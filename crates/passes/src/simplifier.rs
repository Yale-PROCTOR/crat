use rustc_ast::*;
use rustc_ast_pretty::pprust;
use rustc_hash::{FxHashMap, FxHashSet};
use rustc_hir::{
    def::Res,
    def_id::{LocalDefId, LocalModDefId},
    intravisit, {self as hir},
};
use rustc_middle::{
    hir::nested_filter,
    mir::Location,
    thir,
    ty::{self, TyCtxt},
};
use rustc_span::{Symbol, sym};
use serde::Deserialize;
use utils::{
    ast::{unwrap_cast_and_paren_mut, unwrap_paren_mut},
    ir::{AstToHir, HirToThir, ThirToMir},
};

use crate::rustc_ast::mut_visit::MutVisitor as _;

mod unused_assignments;

#[derive(Clone, Copy, Debug, Default, Deserialize)]
#[serde(default)]
pub struct Config {
    pub keep_initializers: bool,
}

pub fn simplify(config: Config, tcx: TyCtxt<'_>) -> String {
    let mut expanded_ast = utils::ast::expanded_ast(tcx);
    let ast_to_hir = utils::ast::make_ast_to_hir(&mut expanded_ast, tcx);
    utils::ast::remove_unnecessary_items_from_ast(&mut expanded_ast);

    let mut hir_visitor = HirVisitor {
        tcx,
        imports: FxHashMap::default(),
    };
    tcx.hir_visit_all_item_likes_in_crate(&mut hir_visitor);

    let hir_to_thir = utils::ir::map_hir_to_thir(tcx);
    let unused_assignments = unused_assignments::find_unused_assignments(tcx);

    let mut visitor = AstVisitor {
        config,
        tcx,
        ast_to_hir,
        hir_to_thir,
        thir_to_mir: unused_assignments.thir_to_mir,
        imports: hir_visitor.imports,
        dead_assignments: unused_assignments.dead_assignments,
    };

    visitor.visit_crate(&mut expanded_ast);
    pprust::crate_to_string_for_macros(&expanded_ast)
}

struct AstVisitor<'tcx> {
    config: Config,
    tcx: TyCtxt<'tcx>,
    ast_to_hir: AstToHir,
    hir_to_thir: HirToThir,
    thir_to_mir: FxHashMap<LocalDefId, ThirToMir>,
    imports: FxHashMap<LocalModDefId, FxHashSet<LocalDefId>>,
    dead_assignments: FxHashSet<(LocalDefId, Location)>,
}

impl mut_visit::MutVisitor for AstVisitor<'_> {
    fn flat_map_stmt(&mut self, s: Stmt) -> smallvec::SmallVec<[Stmt; 1]> {
        let mut stmts = mut_visit::walk_flat_map_stmt(self, s);
        stmts.retain(|stmt| {
            if is_empty_block_stmt(stmt) {
                false
            } else if let StmtKind::Semi(e) = &stmt.kind
                && let ExprKind::Assign(_, r, _) | ExprKind::AssignOp(_, _, r) = &e.kind
                && !utils::ast::has_side_effects(r)
                && let Some(hir_stmt) = self.ast_to_hir.get_stmt(stmt.id, self.tcx)
                && let hir::StmtKind::Semi(e) = hir_stmt.kind
                && matches!(
                    e.kind,
                    hir::ExprKind::Assign(_, _, _) | hir::ExprKind::AssignOp(_, _, _)
                )
                // Overloaded assignments mutate the receiver through a call.
                // Only the call's unit result is dead.
                && self.tcx.typeck(e.hir_id.owner).type_dependent_def_id(e.hir_id).is_none()
                && let Some(loc) = self.hir_expr_to_loc(e)
            {
                !self.dead_assignments.contains(&loc)
            } else {
                true
            }
        });
        stmts
    }

    fn visit_local(&mut self, local: &mut Local) {
        mut_visit::walk_local(self, local);

        if !self.config.keep_initializers
            && let LocalKind::Init(init) = &local.kind
            && !utils::ast::has_side_effects(init)
            && let Some(hir_let_stmt) = self.ast_to_hir.get_let_stmt(local.id, self.tcx)
            && let hir::PatKind::Binding(_, hir_id, _, _) = hir_let_stmt.pat.kind
            && let Some(init) = hir_let_stmt.init
            && let Some(loc) = self.hir_expr_to_loc(init)
            && self.dead_assignments.contains(&loc)
        {
            let typeck = self.tcx.typeck(hir_let_stmt.hir_id.owner);
            let ty = typeck.node_type(hir_id);
            local.kind = LocalKind::Decl;
            if local.ty.is_none() {
                let ty = utils::ir::mir_ty_to_string(ty, self.tcx);
                local.ty = Some(ptr::P(utils::ty!("{ty}")));
            }
        }
    }

    fn visit_expr(&mut self, expr: &mut Expr) {
        if matches!(expr.kind, ExprKind::Cast(_, _)) {
            let hir_expr = self.ast_to_hir.get_expr(expr.id, self.tcx).unwrap();
            if let Some(v) = self.eval_lit_cast(hir_expr) {
                let annotation = if self.need_annotation(hir_expr) || !v.fits_i32() {
                    let typeck = self
                        .tcx
                        .typeck(self.tcx.hir_enclosing_body_owner(hir_expr.hir_id));
                    let ty = typeck.expr_ty(hir_expr);
                    format!("{ty}")
                } else {
                    "".to_string()
                };

                let lit = find_lit(expr);
                let new_expr = if v.is_negative() {
                    utils::expr!("{v}{annotation}")
                } else {
                    match lit.as_str().as_bytes() {
                        [b'0', b'x', ..] => utils::expr!("{v:#x}{annotation}"),
                        [b'0', b'o', ..] => utils::expr!("{v:#o}{annotation}"),
                        [b'0', b'b', ..] => utils::expr!("{v:#b}{annotation}"),
                        _ => utils::expr!("{v}{annotation}"),
                    }
                };
                *expr = new_expr;
                return;
            } else if let Some(tys) = self.compress_casts(hir_expr) {
                let e = unwrap_cast_and_paren_mut(expr);
                mut_visit::walk_expr(self, e);
                self.visit_post(e);
                let mut e_str = pprust::expr_to_string(e);
                if !is_atomic(e) {
                    e_str = format!("({e_str})");
                }
                for ty in &tys[1..] {
                    use std::fmt::Write;
                    write!(e_str, " as {ty}").unwrap();
                }
                *expr = utils::expr!("{e_str}");
                return;
            }
        }

        mut_visit::walk_expr(self, expr);

        self.visit_post(expr);
    }

    fn visit_ty(&mut self, ty: &mut Ty) {
        mut_visit::walk_ty(self, ty);

        if let Some(hir_ty) = self.ast_to_hir.get_ty(ty.id, self.tcx)
            && let hir::TyKind::Path(hir::QPath::Resolved(_, path)) = &hir_ty.kind
            && let Res::Def(kind, def_id) = path.res
        {
            if kind == hir::def::DefKind::TyAlias
                && let mir_ty = self.tcx.type_of(def_id).skip_binder()
                && (utils::file::file_param_index(mir_ty, self.tcx).is_some()
                    || mir_ty.is_numeric()
                        && is_libc_ty(path.segments.last().unwrap().ident.as_str()))
            {
                *ty = utils::ty!("{}", utils::ir::mir_ty_to_string(mir_ty, self.tcx));
            } else if let TyKind::Path(None, ast_path) = &mut ty.kind {
                self.shorten_path(ast_path, hir_ty.hir_id);
            }
        }
    }

    fn visit_pat(&mut self, pat: &mut Pat) {
        mut_visit::walk_pat(self, pat);

        if let Some(hir_pat) = self.ast_to_hir.get_pat(pat.id, self.tcx) {
            match &mut pat.kind {
                PatKind::Path(None, path)
                | PatKind::TupleStruct(None, path, _)
                | PatKind::Struct(None, path, _, _) => {
                    self.shorten_variant_path(path, hir_pat.hir_id);
                }
                _ => {}
            }
        }
    }
}

impl<'tcx> AstVisitor<'tcx> {
    fn is_available(&self, def_id: LocalDefId, mod_id: LocalModDefId) -> bool {
        mod_id == self.tcx.parent_module_from_def_id(def_id)
            || self
                .imports
                .get(&mod_id)
                .is_some_and(|s| s.contains(&def_id))
    }

    fn shorten_path(&self, path: &mut Path, hir_id: hir::HirId) {
        let Some(&res) = self.ast_to_hir.path_span_to_res.get(&path.span) else { return };
        if self.enum_def_id_for_variant_res(res).is_some() {
            self.shorten_variant_path(path, hir_id);
        } else if let Res::Def(_, def_id) = res
            && let Some(local_def_id) = def_id.as_local()
            && let mod_id = self.tcx.parent_module(hir_id)
            && self.is_available(local_def_id, mod_id)
            && let Some(last_seg) = path.segments.last().cloned()
        {
            path.segments.clear();
            path.segments.push(last_seg);
        }
    }

    fn shorten_variant_path(&self, path: &mut Path, hir_id: hir::HirId) {
        if path.segments.len() < 2 {
            return;
        }
        if let Some(&res) = self.ast_to_hir.path_span_to_res.get(&path.span)
            && let Some(enum_def_id) = self.enum_def_id_for_variant_res(res)
            && let mod_id = self.tcx.parent_module(hir_id)
            && self.is_available(enum_def_id, mod_id)
        {
            let enum_seg = path.segments[path.segments.len() - 2].clone();
            let variant_seg = path.segments[path.segments.len() - 1].clone();
            path.segments.clear();
            path.segments.push(enum_seg);
            path.segments.push(variant_seg);
        }
    }

    fn enum_def_id_for_variant_res(&self, res: Res) -> Option<LocalDefId> {
        let Res::Def(kind, def_id) = res else {
            return None;
        };
        let variant_def_id = match kind {
            hir::def::DefKind::Variant => def_id,
            hir::def::DefKind::Ctor(hir::def::CtorOf::Variant, _) => self.tcx.parent(def_id),
            _ => return None,
        };
        self.tcx.parent(variant_def_id).as_local()
    }

    fn hir_expr_to_loc(&self, expr: &hir::Expr<'tcx>) -> Option<(LocalDefId, Location)> {
        let expr = utils::hir::unwrap_drop_temps(expr);
        // A closure shares its enclosing item's HIR owner but has its own
        // THIR expression indices and MIR locations.
        let owner = self.tcx.hir_enclosing_body_owner(expr.hir_id);
        let thir_to_mir = self.thir_to_mir.get(&owner)?;
        let (thir, _) = self.tcx.thir_body(owner).unwrap();
        let thir = thir.borrow();
        let expr_id = thir_unwrap_use(*self.hir_to_thir.exprs.get(&expr.hir_id)?, &thir);
        let loc = *thir_to_mir.expr_to_locs.get(&expr_id)?.first()?;
        Some((owner, loc))
    }

    fn visit_post(&self, expr: &mut Expr) {
        let id = expr.id;

        match &mut expr.kind {
            ExprKind::Struct(box StructExpr { path, .. }) | ExprKind::Path(None, path) => {
                if let Some(hir_expr) = self.ast_to_hir.get_expr(id, self.tcx) {
                    self.shorten_path(path, hir_expr.hir_id);
                }
            }
            _ => {}
        }

        if self.try_simplify_some_unwrap(expr) || try_simplify_ref_deref(expr) {
            return;
        }

        match &mut expr.kind {
            ExprKind::Paren(e) => {
                if is_atomic(e) {
                    *expr = utils::ast::take_expr(e);
                }
            }
            ExprKind::Binary(op, l, r) => {
                if is_zero(l)
                    && matches!(
                        op.node,
                        BinOpKind::Mul
                            | BinOpKind::Div
                            | BinOpKind::Rem
                            | BinOpKind::BitAnd
                            | BinOpKind::Shl
                            | BinOpKind::Shr
                    )
                    || is_zero(r) && matches!(op.node, BinOpKind::Mul | BinOpKind::BitAnd)
                {
                    // avoid clippy::erasing_op
                    *expr = utils::expr!("0");
                } else if matches!(op.node, BinOpKind::Le | BinOpKind::Gt)
                    && is_zero(r)
                    && let Some(hir_expr) = self.ast_to_hir.get_expr(id, self.tcx)
                    && let hir::ExprKind::Binary(_, hir_l, _) = &hir_expr.kind
                    && let typeck = self.tcx.typeck(hir_expr.hir_id.owner)
                    && let ty = typeck.expr_ty(hir_l)
                    && ty.is_integral()
                    && !ty.is_signed()
                {
                    // avoid clippy::absurd_extreme_comparisons
                    if op.node == BinOpKind::Le {
                        op.node = BinOpKind::Eq;
                    } else {
                        op.node = BinOpKind::Ne;
                    }
                }
            }
            _ => {}
        }
    }

    fn try_simplify_some_unwrap(&self, expr: &mut Expr) -> bool {
        if !self.is_option_some_unwrap(expr.id) {
            return false;
        }

        let ExprKind::MethodCall(call) = &mut expr.kind else {
            return false;
        };
        if call.seg.ident.name != sym::unwrap || !call.args.is_empty() {
            return false;
        }

        let receiver = unwrap_paren_mut(&mut call.receiver);
        let ExprKind::Call(callee, args) = &mut receiver.kind else {
            return false;
        };
        if !matches!(&callee.kind, ExprKind::Path(_, _)) {
            return false;
        }
        let [arg] = &mut args[..] else {
            return false;
        };

        *expr = utils::ast::take_expr(arg);
        true
    }

    fn is_option_some_unwrap(&self, node_id: NodeId) -> bool {
        let Some(hir_expr) = self.ast_to_hir.get_expr(node_id, self.tcx) else {
            return false;
        };
        let hir::ExprKind::MethodCall(seg, receiver, [], _) = hir_expr.kind else {
            return false;
        };
        if seg.ident.name != sym::unwrap {
            return false;
        }

        let typeck = self.tcx.typeck(hir_expr.hir_id.owner);
        let ty::TyKind::Adt(receiver_def, _) = typeck.expr_ty(receiver).kind() else {
            return false;
        };
        if !self
            .tcx
            .is_lang_item(receiver_def.did(), hir::LangItem::Option)
        {
            return false;
        }

        let hir::ExprKind::Call(callee, [_]) = receiver.kind else {
            return false;
        };
        let hir::ExprKind::Path(hir::QPath::Resolved(_, path)) = callee.kind else {
            return false;
        };
        let Res::Def(hir::def::DefKind::Ctor(hir::def::CtorOf::Variant, _), def_id) = path.res
        else {
            return false;
        };
        let variant_def_id = self.tcx.parent(def_id);
        self.tcx.item_name(variant_def_id) == sym::Some
            && self
                .tcx
                .is_lang_item(self.tcx.parent(variant_def_id), hir::LangItem::Option)
    }

    fn eval_lit_cast(&self, expr: &hir::Expr) -> Option<Int> {
        let typeck = self
            .tcx
            .typeck(self.tcx.hir_enclosing_body_owner(expr.hir_id));
        let ty = typeck.expr_ty(expr);
        if !ty.is_integral() {
            return None;
        }
        match expr.kind {
            hir::ExprKind::Lit(lit) => {
                if let LitKind::Int(n, _) = lit.node {
                    Some(Int::U128(n.0).to_ty(ty))
                } else {
                    None
                }
            }
            hir::ExprKind::Unary(hir::UnOp::Neg, e) => {
                let v = self.eval_lit_cast(e)?;
                v.neg()
            }
            hir::ExprKind::Cast(e, _) => Some(self.eval_lit_cast(e)?.to_ty(ty)),
            hir::ExprKind::DropTemps(e) => self.eval_lit_cast(e),
            _ => None,
        }
    }

    fn need_annotation(&self, expr: &hir::Expr) -> bool {
        let mut curr_id = expr.hir_id;
        for (parent_id, parent_node) in self.tcx.hir_parent_iter(expr.hir_id) {
            let hir::Node::Expr(parent) = parent_node else { break };
            match parent.kind {
                hir::ExprKind::MethodCall(_, receiver, _, _) => {
                    return receiver.hir_id == curr_id;
                }
                hir::ExprKind::Binary(op, l, _)
                    if matches!(op.node, BinOpKind::Shl | BinOpKind::Shr)
                        && l.hir_id == curr_id =>
                {
                    return true;
                }
                hir::ExprKind::Index(_, idx, _) if idx.hir_id == curr_id => return true,
                hir::ExprKind::Index(_, _, _) => return false,
                hir::ExprKind::Cast(_, _) => {
                    let typeck = self
                        .tcx
                        .typeck(self.tcx.hir_enclosing_body_owner(parent.hir_id));
                    let target = typeck.expr_ty(parent);
                    return target.is_raw_ptr() || target.is_floating_point();
                }
                _ => {}
            }
            curr_id = parent_id;
        }
        false
    }

    fn compress_casts(&self, expr: &hir::Expr) -> Option<Vec<ty::Ty<'tcx>>> {
        let typeck = self
            .tcx
            .typeck(self.tcx.hir_enclosing_body_owner(expr.hir_id));
        let ty = typeck.expr_ty(expr);
        if !ty.is_integral() && !ty.is_bool() {
            return None;
        }
        match expr.kind {
            hir::ExprKind::Cast(e, _) => {
                let mut tys = self.compress_casts(e)?;
                loop {
                    if tys.len() == 1 {
                        if tys[0] != ty {
                            tys.push(ty);
                        }
                        break;
                    }
                    let last = tys.last().unwrap();
                    let size1 = utils::ir::ty_size(*last, expr.hir_id.owner, self.tcx);
                    let size2 = utils::ir::ty_size(ty, expr.hir_id.owner, self.tcx);
                    if size1 != size2 {
                        tys.push(ty);
                        break;
                    } else {
                        tys.pop();
                    }
                }
                Some(tys)
            }
            hir::ExprKind::DropTemps(e) => self.compress_casts(e),
            _ => Some(vec![ty]),
        }
    }
}

fn try_simplify_ref_deref(expr: &mut Expr) -> bool {
    let ExprKind::Unary(UnOp::Deref, inner) = &mut expr.kind else {
        return false;
    };
    let inner = unwrap_paren_mut(inner);
    let ExprKind::AddrOf(BorrowKind::Ref, _, borrowed) = &mut inner.kind else {
        return false;
    };

    *expr = utils::ast::take_expr(borrowed);
    true
}

fn is_empty_block_stmt(stmt: &Stmt) -> bool {
    let (StmtKind::Expr(expr) | StmtKind::Semi(expr)) = &stmt.kind else {
        return false;
    };
    let ExprKind::Block(block, _) = &expr.kind else {
        return false;
    };
    block.stmts.is_empty()
}

fn is_libc_ty(ty: &str) -> bool {
    if ty.starts_with("c_") {
        return true;
    }
    if ty.ends_with("_t")
        && (ty.starts_with("int")
            || ty.starts_with("__int")
            || ty.starts_with("uint")
            || ty.starts_with("__uint")
            || ty.starts_with("off")
            || ty.starts_with("__off")
            || ty.starts_with("size")
            || ty.starts_with("__size")
            || ty.starts_with("isize")
            || ty.starts_with("__isize"))
    {
        return true;
    }
    false
}

fn thir_unwrap_use(expr_id: thir::ExprId, body: &thir::Thir<'_>) -> thir::ExprId {
    if let thir::ExprKind::Use { source } | thir::ExprKind::Scope { value: source, .. } =
        body[expr_id].kind
    {
        thir_unwrap_use(source, body)
    } else {
        expr_id
    }
}

fn is_zero(expr: &Expr) -> bool {
    if let ExprKind::Lit(lit) = &expr.kind {
        lit.kind == token::LitKind::Integer && lit.symbol.as_str() == "0"
    } else {
        false
    }
}

fn find_lit(expr: &Expr) -> Symbol {
    match &expr.kind {
        ExprKind::Lit(lit) => lit.symbol,
        ExprKind::Unary(UnOp::Neg, e) | ExprKind::Cast(e, _) | ExprKind::Paren(e) => find_lit(e),
        _ => panic!("{expr:?}"),
    }
}

fn is_atomic(expr: &Expr) -> bool {
    match &expr.kind {
        ExprKind::Array(..)
        | ExprKind::Call(..)
        | ExprKind::MethodCall(..)
        | ExprKind::Tup(..)
        | ExprKind::Lit(..)
        | ExprKind::Path(..)
        | ExprKind::Break(None, None)
        | ExprKind::Continue(..)
        | ExprKind::Ret(None)
        | ExprKind::Repeat(..)
        | ExprKind::Paren(..)
        | ExprKind::FormatArgs(..) => true,
        ExprKind::Field(e, ..) | ExprKind::Index(e, ..) => is_atomic(e),
        _ => false,
    }
}

#[derive(Debug, Clone, Copy)]
enum Int {
    I8(i8),
    I16(i16),
    I32(i32),
    I64(i64),
    I128(i128),
    Isize(isize),
    U8(u8),
    U16(u16),
    U32(u32),
    U64(u64),
    U128(u128),
    Usize(usize),
}

macro_rules! impl_int_fmt {
    ($trait:ident, $fmt:expr) => {
        impl std::fmt::$trait for Int {
            fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
                match self {
                    Self::I8(v) => std::fmt::$trait::fmt(v, f),
                    Self::I16(v) => std::fmt::$trait::fmt(v, f),
                    Self::I32(v) => std::fmt::$trait::fmt(v, f),
                    Self::I64(v) => std::fmt::$trait::fmt(v, f),
                    Self::I128(v) => std::fmt::$trait::fmt(v, f),
                    Self::Isize(v) => std::fmt::$trait::fmt(v, f),
                    Self::U8(v) => std::fmt::$trait::fmt(v, f),
                    Self::U16(v) => std::fmt::$trait::fmt(v, f),
                    Self::U32(v) => std::fmt::$trait::fmt(v, f),
                    Self::U64(v) => std::fmt::$trait::fmt(v, f),
                    Self::U128(v) => std::fmt::$trait::fmt(v, f),
                    Self::Usize(v) => std::fmt::$trait::fmt(v, f),
                }
            }
        }
    };
}

impl_int_fmt!(Display, "");
impl_int_fmt!(UpperHex, ":X");
impl_int_fmt!(LowerHex, ":x");
impl_int_fmt!(Octal, ":o");
impl_int_fmt!(Binary, ":b");

macro_rules! define_int_conversions {
    ($name:ident, $variant:ident, $ty:ty) => {
        fn $name(self) -> Self {
            match self {
                Self::I8(v) => Self::$variant(v as $ty),
                Self::I16(v) => Self::$variant(v as $ty),
                Self::I32(v) => Self::$variant(v as $ty),
                Self::I64(v) => Self::$variant(v as $ty),
                Self::I128(v) => Self::$variant(v as $ty),
                Self::Isize(v) => Self::$variant(v as $ty),
                Self::U8(v) => Self::$variant(v as $ty),
                Self::U16(v) => Self::$variant(v as $ty),
                Self::U32(v) => Self::$variant(v as $ty),
                Self::U64(v) => Self::$variant(v as $ty),
                Self::U128(v) => Self::$variant(v as $ty),
                Self::Usize(v) => Self::$variant(v as $ty),
            }
        }
    };
}

impl Int {
    define_int_conversions!(to_i8, I8, i8);

    define_int_conversions!(to_i16, I16, i16);

    define_int_conversions!(to_i32, I32, i32);

    define_int_conversions!(to_i64, I64, i64);

    define_int_conversions!(to_i128, I128, i128);

    define_int_conversions!(to_isize, Isize, isize);

    define_int_conversions!(to_u8, U8, u8);

    define_int_conversions!(to_u16, U16, u16);

    define_int_conversions!(to_u32, U32, u32);

    define_int_conversions!(to_u64, U64, u64);

    define_int_conversions!(to_u128, U128, u128);

    define_int_conversions!(to_usize, Usize, usize);

    fn to_ty(self, ty: ty::Ty<'_>) -> Self {
        match ty.kind() {
            ty::Int(ty::IntTy::I8) => self.to_i8(),
            ty::Int(ty::IntTy::I16) => self.to_i16(),
            ty::Int(ty::IntTy::I32) => self.to_i32(),
            ty::Int(ty::IntTy::I64) => self.to_i64(),
            ty::Int(ty::IntTy::I128) => self.to_i128(),
            ty::Int(ty::IntTy::Isize) => self.to_isize(),
            ty::Uint(ty::UintTy::U8) => self.to_u8(),
            ty::Uint(ty::UintTy::U16) => self.to_u16(),
            ty::Uint(ty::UintTy::U32) => self.to_u32(),
            ty::Uint(ty::UintTy::U64) => self.to_u64(),
            ty::Uint(ty::UintTy::U128) => self.to_u128(),
            ty::Uint(ty::UintTy::Usize) => self.to_usize(),
            _ => panic!("{ty}"),
        }
    }

    fn neg(self) -> Option<Self> {
        match self {
            Self::I8(v) => Some(Self::I8(-v)),
            Self::I16(v) => Some(Self::I16(-v)),
            Self::I32(v) => Some(Self::I32(-v)),
            Self::I64(v) => Some(Self::I64(-v)),
            Self::I128(v) => Some(Self::I128(-v)),
            Self::Isize(v) => Some(Self::Isize(-v)),
            _ => None,
        }
    }

    fn is_negative(self) -> bool {
        match self {
            Self::I8(v) => v < 0,
            Self::I16(v) => v < 0,
            Self::I32(v) => v < 0,
            Self::I64(v) => v < 0,
            Self::I128(v) => v < 0,
            Self::Isize(v) => v < 0,
            _ => false,
        }
    }

    fn fits_i32(self) -> bool {
        match self {
            Self::I8(_) | Self::I16(_) | Self::I32(_) => true,
            Self::U8(_) | Self::U16(_) => true,
            Self::U32(v) => v <= i32::MAX as u32,
            Self::I64(v) => v >= i32::MIN as i64 && v <= i32::MAX as i64,
            Self::U64(v) => v <= i32::MAX as u64,
            Self::I128(v) => v >= i32::MIN as i128 && v <= i32::MAX as i128,
            Self::U128(v) => v <= i32::MAX as u128,
            Self::Isize(v) => v >= i32::MIN as isize && v <= i32::MAX as isize,
            Self::Usize(v) => v <= i32::MAX as usize,
        }
    }
}

struct HirVisitor<'tcx> {
    tcx: TyCtxt<'tcx>,
    imports: FxHashMap<LocalModDefId, FxHashSet<LocalDefId>>,
}

impl<'tcx> intravisit::Visitor<'tcx> for HirVisitor<'tcx> {
    type NestedFilter = nested_filter::OnlyBodies;

    fn maybe_tcx(&mut self) -> Self::MaybeTyCtxt {
        self.tcx
    }

    fn visit_use(&mut self, path: &'tcx rustc_hir::UsePath<'tcx>, hir_id: rustc_hir::HirId) {
        intravisit::walk_use(self, path, hir_id);

        let mod_id = self.tcx.parent_module(hir_id);
        let mut add = |res: Option<Res>| {
            if let Some(res) = res
                && let Res::Def(_, def_id) = res
                && let Some(def_id) = def_id.as_local()
            {
                self.imports.entry(mod_id).or_default().insert(def_id);
            }
        };
        add(path.res.value_ns);
        add(path.res.type_ns);
        add(path.res.macro_ns);
    }
}

#[cfg(test)]
mod tests {
    fn run_test(code: &str, includes: &[&str], excludes: &[&str]) {
        run_with_config(code, super::Config::default(), includes, excludes);
    }

    fn run_with_config(code: &str, config: super::Config, includes: &[&str], excludes: &[&str]) {
        let s = utils::compilation::run_compiler_on_str(code, |tcx| super::simplify(config, tcx))
            .unwrap();
        utils::compilation::run_compiler_on_str(&s, utils::type_check).expect(&s);
        for include in includes {
            assert!(s.contains(include), "Expected to find `{include}` in:\n{s}");
        }
        for exclude in excludes {
            assert!(
                !s.contains(exclude),
                "Expected not to find `{exclude}` in:\n{s}"
            );
        }
    }

    #[test]
    fn closure_stores_do_not_share_liveness_with_the_enclosing_function() {
        run_test(
            r#"
fn fill(pair: Option<(u64, u64)>) -> (u64, u64) {
    let mut dead = 0;
    dead = 1; dead = 2; dead = 3; dead = 4;
    let mut result = (0, 0);
    pair.map(|src| {
        result.0 = src.0;
        result.1 = src.1;
    });
    result
}"#,
            &["result.0 = src.0;", "result.1 = src.1;"],
            &["dead = 4;"],
        );
    }

    #[test]
    fn overloaded_assignments_keep_their_receiver_effects() {
        run_test(
            r#"
struct Flags(u8);
impl std::ops::BitOrAssign<u8> for Flags {
    fn bitor_assign(&mut self, value: u8) { self.0 |= value; }
}
fn set(mut flags: Flags) -> u8 {
    flags |= 1;
    flags.0
}"#,
            &["flags |= 1;"],
            &[],
        );
    }

    #[test]
    fn grouped_import_with_self() {
        run_test(
            "use std::io::{self, Read}; fn f(r: &mut impl Read) -> io::Result<usize> { r.read(&mut []) }",
            &["io::Result<usize>"],
            &[],
        );
    }

    #[test]
    fn keep_initializers_still_removes_dead_assignments() {
        let code = "fn f(x: i32) -> i32 { let mut n: i32 = 7 as i32; n = 12; n = x; n }";
        run_test(code, &["let mut n: i32;", "n = x;"], &["= 7", "= 12"]);
        run_with_config(
            code,
            super::Config {
                keep_initializers: true,
            },
            &["let mut n: i32 = 7", "n = x;"],
            &["as i32", "= 12"],
        );
    }

    #[test]
    fn array_length_cast_in_struct_field() {
        run_test(
            "const N: u32 = 3; struct Rows { data: Vec<[i64; N as usize]>, bytes: [u8; 4u32 as usize] }",
            &["N as usize", "[u8; 4]"],
            &["4u32 as usize"],
        );
    }

    #[test]
    fn test_int_cast() {
        run_test("fn f() { 1 as i32 as i64; }", &["1"], &["as"])
    }

    #[test]
    fn test_neg_int_cast() {
        run_test("fn f() { -1 as i32 as i64; }", &["-1"], &["as"])
    }

    #[test]
    fn test_keep_signed_operand_in_raw_pointer_cast() {
        run_test(
            "const SENTINEL: *mut core::ffi::c_void = -(1 as core::ffi::c_int) as *mut core::ffi::c_void;",
            &["-1i32 as *mut core::ffi::c_void"],
            &[],
        )
    }

    #[test]
    fn preserves_integer_arithmetic_width_before_float_cast() {
        run_test(
            r#"
                type Wide = i64;
                const LOWER: f64 = (-(21086676 as i32) as Wide * 10000 as Wide) as f64;
                const UPPER: f64 =
                    (25340230 as Wide * 10000 as i32 as Wide + 799 as Wide) as f64;
            "#,
            &["-21086676i64 * 10000i64", "25340230i64 * 10000i64 + 799i64"],
            &[],
        )
    }

    #[test]
    fn test_hex_int_cast() {
        run_test("fn f() { 0xf as i32 as i64; }", &["0xf"], &["as"])
    }

    #[test]
    fn test_octal_int_cast() {
        run_test("fn f() { 0o17 as i32 as i64; }", &["0o17"], &["as"])
    }

    #[test]
    fn test_binary_int_cast() {
        run_test("fn f() { 0b1111 as i32 as i64; }", &["0b1111"], &["as"])
    }

    #[test]
    fn test_int_cast_method_call() {
        run_test("fn f() { (1 as i32).wrapping_add(0); }", &["1i32"], &["as"])
    }

    #[test]
    fn test_int_cast_shift() {
        run_test("fn f() { (1 as i32 as u32) >> 1; }", &["1u32"], &["as"])
    }

    #[test]
    fn test_int_cast_index() {
        run_test(
            "fn f(a: &[i32]) { let _ = a[0 as usize]; }",
            &["a[0usize]"],
            &["as"],
        )
    }

    #[test]
    fn test_neg_hex_int_cast() {
        run_test("fn f() { 0xff as u8 as i8; }", &["-1"], &["as"])
    }

    #[test]
    fn test_cast_1() {
        run_test("fn f(x: i32) { x as i32 as i32; }", &["x"], &["as"])
    }

    #[test]
    fn test_cast_2() {
        run_test("fn f(x: i32) { x as u32 as i32; }", &["x"], &["as"])
    }

    #[test]
    fn test_cast_3() {
        run_test(
            "fn f(x: i64) { x as i32 as u32; }",
            &["x as u32"],
            &["as i32"],
        )
    }

    #[test]
    fn test_lit_paren() {
        run_test("fn f() { ((1)); }", &["1"], &["(1)"])
    }

    #[test]
    fn test_path_paren() {
        run_test("fn f(x: i32) { ((x)); }", &["x"], &["((x))"])
    }

    #[test]
    fn test_call_paren() {
        run_test("fn f() { ((f())); }", &["f()"], &["((f()))"])
    }

    #[test]
    fn test_method_call_paren() {
        run_test(
            "fn f() { ((1u32.wrapping_add(1))); }",
            &["1u32.wrapping_add(1)"],
            &["((1u32.wrapping_add(1)))"],
        )
    }

    #[test]
    fn test_index_paren() {
        run_test("fn f(x: &[i32]) { ((x[0])); }", &["x[0]"], &["((x[0]))"])
    }

    #[test]
    fn test_field_paren() {
        run_test(
            "struct S(i32); fn f(x: S) { ((x.0)); }",
            &["x.0"],
            &["((x.0))"],
        )
    }

    #[test]
    fn test_empty_block_stmt() {
        run_test(
            r#"extern "C" { fn g(); } unsafe fn f() { {} 'a: {} {}; 'b: {}; g(); }"#,
            &["g();"],
            &["{}", "'a", "'b"],
        )
    }

    #[test]
    fn test_nested_empty_block_stmt() {
        run_test(
            r#"extern "C" { fn g(); } unsafe fn f() { { {}; } g(); }"#,
            &["g();"],
            &["{}"],
        )
    }

    #[test]
    fn test_keep_empty_block_value() {
        run_test("fn f() { let _ = {}; }", &["let _ = {};"], &[])
    }

    #[test]
    fn test_some_unwrap_ref_arg() {
        run_test(
            "fn g(_: &mut i32) {} fn f() { let mut x = 0; g(Some(&mut x).unwrap()); }",
            &["g(&mut x)"],
            &["Some(&mut x).unwrap()"],
        )
    }

    #[test]
    fn test_some_unwrap_deref_assignment() {
        run_test(
            "fn f() -> i32 { let mut x = 0; *Some(&mut x).unwrap() = 1; x }",
            &["x = 1; x"],
            &["*Some(&mut x).unwrap()"],
        )
    }

    #[test]
    fn test_some_unwrap_deref_call_result() {
        run_test(
            "fn cast_ref<T>(x: &T) -> &T { x } fn f(x: i32) -> i32 { *Some(cast_ref(&x)).unwrap() }",
            &["*cast_ref(&x)"],
            &["Some(cast_ref(&x)).unwrap()"],
        )
    }

    #[test]
    fn test_ref_deref() {
        run_test(
            "fn f(seed: &mut i32) -> i32 { *seed = 69069 * *&*seed + 1; *&*seed }",
            &["*seed = 69069 * *seed + 1", "; *seed }"],
            &["*&"],
        )
    }

    #[test]
    fn test_do_not_simplify_shadowed_some_unwrap() {
        run_test(
            "struct W(i32); impl W { fn unwrap(self) -> i32 { self.0 } } fn Some(x: i32) -> W { W(x) } fn f() -> i32 { Some(1).unwrap() }",
            &["Some(1).unwrap()"],
            &[],
        )
    }

    #[test]
    fn test_do_not_simplify_raw_ref_deref() {
        run_test(
            "unsafe fn f(x: *mut i32) -> i32 { *(&raw const *x) }",
            &["&raw const"],
            &[],
        )
    }

    #[test]
    fn test_int_cast_out_of_i32_range() {
        run_test("fn f() { 0xb504f32d as u32; }", &["0xb504f32du32"], &["as"])
    }

    #[test]
    fn test_keep_generics_when_shortening_ty_path() {
        run_test(
            "mod m { pub struct S<'a, T>(&'a T); } use crate::m::S; fn f<'a>(x: &'a i32) { let _y: crate::m::S<'a, i32>; }",
            &["let _y: S<'a, i32>;"],
            &[],
        )
    }

    #[test]
    fn test_shorten_struct_construction_path() {
        run_test(
            "mod m { pub struct S { pub x: i32 } } use crate::m::S; fn f() -> crate::m::S { crate::m::S { x: 1 } }",
            &["S { x: 1 }"],
            &["crate::m::S {"],
        )
    }

    #[test]
    fn test_shorten_path_expr() {
        run_test(
            "mod m { pub fn g() {} } use crate::m::g; fn f() { crate::m::g(); }",
            &["g()"],
            &["crate::m::g()"],
        )
    }

    #[test]
    fn shorten_enum_constructor_keeps_the_enum_name() {
        run_test(
            "enum E { A(i32), B } fn f() -> [E; 2] { [crate::E::A(42), E::B] }",
            &["E::A(42)", "E::B"],
            &["crate::E::A"],
        )
    }

    #[test]
    fn test_shorten_enum_variant_pat_with_imported_enum() {
        run_test(
            "mod m { pub enum E { A, B } } use crate::m::E; fn f(e: E) -> i32 { match e { crate::m::E::A => 1, crate::m::E::B => 2 } }",
            &["E::A => 1", "E::B => 2"],
            &["crate::m::E::A", "crate::m::E::B"],
        )
    }

    #[test]
    fn test_shorten_enum_variant_pat_with_local_enum() {
        run_test(
            "enum E { A } fn f(e: E) -> i32 { match e { crate::E::A => 1 } }",
            &["E::A => 1"],
            &["crate::E::A", "{ A => 1"],
        )
    }
}
