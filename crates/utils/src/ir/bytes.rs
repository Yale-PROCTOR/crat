use rustc_ast::{
    token,
    visit::{self, Visitor},
    *,
};
use rustc_ast_pretty::pprust;
use rustc_hir::{
    self as hir,
    def::{DefKind, Res},
};
use rustc_middle::ty::{self, TyCtxt};
use rustc_span::def_id::LocalDefId;

use crate::{ast::unwrap_cast_and_paren, ir::AstToHir};

pub fn byte_string_source(expr: &Expr) -> &Expr {
    let value = unwrap_cast_and_paren(expr);
    if let ExprKind::MethodCall(call) = &value.kind
        && call.seg.ident.as_str() == "as_ptr"
        && call.args.is_empty()
    {
        unwrap_cast_and_paren(&call.receiver)
    } else {
        value
    }
}

pub fn byte_literal(expr: &Expr) -> Option<String> {
    let lit = byte_string_source(expr);
    matches!(&lit.kind, ExprKind::Lit(token) if token.kind == token::LitKind::ByteStr)
        .then(|| pprust::expr_to_string(lit))
}

fn literal_block(block: &Block) -> Option<String> {
    let [stmt] = block.stmts.as_slice() else { return None };
    let StmtKind::Expr(expr) = &stmt.kind else { return None };
    byte_literal(expr)
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum ByteAccess {
    Read,
    Write,
    // A static RefCell can be borrowed if the entire write stays in
    // one expression. Storing its slice in an outer local would escape.
    WriteInPlace,
}

pub fn byte_slice(
    s: &Expr,
    signed: bool,
    access: ByteAccess,
    map: &AstToHir,
    tcx: TyCtxt<'_>,
    bytemuck: &mut bool,
) -> Option<String> {
    let mutable = access != ByteAccess::Read;
    // A const-to-mut pointer cast does not change a read-only byte view.
    let s = if !mutable
        && let ExprKind::MethodCall(call) = &unwrap_cast_and_paren(s).kind
        && call.seg.ident.as_str() == "cast_mut"
        && call.args.is_empty()
        && let Some(receiver) = map.get_expr(call.receiver.id, tcx)
        && tcx
            .typeck(receiver.hir_id.owner)
            .expr_ty(receiver)
            .is_raw_ptr()
    {
        &call.receiver
    } else {
        s
    };
    let (slice, ty) = if let Some((array, ty)) = crate::ir::array_of_as_ptr(s, map, tcx) {
        if expr_has_with_borrow_call(array)
            || (access == ByteAccess::Write && expr_is_static_path(array, map, tcx))
        {
            return None;
        }
        let code = pprust::expr_to_string(array);
        let borrow = if mutable { "&mut " } else { "&" };
        let deref = if expr_is_ref(array, map, tcx) {
            "*"
        } else {
            ""
        };
        let borrow = format!("{borrow}{deref}({code})");
        (borrow, ty)
    } else if let Some(cursor) = slice_cursor_of_as_ptr(s, mutable, map, tcx) {
        cursor
    } else if !mutable
        && let ExprKind::MethodCall(call) = &unwrap_cast_and_paren(s).kind
        && call.seg.ident.as_str() == "as_ptr"
        && let Some(receiver) = map.get_expr(call.receiver.id, tcx)
        && let ty = tcx.typeck(receiver.hir_id.owner).expr_ty(receiver)
        && let Some(method) = crate::ir::c_string_bytes_method(tcx, ty)
    {
        let code = pprust::expr_to_string(&call.receiver);
        (format!("({code}).{method}()"), tcx.types.u8)
    } else if !mutable && let Some(lit) = byte_literal(s) {
        (lit, tcx.types.u8)
    } else if !mutable
        && let ExprKind::If(cond, yes, Some(no)) = &unwrap_cast_and_paren(s).kind
        && let ExprKind::Block(no, None) = &no.kind
    {
        // The two byte strings can have different array lengths.
        let cond = pprust::expr_to_string(cond);
        let yes = literal_block(yes)?;
        let no = literal_block(no)?;
        (
            format!("(if {cond} {{ &{yes}[..] }} else {{ &{no}[..] }})"),
            tcx.types.u8,
        )
    } else {
        return None;
    };
    if ty != tcx.types.u8 && ty != tcx.types.i8 {
        return None;
    }
    if signed == (ty == tcx.types.i8) {
        return Some(slice);
    }
    *bytemuck = true;
    let cast = if mutable {
        "cast_slice_mut"
    } else {
        "cast_slice"
    };
    let elem = if signed { "i8" } else { "u8" };
    Some(format!("bytemuck::{cast}::<_, {elem}>({slice})"))
}

fn expr_is_ref(expr: &Expr, map: &AstToHir, tcx: TyCtxt<'_>) -> bool {
    map.get_expr(expr.id, tcx)
        .is_some_and(|e| tcx.typeck(e.hir_id.owner).expr_ty(e).is_ref())
}

pub fn slice_cursor_of_as_ptr<'tcx>(
    s: &Expr,
    mutable: bool,
    map: &AstToHir,
    tcx: TyCtxt<'tcx>,
) -> Option<(String, ty::Ty<'tcx>)> {
    let ExprKind::MethodCall(call) = &unwrap_cast_and_paren(s).kind else {
        return None;
    };
    let method_name = call.seg.ident.name.as_str();
    if mutable {
        if method_name != "as_mut_ptr" {
            return None;
        }
    } else if method_name != "as_ptr" && method_name != "as_mut_ptr" {
        return None;
    }
    let receiver = &call.receiver;
    if expr_has_with_borrow_call(receiver) {
        return None;
    }
    let (elem_ty, is_mut_cursor) = slice_cursor_elem_ty(receiver, map, tcx)?;
    let is_offset_by = is_offset_by_call(receiver);
    let receiver = pprust::expr_to_string(receiver);
    let slice = if mutable {
        format!("({receiver}).as_slice_mut()")
    } else if is_mut_cursor && is_offset_by {
        format!("({receiver}).as_deref().as_slice()")
    } else {
        format!("({receiver}).as_slice()")
    };
    Some((slice, elem_ty))
}

fn slice_cursor_elem_ty<'tcx>(
    e: &Expr,
    map: &AstToHir,
    tcx: TyCtxt<'tcx>,
) -> Option<(ty::Ty<'tcx>, bool)> {
    let hir_e = map.get_expr(e.id, tcx)?;
    let typeck = tcx.typeck(hir_e.hir_id.owner);
    let ty = typeck.expr_ty(hir_e).peel_refs();
    let ty::TyKind::Adt(adt_def, generic_args) = ty.kind() else {
        return None;
    };
    let item_name = tcx.item_name(adt_def.did());
    let is_mut_cursor = item_name.as_str() == "SliceCursorMut";
    if item_name.as_str() != "SliceCursor" && !is_mut_cursor {
        return None;
    }
    generic_args.iter().find_map(|arg| {
        if let ty::GenericArgKind::Type(ty) = arg.kind() {
            Some((ty, is_mut_cursor))
        } else {
            None
        }
    })
}

pub fn expr_is_static_path(
    expr: &Expr,
    ast_to_hir: &crate::ir::AstToHir,
    tcx: ty::TyCtxt<'_>,
) -> bool {
    ast_to_hir.get_expr(expr.id, tcx).is_some_and(|hir_expr| {
        matches!(
            hir_expr.kind,
            hir::ExprKind::Path(hir::QPath::Resolved(
                _,
                hir::Path {
                    res: Res::Def(DefKind::Static { .. }, _),
                    ..
                }
            ))
        )
    })
}

fn is_offset_by_call(e: &Expr) -> bool {
    matches!(
        &unwrap_cast_and_paren(e).kind,
        ExprKind::MethodCall(call) if call.seg.ident.name.as_str() == "offset_by"
    )
}

fn expr_has_with_borrow_call(expr: &Expr) -> bool {
    struct Finder(bool);

    impl<'ast> Visitor<'ast> for Finder {
        fn visit_expr(&mut self, expr: &'ast Expr) {
            if self.0 {
                return;
            }
            if let ExprKind::MethodCall(call) = &expr.kind
                && matches!(call.seg.ident.as_str(), "with_borrow" | "with_borrow_mut")
            {
                self.0 = true;
                return;
            }
            visit::walk_expr(self, expr);
        }
    }

    let mut finder = Finder(false);
    finder.visit_expr(expr);
    finder.0
}

pub fn size_matches_type<'tcx>(
    map: &AstToHir,
    tcx: TyCtxt<'tcx>,
    size_expr: &Expr,
    ty: ty::Ty<'tcx>,
    def_id: LocalDefId,
) -> bool {
    let bytes = |ty| {
        let env = ty::TypingEnv::post_analysis(tcx, def_id);
        tcx.layout_of(env.as_query_input(ty))
            .ok()
            .map(|layout| layout.size.bytes())
    };
    if let Some(size) = map.get_expr(crate::ast::unwrap_paren(size_expr).id, tcx)
        && let hir::ExprKind::Path(hir::QPath::Resolved(_, path)) = size.kind
        && let Res::Def(DefKind::Const, id) = path.res
        && tcx.typeck(size.hir_id.owner).expr_ty(size).is_usize()
        && let Ok(constant) = tcx.const_eval_poly(id)
        && let Some(value) = constant.try_to_scalar_int()
    {
        return bytes(ty).is_some_and(|n| value.to_bits(value.size()) == u128::from(n));
    }
    if let ExprKind::Call(func, args) = &unwrap_cast_and_paren(size_expr).kind
        && let ExprKind::Path(_, call_path) = &func.kind
        && args.is_empty()
        && let Some(last_seg) = call_path.segments.last()
        && last_seg.ident.name == rustc_span::sym::size_of
        && let Some(box GenericArgs::AngleBracketed(AngleBracketedArgs { args, .. })) =
            &last_seg.args
        && let Some(AngleBracketedArg::Arg(GenericArg::Type(box ty_generic))) = args.first()
        && let Some(ty_generic) = map.get_ty(ty_generic.id, tcx)
    {
        let typeck = tcx.typeck(ty_generic.hir_id.owner);
        let ty_generic = typeck.node_type(ty_generic.hir_id);
        bytes(ty).is_some_and(|size| bytes(ty_generic) == Some(size))
    } else {
        false
    }
}
