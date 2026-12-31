use etrace::some_or;
use rustc_ast::{mut_visit::MutVisitor as _, *};
use rustc_ast_pretty::pprust;
use rustc_hash::{FxHashMap, FxHashSet};
use rustc_hir::{
    self as hir, HirId,
    def::{DefKind, Res},
    def_id::LocalDefId,
    intravisit,
};
use rustc_infer::infer::TyCtxtInferExt;
use rustc_middle::{
    hir::nested_filter,
    ty::{self, Ty, TyCtxt},
};
use rustc_span::{Symbol, sym};
use rustc_trait_selection::traits::type_known_to_meet_bound_modulo_regions;
use utils::{expr, item};

use crate::return_escape;

pub fn replace_static(tcx: TyCtxt<'_>) -> String {
    let mut krate = utils::ast::expanded_ast(tcx);
    let ast_to_hir = utils::ast::make_ast_to_hir(&mut krate, tcx);
    utils::ast::remove_unnecessary_items_from_ast(&mut krate);

    let mut statics = FxHashMap::default();
    for def_id in tcx.hir_body_owners() {
        if matches!(tcx.def_kind(def_id), DefKind::Static { .. }) {
            statics.insert(def_id, Vec::new());
        }
    }
    let returned_statics = return_escape::statics_returned_by_non_raw_address(tcx);

    let mut visitor = HirVisitor {
        tcx,
        statics,
        calls: return_escape::Calls::default(),
    };
    tcx.hir_visit_all_item_likes_in_crate(&mut visitor);

    let mut immutables = FxHashSet::default();
    let mut cells = FxHashSet::default();
    let mut refcells = FxHashSet::default();
    let mut mutating_calls = FxHashSet::default();
    let mut local_borrows = FxHashMap::default();
    let mut shadows = FxHashMap::<HirId, FxHashSet<Symbol>>::default();
    let mut assignments = FxHashMap::default();
    let mut release = FxHashSet::default();
    for (def_id, exprs) in visitor.statics {
        if exprs.is_empty() || returned_statics.contains(&def_id) {
            continue;
        }
        let ty = tcx.type_of(def_id).instantiate_identity();
        let env = ty::TypingEnv::post_analysis(tcx, def_id);
        if exprs.iter().all(|(_, mutated)| !*mutated) {
            let (infcx, param_env) = tcx.infer_ctxt().build_with_typing_env(env);
            if let Some(sync) = tcx.lang_items().sync_trait()
                && type_known_to_meet_bound_modulo_regions(&infcx, param_env, ty, sync)
            {
                immutables.insert(def_id);
            }
        } else if exprs.iter().all(|(e, _)| match e.kind {
            hir::ExprKind::AddrOf(..) | hir::ExprKind::MethodCall(..) => false,
            hir::ExprKind::Assign(lhs, ..) | hir::ExprKind::AssignOp(_, lhs, _) => {
                matches!(lhs.kind, hir::ExprKind::Path(..))
                    || matches!(lhs.kind, hir::ExprKind::Index(base, ..) if get_static_from_hir_expr(base).is_some())
            }
            _ => true,
        }) && tcx.type_is_copy_modulo_regions(env, ty)
        {
            cells.insert(def_id);
        } else {
            let Some(scopes) = visitor.calls.scopes(tcx, &exprs) else {
                continue;
            };
            assignments.extend(scopes.assignments);
            release.extend(scopes.release.into_iter().map(|id| (id, def_id)));
            for (scope, params) in scopes.shadows {
                shadows.entry(scope).or_default().extend(params);
            }
            for block in scopes.blocks {
                local_borrows.insert((block, def_id), None);
            }
            refcells.insert(def_id);
            for (expr, mutated) in exprs {
                if mutated {
                    mutating_calls.extend(enclosing_calls(tcx, expr.hir_id).map(|id| (id, def_id)));
                }
            }
        }
    }

    if !cells.is_empty() || !refcells.is_empty() {
        for feature in [
            sym::never_type,
            Symbol::intern("thread_local_internals"),
            Symbol::intern("as_array_of_cells"),
        ] {
            if !tcx.features().enabled(feature) {
                krate
                    .attrs
                    .push(utils::ast::make_inner_attribute(sym::feature, feature, tcx));
            }
        }
    }

    let mut visitor = AstVisitor {
        startup: constant_startup(tcx, &cells),
        tcx,
        ast_to_hir,
        immutables,
        cells,
        refcells,
        mutating_calls,
        local_borrows,
        shadows,
        release,
        assignments,
        borrows: FxHashMap::default(),
    };
    visitor.visit_crate(&mut krate);

    pprust::crate_to_string_for_macros(&krate)
}

// C2Rust sometimes registers a constructor just to assign a scalar constant.
// Move that value into the cell before removing the registration. A second
// constructor could observe the old value, so leave ordered startup alone.
struct Startup {
    registration: LocalDefId,
    target: LocalDefId,
    value: String,
}

fn constant_startup(tcx: TyCtxt<'_>, cells: &FxHashSet<LocalDefId>) -> Option<Startup> {
    let mut arrays = tcx.hir_body_owners().filter(|&id| {
        matches!(tcx.def_kind(id), DefKind::Static { .. })
            && tcx
                .codegen_fn_attrs(id)
                .link_section
                .is_some_and(|s| s.as_str().starts_with(".init_array"))
    });
    let registration = arrays.next()?;
    if arrays.next().is_some()
        || tcx.codegen_fn_attrs(registration).link_section?.as_str() != ".init_array"
        || tcx.visibility(registration).is_public()
        || tcx
            .codegen_fn_attrs(registration)
            .contains_extern_indicator()
        || !tcx.has_attr(registration, sym::used)
    {
        return None;
    }
    let hir::ExprKind::Array([callback]) = tcx.hir_body_owned_by(registration).value.kind else {
        return None;
    };
    let hir::ExprKind::Path(hir::QPath::Resolved(_, path)) = callback.kind else { return None };
    let Res::Def(DefKind::Fn, init) = path.res else { return None };
    let init = init.as_local()?;
    let hir::ExprKind::Block(block, _) = tcx.hir_body_owned_by(init).value.kind else {
        return None;
    };
    let [statement] = block.stmts else { return None };
    let hir::StmtKind::Semi(expr) = statement.kind else { return None };
    let hir::ExprKind::Assign(lhs, rhs, _) = expr.kind else { return None };
    let target = get_static_from_hir_expr(lhs)?;
    if block.expr.is_some()
        || !cells.contains(&target)
        || tcx.local_parent(init) != tcx.local_parent(target)
        || tcx.visibility(target).is_public()
        || tcx.codegen_fn_attrs(target).contains_extern_indicator()
        || !matches!(
            tcx.hir_body_owned_by(target).value.kind,
            hir::ExprKind::Lit(_)
        )
        || !constant_scalar(tcx, rhs)
    {
        return None;
    }
    let value = tcx.sess.source_map().span_to_snippet(rhs.span).ok()?;
    Some(Startup {
        registration,
        target,
        value,
    })
}

fn constant_scalar(tcx: TyCtxt<'_>, e: &hir::Expr<'_>) -> bool {
    use hir::ExprKind as E;
    if let E::DropTemps(x) = e.kind {
        return constant_scalar(tcx, x);
    }
    let ty = tcx.typeck(e.hir_id.owner).expr_ty(e);
    if e.span.from_expansion() || !(ty.is_integral() || ty.is_bool()) {
        return false;
    }
    let scalar = |value| constant_scalar(tcx, value);
    match e.kind {
        E::Lit(_) => true,
        E::Path(hir::QPath::Resolved(_, path)) => matches!(path.res, Res::Def(DefKind::Const, _)),
        E::Unary(UnOp::Neg, x) => matches!(x.kind, E::Lit(_)),
        E::Binary(op, a, b) => op.node.is_comparison() && scalar(a) && scalar(b),
        E::If(test, a, Some(b)) => scalar(test) && scalar(a) && scalar(b),
        E::Block(block, _) => block.stmts.is_empty() && block.expr.is_some_and(scalar),
        _ => false,
    }
}

struct AstVisitor<'tcx> {
    startup: Option<Startup>,
    tcx: TyCtxt<'tcx>,
    ast_to_hir: utils::ir::AstToHir,
    immutables: FxHashSet<LocalDefId>,
    cells: FxHashSet<LocalDefId>,
    refcells: FxHashSet<LocalDefId>,
    mutating_calls: FxHashSet<(HirId, LocalDefId)>,
    borrows: FxHashMap<LocalDefId, Borrow>,
    local_borrows: FxHashMap<(HirId, LocalDefId), Option<Borrow>>,
    shadows: FxHashMap<HirId, FxHashSet<Symbol>>,
    release: FxHashSet<(HirId, LocalDefId)>,
    assignments: FxHashMap<HirId, String>,
}

struct Borrow {
    path: String,
    binding: String,
    mutable: bool,
}

impl Borrow {
    fn wrap(&self, expr: &mut Expr) {
        let method = self.method();
        let path = &self.path;
        let binding = &self.binding;
        let e = pprust::expr_to_string(expr);
        *expr = expr!("{path}.{method}(|{binding}| {e})");
    }

    fn method(&self) -> &'static str {
        if self.mutable {
            "with_borrow_mut"
        } else {
            "with_borrow"
        }
    }
}

impl<'tcx> AstVisitor<'tcx> {
    fn borrow_static(
        &mut self,
        id: LocalDefId,
        source: HirId,
        path: String,
        mutable: bool,
    ) -> &str {
        let name = self.tcx.item_name(id.to_def_id());
        if !self.local_borrows.is_empty()
            && let Some(key) = self
                .tcx
                .hir_parent_id_iter(source)
                .filter(|scope| self.local_borrows.contains_key(&(*scope, id)))
                .last()
            && let Some(slot) = self.local_borrows.get_mut(&(key, id))
        {
            let borrow = slot.get_or_insert_with(|| Borrow {
                path,
                binding: format!("{name}_{}_ref", id.local_def_index.as_u32()),
                mutable: false,
            });
            borrow.mutable |= mutable;
            return &borrow.binding;
        }
        let mut binding = format!("{name}_ref");
        if self.borrows.values().any(|b| b.binding == binding) {
            binding = format!("{name}_{}_ref", id.local_def_index.as_u32());
        }
        let borrow = self.borrows.entry(id).or_insert_with(|| Borrow {
            path,
            binding,
            mutable: false,
        });
        borrow.mutable |= mutable;
        &borrow.binding
    }

    fn introduce_borrow(&mut self, expr: &mut Expr) {
        for (_, borrow) in self.borrows.drain() {
            borrow.wrap(expr);
        }
    }

    fn hir_expr_type_contains_ref_or_raw_ptr(&self, expr: &hir::Expr<'_>) -> bool {
        let typeck = self.tcx.typeck(expr.hir_id.owner);
        ty_contains_ref_or_raw_ptr(typeck.expr_ty(expr))
    }

    fn get_hir_parent(&self, hir_id: HirId) -> hir::Node<'tcx> {
        for (_, node) in self.tcx.hir_parent_iter(hir_id) {
            if let hir::Node::Expr(e) = node
                && matches!(e.kind, hir::ExprKind::DropTemps(_))
            {
                continue;
            }
            return node;
        }
        panic!()
    }
}

impl mut_visit::MutVisitor for AstVisitor<'_> {
    fn visit_block(&mut self, body: &mut Block) {
        mut_visit::walk_block(self, body);
        let Some(&id) = self.ast_to_hir.local_map.get(&body.id) else {
            return;
        };
        if let Some(params) = self.shadows.remove(&id) {
            for name in params {
                body.stmts
                    .insert(0, utils::stmt!("let mut {name} = {name};"));
            }
        }
        for ((block, _), slot) in &self.local_borrows {
            if *block != id {
                continue;
            }
            let Some(borrow) = slot else {
                continue;
            };
            let method = borrow.method();
            let mut wrapper = expr!("{}.{method}(|{}| {{}})", borrow.path, borrow.binding);
            let ExprKind::MethodCall(call) = &mut wrapper.kind else { unreachable!() };
            let ExprKind::Closure(closure) = &mut call.args[0].kind else { unreachable!() };
            let ExprKind::Block(inner, _) = &mut closure.body.kind else { unreachable!() };
            std::mem::swap(&mut **inner, body);
            // A function-local thread_local! and its type declarations
            // must still be visible at the new borrow site.
            inner.stmts.retain(|stmt| {
                if matches!(stmt.kind, StmtKind::Item(..)) {
                    body.stmts.push(stmt.clone());
                    false
                } else {
                    true
                }
            });
            body.stmts.push(Stmt {
                id: DUMMY_NODE_ID,
                kind: StmtKind::Expr(ptr::P(wrapper)),
                span: body.span,
            });
        }
    }

    fn visit_item(&mut self, item: &mut Item) {
        mut_visit::walk_item(self, item);
        if let ItemKind::Static(box static_item) = &mut item.kind
            && let Some(def_id) = self.ast_to_hir.global_map.get(&item.id)
        {
            if let Some(init) = &self.startup {
                if *def_id == init.registration {
                    item.attrs
                        .retain(|a| !a.has_name(sym::used) && !a.has_name(sym::link_section));
                } else if *def_id == init.target {
                    static_item.expr = Some(ptr::P(expr!("{}", init.value)));
                }
            }
            if self.immutables.contains(def_id) {
                static_item.mutability = Mutability::Not;
            } else if self.cells.contains(def_id) || self.refcells.contains(def_id) {
                let cell = if self.cells.contains(def_id) {
                    "Cell"
                } else {
                    "RefCell"
                };
                let visibility = pprust::vis_to_string(&item.vis);
                let name = static_item.ident.name;
                let ty = pprust::ty_to_string(&static_item.ty);
                let init = pprust::expr_to_string(static_item.expr.as_ref().unwrap());
                *item = item!(
                    "thread_local! {{
                        {visibility} static {name}: std::cell::{cell}<{ty}> =
                            const {{ std::cell::{cell}::new({init}) }};
                    }}"
                );
            }
        }
    }

    fn visit_expr(&mut self, expr: &mut Expr) {
        let had_previous_borrows = !self.borrows.is_empty();
        if let Some(&id) = self.ast_to_hir.local_map.get(&expr.id)
            && let Some(ty) = self.assignments.remove(&id)
            && let ExprKind::Assign(lhs, rhs, _) | ExprKind::AssignOp(_, lhs, rhs) = &mut expr.kind
        {
            let pending = std::mem::take(&mut self.borrows);
            self.visit_expr(rhs);
            self.introduce_borrow(rhs);
            let value = pprust::expr_to_string(rhs);
            let name = format!("__crat_rhs_{}", id.local_id.as_u32());
            **rhs = expr!("{name}");
            self.visit_expr(lhs);
            self.introduce_borrow(expr);
            *expr = expr!(
                "{{let {name}: {ty} = {value}; {}}}",
                pprust::expr_to_string(expr)
            );
            self.borrows = pending;
            return;
        }
        mut_visit::walk_expr(self, expr);

        let hir_expr = some_or!(self.ast_to_hir.get_expr(expr.id, self.tcx), return);
        match &mut expr.kind {
            ExprKind::Path(_, _) => {
                if let Some(def_id) = get_static_from_hir_expr(hir_expr)
                    && let Some((_, is_mut)) = find_context(hir_expr, self.tcx)
                {
                    if self.cells.contains(&def_id)
                        && !is_mut
                        && !matches!(self.tcx.parent_hir_node(hir_expr.hir_id),
                            hir::Node::Expr(hir::Expr {kind: hir::ExprKind::Index(base, ..), ..})
                            if base.hir_id == hir_expr.hir_id &&
                                matches!(self.tcx.type_of(def_id).instantiate_identity().kind(), ty::Array(..)))
                    {
                        let path = pprust::expr_to_string(expr);
                        *expr = expr!("{path}.get()");
                    } else if self.refcells.contains(&def_id) {
                        let parent = self.get_hir_parent(hir_expr.hir_id);
                        let binding = self.borrow_static(
                            def_id,
                            hir_expr.hir_id,
                            pprust::expr_to_string(expr),
                            is_mut,
                        );
                        if matches!(parent, hir::Node::Expr(e)
                            if matches!(e.kind, hir::ExprKind::Field(base, _) | hir::ExprKind::Index(base, ..)
                                if base.hir_id == hir_expr.hir_id))
                        {
                            *expr = expr!("{binding}");
                        } else {
                            *expr = expr!("*{binding}");
                        }
                    }
                }
            }
            ExprKind::Index(base, idx, _) => {
                let hir::ExprKind::Index(hir_base, _, _) = &hir_expr.kind else {
                    panic!("{hir_expr:?}");
                };
                if let Some(def_id) = get_static_from_hir_expr(hir_base)
                    && self.cells.contains(&def_id)
                    && matches!(
                        self.tcx.type_of(def_id).instantiate_identity().kind(),
                        ty::Array(..)
                    )
                    && let Some((_, false)) = find_context(hir_expr, self.tcx)
                {
                    let path = pprust::expr_to_string(base);
                    let idx = pprust::expr_to_string(idx);
                    *expr = expr!("{path}.with(|__v| __v.as_array_of_cells()[{idx}].get())");
                }
            }
            ExprKind::Assign(lhs, rhs, _) => {
                let hir::ExprKind::Assign(hir_lhs, _, _) = &hir_expr.kind else {
                    // Destructuring assignments have no single static target.
                    return;
                };
                if let Some(def_id) = get_static_from_hir_expr(hir_lhs)
                    && self.cells.contains(&def_id)
                {
                    let x = pprust::expr_to_string(lhs);
                    let rhs = pprust::expr_to_string(rhs);
                    *expr = expr!("{x}.set({rhs})");
                } else if let hir::ExprKind::Index(hir_base, _, _) = hir_lhs.kind
                    && let Some(def_id) = get_static_from_hir_expr(hir_base)
                    && self.cells.contains(&def_id)
                {
                    let rhs = pprust::expr_to_string(rhs);
                    let ExprKind::Index(base, idx, _) = &lhs.kind else { panic!("{lhs:?}") };
                    let x = pprust::expr_to_string(base);
                    let idx = pprust::expr_to_string(idx);
                    *expr = expr!("{x}.with(|__v| __v.as_array_of_cells()[{idx}].set({rhs}))");
                }
            }
            ExprKind::AssignOp(op, lhs, rhs) => {
                let hir::ExprKind::AssignOp(_, hir_lhs, _) = &hir_expr.kind else {
                    panic!("{hir_expr:?}");
                };
                let op = match op.node {
                    AssignOpKind::AddAssign => "+",
                    AssignOpKind::SubAssign => "-",
                    AssignOpKind::MulAssign => "*",
                    AssignOpKind::DivAssign => "/",
                    AssignOpKind::RemAssign => "%",
                    AssignOpKind::BitXorAssign => "^",
                    AssignOpKind::BitAndAssign => "&",
                    AssignOpKind::BitOrAssign => "|",
                    AssignOpKind::ShlAssign => "<<",
                    AssignOpKind::ShrAssign => ">>",
                };
                if let Some(def_id) = get_static_from_hir_expr(hir_lhs)
                    && self.cells.contains(&def_id)
                {
                    let x = pprust::expr_to_string(lhs);
                    let rhs = pprust::expr_to_string(rhs);
                    *expr = expr!("{x}.set({x}.get() {op} ({rhs}))");
                } else if let hir::ExprKind::Index(hir_base, _, _) = hir_lhs.kind
                    && let Some(def_id) = get_static_from_hir_expr(hir_base)
                    && self.cells.contains(&def_id)
                {
                    let rhs = pprust::expr_to_string(rhs);
                    let ExprKind::Index(base, idx, _) = &lhs.kind else { panic!("{lhs:?}") };
                    let x = pprust::expr_to_string(base);
                    let idx = pprust::expr_to_string(idx);
                    *expr = expr!(
                        "{x}.with(|__v| {{
                            let __v = &__v.as_array_of_cells()[{idx}];
                            __v.set(__v.get() {op} ({rhs}));
                        }})"
                    );
                }
            }
            ExprKind::AddrOf(kind, mutability, _) => {
                let hir::ExprKind::AddrOf(_, _, hir_e) = &hir_expr.kind else {
                    panic!("{hir_expr:?}");
                };
                if let Some(def_id) = get_static_from_hir_expr(hir_e)
                    && let Some(borrow) = self.borrows.get(&def_id)
                {
                    let binding = &borrow.binding;
                    *expr = match (kind, mutability) {
                        (BorrowKind::Ref, _) => expr!("{binding}"),
                        (BorrowKind::Raw, Mutability::Not) => expr!("(&raw const *{binding})"),
                        (BorrowKind::Raw, Mutability::Mut) => expr!("(&raw mut *{binding})"),
                    };
                }
            }
            _ => {}
        }

        // A previous argument may still borrow a different static. Release
        // only values copied out here before a call that reenters their owner.
        if !self.release.is_empty() {
            self.borrows.retain(|&id, borrow| {
                if self.release.contains(&(hir_expr.hir_id, id)) {
                    borrow.wrap(expr);
                    false
                } else {
                    true
                }
            });
        }
        if had_previous_borrows || self.borrows.is_empty() {
            return;
        }
        match self.get_hir_parent(hir_expr.hir_id) {
            hir::Node::Expr(e) => {
                if self.borrows.values().all(|borrow| !borrow.mutable)
                    && match e.kind {
                        hir::ExprKind::Call(_, args) => {
                            // A later mutable argument must share the borrow with earlier reads.
                            args.iter().any(|arg| arg.hir_id == hir_expr.hir_id)
                                && !enclosing_calls(self.tcx, hir_expr.hir_id).any(|call| {
                                    self.borrows
                                        .keys()
                                        .any(|&id| self.mutating_calls.contains(&(call, id)))
                                })
                        }
                        // A match can copy fields without moving the whole scrutinee.
                        // Keep that match inside the borrow for non-Copy values.
                        hir::ExprKind::Match(scrutinee, ..) => {
                            scrutinee.hir_id == hir_expr.hir_id
                                && (!scrutinee.is_syntactic_place_expr()
                                    || is_copy_expr(self.tcx, scrutinee))
                        }
                        _ => false,
                    }
                    && !self.hir_expr_type_contains_ref_or_raw_ptr(hir_expr)
                {
                    self.introduce_borrow(expr);
                }

                if let hir::ExprKind::If(p, _, _) | hir::ExprKind::Ret(Some(p)) = e.kind
                    && std::iter::once(hir_expr.hir_id)
                        .chain(self.tcx.hir_parent_id_iter(hir_expr.hir_id))
                        .any(|id| id == p.hir_id)
                {
                    // Don't introduce borrows at If condition boundary when
                    // the If is embedded in a larger expression — the Stmt
                    // boundary will wrap the whole statement instead.
                    // But do NOT skip for else-if: the inner If is in the
                    // else branch and its condition is a separate scope.
                    let parent_of_if = self.get_hir_parent(e.hir_id);
                    let is_else_if = if let hir::Node::Expr(pe) = parent_of_if
                        && let hir::ExprKind::If(cond, _, _) = &pe.kind
                    {
                        e.hir_id != cond.hir_id
                            && !self
                                .tcx
                                .hir_parent_id_iter(e.hir_id)
                                .any(|id| id == cond.hir_id)
                    } else {
                        false
                    };
                    let skip = matches!(e.kind, hir::ExprKind::If(..))
                        && !is_else_if
                        && !matches!(
                            parent_of_if,
                            hir::Node::Stmt(_) | hir::Node::LetStmt(_) | hir::Node::Block(_)
                        );
                    if !skip {
                        self.introduce_borrow(expr);
                    }
                }
            }
            hir::Node::Stmt(_) | hir::Node::LetStmt(_) => {
                self.introduce_borrow(expr);
            }
            hir::Node::Block(block) => {
                let mut parent = self.get_hir_parent(block.hir_id);
                if let hir::Node::Expr(e) = parent
                    && matches!(e.kind, hir::ExprKind::Block(..))
                {
                    parent = self.get_hir_parent(e.hir_id);
                }
                if !matches!(parent, hir::Node::Expr(e) if matches!(e.kind, hir::ExprKind::If(..)))
                {
                    self.introduce_borrow(expr);
                }
            }
            _ => {}
        }
    }
}

fn enclosing_calls(tcx: TyCtxt<'_>, expr: HirId) -> impl Iterator<Item = HirId> {
    tcx.hir_parent_iter(expr)
        .map_while(|(_, node)| match node {
            hir::Node::Expr(e) => Some(e),
            _ => None,
        })
        .filter(|e| matches!(e.kind, hir::ExprKind::Call(..)))
        .map(|e| e.hir_id)
}

pub(super) fn ty_contains_ref_or_raw_ptr(ty: Ty<'_>) -> bool {
    match ty.kind() {
        ty::Ref(..) | ty::RawPtr(..) => true,
        ty::Array(ty, _) | ty::Slice(ty) => ty_contains_ref_or_raw_ptr(*ty),
        ty::Tuple(tys) => tys.iter().any(ty_contains_ref_or_raw_ptr),
        // A borrowed handle such as BorrowedFd<'_> can carry its borrow
        // in a lifetime parameter without any reference type argument.
        ty::Adt(_, args) => {
            args.iter().any(|arg| arg.as_region().is_some())
                || args.types().any(ty_contains_ref_or_raw_ptr)
        }
        _ => false,
    }
}

fn get_static_from_hir_expr(expr: &hir::Expr<'_>) -> Option<LocalDefId> {
    if let hir::ExprKind::Path(hir::QPath::Resolved(_, path)) = &expr.kind
        && let Res::Def(DefKind::Static { .. }, def_id) = path.res
        && let Some(def_id) = def_id.as_local()
    {
        Some(def_id)
    } else {
        None
    }
}

pub(super) fn is_copy_expr<'tcx>(tcx: TyCtxt<'tcx>, expr: &hir::Expr<'tcx>) -> bool {
    let owner = expr.hir_id.owner;
    tcx.type_is_copy_modulo_regions(
        ty::TypingEnv::post_analysis(tcx, owner),
        tcx.typeck(owner).expr_ty(expr),
    )
}

// Keep the borrow across a match only for scalar results computed without
// control transfers or callbacks that could re-enter the borrowed static.
fn simple_match_value<'tcx>(tcx: TyCtxt<'tcx>, expr: &hir::Expr<'tcx>) -> bool {
    let typeck = tcx.typeck(expr.hir_id.owner);
    let ty = typeck.expr_ty(expr);
    if !ty.is_primitive() && !ty.is_raw_ptr() {
        return false;
    }
    let simple = |value| simple_match_value(tcx, value);
    let (callee, args) = match expr.kind {
        hir::ExprKind::Path(_) | hir::ExprKind::Lit(_) => return true,
        hir::ExprKind::Cast(value, _) => return simple(value),
        hir::ExprKind::Block(block, _) => {
            return block.stmts.is_empty() && block.expr.is_some_and(simple);
        }
        hir::ExprKind::MethodCall(_, recv, args, _) if simple(recv) => {
            (typeck.type_dependent_def_id(expr.hir_id), args)
        }
        hir::ExprKind::Call(func, args) if matches!(func.kind, hir::ExprKind::Path(_)) => {
            let ty::FnDef(def, _) = typeck.expr_ty(func).kind() else { return false };
            (Some(*def), args)
        }
        _ => return false,
    };
    callee.is_some_and(|def| !def.is_local() && tcx.crate_name(def.krate) == sym::core)
        && args.iter().all(simple)
}

fn can_borrow_tail_match<'tcx>(tcx: TyCtxt<'tcx>, id: HirId, arms: &[hir::Arm<'tcx>]) -> bool {
    let owner = tcx.hir_enclosing_body_owner(id);
    let hir::ExprKind::Block(block, _) = tcx.hir_body_owned_by(owner).value.kind else {
        return false;
    };
    block.expr.is_some_and(|tail| tail.hir_id == id)
        && arms.iter().all(|arm| {
            arm.guard.is_none()
                && arm.pat.walk_short(|p| {
                    !matches!(
                        p.kind,
                        hir::PatKind::Binding(BindingMode(ByRef::Yes(_), _), ..)
                    )
                })
                && simple_match_value(tcx, arm.body)
        })
}

fn find_context<'a, 'tcx>(
    mut expr: &'a hir::Expr<'tcx>,
    tcx: TyCtxt<'tcx>,
) -> Option<(&'a hir::Expr<'tcx>, bool)> {
    // A shared reference stored in a static can be copied out of the
    // slot. Indexing or borrowing its referent does not borrow the slot.
    if matches!(
        tcx.typeck(expr.hir_id.owner).expr_ty(expr).kind(),
        ty::Ref(_, _, Mutability::Not)
    ) && !matches!(
        tcx.typeck(expr.hir_id.owner).expr_ty_adjusted(expr).kind(),
        ty::Ref(_, _, Mutability::Mut)
    ) && let Some(parent) = utils::hir::parent_expr(tcx, expr.hir_id)
        && !matches!(
            parent.kind,
            hir::ExprKind::AddrOf(..) | hir::ExprKind::Assign(..) | hir::ExprKind::AssignOp(..)
        )
    {
        return Some((expr, false));
    }
    let mut mutated = false;
    for (_, node) in tcx.hir_parent_iter(expr.hir_id) {
        match node {
            hir::Node::Expr(parent) => match parent.kind {
                hir::ExprKind::MethodCall(_, receiver, _, _) => {
                    if receiver.hir_id == expr.hir_id {
                        // Standard methods on Option, Box, Vec and slices can
                        // borrow the owner through implicit derefs. Let rustc
                        // distinguish a shared borrow from a mutable one.
                        let typeck = tcx.typeck(receiver.hir_id.owner);
                        if let ty::Ref(_, _, m) = typeck.expr_ty_adjusted(receiver).kind()
                            && !typeck.expr_adjustments(receiver).is_empty()
                            && let Some(def) = typeck.type_dependent_def_id(parent.hir_id)
                            && matches!(
                                tcx.crate_name(def.krate).as_str(),
                                "core" | "alloc" | "std"
                            )
                        {
                            expr = parent;
                            mutated = m.is_mut();
                        } else if !typeck.expr_adjustments(receiver).is_empty()
                            || !is_copy_expr(tcx, receiver)
                        {
                            return None;
                        }
                    }
                    break;
                }
                hir::ExprKind::Unary(UnOp::Deref, target)
                    if tcx.typeck(expr.hir_id.owner).expr_ty(target).is_box() =>
                {
                    expr = parent
                }
                hir::ExprKind::DropTemps(..) => {}
                hir::ExprKind::Field(..) => {
                    expr = parent;
                }
                hir::ExprKind::Index(base, ..) if base.hir_id == expr.hir_id => expr = parent,
                hir::ExprKind::AddrOf(_, mutability, _) => {
                    mutated |= mutability.is_mut();
                    expr = parent;
                    break;
                }
                hir::ExprKind::Match(scrutinee, arms, _)
                    if scrutinee.hir_id == expr.hir_id && !is_copy_expr(tcx, expr) =>
                {
                    // Keep the borrow's boundary at the match itself.
                    if !can_borrow_tail_match(tcx, parent.hir_id, arms) {
                        return None;
                    }
                    break;
                }
                hir::ExprKind::Assign(lhs, _, _) | hir::ExprKind::AssignOp(_, lhs, _) => {
                    if lhs.hir_id == expr.hir_id {
                        expr = parent;
                        mutated = true;
                    }
                    break;
                }
                _ => break,
            },
            hir::Node::Item(..)
            | hir::Node::Arm(..)
            | hir::Node::ExprField(..)
            | hir::Node::Stmt(..)
            | hir::Node::Block(..)
            | hir::Node::LetStmt(..) => break,
            _ => panic!("{node:?}"),
        }
    }
    Some((expr, mutated))
}

struct HirVisitor<'tcx> {
    calls: return_escape::Calls,
    tcx: TyCtxt<'tcx>,
    statics: FxHashMap<LocalDefId, Vec<(&'tcx hir::Expr<'tcx>, bool)>>,
}

impl<'tcx> intravisit::Visitor<'tcx> for HirVisitor<'tcx> {
    type NestedFilter = nested_filter::OnlyBodies;

    fn maybe_tcx(&mut self) -> Self::MaybeTyCtxt {
        self.tcx
    }

    fn visit_expr(&mut self, expr: &'tcx hir::Expr<'tcx>) {
        self.calls.record(self.tcx, expr);
        if let Some(def_id) = get_static_from_hir_expr(expr)
            && let Some(uses) = self.statics.get_mut(&def_id)
        {
            if !self.tcx.hir_is_inside_const_context(expr.hir_id)
                && let Some(context) = find_context(expr, self.tcx)
            {
                uses.push(context);
            } else {
                self.statics.remove(&def_id);
            }
        }

        intravisit::walk_expr(self, expr);
    }
}

#[cfg(test)]
mod tests {
    fn run_test(code: &str, includes: &[&str], excludes: &[&str]) -> String {
        let s = utils::compilation::run_compiler_on_str(code, super::replace_static).unwrap();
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
        s
    }

    #[test]
    fn move_private_constant_startup_into_cell() {
        let code = r#"
            const ENABLED: i32 = 1;
            static mut STATE: i32 = 0;
            unsafe extern "C" fn setup() { STATE = if ENABLED != 0 { -1 } else { 0 }; }
            #[used] #[link_section = ".init_array"]
            static HOOK: [unsafe extern "C" fn(); 1] = [setup];
            unsafe fn read() -> i32 { STATE }
        "#;
        run_test(
            code,
            &["Cell::new(if ENABLED", "STATE.get()"],
            &["link_section", "#[used]"],
        );
        for extra in [
            code.replace("if ENABLED != 0 { -1 } else { 0 }", "read()"),
            code.replace("STATE = if", "read(); STATE = if"),
            code.replace("static mut STATE", "pub static mut STATE"),
            code.replace(".init_array", ".other"),
            code.replace("static HOOK", "#[no_mangle] static HOOK"),
            code.replace("ENABLED != 0", "STATE != 0"),
            format!(
                "{code} #[used] #[link_section = \".init_array\"] static SECOND: [unsafe extern \"C\" fn(); 1] = [setup];"
            ),
        ] {
            run_test(
                &extra,
                &["link_section", "#[used]"],
                &["Cell::new(if ENABLED"],
            );
        }
    }

    #[test]
    fn test_immutable() {
        let code = r#"
static mut X: u32 = 0;
unsafe fn f() -> u32 { X }
"#;
        run_test(code, &["static X"], &["static mut"]);
    }

    #[test]
    fn stored_shared_borrow_keeps_a_read_only_static() {
        let code = "static mut DATA: [i8; 2] = [1, 0];
            unsafe fn read() -> i8 {
                let bytes: &[i8] = &DATA;
                bytes[0]
            }";
        run_test(code, &["static DATA:"], &["static mut", "thread_local!"]);
        run_test(
            &format!("{code} unsafe fn write() {{ DATA[0] = 2; }}"),
            &["static mut DATA:"],
            &["thread_local!"],
        );
    }

    #[test]
    fn cloning_an_array_into_a_vector_only_reads_the_static() {
        run_test(
            "static mut DATA: [i8; 2] = [1, 0]; unsafe fn copy() -> Vec<i8> { DATA.to_vec() }",
            &["static DATA:"],
            &["static mut", "thread_local!"],
        );
    }

    #[test]
    fn match_arm_can_copy_a_default_record() {
        run_test(
            r#"
#![feature(derive_clone_copy)]
#[derive(Clone, Copy)]
struct Settings { flags: u32 }
static mut DEFAULT: Settings = Settings { flags: 0 };
unsafe fn set(flags: u32) { DEFAULT.flags = flags; }
unsafe fn read(given: Option<&Settings>) -> u32 {
    let ref chosen = match given { Some(s) => *s, None => DEFAULT };
    chosen.flags
}"#,
            &["DEFAULT.with_borrow("],
            &["static mut"],
        );
    }

    #[test]
    fn tuple_assignment_can_read_a_static() {
        run_test(
            "static mut COUNT: i32 = 0;
            unsafe fn read() -> i32 {
                let (first, second);
                (first, second) = (COUNT, 1);
                first + second
            }",
            &["(first, second) = (COUNT, 1)"],
            &["static mut"],
        );
    }

    #[test]
    fn indexed_slice_length_only_reads_the_static() {
        run_test(
            r#"
struct Entry { name: &'static [i8], key: i32 }
unsafe fn key(i: usize) -> i32 {
    static mut TABLE: [Entry; 1] = [Entry { name: &[], key: 0 }];
    if TABLE[i].name.is_empty() { return 0; }
    TABLE[i].key
}"#,
            &["static TABLE:"],
            &["static mut", "thread_local!"],
        );
    }

    #[test]
    fn test_only_sync_statics_become_immutable() {
        let code = r#"
struct Table(*const u8);
unsafe impl Sync for Table {}
static mut PTRS: [*const u8; 1] = [std::ptr::null()];
static mut TABLE: Table = Table(std::ptr::null());
unsafe fn f() -> bool { PTRS[0].is_null() && TABLE.0.is_null() }
"#;
        run_test(
            code,
            &["static mut PTRS:", "static TABLE:"],
            &["thread_local!"],
        );
    }

    #[test]
    fn test_static_initializer_keeps_referenced_storage() {
        let code = r#"
static mut DATA: [u8; 4] = [0; 4];
static mut BASE: *mut u8 = unsafe { DATA.as_mut_ptr() };
unsafe fn f(i: usize) {
    DATA[i] = 1;
    BASE = DATA.as_mut_ptr();
}
"#;
        run_test(
            code,
            &["static mut DATA:", "BASE.set("],
            &["static mut BASE:"],
        );
    }

    #[test]
    fn test_stored_cursor_keeps_its_buffer_but_not_the_index() {
        let code = r#"
mod slice_cursor {
    pub struct SliceCursorMut<'a>(pub &'a mut [u8]);
    impl<'a> SliceCursorMut<'a> {
        pub fn new(x: &'a mut [u8]) -> Self { Self(x) }
    }
}
use slice_cursor::SliceCursorMut;
static mut BUF: [u8; 8] = [0; 8];
static mut POS: usize = 0;
unsafe fn f(pos: usize) {
    POS = pos;
    let mut cursor = SliceCursorMut::new(&mut BUF);
    cursor = SliceCursorMut::new(&mut (&mut BUF)[POS..]);
    cursor.0[0] = 1;
}
"#;
        run_test(
            code,
            &["static mut BUF:", "POS.get()"],
            &["static mut POS:", "from_raw_parts"],
        );
    }

    #[test]
    fn borrowed_file_descriptor_stays_inside_the_static_borrow() {
        run_test(
            r#"
use std::os::fd::{AsFd,BorrowedFd,AsRawFd};
static mut HANDLE: Option<std::fs::File> = None;
fn inspect(fd:BorrowedFd<'_>)->i32 {fd.as_raw_fd()}
unsafe fn call(file:std::fs::File)->i32 {
    HANDLE=Some(file);
    inspect(AsFd::as_fd(HANDLE.as_ref().unwrap()))
}
"#,
            &["HANDLE.with_borrow(", "inspect(AsFd::as_fd("],
            &["static mut HANDLE", "inspect(HANDLE.with_borrow("],
        );
    }

    #[test]
    fn test_stored_slice_keeps_its_source() {
        let code = r#"
static mut INPUT: *mut u8 = std::ptr::null_mut();
unsafe fn f() -> usize {
    let files: &mut [*mut u8];
    files = std::slice::from_mut(&mut INPUT);
    files.len()
}
"#;
        run_test(code, &["static mut INPUT:"], &["with_borrow"]);
    }

    #[test]
    fn stored_raw_reborrows_keep_the_array_but_not_the_index() {
        run_test(
            r#"
static mut SRC: [i8; 4] = [0; 4];
static mut DST: [i8; 4] = [0; 4];
static mut POS: usize = 0;
unsafe fn write(x: i8) {
    let buf = &mut *&raw mut DST;
    buf[POS] = x;
    SRC[POS] = x;
    POS += 1;
}
unsafe fn read() -> i8 {
    let buf = &*&raw const SRC;
    buf[POS]
}
"#,
            &["static mut SRC:", "static mut DST:", "POS.get()"],
            &["static mut POS:", "with_borrow"],
        );
    }

    #[test]
    fn test_existing_features_and_qualified_statics() {
        let code = r#"
#![feature(never_type, thread_local_internals, as_array_of_cells)]
mod globals {
    pub static mut ERR: i32 = 0;
    pub(crate) static mut COUNT: i32 = 0;
}
use globals::ERR as FLAG;
unsafe fn f() {
    crate::globals::ERR = 1;
    FLAG += 1;
    touch(&mut globals::COUNT);
    globals::COUNT = crate::globals::ERR;
}
fn touch(_: &mut i32) {}
"#;
        run_test(
            code,
            &[
                "pub static ERR:",
                "pub(crate) static COUNT:",
                "crate::globals::ERR.set(",
                "FLAG.set(",
                "FLAG.get()",
                "globals::COUNT.with_borrow_mut(",
                "crate::globals::ERR.get()",
            ],
            &[
                "static mut",
                "#![feature(never_type)]",
                "#![feature(thread_local_internals)]",
                "#![feature(as_array_of_cells)]",
            ],
        );
    }

    #[test]
    fn option_backed_buffer_accesses() {
        run_test(
            r#"
static mut DATA: Option<Box<[u32]>> = None;
unsafe fn update(n: usize) -> usize {
    let mut v = DATA.take().unwrap_or_default().into_vec();
    v.resize(n, 0);
    DATA = Some(v.into_boxed_slice());
    DATA.as_mut().unwrap()[0] += 2;
    DATA.as_deref_mut().unwrap()[1] = DATA.as_ref().unwrap()[0];
    DATA.as_deref().unwrap_or(&[]).len()
}
"#,
            &[
                "RefCell<Option<Box<[u32]>>>",
                "DATA.with_borrow_mut(",
                "DATA.with_borrow(",
            ],
            &["static mut DATA:"],
        );
    }

    #[test]
    fn optional_elements_of_a_function_local_table() {
        run_test(
            r#"
unsafe fn put(i: usize, v: Box<[u8]>) -> Option<Box<[u8]>> {
    struct Row { name: Option<Box<[u8]>> }
    static mut TABLE: Option<Box<[Row]>> = None;
    if TABLE.is_none() { TABLE = Some(Box::new([Row { name: None }])); }
    let old = TABLE.as_deref_mut().unwrap()[i].name.take();
    TABLE.as_deref_mut().unwrap()[i].name = Some(v);
    old
}
"#,
            &["RefCell<Option<Box<[Row]>>>", "TABLE.with_borrow_mut("],
            &["static mut TABLE:"],
        );
    }

    #[test]
    fn shared_local_views_of_a_boxed_field() {
        run_test(
            r#"
struct State { data: Option<Box<[u16]>>, n: usize }
static mut STATE: State = State { data: None, n: 0 };
unsafe fn init(x: Box<[u16]>) {
    STATE.n = x.len();
    STATE.data = Some(x);
}
unsafe fn sum(i: usize) -> u16 {
    let suffix = &STATE.data.as_ref().unwrap()[i..];
    let last = STATE.n - i - 1;
    suffix[last]
}
"#,
            &[
                "RefCell<State>",
                "STATE.with_borrow(",
                "let suffix = &STATE_",
            ],
            &["static mut STATE:", "let suffix = STATE.with_borrow("],
        );
    }

    #[test]
    fn keep_escaping_or_invalidated_borrows() {
        let setup = r#"
static mut DATA: Option<Box<[u8]>> = None;
unsafe fn init(x: Box<[u8]>) { DATA = Some(x); }
unsafe fn indirect() { init(Box::new([42])); }
"#;
        for access in [
            "unsafe fn escape() -> &'static [u8] { DATA.as_deref().unwrap() }",
            "unsafe fn escape() -> &'static [u8] { return DATA.as_ref().unwrap(); }",
            "unsafe fn escape() -> &'static [u8] { let view = DATA.as_deref().unwrap(); view }",
            "unsafe fn escape() -> &'static [u8] { let view = DATA.as_deref().unwrap(); return view; }",
            "unsafe fn get() -> u8 { let view = DATA.as_deref().unwrap(); DATA = None; view[0] }",
            "unsafe fn get() -> u8 { let view = DATA.as_deref().unwrap(); indirect(); view[0] }",
        ] {
            run_test(
                &format!("{setup}{access}"),
                &["static mut DATA:"],
                &["DATA.with_borrow"],
            );
        }
    }

    #[test]
    fn resize_vec_and_read_slice() {
        run_test(
            r#"
static mut DATA: Vec<u32> = Vec::new();
unsafe fn push(v: u32) -> u32 {
    DATA.resize(1, 0);
    DATA.push(v);
    DATA[0] = DATA.len() as u32;
    DATA[1]
}
unsafe fn head() -> u32 {
    let view = DATA.as_slice();
    view[0]
}
"#,
            &[
                "RefCell<Vec<u32>>",
                "DATA.with_borrow_mut(",
                "DATA.with_borrow(",
            ],
            &["static mut DATA:"],
        );
    }

    #[test]
    fn copied_stable_string_references() {
        run_test(
            r#"
static mut TEXT: &'static [u8] = b"";
unsafe fn update(x: &'static [u8], i: usize) -> Option<&'static u8> {
    TEXT = x;
    let s = &TEXT[i..];
    if s[0] == TEXT[0] { TEXT.first() } else { s.first() }
}
"#,
            &[
                "Cell<&'static [u8]>",
                "TEXT.set(",
                "TEXT.get().first()",
                "&TEXT.get()[i..]",
            ],
            &["static mut TEXT", "RefCell", "as_array_of_cells()"],
        );
    }

    #[test]
    fn fallback_record_is_borrowed_through_the_last_read() {
        run_test(
            r#"
struct Options { data: [u32; 8] }
static mut DEFAULT: Options = Options { data: [0; 8] };
unsafe fn update(mut opt: Option<&mut Options>, i: usize) -> u32 {
    let field = (&mut (if opt.is_some() { opt.as_deref_mut() } else { Some(&mut DEFAULT) }).unwrap().data[i..]).first_mut();
    let prior = *field.as_deref().unwrap();
    *field.unwrap() += 1;
    prior
}
"#,
            &[
                "RefCell<Options>",
                "DEFAULT.with_borrow_mut(",
                "let field =",
            ],
            &["static mut DEFAULT", "let field = DEFAULT.with_borrow_mut("],
        );
    }

    #[test]
    fn saved_views_after_initialization() {
        run_test(
            r#"
unsafe fn update(data: Box<[i8]>, i: usize) -> i8 {
    static mut DATA: Option<Box<[i8]>> = None;
    drop(DATA.take());
    DATA = Some(data);
    DATA.as_mut().unwrap()[0] = 0;
    let suffix = &DATA.as_deref().unwrap()[i..];
    suffix[0]
}
"#,
            &[
                "RefCell<Option<Box<[i8]>>>",
                "DATA.with_borrow_mut(",
                "let suffix = &(*DATA_",
            ],
            &["static mut DATA:", "let suffix = DATA.with_borrow("],
        );
    }

    #[test]
    fn close_the_borrow_before_calls_that_may_reenter() {
        let output = run_test(
            r#"
static mut BUF: Option<Box<[u8]>> = None;
unsafe fn take() -> u8 { BUF.take().unwrap()[0] }
unsafe fn choose(x: u8) -> u8 { x + take() }
static mut N: u8 = 0;
unsafe fn assign(n: &mut u8, x: u8) { *n = x + take(); }
unsafe fn call() { assign(&mut N, BUF.as_mut().unwrap()[0]); }
unsafe fn consume() -> u8 {
    choose(BUF.as_mut().unwrap()[0])
}
unsafe fn new() -> Box<[u8]> { Box::new([take()]) }
unsafe fn refresh() { BUF = Some(new()); }
unsafe fn singleton() { BUF = Some(Box::new([take()])); }
"#,
            &[
                "choose(BUF.with_borrow_mut(",
                "let __crat_rhs_",
                " = Some(new());",
            ],
            &[
                "static mut BUF:",
                "BUF_ref| choose(",
                "*BUF_ref = Some(new())",
            ],
        );
        assert!(
            output
                .split_whitespace()
                .collect::<String>()
                .contains("assign(N_ref,BUF.with_borrow_mut(")
        );
        run_test(
            r#"
static mut BUF: Option<Box<[u8]>> = None;
unsafe fn replace() { BUF = None; }
unsafe fn consume(x: &[u8]) -> u8 { replace(); x[0] }
unsafe fn read() -> u8 { consume(BUF.as_deref().unwrap()) }
"#,
            &["static mut BUF:"],
            &["BUF.with_borrow"],
        );
    }

    #[test]
    fn local_copy_finishes_before_the_next_resize() {
        run_test(
            r#"
static mut DATA: Option<Box<[u8]>> = None;
unsafe fn refresh() { DATA = Some(Box::new([1])); }
unsafe fn copy() -> Box<[u8]> {
    refresh();
    let copy = {
        let bytes = if DATA.is_none() { &[] } else { &DATA.as_ref().unwrap()[0..] };
        let mut result = Vec::new();
        result.extend_from_slice(bytes);
        result.into_boxed_slice()
    };
    refresh();
    copy
}
"#,
            &[
                "RefCell<Option<Box<[u8]>>>",
                "DATA.with_borrow(",
                "let bytes =",
            ],
            &["static mut DATA:", "let bytes = DATA.with_borrow("],
        );
    }

    #[test]
    fn scoped_view_can_replace_an_argument() {
        run_test(
            r#"
static mut DATA: Option<Box<[u8]>> = None;
unsafe fn read(mut arg: &[u8], x: Box<[u8]>) -> u8 {
    DATA = Some(x);
    if arg.is_empty() { arg = &DATA.as_ref().unwrap()[1..]; }
    arg[0]
}
"#,
            &[
                "RefCell<Option<Box<[u8]>>>",
                "DATA.with_borrow_mut(",
                "let mut arg = arg;",
            ],
            &["static mut DATA:"],
        );
    }

    #[test]
    fn nested_arrays_in_copyable_records_mutate_the_record() {
        run_test(
            r#"
struct Row { keys: [u32; 2] }
impl Copy for Row {}
impl Clone for Row { fn clone(&self) -> Row { *self } }
static mut ROW: Row = Row { keys: [0; 2] };
static mut TABLE: [Row; 3] = [Row { keys: [0; 2] }; 3];
unsafe fn update(i: usize) -> [u32; 2] {
    ROW.keys[i] += 1;
    TABLE[0] = ROW;
    TABLE[0].keys
}
"#,
            &["RefCell<Row>", "ROW.with_borrow_mut(", "TABLE.with("],
            &["static mut", "TABLE.get().with("],
        );
    }

    #[test]
    fn method_borrowing_a_shared_slice_slot_mutably() {
        run_test(
            r#"
use std::io::Read;
static mut INPUT: &'static [u8] = b"abc";
unsafe fn consume(dst: &mut [u8]) -> usize { INPUT.read(dst).unwrap() }
"#,
            &["RefCell<&'static [u8]>", "INPUT.with_borrow_mut("],
            &["static mut", "INPUT.get().read("],
        );
    }

    #[test]
    fn taking_the_owner_preserves_element_lifetimes() {
        run_test(
            r#"
struct Entry<'a> { key: &'a [u8] }
static mut TABLE: Option<Box<[Entry<'static>]>> = None;
unsafe fn append(key: &'static [u8]) {
    let mut rows = TABLE.take().unwrap_or_default().into_vec();
    rows.push(Entry { key });
    TABLE = Some(rows.into_boxed_slice());
}
unsafe fn key(i: usize) -> &'static [u8] {
    TABLE.as_deref().unwrap()[i].key
}
"#,
            &[
                "RefCell<Option<Box<[Entry<'static>]>>>",
                "TABLE.with_borrow_mut(",
                "TABLE.with_borrow(",
            ],
            &["static mut TABLE:"],
        );
    }

    #[test]
    fn test_raw_pointer_methods_read_the_stored_pointer() {
        let code = r#"
static mut P: *mut u8 = std::ptr::null_mut();
unsafe fn f(p: *mut u8) {
    P = p;
    P = P.offset(1);
    let _x: Option<&u8> = P.as_ref();
    let _y: Option<&mut u8> = P.as_mut();
}
"#;
        run_test(
            code,
            &["P.get().offset(1)", "P.get().as_ref()", "P.get().as_mut()"],
            &["static mut", "RefCell"],
        );
    }

    #[test]
    fn test_mutated_fields_use_borrowed_storage() {
        let code = r#"
struct User { uid: u32, gid: u32 }
static mut USER: User = User { uid: 0, gid: 0 };
unsafe fn f(uid: u32) -> u32 {
    USER.uid = uid;
    USER.gid = USER.uid;
    USER.gid
}
"#;
        run_test(
            code,
            &[
                "RefCell<User>",
                "USER_ref.uid = uid",
                "USER_ref.gid = USER_ref.uid",
            ],
            &["static mut", "USER.get()"],
        );
    }

    #[test]
    fn test_call_shares_borrow_across_read_and_mutable_arguments() {
        let code = r#"
struct State { fd: i32, attr: i32 }
static mut STATE: State = State { fd: 0, attr: 0 };
unsafe fn f() {
    update(STATE.fd, &raw mut STATE.attr);
    update(i32::from(STATE.fd), &mut STATE.attr);
}
fn update(_: i32, _: *mut i32) {}
"#;
        run_test(
            code,
            &[
                "STATE.with_borrow_mut(",
                "update(STATE_ref.fd, &raw mut STATE_ref.attr)",
                "update(i32::from(STATE_ref.fd), &mut STATE_ref.attr)",
            ],
            &["static mut", "STATE.with_borrow("],
        );
    }

    #[test]
    fn test_conditional_fallback_borrow_escapes_the_statement() {
        let code = r#"
static mut DEFAULT: [u8; 4] = [0; 4];
unsafe fn f(input: Option<&mut [u8; 4]>) {
    let p = (if input.is_some() { input } else { Some(&mut DEFAULT) }).unwrap().first_mut();
    *p.unwrap() = 1;
}
"#;
        run_test(code, &["static mut DEFAULT"], &["with_borrow_mut"]);
    }

    #[test]
    fn test_raw_pointer_conditional_does_not_carry_a_borrow() {
        let code = r#"
static mut DEFAULT: [u8; 4] = [0; 4];
unsafe fn f(input: *mut [u8; 4]) {
    let p = (*(if input.is_null() { &raw mut DEFAULT } else { input })).first_mut();
    *p.unwrap() = 1;
}
"#;
        run_test(code, &["DEFAULT.with_borrow_mut("], &["static mut DEFAULT"]);
    }

    #[test]
    fn test_raw_static_address_retains_pointee_for_method_call() {
        let code = r#"
static mut BUF: [u8; 4] = [0; 4];
unsafe fn f() {
    let p = (&raw mut BUF).cast::<u8>();
    *p = 1;
}
"#;
        run_test(
            code,
            &["BUF.with_borrow_mut(", ".cast::<u8>()"],
            &["static mut"],
        );
    }

    #[test]
    fn test_borrow_in_call_survives_sibling_block() {
        let code = r#"
static mut SIZE: i32 = 0;
unsafe fn f() {
    update(&raw mut SIZE, { let n = 42; n });
}
fn update(_: *mut i32, _: i32) {}
"#;
        run_test(
            code,
            &["SIZE.with_borrow_mut(", "update((&raw mut *SIZE_ref)"],
            &["static mut"],
        );
    }

    #[test]
    fn test_distinct_qualified_borrows_and_method_arguments() {
        let code = r#"
mod a { pub static mut BUF: [u8; 4] = [0; 4]; }
mod b { pub static mut BUF: [u8; 4] = [0; 4]; }
unsafe fn f() {
    b::BUF.fill(42);
    a::BUF.copy_from_slice(&b::BUF);
}
"#;
        run_test(
            code,
            &[
                "a::BUF.with_borrow_mut(",
                "b::BUF.with_borrow(",
                ".fill(42)",
                ".copy_from_slice(",
            ],
            &["static mut"],
        );
    }

    #[test]
    fn test_borrow_does_not_leak_from_match_scrutinee_into_arm() {
        let code = r#"
static mut FLAG: i32 = 0;
unsafe fn f() {
    let _p = &raw mut FLAG;
    match FLAG {
        0 => { hit(); return; }
        _ => {}
    }
}
fn hit() {}
"#;
        run_test(code, &["match FLAG.with_borrow("], &["static mut"]);
    }

    #[test]
    fn tail_match_borrows_non_copy_scrutinee_to_read_copy_fields() {
        run_test(
            r#"
struct Entry { data: *const u8, index: usize }
static mut ENTRY: Option<Entry> = None;
unsafe fn set(data: *const u8) { ENTRY = Some(Entry { data, index: 1 }); }
unsafe fn get() -> *const u8 {
    match ENTRY {
        Some(Entry { data, index }) => data.add(index),
        None => std::ptr::null(),
    }
}
"#,
            &["ENTRY.with_borrow(", "match *ENTRY_ref"],
            &["static mut ENTRY:", "match ENTRY.with_borrow("],
        );
    }

    #[test]
    fn non_copy_match_with_early_return_keeps_its_control_flow() {
        run_test(
            r#"
struct Entry(usize);
static mut ENTRY: Option<Entry> = None;
unsafe fn update(n: usize) -> usize {
    match ENTRY {
        Some(Entry(i)) => return i,
        None => {}
    }
    ENTRY = Some(Entry(n));
    n
}
"#,
            &["static mut ENTRY:", "match ENTRY"],
            &["ENTRY.with_borrow"],
        );
    }

    #[test]
    fn non_copy_match_does_not_hold_a_borrow_across_a_call() {
        run_test(
            r#"
struct Entry(usize);
static mut ENTRY: Option<Entry> = None;
unsafe fn init() -> usize { ENTRY = Some(Entry(1)); 1 }
unsafe fn get() -> usize {
    match ENTRY {
        Some(Entry(i)) => i,
        None => init(),
    }
}
"#,
            &["static mut ENTRY:", "match ENTRY"],
            &["ENTRY.with_borrow"],
        );
    }

    #[test]
    fn test_cell_assign() {
        let code = r#"
static mut X: u32 = 0;
unsafe fn f(x: u32) { X = X + x; }
"#;
        run_test(
            code,
            &["thread_local", "std::cell::Cell", ".get()", ".set"],
            &["static mut"],
        );
    }

    #[test]
    fn test_cell_assign_op() {
        let code = r#"
static mut X: u32 = 0;
unsafe fn f(x: u32) { X += x; }
"#;
        run_test(
            code,
            &["thread_local", "std::cell::Cell", ".get()", ".set"],
            &["static mut"],
        );
    }

    #[test]
    fn test_overflowing_arithmetic_reads_static() {
        let code = r#"
static mut N: i64 = 0;
unsafe fn f(digit: i64) {
    let (product, _) = N.overflowing_mul(10);
    *Some(&mut N).unwrap() = product;
    let (sum, _) = N.overflowing_add(digit);
    N = sum;
}
"#;
        run_test(
            code,
            &[
                "N.with_borrow(",
                ".overflowing_mul(10)",
                ".overflowing_add(digit)",
            ],
            &["static mut"],
        );
    }

    #[test]
    fn test_offset_from_reads_pointer_value() {
        let code = r#"
static mut P: *mut u8 = std::ptr::null_mut();
unsafe fn f(p: *mut u8, base: *mut u8) -> isize {
    P = p;
    P.offset_from(base)
}
"#;
        run_test(code, &["P.get().offset_from(base)"], &["static mut"]);
    }

    #[test]
    fn test_map_reads_optional_pointer_value() {
        let code = r#"
static mut OUT: Option<*mut dyn std::io::Write> = None;
unsafe fn f(p: *mut dyn std::io::Write) -> Option<&'static mut dyn std::io::Write> {
    OUT = Some(p);
    OUT.map(|x| &mut *x)
}
"#;
        run_test(code, &["OUT.get().map("], &["static mut OUT"]);
    }

    #[test]
    fn test_unknown_borrowing_method_keeps_only_its_static() {
        let code = r#"
struct Counter(u32);
impl Copy for Counter {}
impl Clone for Counter { fn clone(&self) -> Self { *self } }
impl Counter {
    fn map(&mut self) { self.0 += 1; }
}
static mut X: Counter = Counter(0);
static mut Y: u32 = 0;
unsafe fn f() {
    Y = X.0;
    X.map();
}
"#;
        run_test(
            code,
            &["static mut X", "X.map()", "Y.set("],
            &["static mut Y"],
        );
    }

    #[test]
    fn test_cell_array_assign() {
        let code = r#"
static mut X: [u32; 1] = [0; 1];
unsafe fn f(i: usize, x: u32) { X[i] = X[i] + x; }
"#;
        run_test(
            code,
            &["thread_local", "std::cell::Cell", ".get()", ".set"],
            &["static mut"],
        );
    }

    #[test]
    fn test_cell_array_assign_op() {
        let code = r#"
static mut X: [u32; 1] = [0; 1];
unsafe fn f(i: usize, x: u32) { X[i] += x; }
"#;
        run_test(
            code,
            &["thread_local", "std::cell::Cell", ".get()", ".set"],
            &["static mut"],
        );
    }

    #[test]
    fn test_refcell_ref() {
        let code = r#"
static mut X: i32 = 0;
unsafe fn f() { g(&mut X); h(&X); }
unsafe fn g(x: &mut i32) { *x = 1; }
unsafe fn h(x: &i32) -> i32 { *x }
"#;
        run_test(
            code,
            &[
                "thread_local",
                "std::cell::RefCell",
                ".with_borrow_mut(",
                ".with_borrow(",
            ],
            &["static mut"],
        );
    }

    #[test]
    fn test_refcell_raw_ptr() {
        let code = r#"
static mut X: i32 = 0;
unsafe fn f() { g(&raw mut X); h(&raw const X); }
unsafe fn g(x: *mut i32) { *x = 1; }
unsafe fn h(x: *const i32) -> i32 { *x }
"#;
        run_test(
            code,
            &[
                "thread_local",
                "std::cell::RefCell",
                ".with_borrow_mut(",
                ".with_borrow(",
            ],
            &["static mut"],
        );
    }

    #[test]
    fn test_refcell_path() {
        let code = r#"
static mut X: i32 = 0;
unsafe fn f() { g(&mut X); if X == 1 { h(X); } }
unsafe fn g(x: &mut i32) { *x = 1; }
unsafe fn h(x: i32) -> i32 { x }
"#;
        run_test(
            code,
            &[
                "thread_local",
                "std::cell::RefCell",
                ".with_borrow_mut(",
                ".with_borrow(",
            ],
            &["static mut"],
        );
    }

    #[test]
    fn test_refcell_assign() {
        let code = r#"
static mut X: i32 = 0;
unsafe fn f() { g(&mut X); X = 1; }
unsafe fn g(x: &mut i32) { *x = 1; }
"#;
        run_test(
            code,
            &["thread_local", "std::cell::RefCell", ".with_borrow_mut("],
            &["static mut"],
        );
    }

    #[test]
    fn test_refcell_assign_op() {
        let code = r#"
static mut X: i32 = 0;
unsafe fn f() { g(&mut X); X += 1; }
unsafe fn g(x: &mut i32) { *x = 1; }
"#;
        run_test(
            code,
            &["thread_local", "std::cell::RefCell", ".with_borrow_mut("],
            &["static mut"],
        );
    }

    #[test]
    fn test_refcell_array() {
        let code = r#"
static mut X: [i32; 1] = [0; 1];
unsafe fn f(i: usize) { g(X.as_mut_ptr()); let _ = X[i]; }
unsafe fn g(x: *mut i32) { *x = 1; }
"#;
        run_test(
            code,
            &[
                "thread_local",
                "std::cell::RefCell",
                ".with_borrow_mut(",
                ".with_borrow(",
            ],
            &["static mut"],
        );
    }

    #[test]
    fn test_refcell_array_assign() {
        let code = r#"
static mut X: [i32; 1] = [0; 1];
unsafe fn f(i: usize) { g(X.as_mut_ptr()); X[i] = 1; }
unsafe fn g(x: *mut i32) { *x = 1; }
"#;
        run_test(
            code,
            &["thread_local", "std::cell::RefCell", ".with_borrow_mut("],
            &["static mut"],
        );
    }

    #[test]
    fn test_refcell_array_assign_op() {
        let code = r#"
static mut X: [i32; 1] = [0; 1];
unsafe fn f(i: usize) { g(X.as_mut_ptr()); X[i] += 1; }
unsafe fn g(x: *mut i32) { *x = 1; }
"#;
        run_test(
            code,
            &["thread_local", "std::cell::RefCell", ".with_borrow_mut("],
            &["static mut"],
        );
    }

    #[test]
    fn test_refcell_struct() {
        let code = r#"
struct S { x: i32, y: i32 }
static mut X: S = S { x: 0, y: 0 };
unsafe fn f() { g(&mut X); h(X.x, X.y); }
unsafe fn g(x: &mut S) { x.x = 1; x.y = 2; }
unsafe fn h(x: i32, y: i32) -> i32 { x + y }
"#;
        run_test(
            code,
            &[
                "thread_local",
                "std::cell::RefCell",
                ".with_borrow_mut(",
                ".with_borrow(",
            ],
            &["static mut"],
        );
    }

    #[test]
    fn test_refcell_struct_assign() {
        let code = r#"
struct S { x: i32, y: i32 }
static mut X: S = S { x: 0, y: 0 };
unsafe fn f() { g(&mut X); X.x = 1; X.y = 2; }
unsafe fn g(x: &mut S) { x.x = 1; x.y = 2; }
"#;
        run_test(
            code,
            &["thread_local", "std::cell::RefCell", ".with_borrow_mut("],
            &["static mut"],
        );
    }

    #[test]
    fn test_refcell_return() {
        let code = r#"
static mut X: i32 = 0;
unsafe fn f() -> *mut i32 { X = 1; return &raw mut X; }
"#;
        run_test(
            code,
            &["thread_local", "std::cell::RefCell", ".with_borrow_mut("],
            &["static mut"],
        );
    }

    #[test]
    fn test_reference_return_keeps_static_mut() {
        let code = r#"
unsafe fn f<'a>(outer: &'a mut i32) -> &'a mut i32 {
    static mut X: i32 = 1;
    if *outer >= X {
        X += *outer;
        return (Some(&mut X)).unwrap();
    } else {
        *outer += X;
        return outer;
    }
}
"#;
        run_test(
            code,
            &["static mut X"],
            &["thread_local", "std::cell::RefCell", ".with_borrow_mut("],
        );
    }

    #[test]
    fn test_refcell_multiple() {
        let code = r#"
static mut X: i32 = 0;
static mut Y: i32 = 0;
unsafe fn f() { g(&mut X, &mut Y); }
unsafe fn g(x: &mut i32, y: &mut i32) { *x = 1; *y = 2; }
"#;
        run_test(
            code,
            &["thread_local", "std::cell::RefCell", ".with_borrow_mut("],
            &["static mut"],
        );
    }

    #[test]
    fn embedded_if_drops_its_guard_before_reentry() {
        let output = run_test(
            r#"
static mut V: Vec<u8> = Vec::new();
unsafe fn grow() -> usize { V.push(1); 1 }
unsafe fn read() -> usize { 1 + if V.is_empty() { grow() } else { 0 } }
unsafe fn read_else() -> usize { 1 + if V.is_empty() { grow() } else { V.len() } }
unsafe fn pop() -> usize { 1 + if V.pop().is_some() { V.len() } else { grow() } }
fn set(n: u8, v: &mut Vec<u8>) { v.push(n); }
unsafe fn append() { set(if V.is_empty() { 1 } else { 0 }, &mut V); }
"#,
            &["RefCell<Vec<u8>>"],
            &["static mut V:"],
        );
        let compact = output.split_whitespace().collect::<String>();
        assert_eq!(compact.matches("1+ifV.with_borrow(").count(), 2, "{output}");
        assert!(compact.contains("1+ifV.with_borrow_mut("), "{output}");
        assert_eq!(compact.matches("{V.with_borrow(").count(), 2, "{output}");
        assert!(
            compact.contains("V.with_borrow_mut(|V_ref|set(if(*V_ref).is_empty()"),
            "{output}"
        );
    }

    #[test]
    fn if_let_preserves_bindings_from_the_scrutinee() {
        run_test(
            r#"
static mut V: Vec<u8> = Vec::new();
unsafe fn grow() -> u8 { V.push(1); 1 }
unsafe fn read() -> u8 { 1 + if let Some(x) = V.first() { *x } else { grow() } }
"#,
            &["static mut V:"],
            &["V.with_borrow"],
        );
    }

    #[test]
    fn test_refcell_if_assign() {
        let code = r#"
static mut X: [i32; 10] = [0; 10];
unsafe fn f() { g(X.as_mut_ptr()); X[0] = if X[1] != 0 { 1 } else { 0 }; }
unsafe fn g(x: *mut i32) { *x = 1; }
"#;
        run_test(
            code,
            &["thread_local", "std::cell::RefCell", ".with_borrow_mut("],
            &["static mut"],
        );
    }

    #[test]
    fn test_refcell_if_call() {
        let code = r#"
static mut S: [i32; 10] = [0; 10];
unsafe fn f() {
    h(S.as_mut_ptr());
    g(S[0], if S[1] != 0 { 1 } else { 0 });
}
unsafe fn g(x: i32, y: i32) {}
unsafe fn h(x: *mut i32) { *x = 1; }
"#;
        run_test(
            code,
            &["thread_local", "std::cell::RefCell", ".with_borrow_mut("],
            &["static mut"],
        );
    }

    #[test]
    fn test_refcell_option_methods() {
        let code = r#"
static mut S: Option<i32> = None;
unsafe fn f() {
    S = Some(1);
    if S.as_mut().is_some() {}
    let _x = S.take();
}
"#;
        run_test(
            code,
            &["thread_local", "std::cell::RefCell", ".with_borrow_mut("],
            &["static mut"],
        );
    }

    #[test]
    fn test_refcell_field_offset() {
        let code = r#"
struct S { p: *const u8, i: usize }
static mut S: S = S { p: 0 as *const u8, i: 0 };
unsafe fn f() -> *const u8 {
    S.i = 1;
    S.p.offset(S.i as isize)
}
"#;
        run_test(
            code,
            &["thread_local", "std::cell::RefCell", ".with_borrow("],
            &["static mut"],
        );
    }

    #[test]
    fn test_refcell_else_if() {
        let code = r#"
static mut S: [i32; 10] = [0; 10];
unsafe fn f(y: i32) -> i32 {
    if y != 0 {
        return 0
    } else if S[0] != 0 {
        return 1
    }
    return g(&mut S);
}
unsafe fn g(x: &mut [i32; 10]) -> i32 { x[0] }
"#;
        run_test(
            code,
            &["thread_local", "std::cell::RefCell", ".with_borrow("],
            &["static mut"],
        );
    }

    #[test]
    fn test_refcell_call_arg_read() {
        let code = r#"
struct Node { id: i32, active: i32 }
impl Copy for Node {}
impl Clone for Node { fn clone(&self) -> Self { *self } }
static mut S: [Node; 10] = [Node { id: 0, active: 0 }; 10];
unsafe fn f() -> *mut Node { S.as_mut_ptr() }
unsafe fn g() -> i32 {
    let mut sum = 0;
    let mut i = 0;
    while i < 10 {
        if S[i].active != 0 {
            sum += h(S[i].id);
        }
        i += 1;
    }
    sum
}
unsafe fn h(x: i32) -> i32 { x }
"#;
        run_test(
            code,
            &["thread_local", "std::cell::RefCell", "h(S.with_borrow("],
            &["static mut", "S.with_borrow(|S_ref| sum += h"],
        );
    }

    #[test]
    fn test_refcell_option_ref_call_arg() {
        let code = r#"
struct Hooks { allocate: Option<unsafe fn(usize) -> *mut u8> }
static mut global_hooks: Hooks = Hooks { allocate: None };
unsafe fn f() -> usize {
    global_hooks.allocate = None;
    new_item(Some(&global_hooks))
}
unsafe fn new_item(hooks: Option<&Hooks>) -> usize {
    if hooks.is_some() { 1 } else { 0 }
}
"#;
        run_test(
            code,
            &[
                "thread_local",
                "std::cell::RefCell",
                "global_hooks.with_borrow(|global_hooks_ref|",
                "new_item(Some(global_hooks_ref))",
            ],
            &[
                "static mut",
                "new_item(global_hooks.with_borrow(|global_hooks_ref| Some(global_hooks_ref)))",
            ],
        );
    }

    #[test]
    fn test_refcell_function_pointer_field_call() {
        let code = r#"
struct Hooks { deallocate: Option<unsafe fn(*mut u8)> }
static mut global_hooks: Hooks = Hooks { deallocate: None };
unsafe fn f(ptr: *mut u8) {
    touch(&mut global_hooks);
    global_hooks.deallocate = None;
    if global_hooks.deallocate.is_some() {
        (global_hooks.deallocate).unwrap()(ptr);
    }
}
unsafe fn touch(hooks: &mut Hooks) {}
"#;
        run_test(
            code,
            &[
                "thread_local",
                "std::cell::RefCell",
                "global_hooks.with_borrow(|global_hooks_ref|",
                "(global_hooks_ref.deallocate).unwrap()(ptr)",
            ],
            &[
                "static mut",
                "(global_hooks_ref.deallocate).unwrap()(global_hooks.with_borrow(",
            ],
        );
    }

    #[test]
    fn test_refcell_reference_arg_keeps_later_args_in_scope() {
        let code = r#"
static mut S: [i32; 2] = [0; 2];
unsafe fn f() {
    g(S.as_mut_ptr());
    h(std::slice::from_ref(&S[0]), S[1]);
}
unsafe fn g(x: *mut i32) { *x = 1; }
unsafe fn h(x: &[i32], y: i32) -> i32 { x[0] + y }
"#;
        run_test(
            code,
            &[
                "thread_local",
                "std::cell::RefCell",
                "S.with_borrow(|S_ref| h(std::slice::from_ref(&S_ref[0]), S_ref[1]))",
            ],
            &[
                "static mut",
                "h(std::slice::from_ref(&S.with_borrow(",
                "S.with_borrow(|S_ref| S_ref[1])",
            ],
        );
    }
}
