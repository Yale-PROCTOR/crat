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

mod arrays;

pub fn replace_static(tcx: TyCtxt<'_>) -> String {
    replace_static_with_dependencies(tcx).0
}

pub fn replace_static_with_dependencies(tcx: TyCtxt<'_>) -> (String, bool) {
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
        record_users: FxHashMap::default(),
    };
    tcx.hir_visit_all_item_likes_in_crate(&mut visitor);

    let mut arrays = arrays::Arrays::default();
    let mut immutables = FxHashSet::default();
    let mut cells = FxHashSet::default();
    let mut refcells = FxHashSet::default();
    let mut mutating_calls = FxHashSet::default();
    for (def_id, exprs) in visitor.statics {
        if exprs.is_empty() || returned_statics.contains(&def_id) {
            continue;
        }
        let ty = tcx.type_of(def_id).instantiate_identity();
        let env = ty::TypingEnv::post_analysis(tcx, def_id);
        if arrays.collect(tcx, def_id, &exprs, &visitor.record_users) {
            refcells.insert(def_id);
        } else if exprs.iter().all(|(_, mutated)| !*mutated) {
            let (infcx, param_env) = tcx.infer_ctxt().build_with_typing_env(env);
            if let Some(sync) = tcx.lang_items().sync_trait()
                && type_known_to_meet_bound_modulo_regions(&infcx, param_env, ty, sync)
            {
                immutables.insert(def_id);
            }
        } else if exprs
            .iter()
            .any(|(e, _)| return_escape::borrow_stored_outside_statement(e, tcx))
        {
            // Only a mutable replacement would shorten a stored borrow
            // to the lifetime of the thread-local access.
            continue;
        } else if exprs.iter().all(|(e, _)| match e.kind {
            hir::ExprKind::AddrOf(..) | hir::ExprKind::MethodCall(..) => false,
            hir::ExprKind::Assign(lhs, ..) | hir::ExprKind::AssignOp(_, lhs, _) => {
                !matches!(lhs.kind, hir::ExprKind::Field(..))
            }
            _ => true,
        }) && tcx.type_is_copy_modulo_regions(env, ty)
        {
            cells.insert(def_id);
        } else {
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
        arrays,
        startup: constant_startup(tcx, &cells),
        tcx,
        ast_to_hir,
        immutables,
        cells,
        refcells,
        mutating_calls,
        borrows: FxHashMap::default(),
    };
    visitor.visit_crate(&mut krate);

    (
        pprust::crate_to_string_for_macros(&krate),
        visitor.arrays.bytemuck,
    )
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
    arrays: arrays::Arrays,
    startup: Option<Startup>,
    tcx: TyCtxt<'tcx>,
    ast_to_hir: utils::ir::AstToHir,
    immutables: FxHashSet<LocalDefId>,
    cells: FxHashSet<LocalDefId>,
    refcells: FxHashSet<LocalDefId>,
    mutating_calls: FxHashSet<(HirId, LocalDefId)>,
    borrows: FxHashMap<LocalDefId, Borrow>,
}

struct Borrow {
    path: String,
    binding: String,
    mutable: bool,
}

impl<'tcx> AstVisitor<'tcx> {
    fn borrow_static(
        &mut self,
        id: LocalDefId,
        source: HirId,
        path: String,
        mutable: bool,
    ) -> &str {
        if let Some(binding) = self.arrays.binding(id, source) {
            return binding;
        }
        let name = self.tcx.item_name(id.to_def_id());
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
            let path = borrow.path;
            let binding = borrow.binding;
            let method = if borrow.mutable {
                "with_borrow_mut"
            } else {
                "with_borrow"
            };
            let e = pprust::expr_to_string(expr);
            *expr = expr!("{path}.{method}(|{binding}| {e})");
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
    fn visit_local(&mut self, local: &mut Local) {
        if let Some(&id) = self.ast_to_hir.local_map.get(&local.pat.id) {
            self.arrays.rewrite_local(id, local);
        }
        mut_visit::walk_local(self, local);
    }

    fn visit_item(&mut self, item: &mut Item) {
        mut_visit::walk_item(self, item);

        if let Some(&id) = self.ast_to_hir.global_map.get(&item.id) {
            self.arrays.rewrite_item(id, item);
        }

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
                let qualifier = if self.arrays.owns(*def_id) {
                    ""
                } else {
                    "const "
                };
                *item = item!(
                    "thread_local! {{
                        {visibility} static {name}: std::cell::{cell}<{ty}> =
                            {qualifier}{{ std::cell::{cell}::new({init}) }};
                    }}"
                );
            }
        }
    }

    fn visit_expr(&mut self, expr: &mut Expr) {
        let had_previous_borrows = !self.borrows.is_empty();
        if let Some(&id) = self.ast_to_hir.local_map.get(&expr.id) {
            self.arrays.select_index(id, expr);
        }
        mut_visit::walk_expr(self, expr);

        let hir_expr = some_or!(self.ast_to_hir.get_expr(expr.id, self.tcx), return);
        match &mut expr.kind {
            ExprKind::Path(_, _) => {
                if let Some(def_id) = get_static_from_hir_expr(hir_expr)
                    && let Some((ctx, is_mut)) = find_context(hir_expr, self.tcx)
                {
                    if self.cells.contains(&def_id)
                        && !is_mut
                        && !matches!(ctx.kind, hir::ExprKind::Index(..))
                    {
                        let path = pprust::expr_to_string(expr);
                        *expr = expr!("{path}.get()");
                    } else if self.refcells.contains(&def_id) {
                        let parent = self.get_hir_parent(hir_expr.hir_id);
                        let mutable = is_mut || self.arrays.writes.contains(&hir_expr.hir_id);
                        let binding = self.borrow_static(
                            def_id,
                            hir_expr.hir_id,
                            pprust::expr_to_string(expr),
                            mutable,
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
            ExprKind::Call(box callee, args) => {
                if let Some(box arg) = args.first()
                    && pprust::expr_to_string(arg).ends_with("_ref")
                {
                    let callee_name = pprust::expr_to_string(callee);

                    if callee_name.ends_with("SliceCursor::new") {
                        assert!(args.len() == 1);
                        let arg = pprust::expr_to_string(&args[0]);
                        *expr = expr!(
                            "crate::slice_cursor::SliceCursor::new(unsafe {{ std::slice::from_raw_parts(({arg}).as_ptr(), ({arg}).len()) }})"
                        );
                    } else if callee_name.ends_with("SliceCursorMut::new") {
                        assert!(args.len() == 1);
                        let arg = pprust::expr_to_string(&args[0]);
                        *expr = expr!(
                            "crate::slice_cursor::SliceCursorMut::new(unsafe {{ std::slice::from_raw_parts_mut(({arg}).as_mut_ptr(), ({arg}).len()) }})"
                        );
                    } else if callee_name.ends_with("SliceCursor::with_pos") {
                        assert!(args.len() == 2);
                        let arg = pprust::expr_to_string(&args[0]);
                        let pos = pprust::expr_to_string(&args[1]);
                        *expr = expr!(
                            "crate::slice_cursor::SliceCursor::with_pos(unsafe {{ std::slice::from_raw_parts(({arg}).as_ptr(), ({arg}).len()) }}, {pos})"
                        );
                    } else if callee_name.ends_with("SliceCursorMut::with_pos") {
                        assert!(args.len() == 2);
                        let arg = pprust::expr_to_string(&args[0]);
                        let pos = pprust::expr_to_string(&args[1]);
                        *expr = expr!(
                            "crate::slice_cursor::SliceCursorMut::with_pos(unsafe {{ std::slice::from_raw_parts_mut(({arg}).as_mut_ptr(), ({arg}).len()) }}, {pos})"
                        );
                    }
                }
            }
            _ => {}
        }

        if let Some((owner, path, field)) = self.arrays.index_base(hir_expr.hir_id) {
            let binding = self.borrow_static(owner, hir_expr.hir_id, path, false);
            let index = match &expr.kind {
                ExprKind::Unary(UnOp::Deref, index) => &**index,
                _ => &*expr,
            };
            *expr = expr!("{binding}{field}[{}]", pprust::expr_to_string(index));
        } else {
            self.arrays.rewrite(hir_expr.hir_id, expr);
        }

        // A pending borrow from an earlier sibling must enclose both expressions.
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

fn ty_contains_ref_or_raw_ptr(ty: Ty<'_>) -> bool {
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

fn is_copy_expr<'tcx>(tcx: TyCtxt<'tcx>, expr: &hir::Expr<'tcx>) -> bool {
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
    let mut mutated = false;
    for (_, node) in tcx.hir_parent_iter(expr.hir_id) {
        match node {
            hir::Node::Expr(parent) => match parent.kind {
                hir::ExprKind::MethodCall(method, receiver, _, _) => {
                    if receiver.hir_id == expr.hir_id {
                        let method = method.ident.name.as_str();
                        let owner = receiver.hir_id.owner;
                        let typeck = tcx.typeck(owner);
                        if typeck.expr_ty(receiver).is_raw_ptr()
                            && typeck.expr_adjustments(receiver).is_empty()
                        {
                            break;
                        }
                        match method {
                            "as_mut" | "as_mut_ptr" | "copy_from_slice" | "fill" | "take" => {
                                expr = parent;
                                mutated = true;
                            }
                            "as_ptr" | "as_ref" => {
                                expr = parent;
                            }
                            "is_null" | "is_none" | "is_some" | "unwrap" | "expect" => {}
                            "is_empty" | "len" | "to_vec"
                                if matches!(
                                    typeck.expr_ty(receiver).peel_refs().kind(),
                                    ty::Slice(_) | ty::Array(..)
                                ) => {}
                            _ if method.starts_with("wrapping_") => {}
                            _ => {
                                // A method taking a copy by value only reads the static.
                                if !typeck.expr_adjustments(receiver).is_empty()
                                    || !is_copy_expr(tcx, receiver)
                                {
                                    return None;
                                }
                            }
                        }
                    }
                    break;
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
    tcx: TyCtxt<'tcx>,
    statics: FxHashMap<LocalDefId, Vec<(&'tcx hir::Expr<'tcx>, bool)>>,
    record_users: FxHashMap<LocalDefId, FxHashSet<LocalDefId>>,
}

impl<'tcx> intravisit::Visitor<'tcx> for HirVisitor<'tcx> {
    type NestedFilter = nested_filter::OnlyBodies;

    fn maybe_tcx(&mut self) -> Self::MaybeTyCtxt {
        self.tcx
    }

    fn visit_path(&mut self, path: &hir::Path<'tcx>, id: HirId) {
        if let Res::Def(DefKind::Struct, def) = path.res
            && let Some(record) = def.as_local()
        {
            self.record_users
                .entry(record)
                .or_default()
                .insert(id.owner.def_id);
        }
        intravisit::walk_path(self, path);
    }

    fn visit_expr(&mut self, expr: &'tcx hir::Expr<'tcx>) {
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
    fn run_test(code: &str, includes: &[&str], excludes: &[&str]) {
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
    fn owns_indexed_heap_storage_and_borrows_read_only_suffixes() {
        run_test(
            r#"
extern "C" {
    fn malloc(size: usize) -> *mut u8;
    fn free(ptr: *mut u8);
    fn memcmp(l: *const u8, r: *const u8, size: usize) -> i32;
}
static mut BYTES: *mut u8 = std::ptr::null_mut();
unsafe fn update(i: usize) -> i32 {
    BYTES = malloc(32);
    if BYTES.is_null() { return -1; }
    *BYTES.add(i) = *BYTES.offset(0);
    let ordering = memcmp(BYTES.add(i), BYTES, 1);
    free(BYTES);
    ordering
}
unsafe fn scan(at: usize, n: usize) -> u8 {
    let ptr = BYTES.add(at);
    let bytes = std::slice::from_raw_parts(ptr, n);
    *ptr.add(n - 1) ^ bytes[0]
}
"#,
            &[
                "RefCell<Box<[u8]>>",
                "BYTES.with_borrow_mut(",
                ".is_empty()",
                "cast_slice",
                "BYTES.with_borrow(",
            ],
            &[
                "BYTES.add(",
                "BYTES.offset(",
                "from_raw_parts(",
                "free(BYTES",
            ],
        );
    }

    #[test]
    fn reborrowed_offsets_use_the_same_byte_ranges() {
        run_test(
            r#"
use core::ffi::c_void;
extern "C" {
    fn malloc(size: usize) -> *mut i8;
    fn read(fd: i32, dst: *mut c_void, n: usize) -> isize;
    fn memcmp(l: *const c_void, r: *const c_void, n: usize) -> i32;
}
static mut BYTES: *mut i8 = std::ptr::null_mut();
unsafe fn update(i: isize) -> i32 {
    BYTES = malloc(32);
    *BYTES = 1;
    read(0, &mut *BYTES.offset(i) as *mut i8 as *mut _, 3);
    memcmp(&mut *BYTES.offset(i) as *mut i8 as *const _,
           &mut *BYTES.add(4) as *mut i8 as *const _, 3)
}
unsafe fn scan(at: usize, n: usize) -> i8 {
    let p = (&mut *BYTES.add(at) as *mut i8) as *const i8;
    let bytes = std::slice::from_raw_parts(p, n);
    *p.add(n - 1) ^ bytes[0]
}
"#,
            &[
                "Box<[i8]>",
                "Read::read(",
                ".cmp(",
                "(at) as usize..",
                "bytes[0]",
            ],
            &[
                "BYTES.add(",
                "BYTES.offset(",
                "from_raw_parts(",
                "&mut *BYTES",
            ],
        );
    }

    #[test]
    fn copy_fixed_bytes_into_an_owned_buffer() {
        let code = r#"
use core::ffi::c_void;
extern "C" {
    fn malloc(size: usize) -> *mut i8;
    fn memcpy(dst: *mut c_void, src: *const c_void, n: usize) -> *mut c_void;
}
static mut BUFFER: *mut i8 = std::ptr::null_mut();
unsafe fn update(i: usize) -> i8 {
    static mut PREFIX: [i8; 4] = [0; 4];
    BUFFER = malloc(32);
    memcpy(BUFFER.add(i) as *mut _, PREFIX.as_ptr() as *const _, core::mem::size_of::<[i8; 4]>());
    *BUFFER.add(i)
}
"#;
        run_test(
            code,
            &["Box<[i8]>", "static PREFIX:", "copy_from_slice("],
            &["BUFFER.add(", "PREFIX.as_ptr()"],
        );
        for excluded in [
            code.replace("memcpy(BUFFER", "let p = memcpy(BUFFER"),
            code.replace("PREFIX: [i8;", "PREFIX: [i16;"),
        ] {
            run_test(&excluded, &["malloc(32)"], &["Box<[i8]>"]);
        }
    }

    #[test]
    fn read_only_byte_arguments_survive_a_switch_from_literal_to_heap() {
        let code = r#"
use core::ffi::c_void;
extern "C" {
    fn malloc(size: usize) -> *mut i8;
    fn memcpy(dst: *mut c_void, src: *const c_void, n: usize) -> *mut c_void;
    fn memcmp(a: *const c_void, b: *const c_void, n: usize) -> i32;
}
static mut INPUT: *mut i8 = std::ptr::null_mut();
unsafe fn update(dst: *mut c_void) -> i32 {
    INPUT = b"abc\0" as *const u8 as *mut i8;
    memcpy(dst, INPUT.add(1) as *const _, 2);
    INPUT = malloc(32);
    *INPUT = 1;
    memcmp(INPUT as *const _, dst, 1);
    memcmp(dst, INPUT as *const _, 1)
}
"#;
        run_test(
            code,
            &[
                "Box<[i8]>",
                "Box::from(bytemuck::cast_slice",
                ".as_ptr() as *const _",
            ],
            &["INPUT.add(", "malloc(32)"],
        );
        run_test(
            &code.replace(
                "memcpy(dst,",
                "let p = dst as *mut *mut i8; *p.add(0) = INPUT; memcpy(dst,",
            ),
            &["malloc(32)"],
            &["Box<[i8]>"],
        );
    }

    #[test]
    fn native_printf_borrows_an_offset_for_string_slots_only() {
        let code = r#"
extern "C" {
    fn malloc(n: usize) -> *mut i8;
    fn printf(fmt: *const i8, ...) -> i32;
}
static mut TEXT: *mut i8 = std::ptr::null_mut();
unsafe fn print(i: usize) {
    TEXT = malloc(20);
    *TEXT = 0;
    printf(b"%d %% %*.*s\0" as *const u8 as *const i8, 1, 2, 3, &mut *TEXT.add(i) as *mut i8);
}
"#;
        run_test(
            code,
            &["Box<[i8]>", "TEXT.with_borrow(", "(i) as usize..].as_ptr()"],
            &["TEXT.add(", "printf(TEXT.with_borrow("],
        );
        for excluded in [
            code.replace("%*.*s", "%*.*n"),
            code.replace("%*.*s", "%*.*ls"),
            code.replace("fn printf", "#[link_name = \"other\"] fn printf"),
        ] {
            run_test(&excluded, &["malloc(20)"], &["Box<[i8]>"]);
        }
    }

    #[test]
    fn an_address_printed_as_an_integer_does_not_escape() {
        let code = r#"
extern "C" {
    fn malloc(size: usize) -> *mut i64;
    fn printf(fmt: *const i8, ...) -> i32;
}
static mut WORDS: *mut i64 = std::ptr::null_mut();
unsafe fn init() {
    WORDS = malloc(32);
    *WORDS = 1;
}
unsafe fn show(mut i: i64) {
    if i != 0 {
        i = WORDS.offset(i as isize) as usize as i64;
    }
    let _ = std::fmt::format(format_args!("{}", i as i32));
    printf(b"%d\0" as *const u8 as *const i8, i as i32);
}
"#;
        run_test(
            code,
            &["Box<[i64]>", "(i as isize) as usize..].as_ptr() as usize"],
            &["WORDS.offset("],
        );
        for alias in ["let _ = *(i as *const i64);", "let _ = || i as *const i64;"] {
            run_test(
                &code.replace("let _ =", &format!("{alias} let _ =")),
                &["malloc(32)"],
                &["Box<[i64]>"],
            );
        }
    }

    #[test]
    fn keep_aliases_that_reinterpret_the_array_or_move_before_their_start() {
        for usage in [
            "let p = WORDS as *const u8; *p.add(1)",
            "let p = WORDS.add(1); *p.offset(-1) as u8",
        ] {
            run_test(
                &format!(
                    r#"
extern "C" {{ fn malloc(size: usize) -> *mut u32; }}
static mut WORDS: *mut u32 = std::ptr::null_mut();
unsafe fn load() -> u8 {{
    WORDS = malloc(16);
    {usage}
}}
"#
                ),
                &["malloc(16)"],
                &["Box<[u32]>"],
            );
        }
    }

    #[test]
    fn stored_cursor_borrows_the_global_until_the_scan_finishes() {
        run_test(
            r#"
mod slice_cursor {
    pub struct SliceCursor<'a, T>(pub &'a [T]);
    impl<'a, T> SliceCursor<'a, T> {
        pub fn new(s: &'a [T]) -> Self { Self(s) }
        pub unsafe fn from_raw_parts(p: *const T, n: usize) -> Self { Self(std::slice::from_raw_parts(p, n)) }
    }
}
extern "C" { fn malloc(n: usize) -> *mut i8; }
static mut DATA: *mut i8 = std::ptr::null_mut();
unsafe fn init() { DATA = malloc(16); }
unsafe fn scan(i: usize) -> i8 {
    let mut pos = slice_cursor::SliceCursor::from_raw_parts(DATA, 2_000_000);
    let first = pos.0[0];
    pos = slice_cursor::SliceCursor::from_raw_parts(DATA.add(i), 2_000_000);
    pos.0[0] ^ first
}
"#,
            &[
                "DATA.with_borrow(",
                "SliceCursor::new(",
                "let first = pos.0[0]",
            ],
            &["from_raw_parts(DATA", "pos = DATA.with_borrow("],
        );
    }

    #[test]
    fn global_byte_reads_borrow_files_and_keep_raw_descriptors() {
        run_test(
            r#"
extern "C" {
    fn malloc(n: usize) -> *mut i8;
    fn read(fd: i32, dst: *mut i8, n: usize) -> isize;
}
static mut BUFFER: *mut i8 = std::ptr::null_mut();
unsafe fn read_file(file: &std::fs::File, fd: i32) -> isize {
    BUFFER = malloc(512);
    *BUFFER = 0;
    read(fd, BUFFER, 1);
    read(std::os::fd::AsRawFd::as_raw_fd(file), BUFFER.offset(1), 511)
}
"#,
            &["Read::read(", "cast_slice_mut(", "as isize", "read(fd,"],
            &["as_raw_fd(file)", "BUFFER.offset("],
        );
    }

    #[test]
    fn resizes_a_single_global_record_field() {
        run_test(
            r#"
struct Entry { offset: usize }
impl Copy for Entry {}
impl Clone for Entry { fn clone(&self) -> Entry { *self } }
struct Table { rows: *mut Entry, len: usize }
static mut TABLE: Table = (Table { rows: 0 as *mut Entry, len: 0 });
extern "C" {
    fn malloc(n: usize) -> *mut Entry;
    fn realloc(p: *mut Entry, n: usize) -> *mut Entry;
}
unsafe fn append() {
    TABLE.rows = malloc(64);
    (*TABLE.rows.add(TABLE.len)).offset = 5;
    TABLE.rows = realloc(TABLE.rows, 128);
}
"#,
            &[
                "rows: Box<[crate::Entry]>",
                "TABLE.with_borrow_mut(",
                ".resize(",
                ".into_boxed_slice()",
            ],
            &[".rows.add(", "realloc(TABLE_ref"],
        );
    }

    #[test]
    fn keeps_selected_element_indices_across_calls() {
        run_test(
            r#"
struct Entry { start: usize, end: usize }
impl Copy for Entry {}
impl Clone for Entry { fn clone(&self) -> Entry { *self } }
struct Table { rows: *mut Entry, len: usize }
static mut TABLE: Table = Table { rows: std::ptr::null_mut(), len: 0 };
extern "C" { fn malloc(n: usize) -> *mut Entry; }
unsafe fn setup() -> isize {
    TABLE.rows = malloc(64);
    (*TABLE.rows).start = 1;
    0
}
fn read(e: &Entry) -> usize { e.start }
unsafe fn scan() -> usize {
    let mut p: *const Entry = std::ptr::null();
    let i = setup();
    p = &mut *TABLE.rows.offset(i) as *mut Entry;
    let first = &*TABLE.rows.add(TABLE.len);
    let direct = read(&*TABLE.rows.add(0));
    (*p).end - (*p).start + first.start + direct
}
unsafe fn last() -> usize {
    let mut p: *const Entry = std::ptr::null();
    p = TABLE.rows.add(TABLE.len);
    (*p).start
}
"#,
            &[
                "rows: Box<[crate::Entry]>",
                "let mut p: usize = 0;",
                "p = i as usize;",
                "TABLE_ref.rows[p]",
                "TABLE_ref.rows[first]",
                "read(&",
            ],
            &[".rows.add(", ".rows.offset(", "*p", "as *mut Entry"],
        );
    }

    #[test]
    fn saved_element_does_not_follow_a_replaced_allocation() {
        let code = r#"
extern "C" { fn malloc(n: usize) -> *mut i32; }
static mut DATA: *mut i32 = std::ptr::null_mut();
unsafe fn reset() { DATA = malloc(16); }
unsafe fn read() -> i32 {
    DATA = malloc(16);
    *DATA = 1;
    let p = DATA.add(0);
    *DATA = 2;
    *p
}
"#;
        run_test(code, &["Box<[i32]>", "DATA_ref[p]"], &["DATA.add(0)"]);
        for replace in ["DATA = malloc(16);", "reset();"] {
            run_test(
                &code.replace("*DATA = 2;", &format!("{replace} *DATA = 2;")),
                &["malloc(16)", "*p"],
                &["Box<[i32]>"],
            );
        }
    }

    #[test]
    fn escaped_or_modified_element_pointers_keep_raw_storage() {
        for usage in [
            "let p = &mut *DATA.add(i) as *mut i32; *p = 2;",
            "let p = &*DATA.add(i); retain(p);",
            "let p = &*DATA.add(i) as *const i32 as *const u8; let _ = *p;",
            "let p = DATA.add(i); let _ = &raw const *p;",
        ] {
            run_test(
                &format!(
                    r#"
extern "C" {{ fn malloc(n: usize) -> *mut i32; fn retain(p: *const i32); }}
static mut DATA: *mut i32 = std::ptr::null_mut();
unsafe fn load(i: usize) {{
    DATA = malloc(64);
    *DATA = 1;
    {usage}
}}
"#
                ),
                &["malloc(64)"],
                &["Box<[i32]>"],
            );
        }
    }

    #[test]
    fn leaves_escaped_pointers_and_shared_record_types_unchanged() {
        run_test(
            r#"
extern "C" { fn malloc(n: usize) -> *mut i16; fn retain(p: *mut i16); }
static mut BYTES: *mut i16 = 0 as *mut i16;
struct Table { rows: *mut i16 }
static mut TABLE: Table = Table { rows: 0 as *mut i16 };
unsafe fn fill() {
    BYTES = malloc(8);
    *BYTES.offset(1) = 3;
    retain(BYTES);
    TABLE.rows = malloc(32);
    *TABLE.rows.add(0) = 0;
}
fn unrelated() -> Table { Table { rows: std::ptr::null_mut() } }
"#,
            &["BYTES.get().offset(1)", "rows: *mut i16"],
            &["Box<["],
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
