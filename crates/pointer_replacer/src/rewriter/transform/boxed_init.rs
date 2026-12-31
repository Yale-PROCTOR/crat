//! A whole-object write starts the lifetime of a value in uninitialized storage.
//! Pair it with the consuming destructor before replacing the allocation.
use super::{super::epoch_split::captured, *};

pub(super) enum Action {
    Remove,
    Initialize(Symbol),
    Drop(Symbol),
}

fn pointer_cast_source<'tcx>(
    tcx: TyCtxt<'tcx>,
    mut e: &'tcx hir::Expr<'tcx>,
) -> &'tcx hir::Expr<'tcx> {
    while hir_expr_ty_is_raw_ptr(tcx, e) {
        match e.kind {
            hir::ExprKind::Cast(base, _) => e = base,
            hir::ExprKind::MethodCall(m, base, [], _)
                if m.ident.as_str() == "cast" && hir_expr_ty_is_raw_ptr(tcx, base) =>
            {
                e = base
            }
            _ => break,
        }
    }
    e
}

pub(super) fn freed_local<'tcx>(tcx: TyCtxt<'tcx>, e: &'tcx hir::Expr<'tcx>) -> Option<HirId> {
    let hir::ExprKind::Call(_, [arg]) = e.kind else { return None };
    if !hir_call_matches_foreign_name(tcx, e, "free") {
        return None;
    }
    let src = pointer_cast_source(tcx, arg);
    if !hir_expr_ty_is_raw_ptr(tcx, src) {
        return None;
    }
    hir_unwrapped_local_id(src)
}

fn drop_argument<'tcx>(
    tcx: TyCtxt<'tcx>,
    e: &'tcx hir::Expr<'tcx>,
) -> Option<&'tcx hir::Expr<'tcx>> {
    match e.kind {
        hir::ExprKind::MethodCall(method, base, [], _)
            if method.ident.as_str() == "drop_in_place" && hir_expr_ty_is_raw_ptr(tcx, base) =>
        {
            Some(base)
        }
        hir::ExprKind::Call(f, [arg])
            if matches!(tcx.typeck(e.hir_id.owner).expr_ty(f).kind(), ty::FnDef(did, _)
                if Some(*did) == tcx.lang_items().drop_in_place_fn()) =>
        {
            Some(arg)
        }
        _ => None,
    }
}

fn written_value<'tcx>(
    tcx: TyCtxt<'tcx>,
    call: &'tcx hir::Expr<'tcx>,
) -> Option<(&'tcx hir::Expr<'tcx>, &'tcx hir::Expr<'tcx>)> {
    match call.kind {
        hir::ExprKind::MethodCall(method, dst, [value], _)
            if method.ident.as_str() == "write" && hir_expr_ty_is_raw_ptr(tcx, dst) =>
        {
            Some((dst, value))
        }
        hir::ExprKind::Call(f, [dst, value])
            if matches!(tcx.typeck(call.hir_id.owner).expr_ty(f).kind(), ty::FnDef(did, _)
                if tcx.is_diagnostic_item(rustc_span::sym::ptr_write, *did)) =>
        {
            Some((dst, value))
        }
        _ => None,
    }
}

// An allocation whose value is not yet initialized or has already been
// dropped cannot use the ordinary reference or Box::from_raw rewrites.
// Check the storage operations together, even across closure boundaries.
pub(super) fn raw_storage(tcx: TyCtxt<'_>) -> FxHashMap<HirId, DecisionReason> {
    struct Storage<'tcx>(TyCtxt<'tcx>, FxHashMap<HirId, DecisionReason>);
    impl<'tcx> Visitor<'tcx> for Storage<'tcx> {
        fn visit_expr(&mut self, e: &'tcx hir::Expr<'tcx>) {
            let storage = if let Some(arg) = drop_argument(self.0, e) {
                Some((arg, DecisionReason::RawPointerDrop))
            } else if let hir::ExprKind::MethodCall(m, base, args, _) = e.kind
                && hir_expr_ty_is_raw_ptr(self.0, base)
            {
                // The function form ptr::write already supports assignment
                // to an initialized box. Raw pointer methods need the receiver.
                match (m.ident.as_str(), args) {
                    ("write", [_]) => Some((base, DecisionReason::RawPointerWrite)),
                    ("is_aligned", []) => Some((base, DecisionReason::RawAlignmentCheck)),
                    _ => None,
                }
            } else {
                None
            };
            if let Some((expr, reason)) = storage
                && let Some(id) = hir_unwrapped_local_id(pointer_cast_source(self.0, expr))
                && self.0.typeck(id.owner).node_type(id).is_raw_ptr()
            {
                self.1.insert(id, reason);
            }
            intravisit::walk_expr(self, e);
        }
    }
    let mut storage = Storage(tcx, FxHashMap::default());
    for owner in tcx.hir_body_owners() {
        storage.visit_body(tcx.hir_body_owned_by(owner));
    }
    storage.1
}

pub(super) fn null_return<'tcx>(
    tcx: TyCtxt<'tcx>,
    stmt: &hir::Stmt<'tcx>,
    owner: HirId,
) -> Option<HirId> {
    let (hir::StmtKind::Expr(e) | hir::StmtKind::Semi(e)) = stmt.kind else { return None };
    let hir::ExprKind::If(cond, yes, None) = e.kind else { return None };
    let hir::ExprKind::MethodCall(m, base, [], _) = utils::hir::unwrap_drop_temps(cond).kind else {
        return None;
    };
    if m.ident.as_str() != "is_null" || hir_unwrapped_local_id(base) != Some(owner) {
        return None;
    }
    let hir::ExprKind::Block(block, _) = yes.kind else { return None };
    let ret = match (block.stmts, block.expr) {
        ([s], None) => match s.kind {
            hir::StmtKind::Semi(e) => e,
            _ => return None,
        },
        ([], Some(e)) => e,
        _ => return None,
    };
    let hir::ExprKind::Ret(Some(value)) = ret.kind else { return None };
    (hir_is_null_like_ptr_arg(tcx, value) || hir_unwrapped_local_id(value) == Some(owner))
        .then_some(value.hir_id)
}

fn plan_constructor<'tcx>(
    tcx: TyCtxt<'tcx>,
    did: LocalDefId,
    actions: &mut FxHashMap<HirId, Action>,
) -> Option<HirId> {
    let hir::ExprKind::Block(block, _) = tcx.hir_body_owned_by(did).value.kind else { return None };
    let (tail, stmts) = match (block.expr, block.stmts) {
        (Some(tail), stmts) => (tail, stmts),
        (None, [stmts @ .., last]) => {
            let hir::StmtKind::Semi(tail) = last.kind else { return None };
            (tail, stmts)
        }
        _ => return None,
    };
    let result = match tail.kind {
        hir::ExprKind::Ret(Some(value)) => value,
        _ => tail,
    };
    let owner = hir_unwrapped_local_id(result)?;
    let types = tcx.typeck(did);
    let ty::RawPtr(inner, Mutability::Mut) = *types.node_type(owner).kind() else { return None };
    let output = tcx
        .fn_sig(did)
        .instantiate_identity()
        .skip_binder()
        .output();
    if captured(tcx, owner)
        || result.hir_id != hir_unwrap_casts(result).hir_id
        || output != types.node_type(owner)
        || !raw_pointer_pointee_is_local_struct(tcx, types.node_type(owner))
    {
        return None;
    }
    let (write, earlier) = stmts.split_last()?;
    let hir::StmtKind::Semi(call) = write.kind else { return None };
    let (dst, value) = written_value(tcx, call)?;
    if hir_unwrapped_local_id(dst) != Some(owner)
        || types.expr_ty(dst) != types.node_type(owner)
        || types.expr_ty(value) != inner
    {
        return None;
    }
    let hir::Node::LetStmt(local) = tcx.parent_hir_node(owner) else { return None };
    let init = pointer_cast_source(tcx, local.init?);
    let hir::ExprKind::Call(_, [bytes]) = init.kind else { return None };
    let hir::ExprKind::Call(size, []) = hir_unwrap_casts(bytes).kind else { return None };
    if !hir_expr_ty_is_raw_ptr(tcx, init)
        || !hir_call_matches_foreign_name(tcx, init, "malloc")
        || !matches!(types.expr_ty(size).kind(), ty::FnDef(id, args)
            if tcx.is_diagnostic_item(rustc_span::sym::mem_size_of, *id) && args.type_at(0) == inner)
    {
        return None;
    }
    let pos = earlier
        .iter()
        .position(|s| matches!(s.kind, hir::StmtKind::Let(l) if l.hir_id == local.hir_id))?;
    actions.insert(earlier[pos].hir_id, Action::Remove);
    let guard = earlier.get(pos + 1).and_then(|s| {
        let ret = null_return(tcx, s, owner)?;
        actions.insert(s.hir_id, Action::Remove);
        Some((s.hir_id, ret))
    });
    for ret in return_values(tcx, did)? {
        if ret.hir_id != result.hir_id
            && !hir_is_null_like_ptr_arg(tcx, ret)
            && guard.is_none_or(|(_, id)| ret.hir_id != id)
        {
            return None;
        }
    }
    // No read, alias or escape of uninitialized storage. On a failed
    // initialization path only the empty allocation would have been freed.
    for path in path_uses(tcx, Res::Local(owner)) {
        if path == result.hir_id || path == hir_unwrap_casts(dst).hir_id {
            continue;
        }
        if guard.is_some_and(|(id, _)| tcx.hir_parent_iter(path).any(|(p, _)| p == id)) {
            continue;
        }
        let (stmt, hir::Node::Stmt(s)) = tcx
            .hir_parent_iter(path)
            .find(|(_, n)| matches!(n, hir::Node::Stmt(_)))?
        else {
            return None;
        };
        let hir::StmtKind::Semi(free) = s.kind else { return None };
        if freed_local(tcx, free) != Some(owner) || !cleanup_returns_null(tcx, free) {
            return None;
        }
        actions.insert(stmt, Action::Remove);
    }
    actions.insert(write.hir_id, Action::Initialize(tcx.hir_name(owner)));
    Some(owner)
}

impl<'tcx> TransformVisitor<'_, 'tcx> {
    pub(super) fn try_boxed_init(
        &mut self,
        cleanup: LocalDefId,
        exposed: &FxHashSet<String>,
    ) -> Option<()> {
        let tcx = self.tcx;
        let hir::ExprKind::Block(block, _) = tcx.hir_body_owned_by(cleanup).value.kind else {
            return None;
        };
        let [destroy, release] = block.stmts else { return None };
        let hir::StmtKind::Semi(drop) = destroy.kind else { return None };
        let hir::StmtKind::Semi(free) = release.kind else { return None };
        let arg = drop_argument(tcx, drop)?;
        let param = hir_unwrapped_local_id(arg)?;
        let sig = self.sig_decs.data.get(&cleanup)?;
        if block.expr.is_some()
            || callee_input_param_binding(tcx, cleanup, 0)? != param
            || arg.hir_id != hir_unwrap_casts(arg).hir_id
            || freed_local(tcx, free) != Some(param)
            || sig.input_decs.len() != 1
            || sig.signature_locked
            || is_c_exposed_fn(tcx, cleanup, exposed)
        {
            return None;
        }

        let mut constructors = FxHashSet::default();
        for path in path_uses(tcx, Res::Def(DefKind::Fn, cleanup.to_def_id())) {
            let call = parent_expr(tcx, path)?;
            let hir::ExprKind::Call(f, [arg]) = call.kind else { return None };
            let owner = hir_unwrapped_local_id(arg)?;
            let hir::Node::LetStmt(local) = tcx.parent_hir_node(owner) else { return None };
            if f.hir_id != path
                || self.skip_identity_casts(hir_unwrap_casts(arg).hir_id) != arg.hir_id
            {
                return None;
            }
            constructors.insert(hir_called_local_fn(tcx, local.init?)?);
        }
        if constructors.is_empty() {
            return None;
        }
        let mut actions = FxHashMap::default();
        let mut owners = vec![(param, PtrKind::OptBox)];
        for &did in &constructors {
            if self.sig_decs.data.get(&did)?.signature_locked || is_c_exposed_fn(tcx, did, exposed)
            {
                return None;
            }
            owners.push((plan_constructor(tcx, did, &mut actions)?, PtrKind::Box));
            // Check all instantiations, including callers that just let the
            // allocation go out of scope. Do not mix raw and owned returns.
            for path in path_uses(tcx, Res::Def(DefKind::Fn, did.to_def_id())) {
                let call = parent_expr(tcx, path)?;
                if !matches!(call.kind, hir::ExprKind::Call(f, _) if f.hir_id == path) {
                    return None;
                }
                let hir::Node::LetStmt(local) = tcx.parent_hir_node(call.hir_id) else {
                    return None;
                };
                let hir::PatKind::Binding(_, id, _, None) = local.pat.kind else { return None };
                let types = tcx.typeck(id.owner);
                if captured(tcx, id) || types.node_type(id) != types.expr_ty(call) {
                    return None;
                }
                if !self.owned_until_cleanup(id, &[param], PtrKind::OptBox, false)
                    && !path_uses(tcx, Res::Local(id))
                        .into_iter()
                        .all(|p| self.borrow_only_use(p))
                {
                    return None;
                }
                owners.push((id, PtrKind::OptBox));
            }
        }

        actions.insert(destroy.hir_id, Action::Drop(tcx.hir_name(param)));
        actions.insert(release.hir_id, Action::Remove);
        self.boxed_init.extend(actions);
        self.sig_decs
            .data
            .get_mut(&cleanup)?
            .set_input_dec(0, Some(PtrKind::OptBox));
        for did in constructors {
            self.sig_decs
                .data
                .get_mut(&did)?
                .set_output_dec(Some(PtrKind::OptBox));
        }
        for (id, kind) in owners {
            self.raw_bridge_bindings.remove(&id);
            self.set_ownership_binding(id, kind, DecisionReason::ConsumingCleanup);
        }
        Some(())
    }

    pub(super) fn rewrite_boxed_init(&mut self, action: Action, mut stmt: Stmt) -> Option<Stmt> {
        match action {
            Action::Remove => None,
            Action::Drop(name) => Some(utils::stmt!("::std::mem::drop({name});")),
            Action::Initialize(name) => {
                let StmtKind::Semi(call) = &mut stmt.kind else { unreachable!() };
                let value = match &mut unwrap_paren_mut(call).kind {
                    ExprKind::MethodCall(method) => &mut method.args[0],
                    ExprKind::Call(_, args) => &mut args[1],
                    _ => unreachable!(),
                };
                self.visit_expr(value);
                Some(utils::stmt!(
                    "let {name} = Box::new({});",
                    pprust::expr_to_string(value)
                ))
            }
        }
    }
}
