//! Keep the allocation with the caller of a mutator that returns either its
//! first argument or null. Other calls can still use the returned borrow.
use super::*;

#[derive(Default)]
pub(super) struct SelfReturns {
    pub(super) updates: FxHashSet<HirId>,
    pub(super) forwarded: FxHashSet<HirId>,
}

pub(super) fn rewrite_update(tcx: TyCtxt<'_>, rhs: &mut Expr, original: &hir::Expr<'_>) {
    let hir::ExprKind::Call(_, [arg, ..]) = original.kind else { unreachable!() };
    let (init, name) = if let Some(id) = hir_unwrapped_local_id(arg) {
        (String::new(), tcx.hir_name(id))
    } else {
        // Evaluate an owned temporary once and hold it across the call.
        let ExprKind::Call(_, args) = &mut rhs.kind else { unreachable!() };
        let source = pprust::expr_to_string(&args[0]);
        let mut names = hir_local_ids_in_expr(original)
            .into_iter()
            .map(|id| tcx.hir_name(id).to_string())
            .collect();
        let name = super::super::epoch_split::fresh_name("__crat_owner", &mut names);
        *args[0] = utils::expr!("{name}.as_deref_mut()");
        (format!("let mut {name} = {source};"), name)
    };
    let call = pprust::expr_to_string(rhs);
    *rhs = utils::expr!("{{ {init} if ({call}).is_some() {{ {name} }} else {{ None }} }}");
}

pub(super) fn writes(tcx: TyCtxt<'_>, id: HirId) -> Vec<&hir::Expr<'_>> {
    let mut values = Vec::new();
    let mut record = |value| {
        if let Some((left, right)) = fresh_buffers::alternatives(value) {
            values.extend([left, right]);
        } else {
            values.push(value);
        }
    };
    if let hir::Node::LetStmt(stmt) = tcx.parent_hir_node(id)
        && let Some(init) = stmt.init
    {
        record(init);
    }
    for path in path_uses(tcx, Res::Local(id)) {
        if let Some(expr) = parent_expr(tcx, path)
            && let hir::ExprKind::Assign(lhs, rhs, _) = expr.kind
            && lhs.hir_id == path
        {
            record(rhs);
        }
    }
    values
}

// Some callers retain the result only long enough to check for failure.
fn tests_for_null(tcx: TyCtxt<'_>, path: HirId) -> bool {
    matches!(parent_expr(tcx, path).map(|e| e.kind),
        Some(hir::ExprKind::MethodCall(m, _, [], _)) if m.ident.as_str() == "is_null")
}

fn null_checked_alias(
    tcx: TyCtxt<'_>,
    alias: HirId,
    receivers: &FxHashMap<LocalDefId, HirId>,
) -> bool {
    writes(tcx, alias).iter().all(|value| {
        hir_is_null_like_ptr_arg(tcx, value)
            || hir_called_local_fn(tcx, value).is_some_and(|f| receivers.contains_key(&f))
    }) && path_uses(tcx, Res::Local(alias)).into_iter().all(|path| {
        tests_for_null(tcx, path)
            || matches!(parent_expr(tcx, path).map(|e| e.kind),
                Some(hir::ExprKind::Assign(lhs, _, _)) if lhs.hir_id == path)
    })
}

impl SelfReturns {
    // Every call must either update an owner, forward the original borrow,
    // or only inspect the status before the next borrow.
    fn check_call_sites(
        &self,
        tcx: TyCtxt<'_>,
        owners: &FxHashSet<HirId>,
        receivers: &FxHashMap<LocalDefId, HirId>,
        aliases: &mut FxHashSet<HirId>,
    ) -> Option<()> {
        for &did in receivers.keys() {
            for path in path_uses(tcx, Res::Def(DefKind::Fn, did.to_def_id())) {
                let call = parent_expr(tcx, path)?;
                let hir::ExprKind::Call(f, [arg, rest @ ..]) = call.kind else { return None };
                if f.hir_id != path
                    || hir_unwrapped_local_id(arg).is_some_and(|id| {
                        rest.iter()
                            .any(|other| hir_local_ids_in_expr(other).contains(&id))
                    })
                {
                    return None;
                }
                if self.updates.contains(&call.hir_id) || self.forwarded.contains(&arg.hir_id) {
                    continue;
                }
                let id = hir_unwrapped_local_id(arg)?;
                if !owners.contains(&id) && receivers.get(&path.owner.def_id) != Some(&id) {
                    return None;
                }
                if tests_for_null(tcx, call.hir_id)
                    || matches!(tcx.parent_hir_node(call.hir_id), hir::Node::Stmt(_))
                {
                    continue;
                }
                let expr = parent_expr(tcx, call.hir_id)?;
                let hir::ExprKind::Assign(lhs, _, _) = expr.kind else { return None };
                let alias = hir_unwrapped_local_id(lhs)?;
                if aliases.insert(alias) && !null_checked_alias(tcx, alias, receivers) {
                    return None;
                }
            }
        }
        Some(())
    }
}

impl<'tcx> TransformVisitor<'_, 'tcx> {
    pub(super) fn try_self_return_cleanup(
        &mut self,
        cleanup: LocalDefId,
        exposed: &FxHashSet<String>,
    ) -> Option<()> {
        let tcx = self.tcx;
        let (param, callers) = self.cleanup_owners(cleanup, exposed)?;
        let ty = tcx.typeck(cleanup).node_type(param);
        if !matches!(ty.kind(), ty::RawPtr(_, Mutability::Mut)) {
            return None;
        }
        let owners: FxHashSet<_> = callers.into_iter().collect();
        let mut updates = FxHashSet::default();
        let mut pending = Vec::new();
        let owned = |e| {
            matches!(
                self.forced_local_callee_output_kind(e),
                Some(PtrKind::Box | PtrKind::OptBox)
            )
        };
        for &owner in &owners {
            if tcx.typeck(owner.owner).node_type(owner) != ty
                || !matches!(tcx.parent_hir_node(owner), hir::Node::LetStmt(_))
            {
                return None;
            }
            let mut allocated = false;
            for value in writes(tcx, owner) {
                if hir_is_null_like_ptr_arg(tcx, value) {
                    continue;
                }
                if owned(value) {
                    allocated = true;
                    continue;
                }
                let hir::ExprKind::Call(_, [source, ..]) = value.kind else { return None };
                if owned(source) {
                    allocated = true;
                } else if hir_unwrapped_local_id(source) != Some(owner) {
                    return None;
                }
                updates.insert(value.hir_id);
                pending.push(hir_called_local_fn(tcx, value)?);
            }
            if !allocated {
                return None;
            }
        }
        if updates.is_empty() {
            return None;
        }
        // A lifetime tie alone does not exclude a different allocation on a
        // second return path. Check the values and any forwarded calls too.
        let mut receivers = FxHashMap::default();
        let mut forwarded = FxHashSet::default();
        let mut aliases = FxHashSet::default();
        let mut returns = FxHashSet::default();
        while let Some(did) = pending.pop() {
            if receivers.contains_key(&did) {
                continue;
            }
            let plan = self.lifetime_plans.functions.get(&did)?;
            let receiver = callee_input_param_binding(tcx, did, 0)?;
            if !matches!(plan.input_lifetimes.first(), Some(Some(_)))
                || self.sig_decs.data.get(&did)?.signature_locked
                || is_c_exposed_fn(tcx, did, exposed)
                || tcx.typeck(did).node_type(receiver) != ty
                || tcx.fn_sig(did).skip_binder().skip_binder().output() != ty
            {
                return None;
            }
            receivers.insert(did, receiver);
            let mut values = writes(tcx, receiver);
            for ret in return_values(tcx, did)? {
                if !tcx.typeck(did).expr_ty(ret).is_raw_ptr() {
                    continue;
                }
                if let Some(id) = hir_unwrapped_local_id(ret) {
                    returns.insert(ret.hir_id);
                    if id != receiver {
                        if !matches!(tcx.parent_hir_node(id), hir::Node::LetStmt(_)) {
                            return None;
                        }
                        let sources = writes(tcx, id);
                        // A returned local takes the original borrow for its full
                        // lifetime. The receiver must be dead after this handoff.
                        if sources.iter().any(|value| {
                            !hir_is_null_like_ptr_arg(tcx, value)
                                && path_uses(tcx, Res::Local(receiver))
                                    .iter()
                                    .any(|&path| tcx.hir_span(path).lo() >= value.span.hi())
                        }) {
                            return None;
                        }
                        values.extend(sources);
                        aliases.insert(id);
                    }
                } else {
                    values.push(ret);
                }
            }
            for mut value in values {
                while let hir::ExprKind::Block(block, _) = value.kind {
                    value = block.expr?;
                }
                if hir_is_null_like_ptr_arg(tcx, value) {
                    continue;
                }
                let hir::ExprKind::Call(_, [arg, ..]) = value.kind else { return None };
                if hir_unwrapped_local_id(arg) != Some(receiver) {
                    return None;
                }
                pending.push(hir_called_local_fn(tcx, value)?);
                // Returning this result requires the original lifetime, not
                // a reborrow of the optional parameter.
                forwarded.insert(arg.hir_id);
            }
        }

        for &id in owners.iter().chain(receivers.values()).chain(&aliases) {
            for path in path_uses(tcx, Res::Local(id)) {
                if returns.contains(&path) || self.borrow_only_use(path) {
                    continue;
                }
                let expr = parent_expr(tcx, path)?;
                if matches!(expr.kind, hir::ExprKind::Assign(lhs, _, _) if lhs.hir_id == path) {
                    continue;
                }
                if matches!(expr.kind, hir::ExprKind::Binary(op, ..)
                    if matches!(op.node, hir::BinOpKind::Eq | hir::BinOpKind::Ne))
                {
                    continue;
                }
                let target = hir_called_local_fn(tcx, expr)?;
                if !(receivers.contains_key(&target) || target == cleanup && owners.contains(&id)) {
                    return None;
                }
            }
        }

        let calls = SelfReturns { updates, forwarded };
        calls.check_call_sites(tcx, &owners, &receivers, &mut aliases)?;

        let kind = PtrKind::OptRef(true);
        for (did, receiver) in receivers {
            let lifetime = self.lifetime_plans.functions[&did].output_lifetime;
            let sig = self.sig_decs.data.get_mut(&did).unwrap();
            sig.set_input_dec(0, Some(kind));
            sig.input_lifetimes[0] = lifetime;
            let before = sig.output_dec;
            sig.set_output_dec(Some(kind));
            sig.output_lifetime = lifetime;
            self.diagnostics.record(
                DecisionSubject::Return { did },
                DecisionStage::ReturnInference,
                before,
                sig.output_dec,
                DecisionReason::ReturnBorrowLifetimePlan,
                None,
            );
            self.set_ownership_binding(receiver, kind, DecisionReason::ReturnBorrowLifetimePlan);
        }
        for local in aliases {
            self.set_ownership_binding(local, kind, DecisionReason::ReturnBorrowLifetimePlan);
        }
        self.sig_decs
            .data
            .get_mut(&cleanup)
            .unwrap()
            .set_input_dec(0, Some(PtrKind::OptBox));
        for id in owners.into_iter().chain([param]) {
            self.raw_bridge_bindings.remove(&id);
            self.set_ownership_binding(id, PtrKind::OptBox, DecisionReason::ConsumingCleanup);
        }
        self.self_returns.updates.extend(calls.updates);
        self.self_returns.forwarded.extend(calls.forwarded);
        Some(())
    }
}
