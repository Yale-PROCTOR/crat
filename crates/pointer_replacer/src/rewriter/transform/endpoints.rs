//! A loop can compare a slice's address against an end sentinel. The end
//! may be one past the array, and a look-ahead bound may precede its start.
//! Do not materialize a reference or index into the array at either position.
use super::*;

// A copy advanced only to measure its distance from the original can
// count signed elements directly, even beyond the end of a borrowed view.
pub(super) fn distance_only(tcx: TyCtxt<'_>, id: HirId, init: &hir::Expr<'_>) -> Option<()> {
    use hir::ExprKind as E;
    let origin = utils::hir::local_id(init)?;
    let typeck = tcx.typeck(id.owner);
    let ty::RawPtr(elem, _) = typeck.node_type(id).kind() else { return None };
    if !elem.is_numeric()
        || origin.owner != id.owner
        || typeck.expr_ty(init) != typeck.node_type(id)
    {
        return None;
    }
    let mut measured = false;
    for path in path_uses(tcx, Res::Local(id)) {
        let parent = parent_expr(tcx, path)?;
        match parent.kind {
            E::Assign(lhs, rhs, _)
                if lhs.hir_id == path
                    && matches!(rhs.kind, E::MethodCall(m, p, [_], _)
                    if m.ident.as_str() == "offset" && utils::hir::local_id(p) == Some(id)) => {}
            E::MethodCall(m, p, [arg], _) if p.hir_id == path => match m.ident.as_str() {
                "offset_from" if utils::hir::local_id(arg) == Some(origin) => measured = true,
                "offset"
                    if matches!(parent_expr(tcx, parent.hir_id)?.kind,
                    E::Assign(lhs, _, _) if utils::hir::local_id(lhs) == Some(id)) => {}
                _ => return None,
            },
            _ => return None,
        }
    }
    if !measured || byte_slice_arrays::captured(tcx, id) || byte_slice_arrays::captured(tcx, origin)
    {
        return None;
    }
    // The origin may have moved before entering the endpoint's block.
    // Reject rebinding inside it and any escape of the pointer slot.
    let (scope, _) = tcx
        .hir_parent_iter(id)
        .find(|(_, node)| matches!(node, hir::Node::Block(_)))?;
    for path in path_uses(tcx, Res::Local(origin)) {
        if path == init.hir_id {
            continue;
        }
        match parent_expr(tcx, path)?.kind {
            E::Assign(lhs, _, _)
                if lhs.hir_id != path
                    || !tcx.hir_parent_id_iter(path).any(|parent| parent == scope) => {}
            E::MethodCall(..)
                if typeck
                    .expr_ty_adjusted(tcx.hir_expect_expr(path))
                    .is_raw_ptr() => {}
            E::Call(..) | E::Binary(..) | E::Unary(..) | E::Cast(..) | E::Ret(..) => {}
            _ => return None,
        }
    }
    Some(())
}

impl<'tcx> TransformVisitor<'_, 'tcx> {
    pub(super) fn infer_comparison_endpoints(
        &mut self,
        program: &RustProgram<'tcx>,
        exposed: &FxHashSet<String>,
    ) {
        let tcx = self.tcx;
        let mut addresses = FxHashSet::default();
        let mut pending: Vec<&hir::Expr<'tcx>> = Vec::new();
        for &did in &program.functions {
            for param in tcx.hir_body_owned_by(did).params {
                let hir::PatKind::Binding(_, id, _, _) = param.pat.kind else { continue };
                if !self.endpoint_candidate(id) {
                    continue;
                }
                let uses = path_uses(tcx, Res::Local(id));
                if uses.is_empty()
                    || !uses.into_iter().all(|path| {
                        let Some(hir::ExprKind::Binary(op, a, b)) =
                            parent_expr(tcx, path).map(|e| e.kind)
                        else {
                            return false;
                        };
                        let other = if a.hir_id == path { b } else { a };
                        op.node.is_comparison()
                            && hir_unwrapped_local_id(other)
                                .and_then(|id| self.effective_ptr_kind(id))
                                .is_some_and(|k| {
                                    matches!(k, PtrKind::Slice(_) | PtrKind::SliceCursor(_))
                                })
                    })
                {
                    continue;
                }

                self.follow_endpoint_calls(id, exposed, &mut pending);
            }
        }
        // Work back through the caller's temporaries, stopping at the first
        // value that has any ordinary data use.
        while let Some(expr) = pending.pop() {
            if !addresses.insert(expr.hir_id) {
                continue;
            }
            if let hir::ExprKind::MethodCall(method, receiver, [_], _) = expr.kind
                && matches!(method.ident.as_str(), "offset" | "add" | "sub")
                && matches!(
                    tcx.typeck(expr.hir_id.owner).expr_ty(receiver).kind(),
                    ty::RawPtr(..)
                )
            {
                self.endpoint_offsets.insert(expr.hir_id);
                pending.push(receiver);
            }
            let Some(id) = hir_unwrapped_local_id(expr) else { continue };
            if !self.endpoint_candidate(id) {
                continue;
            }
            let uses = path_uses(tcx, Res::Local(id));
            let hir::Node::LetStmt(binding) = tcx.parent_hir_node(id) else {
                if uses.iter().all(|path| addresses.contains(path)) {
                    self.follow_endpoint_calls(id, exposed, &mut pending);
                }
                continue;
            };
            let mut values = Vec::from_iter(binding.init);
            if uses.into_iter().all(|path| {
                if addresses.contains(&path) {
                    return true;
                }
                if let Some(hir::ExprKind::Assign(lhs, rhs, _)) =
                    parent_expr(tcx, path).map(|e| e.kind)
                    && lhs.hir_id == path
                {
                    values.push(rhs);
                    return true;
                }
                false
            }) {
                self.set_ownership_binding(id, PtrKind::Raw(false), DecisionReason::SliceEndpoint);
                pending.extend(values);
            }
        }
    }

    fn endpoint_candidate(&self, id: HirId) -> bool {
        matches!(
            self.effective_ptr_kind(id),
            Some(PtrKind::Ref(false) | PtrKind::OptRef(false))
        ) && matches!(
            self.tcx.typeck(id.owner).node_type(id).kind(),
            ty::RawPtr(_, Mutability::Not)
        )
    }

    fn follow_endpoint_calls(
        &mut self,
        id: HirId,
        exposed: &FxHashSet<String>,
        pending: &mut Vec<&'tcx hir::Expr<'tcx>>,
    ) {
        let tcx = self.tcx;
        let Some((did, index)) = param_index_for_binding(tcx, id) else { return };
        if is_c_exposed_fn(tcx, did, exposed) {
            return;
        }
        let calls = path_uses(tcx, Res::Def(DefKind::Fn, did.to_def_id()));
        let Some(args) = calls
            .into_iter()
            .map(|path| {
                let hir::ExprKind::Call(func, args) = parent_expr(tcx, path)?.kind else {
                    return None;
                };
                if func.hir_id != path {
                    return None;
                }
                args.get(index)
            })
            .collect::<Option<Vec<_>>>()
        else {
            return;
        };
        if !args.is_empty() && force_signature_input_raw_for_binding(tcx, &mut self.sig_decs, id) {
            self.set_ownership_binding(id, PtrKind::Raw(false), DecisionReason::SliceEndpoint);
            pending.extend(args);
        }
    }

    // Compute the address before creating the exclusive reborrow for
    // scan(p, p.offset(n)). The first argument is just a local read.
    pub(super) fn endpoint_borrows_first_arg(&self, args: &[hir::Expr<'tcx>]) -> bool {
        let [start, end] = args else { return false };
        if self.endpoint_offsets.contains(&end.hir_id)
            && let hir::ExprKind::MethodCall(_, base, ..) = end.kind
            && let Some(id) = hir_unwrapped_local_id(start)
            && hir_unwrapped_local_id(base) == Some(id)
        {
            return matches!(
                self.effective_ptr_kind(id),
                Some(PtrKind::Slice(true) | PtrKind::SliceCursor(true))
            );
        }
        false
    }

    pub(super) fn transform_endpoint_offset(&self, expr: &mut Expr, hir: &hir::Expr<'tcx>) -> bool {
        if !self.endpoint_offsets.contains(&hir.hir_id) {
            return false;
        }
        let ExprKind::MethodCall(call) = &mut unwrap_paren_mut(expr).kind else { return false };
        let hir::ExprKind::MethodCall(method, receiver, ..) = hir.kind else { return false };
        self.transform_rhs(&mut call.receiver, receiver, PtrKind::Raw(false));
        call.seg.ident.name = Symbol::intern(&format!("wrapping_{}", method.ident));
        true
    }
}
