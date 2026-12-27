//! A context that is only forwarded through calls can use the shared
//! argument chosen for the callback, including its nullability.
use super::*;

impl<'tcx> TransformVisitor<'_, 'tcx> {
    pub(super) fn infer_callback_contexts(
        &mut self,
        program: &RustProgram<'tcx>,
        exposed: &FxHashSet<String>,
    ) {
        let tcx = self.tcx;
        let mut forwarded = FxHashMap::default();
        loop {
            let count = forwarded.len();
            for &did in &program.functions {
                let body = tcx.hir_body_owned_by(did);
                if !body.params.iter().any(|p| {
                    self.fn_ptr_rewrite
                        .annotation_decisions
                        .contains_key(&p.pat.hir_id)
                }) || self
                    .sig_decs
                    .data
                    .get(&did)
                    .is_none_or(|s| s.signature_locked)
                    || self.fn_ptr_rewrite.direct_rewrite.contains(&did)
                    || is_c_exposed_fn(tcx, did, exposed)
                {
                    continue;
                }
                for (index, param) in body.params.iter().enumerate() {
                    let id = param.pat.hir_id;
                    if !forwarded.contains_key(&(did, index))
                        && tcx.typeck(did).node_type(id).is_raw_ptr()
                        && let Some(kind) = self.context_kind(id, &forwarded)
                    {
                        forwarded.insert((did, index), kind);
                        self.ptr_kinds.insert(id, kind);
                        self.forced_raw_bindings.remove(&id);
                        self.sig_decs.data.get_mut(&did).unwrap().input_decs[index] = Some(kind);
                        record_signature_input_event(
                            &mut self.diagnostics,
                            tcx,
                            &self.sig_decs,
                            did,
                            index,
                            DecisionReason::FnPtrGroupDecision,
                        );
                    }
                }
            }
            if count == forwarded.len() {
                break;
            }
        }
    }

    fn context_kind(
        &self,
        id: HirId,
        forwarded: &FxHashMap<(LocalDefId, usize), PtrKind>,
    ) -> Option<PtrKind> {
        let tcx = self.tcx;
        if tcx
            .typeck(id.owner)
            .closure_min_captures
            .items()
            .any(|(_, c)| c.contains_key(&id))
        {
            return None;
        }
        let mut kind = None;
        for path in path_uses(tcx, Res::Local(id)) {
            let call = parent_expr(tcx, path)?;
            let hir::ExprKind::Call(func, args) = call.kind else { return None };
            let index = args.iter().position(|a| a.hir_id == path)?;
            let expected = if let Some(f) = hir_called_local_fn(tcx, call) {
                *forwarded.get(&(f, index))?
            } else {
                (*self.callback_decisions(func)?.get(index)?)?
            };
            if !matches!(expected, PtrKind::Ref(false) | PtrKind::OptRef(false))
                || *kind.get_or_insert(expected) != expected
            {
                return None;
            }
        }
        kind
    }
}
