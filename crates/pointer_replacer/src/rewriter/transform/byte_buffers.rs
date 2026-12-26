use super::*;

impl<'tcx> TransformVisitor<'_, 'tcx> {
    // Recover the byte type erased by a const void pointer when both sides
    // of the call agree. Keep the existing slice and cursor conversions.
    pub(super) fn infer_byte_buffers(
        &mut self,
        program: &RustProgram<'tcx>,
        exposed: &FxHashSet<String>,
    ) {
        let tcx = self.tcx;
        for &did in &program.functions {
            if is_c_exposed_fn(tcx, did, exposed) || self.sig_decs.data[&did].signature_locked {
                continue;
            }
            for (index, param) in tcx.hir_body_owned_by(did).params.iter().enumerate() {
                let hir::PatKind::Binding(_, id, _, _) = param.pat.kind else { continue };
                let ty::RawPtr(inner, Mutability::Not) = tcx.typeck(did).node_type(id).kind()
                else {
                    continue;
                };
                if !inner.is_c_void(tcx) || self.forced_raw_bindings.contains(&id) {
                    continue;
                }
                let Some((pointer, uses)) = self.byte_buffer_uses(did, index, id) else { continue };
                let kind = PtrKind::Slice(false);
                self.sig_decs.data.get_mut(&did).unwrap().input_decs[index] = Some(kind);
                let before = self.ptr_kinds.insert(id, kind);
                self.byte_pointers.insert(id, pointer);
                self.byte_pointers
                    .extend(uses.into_iter().map(|id| (id, pointer)));
                if let Some(subject) = subject_for_binding(tcx, id) {
                    self.diagnostics.record(
                        subject,
                        DecisionStage::Signature,
                        before,
                        Some(kind),
                        DecisionReason::ReadOnlyByteBuffer,
                        None,
                    );
                }
            }
        }
    }

    fn byte_buffer_uses(
        &self,
        did: LocalDefId,
        index: usize,
        param: HirId,
    ) -> Option<(ty::Ty<'tcx>, Vec<HirId>)> {
        let tcx = self.tcx;
        let mut uses = path_uses(tcx, Res::Local(param));
        let typeck = tcx.typeck(did);
        let pointer = typeck.expr_ty(parent_expr(tcx, *uses.first()?)?);
        let ty::RawPtr(byte, Mutability::Not) = pointer.kind() else { return None };
        if *byte != tcx.types.u8 && *byte != tcx.types.i8 {
            return None;
        }
        for &id in &uses {
            let cast = parent_expr(tcx, id)?;
            let hir::Node::LetStmt(local) = tcx.parent_hir_node(cast.hir_id) else { return None };
            if !matches!(cast.kind, hir::ExprKind::Cast(..))
                || typeck.expr_ty(cast) != pointer
                || !matches!(
                    self.effective_ptr_kind(local.pat.hir_id),
                    Some(PtrKind::Slice(false) | PtrKind::SliceCursor(false))
                )
            {
                return None;
            }
        }

        let callers = path_uses(tcx, Res::Def(DefKind::Fn, did.to_def_id()));
        if callers.is_empty() {
            return None;
        }
        for id in callers {
            let call = parent_expr(tcx, id)?;
            let hir::ExprKind::Call(callee, args) = call.kind else { return None };
            let arg = args.get(index)?;
            let hir::ExprKind::MethodCall(method, base, [], _) = hir_unwrap_casts(arg).kind else {
                return None;
            };
            let ty = tcx.typeck(id.owner).expr_ty(base).peel_refs();
            if callee.hir_id != id
                || !matches!(method.ident.as_str(), "as_ptr" | "as_mut_ptr")
                || !matches!(ty.kind(), ty::Array(elem, _) | ty::Slice(elem) if elem == byte)
            {
                return None;
            }
            uses.push(arg.hir_id);
        }
        Some((pointer, uses))
    }
}
