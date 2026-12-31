//! A renderer may lend a temporary view while the actual result travels
//! by value. Keep the move of the record and borrow its storage again in
//! the accessor that selects between the allocation and the inline array.
use super::*;

impl<'tcx> TransformVisitor<'_, 'tcx> {
    pub(super) fn result_field_supported(
        &self,
        slot: StructFieldSlot,
        storage: &Array<'tcx>,
        transfer: Option<HirId>,
        exceptional: impl std::ops::Fn(HirId) -> bool,
    ) -> bool {
        if self.c_exposed_abi_fields.contains(&slot)
            || self.c_exposed_thin_abi_fields.contains(&slot)
            || self.c_exposed_cursor_abi_fields.contains(&slot)
            || self.tcx.generics_of(slot.struct_did).count() != 0
            || storage.releases.is_empty()
            || !storage.resizes.is_empty()
        {
            return false;
        }
        for &id in &storage.uses {
            if exceptional(id) || self.array_use(id, Some(storage)) {
                continue;
            }
            if self.returned_buffer_view(id).is_none() {
                return false;
            }
        }
        !self
            .analysis
            .struct_copy_result
            .must_preserve_copy(slot.struct_did)
            || self.moves_record_values(slot.struct_did, transfer)
    }

    fn returned_buffer_view(&self, id: HirId) -> Option<()> {
        let tcx = self.tcx;
        let did = id.owner.def_id;
        let sig = self.sig_decs.data.get(&did)?;
        let result = sole_return_value(tcx, did)?;
        let E::If(cond, ..) = result.kind else { return None };
        let (heap, scratch) = fresh_buffers::alternatives(result)?;
        let E::MethodCall(_, inline, [], _) = scratch.kind else { return None };
        let owner = hir_projection_root_local_id(heap)?;
        let (_, index) = param_index_for_binding(tcx, owner)?;
        (id == heap.hir_id
            && same_place(heap, nonnull_test(cond)?)
            && mutable_array(tcx, scratch)
            && hir_projection_root_local_id(inline) == Some(owner)
            && !sig.signature_locked
            && sig.input_decs[index] == Some(PtrKind::Ref(true))
            && sig.output_dec == Some(PtrKind::Slice(true))
            && sig.input_lifetimes[index] == sig.output_lifetime)
            .then_some(())
    }

    // Ordinary Copy analysis excludes repeated initializers, loads through
    // pointers and user-written Copy impls. Additionally reject any local
    // consumed twice, projections moved out of a record or loop-carried moves.
    pub(in super::super) fn moves_record_values(
        &self,
        record: LocalDefId,
        transfer: Option<HirId>,
    ) -> bool {
        let tcx = self.tcx;
        let copies = &self.analysis.struct_copy_result;
        let Some(records) = copies.movable_containers(tcx, record, transfer) else { return false };
        let mut check = Moves {
            tcx,
            records: &records,
            transfer,
            valid: true,
        };
        for_each_hir_fn_body(tcx, |body, _| {
            let did = body.value.hir_id.owner.def_id.to_def_id();
            if !tcx.is_automatically_derived(tcx.parent(did)) {
                check.visit_body(body);
            }
        });
        check.valid
    }
}

struct Moves<'a, 'tcx> {
    tcx: TyCtxt<'tcx>,
    records: &'a FxHashSet<LocalDefId>,
    transfer: Option<HirId>,
    valid: bool,
}

impl<'tcx> Visitor<'tcx> for Moves<'_, 'tcx> {
    fn visit_expr(&mut self, e: &'tcx hir::Expr<'tcx>) {
        if !self.valid {
            return;
        }
        let tcx = self.tcx;
        let id = e.hir_id;
        if Some(id) != self.transfer
            && matches!(
                e.kind,
                E::Path(..) | E::Field(..) | E::Index(..) | E::Unary(UnOp::Deref, _)
            )
            && let ty::Adt(adt, _) = tcx.typeck(id.owner).expr_ty(e).kind()
            && adt
                .did()
                .as_local()
                .is_some_and(|did| self.records.contains(&did))
            && !matches!(
                parent_expr(tcx, id).map(|e| e.kind),
                Some(E::Field(..) | E::AddrOf(..))
            )
            && !matches!(parent_expr(tcx, id).map(|e| e.kind), Some(E::Assign(dst, ..)) if dst.hir_id == id)
        {
            self.valid = hir_unwrapped_local_id(e).is_some_and(|var| {
                path_uses(tcx, Res::Local(var)).last() == Some(&id)
                    && !tcx.hir_parent_iter(id).any(|(_, node)| {
                        let hir::Node::Expr(parent) = node else { return false };
                        match parent.kind {
                            E::Loop(..) => !parent.span.contains(tcx.hir_span(var)),
                            E::Closure(..) | E::MethodCall(..) => true,
                            _ => false,
                        }
                    })
            });
        }
        intravisit::walk_expr(self, e);
    }
}
