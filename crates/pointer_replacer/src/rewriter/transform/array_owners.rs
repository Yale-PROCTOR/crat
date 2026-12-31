//! Ownership flow around an allocated array field. A record may pass through
//! several constructors before a caller hands it to a consuming cleanup.
use super::*;

fn cleanup_callers(tcx: TyCtxt<'_>, cleanup: LocalDefId) -> Option<Vec<HirId>> {
    let mut callers = Vec::new();
    for path in path_uses(tcx, Res::Def(DefKind::Fn, cleanup.to_def_id())) {
        let call = parent_expr(tcx, path)?;
        let hir::ExprKind::Call(f, [arg]) = call.kind else { return None };
        if f.hir_id != path {
            return None;
        }
        callers.push(hir_unwrapped_local_id(arg)?);
    }
    (!callers.is_empty()).then_some(callers)
}

fn has_early_return(tcx: TyCtxt<'_>, did: LocalDefId) -> bool {
    struct Returns(bool);
    impl<'tcx> Visitor<'tcx> for Returns {
        fn visit_expr(&mut self, e: &'tcx hir::Expr<'tcx>) {
            if matches!(e.kind, hir::ExprKind::Ret(_)) {
                self.0 = true;
            } else {
                intravisit::walk_expr(self, e);
            }
        }
    }
    let mut returns = Returns(false);
    returns.visit_body(tcx.hir_body_owned_by(did));
    returns.0
}

impl<'tcx> TransformVisitor<'_, 'tcx> {
    // A cleanup on a fatal error path does not consume the owner on
    // the succeeding path. C wrappers often discard the never type.
    pub(super) fn cleanup_terminates(&mut self, owner: HirId, call: &hir::Expr<'_>) -> Option<()> {
        let tcx = self.tcx;
        let hir::Node::Stmt(stmt) = tcx.parent_hir_node(call.hir_id) else { return None };
        let hir::Node::Block(block) = tcx.parent_hir_node(stmt.hir_id) else { return None };
        let hir::StmtKind::Semi(exit) = block.stmts.last()?.kind else { return None };
        if !matches!(exit.kind, hir::ExprKind::Call(..))
            || path_uses(tcx, Res::Local(owner)).into_iter().any(|id| {
                let span = tcx.hir_span(id);
                block.span.contains(span) && span.lo() > call.span.hi()
            })
        {
            return None;
        }
        if tcx.typeck(owner.owner).expr_ty(exit).is_never() {
            return Some(());
        }
        let did = hir_called_local_fn(tcx, exit)?;
        if self.sig_decs.data.get(&did)?.signature_locked
            || !tcx.typeck(owner.owner).expr_ty(exit).is_unit()
            || !tcx.typeck(did).expr_ty(last_fn_expr(tcx, did)?).is_never()
            || tcx
                .mir_drops_elaborated_and_const_checked(did)
                .borrow()
                .basic_blocks
                .iter()
                .any(|bb| {
                    matches!(
                        bb.terminator().kind,
                        rustc_middle::mir::TerminatorKind::Return
                    )
                })
            || !path_uses(tcx, Res::Def(DefKind::Fn, did.to_def_id()))
                .into_iter()
                .all(|path| {
                    parent_expr(tcx, path).is_some_and(|e| hir_called_local_fn(tcx, e) == Some(did))
                })
        {
            return None;
        }
        self.resized_arrays.diverging.insert(did);
        Some(())
    }

    pub(super) fn points_to_array_owner(&self, param: HirId) -> bool {
        let ty::RawPtr(record, _) = *self.tcx.typeck(param.owner).node_type(param).kind() else {
            return false;
        };
        hir_local_struct_did_from_ty(record).is_some_and(|did| {
            self.resized_arrays
                .fields
                .keys()
                .any(|slot| slot.struct_did == did)
        })
    }

    // An identity cast on a caller's box can hide a short mutable borrow.
    // Reconsider projection-only receivers after recovering their storage.
    pub(super) fn infer_array_receivers(&mut self, did: LocalDefId) {
        let tcx = self.tcx;
        let Some(sig) = self.sig_decs.data.get(&did) else { return };
        if sig.signature_locked || self.resized_arrays.fields.is_empty() {
            return;
        }
        for (idx, param) in tcx.hir_body_owned_by(did).params.iter().enumerate() {
            let hir::PatKind::Binding(_, id, _, _) = param.pat.kind else { continue };
            if !self.points_to_array_owner(id) {
                continue;
            }
            let uses = path_uses(tcx, Res::Local(id));
            // C permits writing through a pointer field of a const record. Once
            // the field owns the array the same write needs a mutable receiver.
            if matches!(
                self.effective_ptr_kind(id),
                Some(PtrKind::Ref(false) | PtrKind::OptRef(false))
            ) && uses.iter().any(|&path| {
                let Some(base) = parent_expr(tcx, path) else { return false };
                hir_direct_raw_deref_local_id(base) == Some(id)
                    && parent_expr(tcx, base.hir_id).is_some_and(|field| {
                        matches!(field.kind, hir::ExprKind::Field(..))
                            && self.mutable_array_borrow(field)
                    })
            }) {
                self.require_mutable_receiver(id, DecisionReason::BorrowPromotedMut);
                continue;
            }
            if self.effective_ptr_kind(id) != Some(PtrKind::Raw(true))
                || uses.is_empty()
                || !uses.iter().all(|&p| {
                    self.borrow_only_use(p)
                        && parent_expr(tcx, p).is_some_and(|e| match e.kind {
                            hir::ExprKind::Unary(hir::UnOp::Deref, _) => matches!(
                                parent_expr(tcx, e.hir_id).map(|x| x.kind),
                                Some(hir::ExprKind::Field(..))
                            ),
                            hir::ExprKind::Call(..) => true,
                            _ => false,
                        })
                })
            {
                continue;
            }
            let calls = path_uses(tcx, Res::Def(DefKind::Fn, did.to_def_id()));
            if !calls.is_empty()
                && calls.iter().all(|&p| {
                    let Some(call) = parent_expr(tcx, p) else { return false };
                    let hir::ExprKind::Call(f, args) = call.kind else { return false };
                    let Some(arg) = args.get(idx) else { return false };
                    let Some(local) = hir_unwrapped_local_id(arg) else { return false };
                    f.hir_id == p
                        && self.skip_identity_casts(hir_unwrap_casts(arg).hir_id) == arg.hir_id
                        && match tcx.parent_hir_node(local) {
                            hir::Node::LetStmt(stmt) => stmt.init.is_some_and(|init| {
                                matches!(
                                    self.forced_local_callee_output_kind(init),
                                    Some(PtrKind::Box | PtrKind::OptBox)
                                )
                            }),
                            hir::Node::Param(_) => matches!(
                                self.effective_ptr_kind(local),
                                Some(PtrKind::Ref(true) | PtrKind::OptRef(true))
                            ),
                            _ => false,
                        }
                        && args.iter().all(|e| {
                            e.hir_id == arg.hir_id || !hir_local_ids_in_expr(e).contains(&local)
                        })
                })
            {
                self.borrow_array_receiver(id);
            }
        }
    }

    pub(super) fn copy_borrows_owner(&self, expr: &'tcx hir::Expr<'tcx>) -> bool {
        let hir::ExprKind::Call(_, [dst, _, size]) = expr.kind else { return false };
        let dst = hir_unwrap_casts(dst);
        let Some(owner) = hir_projection_root_local_id(dst) else { return false };
        matches!(self.tcx.parent_hir_node(expr.hir_id), hir::Node::Stmt(_))
            && matches!(
                self.effective_ptr_kind(owner),
                Some(PtrKind::OptBox | PtrKind::OptRef(true))
            )
            && hir_struct_field_slot(self.tcx, dst)
                .is_some_and(|slot| self.resized_arrays.fields.contains_key(&slot))
            && hir_call_matches_foreign_name(self.tcx, expr, "memcpy")
            && hir_local_ids_in_expr(size).contains(&owner)
    }

    // Copy the scalar configuration of a borrowed record, omitting only
    // pointers that are overwritten unconditionally before any read.
    pub(super) fn overwrites_layout_field(&self, id: HirId, slot: StructFieldSlot) -> bool {
        let tcx = self.tcx;
        let Some(call) = parent_expr(tcx, id) else { return false };
        if matches!(call.kind, hir::ExprKind::Assign(..)) {
            return self.reinitializes_stored_field(call, slot).is_some();
        }
        let hir::ExprKind::Call(_, args) = call.kind else { return false };
        let Some(pos) = args.iter().position(|e| e.hir_id == id) else { return false };
        let Some(did) = hir_called_local_fn(tcx, call) else { return false };
        let Some(param) = callee_input_param_binding(tcx, did, pos) else { return false };
        let body = tcx.hir_body_owned_by(did);
        let hir::ExprKind::Block(block, _) = body.value.kind else { return false };
        let uses = path_uses(tcx, Res::Local(param));
        for &path in &uses {
            let Some(field) = parent_expr(tcx, path) else { return false };
            if let hir::ExprKind::Assign(_, rhs, _) = field.kind {
                // The callee moves its by-value parameter into fresh storage
                // before allocating the fields there.
                return rhs.hir_id == path
                    && uses.last() == Some(&path)
                    && self.reinitializes_stored_field(field, slot).is_some();
            }
            let Some(read) = hir_struct_field_slot(tcx, field) else { return false };
            if read != slot {
                continue;
            }
            let Some(assign) = parent_expr(tcx, field.hir_id) else { return false };
            let hir::ExprKind::Assign(lhs, rhs, _) = assign.kind else { return false };
            return lhs.hir_id == field.hir_id
                && resized_arrays::allocation(tcx, rhs)
                && block.stmts.iter().any(|s| {
                    matches!(s.kind,
                    hir::StmtKind::Semi(stmt) if stmt.hir_id == assign.hir_id)
                })
                && !uses.iter().any(|&p| {
                    rhs.span.contains(tcx.hir_span(p))
                        && parent_expr(tcx, p)
                            .and_then(|e| hir_struct_field_slot(tcx, e))
                            .is_none_or(|read| read == slot)
                });
        }
        false
    }

    fn allocated_field(
        &self,
        stmt: &hir::Stmt<'tcx>,
        dst: HirId,
    ) -> Option<(StructFieldSlot, &'tcx hir::Expr<'tcx>)> {
        let hir::StmtKind::Semi(write) = stmt.kind else { return None };
        let hir::ExprKind::Assign(field, rhs, _) = write.kind else { return None };
        let hir::ExprKind::Field(base, _) = field.kind else { return None };
        if hir_direct_raw_deref_local_id(base)? != dst || !resized_arrays::allocation(self.tcx, rhs)
        {
            return None;
        }
        Some((hir_struct_field_slot(self.tcx, field)?, rhs))
    }

    fn reinitializes_stored_field(
        &self,
        store: &'tcx hir::Expr<'tcx>,
        slot: StructFieldSlot,
    ) -> Option<()> {
        let tcx = self.tcx;
        let hir::ExprKind::Assign(lhs, _, _) = store.kind else { return None };
        let mut dst = hir_direct_raw_deref_local_id(lhs)?;
        let hir::Node::Stmt(stmt) = tcx.parent_hir_node(store.hir_id) else { return None };
        let hir::Node::Block(block) = tcx.parent_hir_node(stmt.hir_id) else { return None };
        let pos = block.stmts.iter().position(|s| s.hir_id == stmt.hir_id)?;
        let (mut prev, earlier) = block.stmts[..pos].split_last()?;
        if boxed_init::null_return(tcx, prev, dst).is_some() {
            prev = earlier.last()?;
        }
        let hir::StmtKind::Let(local) = prev.kind else { return None };
        let hir::PatKind::Binding(_, binding, _, _) = local.pat.kind else { return None };
        let init = local.init?;
        let record = tcx.typeck(dst.owner).expr_ty(lhs);
        if binding != dst
            || hir_called_local_fn(tcx, init).is_some()
            || !hir_supports_scalar_box_allocator_root(tcx, record, init)
        {
            return None;
        }

        // The first operation may be an unconditional call to an initializer,
        // including the left operand of a success check.
        let mut writes = &block.stmts[pos + 1..];
        let (hir::StmtKind::Semi(first) | hir::StmtKind::Expr(first)) = writes.first()?.kind else {
            return None;
        };
        let call = if let hir::ExprKind::If(cond, ..) = first.kind {
            let cond = utils::hir::unwrap_drop_temps(cond);
            if let hir::ExprKind::Binary(_, left, _) = cond.kind {
                left
            } else {
                cond
            }
        } else {
            first
        };
        if let hir::ExprKind::Call(_, [arg]) = call.kind {
            if hir_unwrapped_local_id(arg)? != dst {
                return None;
            }
            let did = hir_called_local_fn(tcx, call)?;
            dst = callee_input_param_binding(tcx, did, 0)?;
            let hir::ExprKind::Block(body, _) = tcx.hir_body_owned_by(did).value.kind else {
                return None;
            };
            writes = body.stmts;
        }
        let name = tcx.adt_def(slot.struct_did).non_enum_variant().fields
            [FieldIdx::from_usize(slot.field_index)]
        .name;
        for stmt in writes {
            let (field, rhs) = self.allocated_field(stmt, dst)?;
            if hir_local_ids_outside_top_level_field_projections(rhs).contains(&dst)
                || hir_top_level_field_projection_uses_in_expr(rhs).contains(&(dst, name))
            {
                return None;
            }
            if field == slot {
                return Some(());
            }
        }
        None
    }

    pub(super) fn rewrite_layout_copy(&self, expr: &mut Expr, input: &hir::Expr<'tcx>) {
        let Some(fields) = self.resized_arrays.layouts.get(&input.hir_id) else { return };
        let ty = self.ty_name(self.tcx.typeck(input.hir_id.owner).expr_ty(input));
        let mut names = fields
            .iter()
            .map(|slot| {
                let field = self.tcx.adt_def(slot.struct_did).non_enum_variant().fields
                    [FieldIdx::from_usize(slot.field_index)]
                .name;
                format!("{field}: Default::default()")
            })
            .collect::<Vec<_>>();
        names.sort();
        *expr = utils::expr!(
            "{ty} {{ {}, ..{} }}",
            names.join(", "),
            pprust::expr_to_string(expr)
        );
    }

    pub(super) fn array_suffix(&self, field: HirId, uses: &[HirId]) -> Option<(HirId, PtrKind)> {
        let tcx = self.tcx;
        let init = parent_expr(tcx, field)?;
        let hir::ExprKind::MethodCall(method, base, [_], _) = init.kind else { return None };
        let hir::Node::LetStmt(stmt) = tcx.parent_hir_node(self.skip_identity_casts(init.hir_id))
        else {
            return None;
        };
        let hir::PatKind::Binding(_, local, _, _) = stmt.pat.kind else { return None };
        if base.hir_id != field || !matches!(method.ident.as_str(), "offset" | "add") {
            return None;
        }
        let kind = match self.effective_ptr_kind(local)? {
            kind @ (PtrKind::Slice(false) | PtrKind::SliceCursor(false)) => {
                return Some((local, kind));
            }
            kind @ (PtrKind::Slice(true) | PtrKind::SliceCursor(true)) => kind,
            PtrKind::Raw(true) => PtrKind::SliceCursor(true),
            _ => return None,
        };
        let mut end = init.span.hi();
        for id in path_uses(tcx, Res::Local(local)) {
            let usage = parent_expr(tcx, id)?;
            match usage.kind {
                hir::ExprKind::Unary(hir::UnOp::Deref, _) => {}
                hir::ExprKind::Assign(lhs, rhs, _)
                    if lhs.hir_id == id
                        && matches!(rhs.kind, hir::ExprKind::MethodCall(_, ptr, [_], _) if hir_unwrapped_local_id(ptr) == Some(local)) =>
                    {}
                hir::ExprKind::MethodCall(m, _, [_], _)
                    if matches!(m.ident.as_str(), "add" | "offset") => {}
                _ => return None,
            }
            end = end.max(usage.span.hi());
        }
        if uses.iter().any(|&id| {
            id.owner == field.owner && (init.span.hi()..end).contains(&tcx.hir_span(id).lo())
        }) {
            return None;
        }
        Some((local, kind))
    }

    pub(super) fn returned_array_field(
        &self,
        value: &'tcx hir::Expr<'tcx>,
    ) -> Option<&'tcx hir::Expr<'tcx>> {
        let tcx = self.tcx;
        let did = value.hir_id.owner.def_id;
        let sig = self.sig_decs.data.get(&did)?;
        let hir::ExprKind::MethodCall(method, field, [_], _) = value.kind else { return None };
        let hir::ExprKind::Field(owner, _) = field.kind else { return None };
        let param = hir_direct_raw_deref_local_id(owner)?;
        param_index_for_binding(tcx, param)?;
        if !matches!(method.ident.as_str(), "offset" | "add")
            || sig.signature_locked
            || sig.output_dec != Some(PtrKind::Raw(false))
            || !path_uses(tcx, Res::Local(param))
                .iter()
                .all(|&id| self.borrow_only_use(id))
        {
            return None;
        }
        for path in path_uses(tcx, Res::Def(DefKind::Fn, did.to_def_id())) {
            let call = parent_expr(tcx, path)?;
            if hir_called_local_fn(tcx, call) != Some(did) {
                return None;
            }
            match tcx.parent_hir_node(call.hir_id) {
                hir::Node::Stmt(s) if matches!(s.kind, hir::StmtKind::Semi(_)) => {}
                hir::Node::Expr(e)
                    if matches!(e.kind, hir::ExprKind::Unary(hir::UnOp::Deref, _)) => {}
                _ => return None,
            }
        }
        Some(field)
    }

    pub(super) fn borrow_array_receiver(&mut self, id: HirId) {
        let tcx = self.tcx;
        let Some((did, idx)) = param_index_for_binding(tcx, id) else { return };
        let kind = PtrKind::Ref(true);
        let sig = self.sig_decs.data.get_mut(&did).unwrap();
        sig.set_input_dec(idx, Some(kind));
        // A raw receiver had no declared borrowing lifetime. Once recovered,
        // a returned view tied to this record needs a matching input.
        if let Some(lifetime) = sig.output_lifetime
            && !sig.input_lifetimes.contains(&Some(lifetime))
        {
            sig.input_lifetimes[idx] = Some(lifetime);
        }
        self.set_ownership_binding(id, kind, DecisionReason::ReturnBorrowLifetimePlan);
        for path in path_uses(tcx, Res::Def(DefKind::Fn, did.to_def_id())) {
            if let Some(call) = parent_expr(tcx, path)
                && let hir::ExprKind::Call(_, args) = call.kind
                && let Some(receiver) = args
                    .get(idx)
                    .and_then(|arg| hir_projection_root_local_id(arg))
            {
                self.mutable_cleanup_receiver(receiver);
            }
        }
    }

    fn cleanup_param(&self, cleanup: LocalDefId, exposed: &FxHashSet<String>) -> Option<HirId> {
        let sig = self.sig_decs.data.get(&cleanup)?;
        if sig.signature_locked
            || sig.input_decs.len() != 1
            || is_c_exposed_fn(self.tcx, cleanup, exposed)
        {
            return None;
        }
        callee_input_param_binding(self.tcx, cleanup, 0)
    }

    pub(super) fn cleanup_owners(
        &self,
        cleanup: LocalDefId,
        exposed: &FxHashSet<String>,
    ) -> Option<(HirId, Vec<HirId>)> {
        let tcx = self.tcx;
        let param = self.cleanup_param(cleanup, exposed)?;
        let ty = tcx.typeck(cleanup).node_type(param);
        if !raw_pointer_pointee_is_local_struct(tcx, ty) {
            return None;
        }
        let free = last_fn_expr(tcx, cleanup)?;
        let hir::ExprKind::Call(_, [arg]) = free.kind else { return None };
        if boxed_init::freed_local(tcx, free)? != param
            || !self.only_borrows_before_handoff(param, hir_unwrap_casts(arg).hir_id)
        {
            return None;
        }
        Some((param, cleanup_callers(tcx, cleanup)?))
    }

    // A borrow can expose the owner through a capture, the address of the
    // entire record, or a helper which returns its receiver.
    fn may_alias_cleanup_owner(&self, id: HirId, record: ty::Ty<'tcx>) -> bool {
        let tcx = self.tcx;
        byte_slice_arrays::captured(tcx, id)
            || path_uses(tcx, Res::Local(id)).into_iter().any(|path| {
                let Some(e) = parent_expr(tcx, self.skip_identity_casts(path)) else {
                    return false;
                };
                match e.kind {
                    hir::ExprKind::Unary(hir::UnOp::Deref, _) => !matches!(
                        parent_expr(tcx, e.hir_id).map(|p| p.kind),
                        Some(hir::ExprKind::Field(..))
                    ),
                    hir::ExprKind::Call(..) => {
                        unwrap_ptr_from_mir_ty(tcx.typeck(id.owner).expr_ty(e))
                            .is_some_and(|(pointee, _)| pointee == record)
                    }
                    _ => false,
                }
            })
    }

    // A caller can dispose of fields before handing the same record to the
    // final destructor. Validate all paths back to local owners before changing
    // any signature. Every link consumes, including calls from error paths.
    pub(super) fn cleanup_chain(
        &self,
        cleanup: LocalDefId,
        exposed: &FxHashSet<String>,
    ) -> Option<(Vec<HirId>, Vec<HirId>)> {
        let tcx = self.tcx;
        let (param, mut pending) = self.cleanup_owners(cleanup, exposed)?;
        let ty = tcx.typeck(cleanup).node_type(param);
        let mut params = vec![param];
        let mut owners = Vec::new();
        while let Some(id) = pending.pop() {
            if !matches!(tcx.parent_hir_node(id), hir::Node::Param(_)) {
                owners.push(id);
                continue;
            }
            let did = id.owner.def_id;
            let tail = last_fn_expr(tcx, did)?;
            let hir::ExprKind::Call(_, [arg]) = tail.kind else { return None };
            let target = hir_called_local_fn(tcx, tail)?;
            if !params.iter().any(|p| p.owner.def_id == target)
                || params.contains(&id)
                || self.cleanup_param(did, exposed)? != id
                || tcx.visibility(did).is_public()
                || tcx.typeck(did).node_type(id) != ty
                || hir_unwrapped_local_id(arg) != Some(id)
                || self.skip_identity_casts(hir_unwrap_casts(arg).hir_id) != arg.hir_id
                || !self.only_borrows_before_handoff(id, hir_unwrap_casts(arg).hir_id)
            {
                return None;
            }
            params.push(id);
            pending.extend(cleanup_callers(tcx, did)?);
        }
        let (record, _) = unwrap_ptr_from_mir_ty(ty)?;
        if params.len() > 1
            && (params.iter().any(|p| has_early_return(tcx, p.owner.def_id))
                || params
                    .iter()
                    .chain(&owners)
                    .any(|&id| self.may_alias_cleanup_owner(id, record)))
        {
            return None;
        }
        Some((params, owners))
    }

    // Null tests of freshly allocated, non-optional boxed slices become false.
    // A helper that calls the destructor only in this branch borrows the record.
    fn infallible_array_cleanup(&self, owner: HirId, cleanup: LocalDefId) -> Option<HirId> {
        fn checks(
            tcx: TyCtxt<'_>,
            e: &hir::Expr<'_>,
            owner: HirId,
            fields: &FxHashSet<StructFieldSlot>,
        ) -> bool {
            match utils::hir::unwrap_drop_temps(e).kind {
                hir::ExprKind::Binary(op, a, b) if op.node == hir::BinOpKind::Or => {
                    checks(tcx, a, owner, fields) && checks(tcx, b, owner, fields)
                }
                hir::ExprKind::MethodCall(m, field, [], _) if m.ident.as_str() == "is_null" => {
                    matches!(field.kind, hir::ExprKind::Field(base, _)
                        if hir_direct_raw_deref_local_id(base) == Some(owner))
                        && hir_struct_field_slot(tcx, field)
                            .is_some_and(|slot| fields.contains(&slot))
                }
                _ => false,
            }
        }
        let tcx = self.tcx;
        let body = tcx.hir_body_owned_by(owner.owner.def_id);
        let hir::ExprKind::Block(block, _) = body.value.kind else { return None };
        let mut fields = FxHashSet::default();
        for stmt in block.stmts {
            if let Some((slot, _)) = self.allocated_field(stmt, owner) {
                if self.field_ptr_kind(slot) == Some(PtrKind::BoxedSlice) {
                    fields.insert(slot);
                }
                continue;
            }
            let (hir::StmtKind::Expr(e) | hir::StmtKind::Semi(e)) = stmt.kind else { return None };
            let hir::ExprKind::If(cond, yes, None) = e.kind else { return None };
            let hir::ExprKind::Block(then, _) = yes.kind else { return None };
            let [first, ..] = then.stmts else { return None };
            let hir::StmtKind::Semi(call) = first.kind else { return None };
            let hir::ExprKind::Call(_, [arg]) = call.kind else { return None };
            return (hir_called_local_fn(tcx, call) == Some(cleanup)
                && hir_unwrapped_local_id(arg) == Some(owner)
                && checks(tcx, cond, owner, &fields)
                && path_uses(tcx, Res::Local(owner)).into_iter().all(|p| {
                    p == arg.hir_id
                        || parent_expr(tcx, p)
                            .is_some_and(|e| hir_direct_raw_deref_local_id(e) == Some(owner))
                }))
            .then_some(stmt.hir_id);
        }
        None
    }

    // Work backwards from all calls to the destructor until we encounter
    // fresh record allocations, then check every use of every factory.
    pub(super) fn try_array_owner_cleanup(
        &mut self,
        cleanup: LocalDefId,
        exposed: &FxHashSet<String>,
    ) -> Option<()> {
        if !self.frees_resized_field(cleanup) {
            return None;
        }
        let tcx = self.tcx;
        let (param, mut pending) = self.cleanup_owners(cleanup, exposed)?;
        let ty = tcx.typeck(cleanup).node_type(param);
        let ty::RawPtr(inner, Mutability::Mut) = *ty.kind() else { return None };
        let mut constructors = FxHashSet::default();
        let mut owners = FxHashSet::default();
        let mut guards = Vec::new();
        let mut allocated = false;
        let mut forwarded = Vec::new();
        while let Some(owner) = pending.pop() {
            let did = owner.owner.def_id;
            if matches!(tcx.parent_hir_node(owner), hir::Node::Param(_)) {
                if self.sig_decs.data.get(&did)?.signature_locked
                    || is_c_exposed_fn(tcx, did, exposed)
                {
                    return None;
                }
                guards.push((
                    self.infallible_array_cleanup(owner, cleanup)?,
                    boxed_init::Action::Remove,
                ));
                continue;
            }
            if !owners.insert(owner) {
                continue;
            }
            let hir::Node::LetStmt(local) = tcx.parent_hir_node(owner) else { return None };
            let init = local.init?;
            if tcx.typeck(did).node_type(owner) != ty || tcx.typeck(did).expr_ty(init) != ty {
                return None;
            }
            let forwards = last_fn_expr(tcx, did).is_some_and(|tail| {
                matches!(tail.kind,
                hir::ExprKind::Ret(Some(value)) if hir_unwrapped_local_id(value) == Some(owner))
            });
            if !self.owned_until_cleanup(owner, &[param], PtrKind::OptBox, forwards) {
                return None;
            }
            if forwards {
                if self.sig_decs.data.get(&did)?.signature_locked
                    || is_c_exposed_fn(tcx, did, exposed)
                    || return_values(tcx, did)?.iter().any(|ret| {
                        !hir_is_null_like_ptr_arg(tcx, ret)
                            && hir_unwrapped_local_id(ret) != Some(owner)
                    })
                {
                    return None;
                }
                constructors.insert(did);
            }
            if hir_supports_scalar_box_allocator_root(tcx, inner, init) {
                allocated = true;
                continue;
            }
            let callee = hir_called_local_fn(tcx, init)?;
            if let hir::ExprKind::Call(_, [bytes]) = init.kind
                && hir_size_of_call_matches_expected(tcx, bytes, inner)
                && utils::hir::forwarding_allocator(tcx, callee)
            {
                forwarded.push(init.hir_id);
                allocated = true;
                continue;
            }
            let tail = last_fn_expr(tcx, callee)?;
            let hir::ExprKind::Ret(Some(result)) = tail.kind else { return None };
            pending.push(hir_unwrapped_local_id(result)?);
        }
        if !allocated || constructors.is_empty() {
            return None;
        }
        for &did in &constructors {
            for path in path_uses(tcx, Res::Def(DefKind::Fn, did.to_def_id())) {
                let call = parent_expr(tcx, path)?;
                let hir::Node::LetStmt(stmt) = tcx.parent_hir_node(call.hir_id) else {
                    return None;
                };
                let hir::PatKind::Binding(_, id, _, _) = stmt.pat.kind else { return None };
                if !owners.contains(&id) || hir_called_local_fn(tcx, call) != Some(did) {
                    return None;
                }
            }
        }
        self.boxed_init.extend(guards);
        self.fresh_buffers
            .allocations
            .extend(forwarded.into_iter().map(|id| (id, PtrKind::OptBox)));
        for did in constructors {
            let sig = self.sig_decs.data.get_mut(&did)?;
            let before = sig.output_dec;
            sig.set_output_dec(Some(PtrKind::OptBox));
            self.diagnostics.record(
                DecisionSubject::Return { did },
                DecisionStage::ReturnInference,
                before,
                sig.output_dec,
                DecisionReason::ConsumingCleanup,
                None,
            );
        }
        self.sig_decs
            .data
            .get_mut(&cleanup)?
            .set_input_dec(0, Some(PtrKind::OptBox));
        owners.insert(param);
        for id in owners {
            self.raw_bridge_bindings.remove(&id);
            self.set_ownership_binding(id, PtrKind::OptBox, DecisionReason::ConsumingCleanup);
        }
        Some(())
    }
}
