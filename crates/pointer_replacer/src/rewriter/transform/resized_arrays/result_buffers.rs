//! A resizable byte buffer can lend out either its own allocation or
//! caller-provided scratch space. Borrow for each write, then reborrow
//! the current storage on return. Lending the first view to the caller
//! would prevent replacing the allocation on the short-buffer path.
use hir::ExprKind as E;

use super::*;

fn field(expr: &hir::Expr<'_>) -> Option<(HirId, Symbol)> {
    let E::Field(base, name) = expr.kind else { return None };
    Some((hir_direct_raw_deref_local_id(base)?, name.name))
}

fn nonnull_test<'a>(e: &hir::Expr<'a>) -> Option<&'a hir::Expr<'a>> {
    let E::Unary(UnOp::Not, positive) = utils::hir::unwrap_drop_temps(e).kind else { return None };
    let E::MethodCall(name, field, [], _) = positive.kind else { return None };
    (name.ident.as_str() == "is_null").then_some(field)
}

fn mutable_array(tcx: TyCtxt<'_>, e: &hir::Expr<'_>) -> bool {
    matches!(e.kind, E::MethodCall(m, base, [], _) if m.ident.as_str() == "as_mut_ptr"
        && matches!(tcx.typeck(e.hir_id.owner).expr_ty(base).kind(), ty::Array(..)))
}

struct Storage {
    receiver: HirId,
    owner: HirId,
    moved: Option<HirId>,
    slot: StructFieldSlot,
    allocation: HirId,
}

impl<'tcx> TransformVisitor<'_, 'tcx> {
    pub(in super::super) fn infer_result_buffers(
        &mut self,
        program: &RustProgram<'tcx>,
        exposed: &FxHashSet<String>,
        collector: &Collector<'tcx>,
    ) {
        for &did in &program.functions {
            let sig = &self.sig_decs.data[&did];
            if sig.signature_locked
                || !matches!(sig.output_dec, Some(PtrKind::Raw(_) | PtrKind::Slice(_)))
                || is_c_exposed_fn(self.tcx, did, exposed)
                || self.result_buffer(did, collector, exposed).is_some()
                || self.sig_decs.data[&did].output_dec != Some(PtrKind::Slice(true))
            {
                continue;
            }
            // With no saved view, the ordinary slice conversion already
            // borrows at the right point, including on an early return.
            let Some(mut values) = return_values(self.tcx, did) else { continue };
            while let Some(value) = values.pop() {
                if let Some((a, b)) = fresh_buffers::alternatives(value) {
                    values.extend([a, b]);
                } else if let Some(storage) = self.result_storage(collector, value, value) {
                    self.install_result_storage(storage);
                }
            }
        }
    }

    // The saved entry can select a field or one indexed element of a
    // different field. The result may borrow either through the same owner.
    fn selected_entry(
        &self,
        id: HirId,
        collector: &Collector<'tcx>,
    ) -> Option<(HirId, Option<HirId>)> {
        let tcx = self.tcx;
        let entry = collector.arrays.get(&Place::Local(id))?;
        let (left, right) = match entry.initializers.as_slice() {
            [init] => fresh_buffers::alternatives(init)?,
            [first, second] => (*first, *second),
            _ => return None,
        };
        let projection = |e: &'tcx hir::Expr<'tcx>| {
            let E::AddrOf(_, Mutability::Mut, target) = hir_unwrap_casts(e).kind else {
                return None;
            };
            Some(target)
        };
        let (a, b) = (projection(left)?, projection(right)?);
        let (inline, indexed) = if matches!(a.kind, E::Field(..)) {
            (a, b)
        } else {
            (b, a)
        };
        let array = element_strings::element_array(indexed)?;
        let (owner, _) = field(inline)?;
        let (base, table) = field(array)?;
        let slot = hir_struct_field_slot(tcx, array)?;
        let end = tcx.hir_body_owned_by(id.owner.def_id).value.span.hi();
        if owner != base
            || !matches!(
                self.field_ptr_kind(slot),
                Some(PtrKind::OptBoxedSlice | PtrKind::BoxedSlice)
            )
            || self.effective_ptr_kind(owner) != Some(PtrKind::Ref(true))
            || !uninterrupted_borrow(tcx, array, end, &[])
            || !uninterrupted_borrow(tcx, inline, end, &[])
        {
            return None;
        }
        for &path in &entry.uses {
            let op = parent_expr(tcx, path)?;
            match op.kind {
                E::Assign(lhs, _, _) if lhs.hir_id == path => {}
                E::Unary(UnOp::Deref, _)
                    if matches!(parent_expr(tcx, op.hir_id)?.kind, E::Field(..)) => {}
                _ => return None,
            }
        }

        // If the inline entry is moved into the array on its first growth,
        // take its allocation with it. Require an immediate source reset.
        let mut moved = None;
        for path in path_uses(tcx, Res::Local(owner)) {
            let Some(value) = parent_expr(tcx, path).and_then(|p| parent_expr(tcx, p.hir_id))
            else {
                continue;
            };
            if !same_place(value, inline) || !matches!(self.expr_ctx(value), ExprCtx::Rvalue) {
                continue;
            }
            let Some(assign) = parent_expr(tcx, value.hir_id) else { continue };
            if let E::Assign(dst, rhs, _) = assign.kind
                && rhs.hir_id == value.hir_id
            {
                let target = element_strings::element_array(dst)?;
                let matches_array = field(target) == Some((owner, table))
                    || hir_unwrapped_local_id(target).is_some_and(|id| {
                        let hir::Node::LetStmt(stmt) = tcx.parent_hir_node(id) else {
                            return false;
                        };
                        stmt.init
                            .and_then(|init| reallocation(tcx, array, init))
                            .is_some_and(|call| {
                                self.resized_arrays.temporary_growth.contains(&call)
                            })
                    });
                if !matches_array {
                    return None;
                }
                let stmt = tcx.parent_hir_id(assign.hir_id);
                let hir::Node::Block(block) = tcx.parent_hir_node(stmt) else { return None };
                let idx = block.stmts.iter().position(|s| s.hir_id == stmt)?;
                let hir::StmtKind::Semi(reset) = block.stmts.get(idx + 1)?.kind else {
                    return None;
                };
                let E::Assign(place, _, _) = reset.kind else { return None };
                if !same_place(place, inline) || moved.replace(value.hir_id).is_some() {
                    return None;
                }
            }
        }
        Some((owner, moved))
    }

    fn fallback_array(
        &self,
        view: HirId,
        value: &hir::Expr<'tcx>,
        owner: HirId,
        heap: &hir::Expr<'tcx>,
    ) -> Option<String> {
        let tcx = self.tcx;
        if !mutable_array(tcx, value) {
            return None;
        }
        let E::MethodCall(_, base, _, _) = value.kind else { return None };
        let (parent, array) = field(base)?;
        if parent != owner {
            return None;
        }
        let condition = tcx.hir_parent_iter(value.hir_id).find_map(|(_, node)| {
            let hir::Node::Expr(e) = node else { return None };
            let E::If(cond, ..) = e.kind else { return None };
            Some(utils::hir::unwrap_drop_temps(cond))
        })?;
        let mut guarded = condition;
        if let E::Binary(ne, flag, zero) = condition.kind
            && ne.node == BinOpKind::Ne
            && utils::hir::eval_to_int(zero, tcx) == Some(0)
        {
            let flag = hir_unwrapped_local_id(flag)?;
            let hir::Node::LetStmt(stmt) = tcx.parent_hir_node(flag) else { return None };
            guarded = stmt.init?;
        }
        let E::Binary(and, check, null) = guarded.kind else { return None };
        let E::MethodCall(m, recv, [], _) = null.kind else { return None };
        let E::Binary(op, idx, literal) = check.kind else { return None };
        let E::Lit(lit) = literal.kind else { return None };
        let LitKind::Int(limit, _) = lit.node else {
            return None;
        };
        if and.node != BinOpKind::And
            || !op.node.is_comparison()
            || m.ident.as_str() != "is_null"
            || !(hir_unwrapped_local_id(recv) == Some(view) || same_place(heap, recv))
        {
            return None;
        }
        let index = utils::hir::local_id(idx)?;
        param_index_for_binding(tcx, index)?;
        if path_uses(tcx, Res::Local(index)).into_iter().any(|id| {
            matches!(
                parent_expr(tcx, id).map(|e| e.kind),
                Some(E::Assign(lhs, _, _) | E::AssignOp(_, lhs, _)) if lhs.hir_id == id
            )
        }) {
            return None;
        }
        let limit = limit.0;
        Some(format!(
            "if {} {} {limit} {{ &mut {}.{array} }} else {{ &mut [] }}",
            tcx.hir_name(index),
            op.node.as_str(),
            tcx.hir_name(owner)
        ))
    }

    // Require a single checked replacement and reject unrecognized
    // aliases. The only exceptional uses are the result projections.
    fn result_storage(
        &self,
        collector: &Collector<'tcx>,
        heap: &hir::Expr<'tcx>,
        refreshed: &hir::Expr<'tcx>,
    ) -> Option<Storage> {
        let tcx = self.tcx;
        let ty = tcx.typeck(heap.hir_id.owner).expr_ty(heap);
        if !matches!(ty.kind(), ty::RawPtr(t, Mutability::Mut) if *t == tcx.types.i8) {
            return None;
        }
        let (receiver, _) = field(heap)?;
        let mut moved = None;
        let owner = if self.effective_ptr_kind(receiver) == Some(PtrKind::Ref(true)) {
            receiver
        } else {
            let (parent, record) = self.selected_entry(receiver, collector)?;
            moved = record;
            parent
        };
        let slot = hir_struct_field_slot(tcx, heap)?;
        let storage = collector.arrays.get(&Place::Field(slot))?;
        if self.c_exposed_abi_fields.contains(&slot)
            || (self
                .analysis
                .struct_copy_result
                .must_preserve_copy(slot.struct_did)
                && moved.is_none())
            || self.c_exposed_thin_abi_fields.contains(&slot)
            || self.c_exposed_cursor_abi_fields.contains(&slot)
            || tcx.generics_of(slot.struct_did).count() != 0
            || storage.releases.is_empty()
            || !storage.resizes.is_empty()
            || !storage.uses.iter().all(|&id| {
                id == heap.hir_id || id == refreshed.hir_id || self.array_use(id, Some(storage))
            })
        {
            return None;
        }
        let assigned: Vec<_> = storage
            .initializers
            .iter()
            .filter(|e| !hir_is_null_like_ptr_arg(tcx, e))
            .collect();
        let [alloc] = assigned.as_slice() else { return None };
        let alloc = hir_unwrap_casts(alloc);
        growth::checked_allocation(tcx, alloc)?;
        let store = parent_expr(tcx, alloc.hir_id)?;
        let E::Assign(dest, _, _) = store.kind else { return None };
        if !same_place(dest, heap) {
            return None;
        }
        Some(Storage {
            receiver,
            owner,
            moved,
            slot,
            allocation: alloc.hir_id,
        })
    }

    fn install_result_storage(&mut self, storage: Storage) {
        let Storage {
            receiver,
            owner,
            moved,
            slot,
            allocation,
        } = storage;
        if receiver != owner {
            self.set_ownership_binding(
                receiver,
                PtrKind::Ref(true),
                DecisionReason::BorrowPromotedMut,
            );
            self.resized_arrays.record_moves.extend(moved);
        }

        self.resized_arrays
            .fields
            .insert(slot, PtrKind::OptBoxedSlice);
        self.fresh_buffers
            .allocations
            .insert(allocation, PtrKind::BoxedSlice);
    }

    fn result_buffer(
        &mut self,
        did: LocalDefId,
        collector: &Collector<'tcx>,
        exposed: &FxHashSet<String>,
    ) -> Option<()> {
        let tcx = self.tcx;
        let output = sole_return_value(tcx, did)?;
        let view = hir_unwrapped_local_id(output)?;
        let typeck = tcx.typeck(did);
        if !matches!(typeck.node_type(view).kind(), ty::RawPtr(t, Mutability::Mut) if *t == tcx.types.i8)
        {
            return None;
        }
        let views = collector.arrays.get(&Place::Local(view))?;
        let [init, middle @ .., refreshed] = views.initializers.as_slice() else { return None };
        let (heap, other) = match middle {
            [] => {
                let E::If(test, _, _) = init.kind else { return None };
                let (heap, other) = fresh_buffers::alternatives(init)?;
                if same_place(other, refreshed) && mutable_array(tcx, heap) {
                    (other, heap)
                } else {
                    if !same_place(heap, nonnull_test(test)?) {
                        return None;
                    }
                    (heap, other)
                }
            }
            [fallback] => (*init, *fallback),
            _ => return None,
        };
        if !same_place(heap, refreshed) {
            return None;
        }
        let storage = self.result_storage(collector, heap, refreshed)?;
        let (_, name) = field(heap)?;
        let Storage {
            receiver, owner, ..
        } = storage;
        let (_, source) = param_index_for_binding(tcx, owner)?;
        if !views.uses.iter().all(|&id| {
            id == output.hir_id
                || matches!(parent_expr(tcx, id).map(|e| e.kind), Some(E::Assign(lhs, _, _)) if lhs.hir_id == id)
                || self.buffer_use(id, PtrKind::Slice(true))
        }) {
            return None;
        }
        let holder = tcx.hir_name(receiver);
        let mut borrows = vec![source];
        let mut borrowed = None;
        let fallback = if mutable_array(tcx, other) {
            self.fallback_array(view, other, owner, heap)?
        } else if let Some(local) = hir_unwrapped_local_id(other) {
            if self.effective_ptr_kind(local) != Some(PtrKind::Slice(true)) {
                return None;
            }
            borrows.push(param_index_for_binding(tcx, local)?.1);
            tcx.hir_name(local).to_string()
        } else {
            let (base, field) = field(other)?;
            let key = hir_struct_field_slot(tcx, other)?;
            let scratch = collector.arrays.get(&Place::Field(key))?;
            if base != receiver
                || scratch.uses != [other.hir_id]
                || scratch.initializers.is_empty()
                || !scratch
                    .initializers
                    .iter()
                    .all(|init| hir_is_null_like_ptr_arg(tcx, init) || mutable_array(tcx, init))
            {
                return None;
            }
            borrowed = Some(key);
            format!("&mut *{holder}.{field}")
        };
        let mut returns = Vec::new();
        let mut bindings = Vec::new();
        if !matches!(self.sig_decs.data[&did].output_dec, Some(PtrKind::Slice(_))) {
            self.collect_buffer_callers(did, borrows, exposed, &mut returns, &mut bindings)?;
        }
        self.install_result_storage(storage);
        self.resized_arrays.delayed_views.insert(view);
        for (id, inputs, m) in returns {
            let sig = self.sig_decs.data.get_mut(&id).unwrap();
            let lifetime = sig
                .output_lifetime
                .unwrap_or_else(|| Symbol::intern("buffer"));
            for input in inputs {
                sig.input_lifetimes[input] = Some(lifetime);
            }
            sig.set_output_dec(Some(PtrKind::Slice(m)));
            sig.output_lifetime = Some(lifetime);
        }
        for id in bindings {
            self.set_ownership_binding(
                id,
                PtrKind::Slice(false),
                DecisionReason::ReturnBorrowLifetimePlan,
            );
        }
        if let Some(key) = borrowed {
            self.resized_arrays.fields.insert(key, PtrKind::Slice(true));
            self.lifetime_plans
                .structs
                .entry(key.struct_did)
                .or_default()
                .field_lifetimes
                .insert(key.field_index, Symbol::intern("scratch"));
        }
        self.set_ownership_binding(
            view,
            PtrKind::Slice(true),
            DecisionReason::ReturnBorrowLifetimePlan,
        );
        let reborrow = utils::expr!(
            "match {holder}.{name}.as_deref_mut() {{ Some(bytes) => bytes, None => {fallback} }}"
        );
        self.resized_arrays
            .refreshed_results
            .insert(output.hir_id, reborrow);
        Some(())
    }

    // Propagate the lifetime through private wrappers. Every possible
    // storage source must be forwarded from a borrowed parameter.
    fn collect_buffer_callers(
        &self,
        did: LocalDefId,
        inputs: Vec<usize>,
        exposed: &FxHashSet<String>,
        returns: &mut Vec<(LocalDefId, Vec<usize>, bool)>,
        bindings: &mut Vec<HirId>,
    ) -> Option<()> {
        let tcx = self.tcx;
        let sig = self.sig_decs.data.get(&did)?;
        let result = tcx
            .fn_sig(did)
            .instantiate_identity()
            .skip_binder()
            .output();
        let ty::RawPtr(t, m) = result.kind() else { return None };
        if *t != tcx.types.i8
            || sig.signature_locked
            || is_c_exposed_fn(tcx, did, exposed)
            || returns.iter().any(|(id, _, _)| *id == did)
            || !inputs.iter().all(|&i| {
                matches!(
                    sig.input_decs[i],
                    Some(PtrKind::Ref(true) | PtrKind::Slice(true))
                )
            })
        {
            return None;
        }
        returns.push((did, inputs.clone(), m.is_mut()));
        for id in path_uses(tcx, Res::Def(DefKind::Fn, did.to_def_id())) {
            let call = parent_expr(tcx, id)?;
            let E::Call(func, args) = call.kind else { return None };
            if func.hir_id != id {
                return None;
            }
            let caller = id.owner.def_id;
            if matches!(
                parent_expr(tcx, call.hir_id).map(|e| e.kind),
                Some(E::Ret(_))
            ) && self
                .sig_decs
                .data
                .get(&caller)
                .is_some_and(|s| matches!(s.output_dec, Some(PtrKind::Slice(_))))
            {
                continue;
            }
            if sole_return_value(tcx, caller)
                .is_some_and(|e| hir_unwrap_casts(e).hir_id == call.hir_id)
            {
                let next = inputs
                    .iter()
                    .map(|&i| {
                        Some(param_index_for_binding(tcx, hir_unwrapped_local_id(&args[i])?)?.1)
                    })
                    .collect::<Option<Vec<_>>>()?;
                self.collect_buffer_callers(caller, next, exposed, returns, bindings)?;
            } else if let hir::Node::LetStmt(stmt) = tcx.parent_hir_node(call.hir_id) {
                let id = stmt.pat.hir_id;
                if !path_uses(tcx, Res::Local(id))
                    .iter()
                    .all(|&path| self.string_argument(path))
                {
                    return None;
                }
                bindings.push(id);
            } else if !self.string_argument(call.hir_id) {
                return None;
            }
        }
        Some(())
    }

    fn string_argument(&self, id: HirId) -> bool {
        let Some(call) = parent_expr(self.tcx, id) else { return false };
        self.buffer_use(id, PtrKind::Slice(false))
            || ["error", "puts", "fputs"]
                .iter()
                .any(|name| hir_call_matches_foreign_name(self.tcx, call, name))
    }
}

impl TransformVisitor<'_, '_> {
    // When capacity and address use the same discriminator, read the
    // scalar first. The next statement would borrow an already lent owner.
    pub(in super::super) fn defer_result_views(&self, block: &mut Block) {
        if self.resized_arrays.delayed_views.is_empty() {
            return;
        }
        let init = |stmt: &Stmt| {
            let StmtKind::Let(local) = &stmt.kind else { return None };
            let binding = self.ast_to_hir.get_let_stmt(local.id, self.tcx)?;
            let value = binding.init?;
            let E::If(test, _, _) = value.kind else { return None };
            Some((binding.pat.hir_id, nonnull_test(test)?, value))
        };
        for i in 1..block.stmts.len() {
            if let Some((view, receiver, _)) = init(&block.stmts[i - 1])
                && self.resized_arrays.delayed_views.contains(&view)
                && let Some((id, other, value)) = init(&block.stmts[i])
                && same_place(receiver, other)
                && self.tcx.typeck(id.owner).node_type(id).is_integral()
                && let Some((a, b)) = fresh_buffers::alternatives(value)
                && [a, b]
                    .iter()
                    .all(|e| field(e).is_some() || hir_unwrapped_local_id(e).is_some())
            {
                block.stmts.swap(i - 1, i);
            }
        }
    }
}
