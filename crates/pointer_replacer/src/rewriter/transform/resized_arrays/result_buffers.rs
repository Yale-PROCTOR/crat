//! A resizable byte buffer can lend out either its own allocation or
//! caller-provided scratch space. Borrow for each write, then reborrow
//! the current storage on return. Lending the first view to the caller
//! would prevent replacing the allocation on the short-buffer path.
use hir::ExprKind as E;

use super::*;
use crate::rewriter::epoch_split::{pure_arm, unchanged};

mod inline;
mod owned_result;
mod paired_fields;
mod split_getter;

pub(super) use paired_fields::ResultStatement;
pub(super) use split_getter::SplitGetter;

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

struct FallbackGuard<'tcx> {
    check: &'tcx hir::Expr<'tcx>,
    recv: &'tcx hir::Expr<'tcx>,
    flag: Option<HirId>,
}

fn fallback_guard<'tcx>(
    tcx: TyCtxt<'tcx>,
    condition: &hir::Expr<'tcx>,
) -> Option<FallbackGuard<'tcx>> {
    let condition = utils::hir::unwrap_drop_temps(condition);
    let mut guarded = condition;
    let mut flag = None;
    if let E::Binary(ne, value, zero) = condition.kind
        && ne.node == BinOpKind::Ne
        && utils::hir::eval_to_int(zero, tcx) == Some(0)
    {
        let binding = hir_unwrapped_local_id(value)?;
        if !unchanged(tcx, binding) {
            return None;
        }
        let hir::Node::LetStmt(stmt) = tcx.parent_hir_node(binding) else { return None };
        guarded = stmt.init?;
        flag = Some(binding);
    }
    let E::Binary(and, check, null) = guarded.kind else { return None };
    let E::MethodCall(m, recv, [], _) = null.kind else { return None };
    if and.node != BinOpKind::And || m.ident.as_str() != "is_null" {
        return None;
    }
    Some(FallbackGuard { check, recv, flag })
}

// Only a direct then-arm value or assignment establishes the positive guard.
fn then_condition(tcx: TyCtxt<'_>, value: HirId) -> Option<&hir::Expr<'_>> {
    let mut node = tcx.parent_hir_node(value);
    if let hir::Node::Expr(assign) = node
        && let E::Assign(_, rhs, _) = assign.kind
        && rhs.hir_id == value
    {
        node = tcx.parent_hir_node(assign.hir_id);
        if let hir::Node::Stmt(stmt) = node {
            node = tcx.parent_hir_node(stmt.hir_id);
        }
    }
    let hir::Node::Block(block) = node else { return None };
    let wrapper = parent_expr(tcx, block.hir_id)?;
    let E::If(cond, yes, _) = parent_expr(tcx, wrapper.hir_id)?.kind else { return None };
    (yes.hir_id == wrapper.hir_id).then_some(cond)
}

struct Storage {
    receiver: HirId,
    owner: HirId,
    moved: Option<HirId>,
    getter: Option<SplitGetter>,
    slot: StructFieldSlot,
    allocation: HirId,
}

impl<'tcx> TransformVisitor<'_, 'tcx> {
    // A cleanup loop can walk either the allocated rows or the single
    // inline row. Taking each row's allocation needs an exclusive view
    // even when the source only passes the field's pointer value to free.
    pub(super) fn cleanup_slice(&self, id: HirId) -> Option<HirId> {
        let tcx = self.tcx;
        let selection = fresh_buffers::conditional_parent(tcx, id)?;
        let hir::Node::LetStmt(local) = tcx.parent_hir_node(selection) else { return None };
        let hir::PatKind::Binding(_, view, _, _) = local.pat.kind else { return None };
        let init = local.init?;
        let E::If(cond, ..) = init.kind else { return None };
        let (rows, fallback) = fresh_buffers::alternatives(init)?;
        let E::AddrOf(_, Mutability::Mut, inline) = hir_unwrap_casts(fallback).kind else {
            return None;
        };
        let (owner, _) = field(rows)?;
        let types = tcx.typeck(id.owner);
        if rows.hir_id != id
            || !same_place(rows, nonnull_test(cond)?)
            || field(inline)?.0 != owner
            || !matches!(types.expr_ty(rows).kind(), ty::RawPtr(elem, Mutability::Mut) if *elem == types.expr_ty(inline))
            || self.effective_ptr_kind(owner)? != PtrKind::Ref(true)
            || byte_slice_arrays::captured(tcx, view)
        {
            return None;
        }

        let mut end = init.span.hi();
        for path in path_uses(tcx, Res::Local(view)) {
            let call = tcx.hir_parent_iter(path).find_map(|(_, node)| match node {
                hir::Node::Expr(e) if matches!(e.kind, E::Call(..)) => Some(e),
                _ => None,
            })?;
            let E::Call(_, [arg]) = call.kind else { return None };
            let E::Field(entry, _) = hir_unwrap_casts(arg).kind else { return None };
            if element_strings::element_array(entry)?.hir_id != path
                || !hir_call_matches_foreign_name(tcx, call, "free")
            {
                return None;
            }
            // A borrow used in a loop has to survive the back edge.
            for (_, node) in tcx.hir_parent_iter(path) {
                if let hir::Node::Expr(e) = node
                    && matches!(e.kind, E::Loop(..))
                    && !e.span.contains(local.span)
                {
                    end = end.max(e.span.hi());
                }
            }
            end = end.max(call.span.hi());
        }
        (end > init.span.hi()
            && uninterrupted_borrow(tcx, rows, end, &[])
            && uninterrupted_borrow(tcx, inline, end, &[]))
        .then_some(view)
    }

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
                } else if let Some(storage) = self.result_storage(collector, value, value, None) {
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
        scratch: Option<(&hir::Expr<'tcx>, &FxHashSet<String>)>,
    ) -> Option<(HirId, Option<HirId>, Option<SplitGetter>)> {
        let tcx = self.tcx;
        let entry = collector.arrays.get(&Place::Local(id))?;
        let mut getter = None;
        let (left, right) = match entry.initializers.as_slice() {
            [call] if matches!(call.kind, E::Call(..)) => {
                let did = hir_called_local_fn(tcx, call)?;
                let values = return_values(tcx, did)?;
                let [left, right] = values.as_slice() else { return None };
                getter = Some((*call, did));
                (*left, *right)
            }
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
        let (owner, first) = field(inline)?;
        let (base, table) = field(array)?;
        let slot = hir_struct_field_slot(tcx, array)?;
        let end = tcx.hir_body_owned_by(owner.owner.def_id).value.span.hi();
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

        if let Some((call, did)) = getter {
            let (other, exposed) = scratch?;
            let (caller, plan) =
                self.split_getter(did, call, owner, id, [first, table], other, exposed)?;
            return Some((caller, None, Some(plan)));
        }

        // If the inline entry is moved into the array on its first growth,
        // take its allocation with it only when the old copy is dead.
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
                inline::transferred(self, inline.hir_id, assign, array)?;
                if moved.replace(value.hir_id).is_some() {
                    return None;
                }
            }
        }
        Some((owner, moved, None))
    }

    fn fallback_array(
        &self,
        view: HirId,
        value: &hir::Expr<'tcx>,
        owner: HirId,
        heap: &hir::Expr<'tcx>,
        getter: Option<&SplitGetter>,
    ) -> Option<String> {
        let tcx = self.tcx;
        // The heap can be tested by the outer selection itself, or by
        // an additional guard on a previously saved view.
        let (value, check) = if let E::If(cond, yes, Some(no)) = value.kind {
            if !hir_is_null_like_ptr_arg(tcx, pure_arm(no)?) {
                return None;
            }
            (pure_arm(yes)?, utils::hir::unwrap_drop_temps(cond))
        } else {
            let FallbackGuard { check, recv, .. } =
                fallback_guard(tcx, then_condition(tcx, value.hir_id)?)?;
            if !(hir_unwrapped_local_id(recv) == Some(view) || same_place(heap, recv)) {
                return None;
            }
            (value, check)
        };
        if !mutable_array(tcx, value) {
            return None;
        }
        let E::MethodCall(_, base, _, _) = value.kind else { return None };
        let (parent, array) = field(base)?;
        if parent != owner {
            return None;
        }
        let E::Binary(op, idx, literal) = check.kind else { return None };
        let E::Lit(lit) = literal.kind else { return None };
        let LitKind::Int(limit, _) = lit.node else {
            return None;
        };
        if !op.node.is_comparison() {
            return None;
        }
        let index = utils::hir::local_id(idx)?;
        param_index_for_binding(tcx, index)?;
        if !unchanged(tcx, index) {
            return None;
        }
        let limit = limit.0;
        let storage = if let Some(getter) = getter {
            format!("*{}", getter.name)
        } else {
            format!("{}.{array}", tcx.hir_name(owner))
        };
        Some(format!(
            "if {} {} {limit} {{ &mut {storage} }} else {{ &mut [] }}",
            tcx.hir_name(index),
            op.node.as_str(),
        ))
    }

    // Require a single checked replacement and reject unrecognized
    // aliases. The only exceptional uses are the result projections.
    fn result_storage(
        &self,
        collector: &Collector<'tcx>,
        heap: &hir::Expr<'tcx>,
        refreshed: &hir::Expr<'tcx>,
        scratch: Option<(&hir::Expr<'tcx>, &FxHashSet<String>)>,
    ) -> Option<Storage> {
        let tcx = self.tcx;
        let ty = tcx.typeck(heap.hir_id.owner).expr_ty(heap);
        if !matches!(ty.kind(), ty::RawPtr(t, Mutability::Mut) if *t == tcx.types.i8) {
            return None;
        }
        let (receiver, _) = field(heap)?;
        let (owner, moved, getter) = if self.effective_ptr_kind(receiver)
            == Some(PtrKind::Ref(true))
            && (scratch.is_none() || param_index_for_binding(tcx, receiver).is_some())
        {
            (receiver, None, None)
        } else {
            self.selected_entry(receiver, collector, scratch)?
        };
        let slot = hir_struct_field_slot(tcx, heap)?;
        let storage = collector.arrays.get(&Place::Field(slot))?;
        if !self.result_field_supported(slot, storage, moved, |id| {
            id == heap.hir_id || id == refreshed.hir_id
        }) {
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
            getter,
            slot,
            allocation: alloc.hir_id,
        })
    }

    fn install_result_storage(&mut self, storage: Storage) {
        let Storage {
            receiver,
            owner,
            moved,
            getter,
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
            self.resized_arrays.split_getters.extend(getter);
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
                let E::If(test, left, Some(right)) = init.kind else { return None };
                let heap = pure_arm(left)?;
                let other = match right.kind {
                    E::If(..) => right,
                    _ => pure_arm(right)?,
                };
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
        if !views.uses.iter().all(|&id| {
            id == output.hir_id
                || matches!(parent_expr(tcx, id).map(|e| e.kind), Some(E::Assign(lhs, _, _)) if lhs.hir_id == id)
                || self.buffer_use(id, PtrKind::Slice(true))
        }) {
            return None;
        }
        if let Some(alias) = hir_direct_raw_deref_local_id(heap) {
            return self.paired_result_fields(collector, exposed, output, alias, other, refreshed);
        }
        let storage = self.result_storage(collector, heap, refreshed, Some((other, exposed)))?;
        let (_, name) = field(heap)?;
        let Storage {
            receiver, owner, ..
        } = storage;
        let (_, source) = param_index_for_binding(tcx, owner)?;
        let holder = tcx.hir_name(receiver);
        let mut borrows = vec![source];
        let mut borrowed = None;
        let fallback = if mutable_array(tcx, other)
            || (middle.is_empty() && matches!(other.kind, E::If(..)))
        {
            self.fallback_array(view, other, owner, heap, storage.getter.as_ref())?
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
        self.install_result_view(
            output,
            borrows,
            exposed,
            &format!("{holder}.{name}"),
            &fallback,
        )?;
        self.install_result_storage(storage);
        self.resized_arrays.delayed_views.insert(view);
        if let Some(key) = borrowed {
            self.resized_arrays.fields.insert(key, PtrKind::Slice(true));
            self.lifetime_plans
                .structs
                .entry(key.struct_did)
                .or_default()
                .field_lifetimes
                .insert(key.field_index, Symbol::intern("scratch"));
        }
        Some(())
    }

    fn install_result_view(
        &mut self,
        output: &hir::Expr<'tcx>,
        borrows: Vec<usize>,
        exposed: &FxHashSet<String>,
        target: &str,
        fallback: &str,
    ) -> Option<()> {
        let view = hir_unwrapped_local_id(output)?;
        let did = view.owner.def_id;
        let mut returns = Vec::new();
        let mut bindings = Vec::new();
        if !matches!(self.sig_decs.data[&did].output_dec, Some(PtrKind::Slice(_))) {
            self.collect_buffer_callers(did, borrows, exposed, &mut returns, &mut bindings)?;
        }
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
        self.set_ownership_binding(
            view,
            PtrKind::Slice(true),
            DecisionReason::ReturnBorrowLifetimePlan,
        );
        let reborrow = utils::expr!(
            "match {target}.as_deref_mut() {{ Some(bytes) => bytes, None => {fallback} }}"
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
            // A constructor can discard the view and return its owner.
            // In a statement the borrow ends before that move.
            if let hir::Node::Stmt(stmt) = tcx.parent_hir_node(call.hir_id)
                && matches!(stmt.kind, hir::StmtKind::Semi(_))
            {
                continue;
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
