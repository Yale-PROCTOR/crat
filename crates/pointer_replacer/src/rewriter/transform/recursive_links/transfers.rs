//! Iterative chains alternate between moving a root, replacing its slot
//! with the successor and attaching the detached record to a different root.
use hir::ExprKind as E;

use super::*;

#[derive(Default)]
struct Transfers {
    moves: FxHashSet<HirId>,
    reads: FxHashMap<HirId, Symbol>,
    allocated: FxHashSet<HirId>,
    handled: FxHashSet<HirId>,
    last_uses: FxHashMap<LocalDefId, FxHashSet<(HirId, rustc_span::Span)>>,
}

fn statement<'tcx>(tcx: TyCtxt<'tcx>, id: HirId) -> Option<(&'tcx [hir::Stmt<'tcx>], usize)> {
    let (stmt, _) = tcx
        .hir_parent_iter(id)
        .find(|(_, node)| matches!(node, hir::Node::Stmt(_)))?;
    let hir::Node::Block(block) = tcx.parent_hir_node(stmt) else { return None };
    Some((
        block.stmts,
        block.stmts.iter().position(|s| s.hir_id == stmt)?,
    ))
}

fn assignment<'tcx>(
    stmt: &'tcx hir::Stmt<'tcx>,
) -> Option<(&'tcx hir::Expr<'tcx>, &'tcx hir::Expr<'tcx>)> {
    let hir::StmtKind::Semi(e) = stmt.kind else { return None };
    let E::Assign(dst, src, _) = e.kind else { return None };
    Some((dst, src))
}

impl Transfers {
    // Between a transfer and an explicit clear, C may still read a scalar
    // from the old pointer. Read it from the new owner instead.
    fn forward_reads<'tcx>(
        &mut self,
        tcx: TyCtxt<'tcx>,
        uses: &Uses<'tcx>,
        id: HirId,
        src: HirId,
    ) -> Option<()> {
        let (stmts, pos) = statement(tcx, src)?;
        let (dest, rhs) = assignment(&stmts[pos])?;
        let new = hir_unwrapped_local_id(dest)?;
        if hir_unwrap_casts(rhs).hir_id != src || new == id {
            return None;
        }
        for stmt in &stmts[pos + 1..] {
            let (lhs, rhs) = assignment(stmt)?;
            if hir_unwrapped_local_id(lhs) == Some(id) {
                return hir_is_null_like_ptr_arg(tcx, rhs).then_some(());
            }
            let local = hir_unwrapped_local_id(lhs)?;
            if local == new
                || hir_local_ids_in_expr(rhs).contains(&new)
                || !ty_is_wrapper_scalar_dag_ty(tcx.typeck(local.owner).expr_ty(lhs))
            {
                return None;
            }
            for &path in uses.paths.get(&id)? {
                if !tcx
                    .hir_parent_iter(path)
                    .any(|(node, _)| node == rhs.hir_id)
                {
                    continue;
                }
                let field = parent_expr(tcx, parent_expr(tcx, path)?.hir_id)?;
                if hir_top_level_field_projection_use(field)?.0 != id
                    || !ty_is_wrapper_scalar_dag_ty(tcx.typeck(id.owner).expr_ty(field))
                {
                    return None;
                }
                self.reads.insert(path, tcx.hir_name(new));
            }
        }
        None
    }

    fn source<'tcx>(
        &mut self,
        tcx: TyCtxt<'tcx>,
        uses: &Uses<'tcx>,
        ty: ty::Ty<'tcx>,
        expr: &'tcx hir::Expr<'tcx>,
    ) -> Option<()> {
        if hir_is_null_like_ptr_arg(tcx, expr) {
            return Some(());
        }
        if let Some((a, b)) = fresh_buffers::alternatives(expr) {
            self.source(tcx, uses, ty, a)?;
            return self.source(tcx, uses, ty, b);
        }
        let value = hir_unwrap_casts(expr);
        let types = tcx.typeck(value.hir_id.owner);
        if hir_supports_scalar_box_allocator_root(tcx, ty.builtin_deref(true)?, value) {
            self.allocated.insert(value.hir_id);
            return Some(());
        }
        if types.expr_ty(value) != ty {
            return None;
        }
        if let Some(did) = hir_called_local_fn(tcx, value) {
            if let E::Call(_, [size]) = value.kind
                && utils::hir::forwarding_allocator(tcx, did)
                && hir_size_of_call_matches_expected(tcx, size, ty.builtin_deref(true)?)
            {
                self.allocated.insert(value.hir_id);
                return Some(());
            }
            self.handled.insert(value.hir_id);
            return (tcx.fn_sig(did).skip_binder().skip_binder().output() == ty).then_some(());
        }
        if let Some(id) = hir_unwrapped_local_id(value) {
            let moves = self
                .last_uses
                .entry(id.owner.def_id)
                .or_insert_with(|| fresh_buffers::buffer_moves(tcx, id.owner.def_id));
            if !moves.contains(&(id, value.span)) && !moves.contains(&(id, expr.span)) {
                self.forward_reads(tcx, uses, id, value.hir_id)?;
            }
        } else {
            // take() clears the slot early. Require an immediate write
            // to that exact place with no intervening read of its owner.
            let (stmts, pos) = statement(tcx, value.hir_id)?;
            let (next, replacement) = assignment(stmts.get(pos + 1)?)?;
            let root = hir_projection_root_local_id(value)?;
            if !resized_arrays::same_place(next, value)
                || hir_local_ids_in_expr(replacement).contains(&root)
                || !matches!(value.kind, E::Field(..) | E::Unary(UnOp::Deref, _))
            {
                return None;
            }
        }
        self.moves.insert(value.hir_id);
        Some(())
    }
}

impl<'tcx> TransformVisitor<'_, 'tcx> {
    pub(super) fn try_link_transfers(
        &mut self,
        uses: &Uses<'tcx>,
        link: StructFieldSlot,
        exposed: &FxHashSet<String>,
    ) -> Option<()> {
        let tcx = self.tcx;
        // Require both attaching a chain and removing the first node.
        let is_link = |e: &hir::Expr<'_>| hir_struct_field_slot(tcx, e) == Some(link);
        if !uses
            .stores
            .iter()
            .any(|(lhs, rhs)| is_link(lhs) && matches!(rhs.kind, E::Field(..)))
            || !uses.stores.iter().any(|(_, rhs)| is_link(rhs))
        {
            return None;
        }
        let record = tcx.type_of(link.struct_did).instantiate_identity();
        let ty = ty::Ty::new_mut_ptr(tcx, record);
        let fields: FxHashSet<_> = local_struct_fields(tcx)
            .into_iter()
            .filter(|f| {
                let object = tcx.type_of(f.struct_did).skip_binder();
                let ty::Adt(adt, args) = object.kind() else { return false };
                adt.non_enum_variant().fields[FieldIdx::from_usize(f.field_index)].ty(tcx, args)
                    == ty
            })
            .collect();
        if fields.len() < 2
            || fields.iter().any(|f| {
                self.c_exposed_abi_fields.contains(f)
                    || self.c_exposed_thin_abi_fields.contains(f)
                    || self.field_is_array_like(*f)
            })
        {
            return None;
        }
        let mut plan = Transfers::default();
        let mut bindings = FxHashSet::default();
        let mut slots = FxHashSet::default();
        let mut addressed = FxHashSet::default();
        let mut results = FxHashSet::default();
        let mut values = Vec::new();
        for (&id, paths) in &uses.paths {
            let local = tcx.typeck(id.owner).node_type(id);
            if local == ty {
                bindings.insert(id);
                values.extend(paths.iter().copied());
                if let Some(init) = uses.initializers.get(&id) {
                    plan.source(tcx, uses, ty, init)?;
                } else if let Some((did, index)) = param_index_for_binding(tcx, id) {
                    for call in self.private_calls(did, exposed)? {
                        let E::Call(_, args) = call.kind else { unreachable!() };
                        plan.source(tcx, uses, ty, args.get(index)?)?;
                    }
                }
            } else if matches!(local.kind(), ty::RawPtr(t, Mutability::Mut) if *t == ty) {
                let (_, index) = param_index_for_binding(tcx, id)?;
                for args in self.slot_callers(id, index, exposed)? {
                    let E::AddrOf(_, Mutability::Mut, place) = args[index].kind else {
                        return None;
                    };
                    addressed.insert(hir_struct_field_slot(tcx, place)?);
                    plan.handled.insert(place.hir_id);
                }
                slots.insert(id);
                for &path in paths {
                    let place = parent_expr(tcx, path)?;
                    if hir_direct_raw_deref_local_id(place)? != id {
                        return None;
                    }
                    values.push(place.hir_id);
                }
            }
        }
        // A field borrowed by a checked slot helper is marked opaque
        // because its address is taken. Every other address use still
        // has to pass the value-use check below.
        if !addressed.is_subset(&fields)
            || fields
                .difference(&addressed)
                .any(|f| self.analysis.opaque_pointer_accesses.fields.contains(f))
        {
            return None;
        }
        for &e in &uses.fields {
            if tcx.typeck(e.hir_id.owner).expr_ty(e) == ty {
                if !fields.contains(&hir_struct_field_slot(tcx, e)?) {
                    return None;
                }
                values.push(e.hir_id);
            }
        }
        for &(lhs, rhs) in &uses.stores {
            if tcx.typeck(lhs.hir_id.owner).expr_ty(lhs) != ty {
                continue;
            }
            plan.handled.insert(lhs.hir_id);
            plan.source(tcx, uses, ty, rhs)?;
        }
        for &value in &uses.returns {
            let did = value.hir_id.owner.def_id;
            if tcx.fn_sig(did).skip_binder().skip_binder().output() == ty {
                if results.insert(did) {
                    values.extend(self.private_calls(did, exposed)?.iter().map(|e| e.hir_id));
                }
                plan.source(tcx, uses, ty, value)?;
            }
        }
        if plan.allocated.is_empty() {
            return None;
        }
        for value in values {
            if plan.moves.contains(&value) || plan.handled.contains(&value) {
                continue;
            }
            let mut parent = parent_expr(tcx, value)?;
            match parent.kind {
                E::Unary(UnOp::Deref, _)
                    if matches!(parent_expr(tcx, parent.hir_id)?.kind, E::Field(..)) =>
                {
                    continue;
                }
                E::MethodCall(m, _, [], _) if m.ident.as_str() == "is_null" => continue,
                _ => {}
            }
            while matches!(parent.kind, E::Cast(..)) {
                parent = parent_expr(tcx, parent.hir_id)?;
            }
            if !hir_call_matches_foreign_name(tcx, parent, "free")
                || !matches!(tcx.hir_expect_expr(value).kind, E::Path(..) | E::Call(..))
            {
                return None;
            }
        }
        for id in bindings {
            if let Some((did, index)) = param_index_for_binding(tcx, id) {
                self.sig_decs
                    .data
                    .get_mut(&did)
                    .unwrap()
                    .set_input_dec(index, Some(PtrKind::OptBox));
            }
            self.raw_bridge_bindings.remove(&id);
            self.set_ownership_binding(id, PtrKind::OptBox, DecisionReason::RecursiveLink);
        }
        for did in results {
            self.fresh_buffers.outputs.insert(did);
            self.sig_decs
                .data
                .get_mut(&did)
                .unwrap()
                .set_output_dec(Some(PtrKind::OptBox));
        }
        for id in slots {
            self.output_arrays.parameters.insert(id, PtrKind::OptBox);
            for &path in &uses.paths[&id] {
                self.nested_borrows
                    .stores
                    .insert(tcx.parent_hir_id(path), PtrKind::OptBox);
            }
        }
        for id in plan.allocated {
            self.fresh_buffers.allocations.insert(id, PtrKind::OptBox);
        }
        self.recursive_links.fields.extend(fields);
        self.recursive_links.moves.extend(plan.moves);
        self.recursive_links.forwarded.extend(plan.reads);
        Some(())
    }
}
