//! Recover ownership through recursive updates and transfers between subtree roots.

use super::*;

#[derive(Default)]
pub(super) struct RecursiveLinks {
    pub(super) fields: FxHashSet<StructFieldSlot>,
    pub(super) moves: FxHashSet<HirId>,
    pub(super) snapshots: FxHashMap<HirId, Symbol>,
}

#[derive(Default)]
struct Uses<'tcx> {
    stores: Vec<(&'tcx hir::Expr<'tcx>, &'tcx hir::Expr<'tcx>)>,
    calls: Vec<&'tcx hir::Expr<'tcx>>,
    initializers: FxHashMap<HirId, &'tcx hir::Expr<'tcx>>,
    returns: Vec<&'tcx hir::Expr<'tcx>>,
    paths: FxHashMap<HirId, Vec<HirId>>,
}

impl<'tcx> Visitor<'tcx> for Uses<'tcx> {
    fn visit_stmt(&mut self, stmt: &'tcx hir::Stmt<'tcx>) {
        if let hir::StmtKind::Let(local) = stmt.kind
            && let hir::PatKind::Binding(_, id, _, _) = local.pat.kind
            && let Some(init) = local.init
        {
            self.initializers.insert(id, init);
        }
        intravisit::walk_stmt(self, stmt);
    }

    fn visit_expr(&mut self, expr: &'tcx hir::Expr<'tcx>) {
        match expr.kind {
            hir::ExprKind::Assign(lhs, rhs, _) => self.stores.push((lhs, rhs)),
            hir::ExprKind::Call(..) => self.calls.push(expr),
            hir::ExprKind::Ret(Some(value)) => self.returns.push(value),
            hir::ExprKind::Path(hir::QPath::Resolved(_, path)) => {
                if let Res::Local(id) = path.res {
                    self.paths.entry(id).or_default().push(expr.hir_id);
                }
            }
            _ => {}
        }
        intravisit::walk_expr(self, expr);
    }
}

fn link_base(expr: &hir::Expr<'_>) -> Option<HirId> {
    let hir::ExprKind::Field(base, _) = expr.kind else { return None };
    hir_direct_raw_deref_local_id(base)
}

impl<'tcx> TransformVisitor<'_, 'tcx> {
    // Copy a scalar out of a short-lived search result before its backing
    // subtree is mutated. Require an immediate read to avoid unwrapping a
    // nullable result whose uses are all conditional.
    fn snapshot_field(&self, uses: &Uses<'tcx>, local: HirId) -> Option<Symbol> {
        let (stmt, _) = self
            .tcx
            .hir_parent_iter(local)
            .find(|(_, node)| matches!(node, hir::Node::Stmt(_)))?;
        let hir::Node::Block(block) = self.tcx.parent_hir_node(stmt) else { return None };
        let index = block.stmts.iter().position(|s| s.hir_id == stmt)?;
        let hir::StmtKind::Semi(next) = block.stmts.get(index + 1)?.kind else { return None };
        let hir::ExprKind::Assign(_, rhs, _) = next.kind else { return None };
        let (root, field) = hir_top_level_field_projection_use(rhs)?;
        if root != local || !ty_is_wrapper_scalar_dag_ty(self.tcx.typeck(local.owner).expr_ty(rhs))
        {
            return None;
        }
        for &path in uses.paths.get(&local)? {
            let hir::Node::Expr(base) = self.tcx.parent_hir_node(path) else { return None };
            let hir::Node::Expr(read) = self.tcx.parent_hir_node(base.hir_id) else { return None };
            if hir_top_level_field_projection_use(read)? != (local, field)
                || !matches!(self.expr_ctx(read), ExprCtx::Rvalue)
            {
                return None;
            }
        }
        Some(field)
    }

    pub(super) fn infer_recursive_links(&mut self, program: &RustProgram<'tcx>) {
        let tcx = self.tcx;
        let mut candidates = FxHashMap::<_, FxHashSet<_>>::default();
        for field in local_struct_fields(tcx) {
            let ty = tcx.type_of(field.struct_did).skip_binder();
            let ty::Adt(adt, args) = ty.kind() else { continue };
            let member = &adt.non_enum_variant().fields[FieldIdx::from_usize(field.field_index)];
            if matches!(member.ty(tcx, args).kind(), ty::RawPtr(inner, Mutability::Mut) if *inner == ty)
            {
                candidates
                    .entry(field.struct_did)
                    .or_default()
                    .insert(field);
            }
        }
        if candidates.is_empty() {
            return;
        }

        let mut uses = Uses::default();
        for &did in &program.functions {
            let body = tcx.hir_body_owned_by(did);
            uses.visit_body(body);
            if let hir::ExprKind::Block(block, _) = body.value.kind
                && let Some(tail) = block.expr
            {
                uses.returns.push(tail);
            }
        }
        for fields in candidates.into_values() {
            self.try_recursive_links(&uses, &fields);
        }
    }

    fn try_recursive_links(
        &mut self,
        uses: &Uses<'tcx>,
        fields: &FxHashSet<StructFieldSlot>,
    ) -> Option<()> {
        let tcx = self.tcx;
        if fields.iter().any(|f| {
            self.c_exposed_abi_fields.contains(f)
                || self.c_exposed_thin_abi_fields.contains(f)
                || self.analysis.opaque_pointer_accesses.fields.contains(f)
                || self.field_is_array_like(*f)
        }) {
            return None;
        }
        let link = |e: &hir::Expr<'_>| hir_struct_field_slot(tcx, e).filter(|f| fields.contains(f));
        let mut updates = FxHashMap::default();
        let mut written = FxHashSet::default();
        let mut bindings = FxHashMap::default();
        let mut moves = FxHashSet::default();
        // A helper can detach and reconnect subtrees without recursing.
        // Check these first so that calls are independent of definition order.
        let mut relinks = FxHashSet::default();
        for &(lhs, rhs) in &uses.stores {
            let did = lhs.hir_id.owner.def_id;
            if link(lhs).is_some() && hir_unwrapped_local_id(rhs).is_some() && relinks.insert(did) {
                self.collect_relinking(uses, fields, did, &mut moves, &mut bindings)?;
                updates.insert(did, 0);
            }
        }
        // Each recursive update or relinking call replaces its own input slot.
        for &(lhs, rhs) in &uses.stores {
            let Some(field) = link(lhs) else { continue };
            if hir_is_null_like_ptr_arg(tcx, rhs) || moves.contains(&rhs.hir_id) {
                continue;
            }
            let base = link_base(lhs)?;
            let (did, index) = param_index_for_binding(tcx, base)?;
            let hir::ExprKind::Call(_, args) = rhs.kind else { return None };
            let callee = hir_called_local_fn(tcx, rhs)?;
            let input = if callee == did {
                written.insert(field);
                args.get(index)?
            } else if relinks.contains(&callee) {
                args.first()?
            } else {
                return None;
            };
            if link(input) != Some(field)
                || link_base(input) != Some(base)
                || self.sig_decs.data.get(&did)?.signature_locked
                || updates
                    .insert(did, index)
                    .is_some_and(|previous| previous != index)
            {
                return None;
            }
            moves.insert(input.hir_id);
            bindings.insert(base, PtrKind::OptBox);
        }
        if written != *fields {
            return None;
        }

        // The recursive cycle must have a source of fresh ownership. A removed
        // node can also return a child detached into a local before free.
        let mut has_allocation = false;
        for &ret in &uses.returns {
            let did = ret.hir_id.owner.def_id;
            let Some(&index) = updates.get(&did) else { continue };
            if relinks.contains(&did) {
                continue;
            }
            let owner = callee_input_param_binding(tcx, did, index)?;
            if let Some(local) = hir_unwrapped_local_id(ret) {
                if local != owner {
                    let init = uses.initializers.get(&local)?;
                    link(init)?;
                    if link_base(init)? != owner {
                        return None;
                    }
                    moves.insert(init.hir_id);
                    bindings.insert(local, PtrKind::OptBox);
                }
            } else if let hir::ExprKind::Call(_, [arg]) = ret.kind
                && hir_called_local_fn(tcx, ret).is_some_and(|callee| relinks.contains(&callee))
                && hir_unwrapped_local_id(arg) == Some(owner)
            {
                moves.insert(arg.hir_id);
            } else if matches!(
                self.forced_local_callee_output_kind(ret),
                Some(PtrKind::Box | PtrKind::OptBox)
            ) {
                has_allocation = true;
            } else if !hir_is_null_like_ptr_arg(tcx, ret) {
                return None;
            }
        }
        if !has_allocation {
            return None;
        }

        self.collect_node_moves(uses, fields, &updates, &mut moves, &mut bindings)?;
        self.collect_root_updates(uses, &updates, &moves, &mut bindings)?;

        let mut readers = FxHashMap::default();
        for &(lhs, rhs) in &uses.stores {
            let Some(local) = hir_unwrapped_local_id(lhs) else { continue };
            if link(rhs).is_some() && link_base(rhs) == Some(local) {
                // A cursor descending through links borrows the tree.
                let (did, index) = param_index_for_binding(tcx, local)?;
                if updates.contains_key(&did) || self.sig_decs.data.get(&did)?.signature_locked {
                    return None;
                }
                let sig = tcx.fn_sig(did).skip_binder().skip_binder();
                if sig.output() != sig.inputs()[index] {
                    continue;
                }
                if readers.insert(did, index).is_some_and(|prev| prev != index) {
                    return None;
                }
            }
        }
        for (&did, &index) in &readers {
            let cursor = callee_input_param_binding(tcx, did, index)?;
            if uses.stores.iter().any(|(lhs, _)| {
                hir_projection_root_local_id(lhs) == Some(cursor)
                    && hir_unwrapped_local_id(lhs) != Some(cursor)
            }) || uses.returns.iter().any(|ret| {
                ret.hir_id.owner.def_id == did
                    && hir_unwrapped_local_id(ret) != Some(cursor)
                    && !hir_is_null_like_ptr_arg(tcx, ret)
            }) {
                return None;
            }
            bindings.insert(cursor, PtrKind::OptRef(false));
        }
        for (&local, &init) in &uses.initializers {
            if hir_called_local_fn(tcx, init).is_some_and(|did| readers.contains_key(&did)) {
                bindings.insert(local, PtrKind::OptRef(false));
                if updates.contains_key(&local.owner.def_id)
                    && let Some(field) = self.snapshot_field(uses, local)
                {
                    self.recursive_links.snapshots.insert(local, field);
                }
            }
        }
        self.recursive_links.fields.extend(fields);
        self.recursive_links.moves.extend(moves);
        self.apply_link_decisions(updates, readers, bindings);
        Some(())
    }

    // Follow straight-line transfers in a helper taking and returning a root.
    // A detached child becomes an independent root and leaves a vacant slot.
    // Each attachment consumes one such root and fills exactly one vacancy.
    fn collect_relinking(
        &self,
        uses: &Uses<'tcx>,
        fields: &FxHashSet<StructFieldSlot>,
        did: LocalDefId,
        moves: &mut FxHashSet<HirId>,
        bindings: &mut FxHashMap<HirId, PtrKind>,
    ) -> Option<()> {
        let tcx = self.tcx;
        let sig = tcx.fn_sig(did).skip_binder().skip_binder();
        if sig.inputs() != [sig.output()] || self.sig_decs.data.get(&did)?.signature_locked {
            return None;
        }
        let root = callee_input_param_binding(tcx, did, 0)?;
        let mut live = FxHashSet::default();
        let mut vacant = FxHashMap::default();
        live.insert(root);
        bindings.insert(root, PtrKind::OptBox);
        let body = tcx.hir_body_owned_by(did);
        let hir::ExprKind::Block(block, _) = body.value.kind else { return None };
        for stmt in block.stmts {
            let expr = match stmt.kind {
                hir::StmtKind::Let(local) => local.init?,
                hir::StmtKind::Semi(expr) | hir::StmtKind::Expr(expr) => expr,
                hir::StmtKind::Item(_) => continue,
            };
            if let hir::ExprKind::Assign(lhs, rhs, _) = expr.kind
                && let Some(slot) = hir_struct_field_slot(tcx, lhs).filter(|s| fields.contains(s))
            {
                let parent = link_base(lhs)?;
                let child = hir_unwrapped_local_id(rhs)?;
                if !live.remove(&child)
                    || !live.contains(&parent)
                    || vacant.contains_key(&child)
                    || vacant.remove(&parent)? != slot
                    || uses.paths.get(&child)?.last() != Some(&rhs.hir_id)
                {
                    return None;
                }
                moves.insert(rhs.hir_id);
                continue;
            }
            // Until the slot is refilled, C still sees its old value while
            // the generated take() has already cleared it.
            if !vacant.is_empty()
                && hir_local_ids_in_expr(expr)
                    .iter()
                    .any(|id| vacant.contains_key(id))
            {
                return None;
            }
            if let hir::StmtKind::Let(local) = stmt.kind
                && let Some(slot) = hir_struct_field_slot(tcx, expr).filter(|s| fields.contains(s))
            {
                let hir::PatKind::Binding(_, child, _, _) = local.pat.kind else { return None };
                let parent = link_base(expr)?;
                if !live.contains(&parent) {
                    return None;
                }
                vacant.insert(parent, slot);
                live.insert(child);
                bindings.insert(child, PtrKind::OptBox);
                moves.insert(expr.hir_id);
            }
        }
        let mut results = uses.returns.iter().filter(|e| e.hir_id.owner.def_id == did);
        let result = hir_unwrapped_local_id(results.next()?)?;
        (results.next().is_none() && vacant.is_empty() && live.len() == 1 && live.contains(&result))
            .then_some(())
    }

    // Copying a child into its parent immediately before freeing the child
    // transfers its contents. Move out of the box to retain the parent address.
    fn collect_node_moves(
        &self,
        uses: &Uses<'tcx>,
        fields: &FxHashSet<StructFieldSlot>,
        updates: &FxHashMap<LocalDefId, usize>,
        moves: &mut FxHashSet<HirId>,
        bindings: &mut FxHashMap<HirId, PtrKind>,
    ) -> Option<()> {
        let tcx = self.tcx;
        for &(lhs, rhs) in &uses.stores {
            let Some(parent) = hir_direct_raw_deref_local_id(lhs) else { continue };
            let Some((did, index)) = param_index_for_binding(tcx, parent) else { continue };
            if updates.get(&did) != Some(&index) {
                continue;
            }
            let child = hir_direct_raw_deref_local_id(rhs)?;
            let [earlier @ .., read, release] = uses.paths.get(&child)?.as_slice() else {
                return None;
            };
            if tcx.parent_hir_id(*read) != rhs.hir_id || !uses.calls.iter().any(|call| {
                hir_call_matches_foreign_name(tcx, call, "free")
                    && matches!(call.kind, hir::ExprKind::Call(_, [arg]) if hir_unwrap_casts(arg).hir_id == *release)
            }) {
                return None;
            }
            for &path in earlier {
                let hir::Node::Expr(expr) = tcx.parent_hir_node(path) else { return None };
                match expr.kind {
                    hir::ExprKind::MethodCall(method, _, [], _)
                        if method.ident.as_str() == "is_null" => {}
                    hir::ExprKind::Assign(dst, src, _)
                        if dst.hir_id == path && hir_unwrapped_local_id(src) == Some(parent) =>
                    {
                        moves.insert(src.hir_id);
                    }
                    _ => return None,
                }
            }
            let init = *uses.initializers.get(&child)?;
            let mut take_child = |value: &hir::Expr<'_>| {
                let value = match value.kind {
                    hir::ExprKind::Block(block, _) if block.stmts.is_empty() => block.expr?,
                    _ => value,
                };
                if link_base(value)? != parent
                    || !fields.contains(&hir_struct_field_slot(tcx, value)?)
                {
                    return None;
                }
                moves.insert(value.hir_id);
                Some(())
            };
            if let hir::ExprKind::If(_, left, Some(right)) = init.kind {
                take_child(left)?;
                take_child(right)?;
            } else {
                take_child(init)?;
            }
            moves.insert(init.hir_id);
            moves.insert(rhs.hir_id);
            bindings.insert(child, PtrKind::OptBox);
        }
        Some(())
    }

    // Outside the recursion, consume only a root that is replaced in place.
    // In particular, calling f(a) to initialize b can leave a live alias a.
    fn collect_root_updates(
        &self,
        uses: &Uses<'tcx>,
        updates: &FxHashMap<LocalDefId, usize>,
        moves: &FxHashSet<HirId>,
        bindings: &mut FxHashMap<HirId, PtrKind>,
    ) -> Option<()> {
        let tcx = self.tcx;
        let update_index =
            |e| hir_called_local_fn(tcx, e).and_then(|did| updates.get(&did).copied());
        for &call in &uses.calls {
            let Some(index) = update_index(call) else { continue };
            let hir::ExprKind::Call(_, args) = call.kind else { unreachable!() };
            let arg = args.get(index)?;
            if moves.contains(&arg.hir_id) {
                continue;
            }
            let local = match tcx.parent_hir_node(call.hir_id) {
                hir::Node::Expr(hir::Expr {
                    kind: hir::ExprKind::Assign(lhs, _, _),
                    ..
                }) => {
                    let local = hir_unwrapped_local_id(lhs)?;
                    if hir_unwrapped_local_id(arg) != Some(local) {
                        return None;
                    }
                    local
                }
                hir::Node::LetStmt(stmt) if hir_is_null_like_ptr_arg(tcx, arg) => stmt.pat.hir_id,
                _ => return None,
            };
            let init = uses.initializers.get(&local)?;
            if !hir_is_null_like_ptr_arg(tcx, init)
                && update_index(init).is_none()
                && !matches!(
                    self.forced_local_callee_output_kind(init),
                    Some(PtrKind::Box | PtrKind::OptBox)
                )
            {
                return None;
            }
            bindings.insert(local, PtrKind::OptBox);
        }
        for &(lhs, rhs) in &uses.stores {
            if let Some(local) = hir_unwrapped_local_id(lhs)
                && bindings.contains_key(&local)
                && update_index(rhs).is_none()
                && !moves.contains(&rhs.hir_id)
                && !hir_is_null_like_ptr_arg(tcx, rhs)
            {
                return None;
            }
        }
        Some(())
    }

    fn apply_link_decisions(
        &mut self,
        updates: FxHashMap<LocalDefId, usize>,
        readers: FxHashMap<LocalDefId, usize>,
        bindings: FxHashMap<HirId, PtrKind>,
    ) {
        for (map, kind) in [
            (updates, PtrKind::OptBox),
            (readers, PtrKind::OptRef(false)),
        ] {
            for (did, index) in map {
                let sig = self.sig_decs.data.get_mut(&did).unwrap();
                self.diagnostics.record(
                    DecisionSubject::Return { did },
                    DecisionStage::OwnershipAnalysis,
                    sig.output_dec,
                    Some(kind),
                    DecisionReason::RecursiveLink,
                    None,
                );
                sig.set_input_dec(index, Some(kind));
                sig.set_output_dec(Some(kind));
            }
        }
        for (local, kind) in bindings {
            self.forced_raw_bindings.remove(&local);
            self.borrowed_raw_params.remove(&local);
            let before = self.ptr_kinds.insert(local, kind);
            if self.diagnostics.is_enabled()
                && let Some(subject) = subject_for_binding(self.tcx, local)
            {
                self.diagnostics.record(
                    subject,
                    DecisionStage::OwnershipAnalysis,
                    before,
                    Some(kind),
                    DecisionReason::RecursiveLink,
                    None,
                );
            }
        }
    }
}
