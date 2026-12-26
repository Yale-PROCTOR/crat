//! Recover ownership when a recursive call consumes a link and returns its replacement.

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
        // Accept null initialization and p.link = f(p.link, ...) in f. A parent
        // pointer, a shared link, or a rotation needs a different transfer rule.
        for &(lhs, rhs) in &uses.stores {
            let Some(field) = link(lhs) else { continue };
            if hir_is_null_like_ptr_arg(tcx, rhs) {
                continue;
            }
            let base = link_base(lhs)?;
            let (did, index) = param_index_for_binding(tcx, base)?;
            let hir::ExprKind::Call(_, args) = rhs.kind else { return None };
            let input = args.get(index)?;
            if hir_called_local_fn(tcx, rhs) != Some(did)
                || link(input) != Some(field)
                || link_base(input) != Some(base)
                || self.sig_decs.data.get(&did)?.signature_locked
                || updates
                    .insert(did, index)
                    .is_some_and(|previous| previous != index)
            {
                return None;
            }
            written.insert(field);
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
            if let Some(local) = hir_unwrapped_local_id(ret) {
                let owner = callee_input_param_binding(tcx, did, index)?;
                if local != owner {
                    let init = uses.initializers.get(&local)?;
                    link(init)?;
                    if link_base(init)? != owner {
                        return None;
                    }
                    moves.insert(init.hir_id);
                    bindings.insert(local, PtrKind::OptBox);
                }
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
