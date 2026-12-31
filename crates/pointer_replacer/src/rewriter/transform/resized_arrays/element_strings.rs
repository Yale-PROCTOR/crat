use super::*;

pub(super) enum Duplicate {
    Borrowed(Symbol),
    Checked(String),
}

impl<'tcx> TransformVisitor<'_, 'tcx> {
    // A cursor can lend out an element's string for the lifetime of its
    // shared owner. Check the actual projection chain, not just its types.
    fn cursor_source(&self, entry: HirId, moves: &[HirId]) -> Option<StructFieldSlot> {
        let hir::Node::LetStmt(stmt) = self.tcx.parent_hir_node(entry) else { return None };
        let init = hir_unwrap_casts(stmt.init?);
        let load = match init.kind {
            hir::ExprKind::AddrOf(_, _, load)
                if self.effective_ptr_kind(entry) == Some(PtrKind::Ref(false)) =>
            {
                load
            }
            hir::ExprKind::Unary(UnOp::Deref, _) if !moves.contains(&init.hir_id) => init,
            _ => return None,
        };
        let base = element_array(load)?;
        let field = hir_struct_field_slot(self.tcx, base)?;
        self.resized_arrays.fields.get(&field)?;
        let owner = hir_projection_root_local_id(base)?;
        let hir::Node::LetStmt(stmt) = self.tcx.parent_hir_node(owner) else { return None };
        let slot = hir_struct_field_slot(self.tcx, stmt.init?)?;
        self.resized_arrays
            .shared_owners
            .contains(&slot)
            .then_some(slot)
    }

    fn lookup_array(&self, lookup: &hir::Expr<'_>) -> Option<HirId> {
        let hir::ExprKind::Call(_, args) = lookup.kind else { return None };
        let sig = self
            .sig_decs
            .data
            .get(&hir_called_local_fn(self.tcx, lookup)?)?;
        if sig.output_dec != Some(PtrKind::Ref(true)) {
            return None;
        }
        let lifetime = sig.output_lifetime?;
        let index = sig
            .input_lifetimes
            .iter()
            .position(|&l| l == Some(lifetime))?;
        hir_unwrapped_local_id(args.get(index)?)
    }

    fn replaces_array(
        &self,
        collector: &Collector<'tcx>,
        source: StructFieldSlot,
        base: &hir::Expr<'_>,
        target: HirId,
        after: rustc_span::BytePos,
    ) -> bool {
        let Some(array) = collector.arrays.get(&Place::Field(source)) else { return false };
        self.effective_ptr_kind(target) == Some(PtrKind::BoxedSlice)
            && array.initializers.iter().any(|init| {
                hir_unwrapped_local_id(init) == Some(target)
                    && init.span.lo() > after
                    && matches!(parent_expr(self.tcx, init.hir_id).map(|e| e.kind),
                        Some(hir::ExprKind::Assign(lhs, _, _)) if same_place(lhs, base))
            })
    }

    // Moving to a replacement array empties the old element. Ordinary
    // projection-only reads borrow an element instead of cloning its owner.
    fn element_copy(&self, collector: &Collector<'tcx>, copy: HirId) -> Option<(HirId, bool)> {
        use hir::ExprKind as E;
        let tcx = self.tcx;
        let hir::Node::Expr(load) = tcx.hir_node(copy) else { return None };
        let base = element_array(load)?;
        let source = hir_struct_field_slot(tcx, base)?;
        if !self.resized_arrays.fields.contains_key(&source) {
            return None;
        }
        let hir::Node::LetStmt(stmt) = tcx.parent_hir_node(copy) else { return None };
        let hir::PatKind::Binding(_, id, _, _) = stmt.pat.kind else { return None };
        let mut destination = None;
        for path in path_uses(tcx, Res::Local(id)) {
            // HIR visits the value before the destination. The destination
            // lookup can read this record before the move, but later code cannot.
            if let Some(dst) = destination
                && !tcx.hir_parent_iter(path).any(|(parent, _)| parent == dst)
            {
                return None;
            }
            let usage = parent_expr(tcx, path)?;
            if matches!(usage.kind, E::Field(..)) {
                if matches!(
                    self.expr_ctx(usage),
                    ExprCtx::Lvalue | ExprCtx::AddrTaken(true)
                ) {
                    return None;
                }
                continue;
            }
            let E::Assign(dst, rhs, _) = usage.kind else { return None };
            let E::Unary(UnOp::Deref, pointer) = dst.kind else { return None };
            let target = match pointer.kind {
                E::Call(..) => self.lookup_array(pointer)?,
                _ => hir_unwrapped_local_id(element_array(dst)?)?,
            };
            if destination.is_some()
                || rhs.hir_id != path
                || !self.replaces_array(collector, source, base, target, usage.span.hi())
            {
                return None;
            }
            destination = Some(dst.hir_id);
        }
        Some((id, destination.is_some()))
    }

    // The same move can go through two saved pointers: one element of the
    // old array and one returned by an indexed lookup in its replacement.
    fn moved_element_pointer(&self, collector: &Collector<'tcx>, copy: HirId) -> Option<HirId> {
        use hir::ExprKind as E;
        let tcx = self.tcx;
        let E::Assign(dst, rhs, _) = parent_expr(tcx, copy)?.kind else { return None };
        let src = hir_direct_raw_deref_local_id(rhs)?;
        let dest = hir_direct_raw_deref_local_id(dst)?;
        let hir::Node::LetStmt(src_stmt) = tcx.parent_hir_node(src) else { return None };
        let hir::Node::LetStmt(dst_stmt) = tcx.parent_hir_node(dest) else { return None };
        let E::AddrOf(_, Mutability::Mut, load) = hir_unwrap_casts(src_stmt.init?).kind else {
            return None;
        };
        let base = element_array(load)?;
        let field = hir_struct_field_slot(tcx, base)?;
        let target = self.lookup_array(dst_stmt.init?)?;
        if self.resized_arrays.fields.get(&field) != Some(&PtrKind::BoxedSlice)
            || self.effective_ptr_kind(dest) != Some(PtrKind::Ref(true))
            || !uninterrupted_borrow(tcx, base, rhs.span.hi(), &[])
            || !self.replaces_array(collector, field, base, target, rhs.span.hi())
        {
            return None;
        }
        let paths = path_uses(tcx, Res::Local(src));
        let (&last, earlier) = paths.split_last()?;
        if parent_expr(tcx, last)?.hir_id != copy {
            return None;
        }
        for &path in earlier {
            let deref = parent_expr(tcx, path)?;
            let field = parent_expr(tcx, deref.hir_id)?;
            if !matches!(deref.kind, E::Unary(UnOp::Deref, _))
                || !matches!(field.kind, E::Field(..))
                || !matches!(self.expr_ctx(field), ExprCtx::Rvalue)
            {
                return None;
            }
        }
        Some(src)
    }

    // An earlier pass may hoist a pointer before a call that mutates
    // another field of the same indexed array. Borrowing the string would
    // keep the index borrow live, so copy its bytes for that one reader.
    fn temporary_string_argument(&self, path: HirId) -> Option<HirId> {
        use hir::ExprKind as E;
        let tcx = self.tcx;
        let E::Field(base, name) = tcx.hir_expect_expr(path).kind else { return None };
        let array = hir_unwrapped_local_id(element_array(base)?)?;
        let hir::Node::LetStmt(stmt) = tcx.parent_hir_node(path) else { return None };
        let id = stmt.pat.hir_id;
        let sites = path_uses(tcx, Res::Local(id));
        let [site] = sites.as_slice() else { return None };
        let call = parent_expr(tcx, *site)?;
        let E::Call(_, args) = call.kind else { return None };
        let index = args.iter().position(|a| a.hir_id == *site)?;
        let sig = self.sig_decs.data.get(&hir_called_local_fn(tcx, call)?)?;
        let output = tcx.typeck(path.owner).expr_ty(call);
        if sig.input_decs.get(index) != Some(&Some(PtrKind::Slice(false)))
            || !(output.is_unit() || output.is_integral() || output.is_bool())
            || byte_slice_arrays::captured(tcx, id)
        {
            return None;
        }
        args.iter()
            .any(|arg| {
                matches!(arg.kind,
                    E::AddrOf(_, Mutability::Mut, child)
                    if matches!(child.kind, E::Field(other, field) if name.name != field.name
                        && element_array(other).and_then(hir_unwrapped_local_id) == Some(array))
                )
            })
            .then_some(id)
    }

    // A duplicated string belongs to the record when initialized directly
    // or handed off by the allocating local. Check every use of
    // both the string and the containing records before dropping Copy.
    pub(super) fn infer_element_string(
        &mut self,
        collector: &Collector<'tcx>,
        slot: StructFieldSlot,
        array: &Array<'tcx>,
    ) -> Option<()> {
        use hir::ExprKind as E;
        let tcx = self.tcx;
        if self.c_exposed_abi_fields.contains(&slot)
            || self.c_exposed_thin_abi_fields.contains(&slot)
            || self.c_exposed_cursor_abi_fields.contains(&slot)
            || !array.resizes.is_empty()
        {
            return None;
        }
        let [source] = array.initializers.as_slice() else { return None };
        let owner = hir_unwrapped_local_id(source);
        let typeck = tcx.typeck(source.hir_id.owner);
        let call = if let Some(owner) = owner {
            let local = collector.arrays.get(&Place::Local(owner))?;
            let [call] = local.initializers.as_slice() else { return None };
            let (&handoff, earlier) = local.uses.split_last()?;
            if handoff != source.hir_id
                || !earlier.iter().all(|&id| self.borrow_only_use(id))
                || typeck.node_type(owner) != typeck.expr_ty(call)
            {
                return None;
            }
            *call
        } else {
            let E::Assign(..) = parent_expr(tcx, source.hir_id)?.kind else { return None };
            *source
        };
        let E::Call(_, [arg]) = call.kind else { return None };
        if !matches!(typeck.expr_ty(call).kind(),ty::RawPtr(t,Mutability::Mut) if *t==tcx.types.i8)
        {
            return None;
        }
        let duplicate = if hir_call_matches_foreign_name(tcx, call, "strdup") {
            let bytes = hir_unwrapped_local_id(arg)?;
            if self.effective_ptr_kind(bytes) != Some(PtrKind::Slice(false)) {
                return None;
            }
            Duplicate::Borrowed(tcx.hir_name(bytes))
        } else {
            let callee = hir_called_local_fn(tcx, call)?;
            let failure = utils::hir::string_duplicate_failure(tcx, callee)?;
            if self.sig_decs.data.get(&callee)?.input_decs != [Some(PtrKind::Slice(false))]
                || !failure.is_local()
                || !tcx
                    .visibility(failure)
                    .is_accessible_from(call.hir_id.owner.def_id.to_def_id(), tcx)
            {
                return None;
            }
            Duplicate::Checked(tcx.def_path_str(failure))
        };
        let mut reads = Vec::new();
        let mut moves = Vec::new();
        let mut borrowed_moves = Vec::new();
        for &copy in collector.copies.get(&slot.struct_did).into_iter().flatten() {
            if let Some(src) = self.moved_element_pointer(collector, copy) {
                borrowed_moves.push(src);
                moves.push(copy);
                continue;
            }
            let (id, moved) = self.element_copy(collector, copy)?;
            if moved {
                moves.push(copy);
            }
            reads.push((id, copy));
        }
        if moves.is_empty() {
            let E::Assign(lhs, _, _) = parent_expr(tcx, source.hir_id)?.kind else { return None };
            let E::Field(base, _) = lhs.kind else { return None };
            let table = hir_unwrapped_local_id(element_array(base)?)?;
            if self
                .analysis
                .struct_copy_result
                .must_preserve_copy(slot.struct_did)
                || !matches!(
                    self.effective_ptr_kind(table),
                    Some(PtrKind::Slice(true) | PtrKind::SliceCursor(true) | PtrKind::BoxedSlice)
                )
            {
                return None;
            }
        }
        let mut view = None;
        let mut addresses = Vec::new();
        let mut released = false;
        let mut copies = Vec::new();
        for &path in &array.uses {
            if let Some(id) = self.temporary_string_argument(path) {
                copies.push(id);
                continue;
            }
            let expr = parent_expr(tcx, path)?;
            match expr.kind {
                E::Assign(lhs, rhs, _) if rhs.hir_id == path => {
                    let cursor = hir_struct_field_slot(tcx, lhs)?;
                    let entry = hir_projection_root_local_id(rhs)?;
                    let source = self.cursor_source(entry, &moves)?;
                    if source.struct_did != cursor.struct_did
                        || view.replace((cursor, source)).is_some()
                    {
                        return None;
                    }
                }
                E::Ret(Some(_)) => {
                    // An address used solely for failure checks never owns the string.
                    for p in path_uses(tcx, Res::Def(DefKind::Fn, path.owner.def_id.to_def_id())) {
                        let call = parent_expr(tcx, p)?;
                        if hir_called_local_fn(tcx, call) != Some(path.owner.def_id)
                            || !matches!(parent_expr(tcx,call.hir_id)?.kind,E::MethodCall(m,_,[],_) if m.ident.as_str()=="is_null")
                        {
                            return None;
                        }
                    }
                    addresses.push(path);
                }
                E::Cast(..)
                    if hir_call_matches_foreign_name(
                        tcx,
                        parent_expr(tcx, expr.hir_id)?,
                        "free",
                    ) =>
                {
                    released = true;
                }
                _ if self.array_use(path, Some(array)) || self.borrowed_array_use(path) => {}
                _ => return None,
            }
        }
        if !released && !matches!(duplicate, Duplicate::Checked(_)) {
            return None;
        }
        if let Some((cursor, root)) = view {
            self.resized_arrays.shared_strings.insert(cursor, root);
        }
        self.resized_arrays.borrowed_addresses.extend(addresses);
        self.resized_arrays
            .duplicates
            .insert(owner.unwrap_or(call.hir_id), duplicate);
        for id in copies {
            self.resized_arrays.copied_strings.insert(id);
            self.set_ownership_binding(
                id,
                PtrKind::Slice(false),
                DecisionReason::ReadOnlyByteBuffer,
            );
        }
        self.resized_arrays.record_reads.extend(reads);
        self.resized_arrays.record_moves.extend(moves);
        for src in borrowed_moves {
            self.set_ownership_binding(src, PtrKind::Ref(true), DecisionReason::BorrowPromotedMut);
        }
        self.resized_arrays
            .fields
            .insert(slot, PtrKind::OptBoxedSlice);
        if let Some(owner) = owner {
            self.raw_bridge_bindings.remove(&owner);
            self.set_ownership_binding(
                owner,
                PtrKind::OptBoxedSlice,
                DecisionReason::OwningArrayBoxedSlice,
            );
        }
        Some(())
    }

    pub(in super::super) fn duplicated_string(&self, id: HirId, value: &Expr) -> Option<Expr> {
        Some(match self.resized_arrays.duplicates.get(&id)? {
            Duplicate::Borrowed(bytes) => utils::expr!(
                "Some({bytes}.iter().copied().take_while(|&b| b != 0).chain([0]).collect::<Vec<_>>().into_boxed_slice())"
            ),
            Duplicate::Checked(handler) => {
                let ExprKind::Call(_, args) = &unwrap_paren(value).kind else { return None };
                let bytes = pprust::expr_to_string(&args[0]);
                utils::expr!(
                    "{{
                        let __src = {bytes};
                        let __n = __src.iter().position(|&b| b == 0).unwrap_or(__src.len());
                        let mut __copy = Vec::new();
                        if __copy.try_reserve_exact(__n + 1).is_err() {{ crate::{handler}(); unreachable!() }}
                        __copy.extend_from_slice(&__src[..__n]);
                        __copy.push(0);
                        Some(__copy.into_boxed_slice())
                    }}"
                )
            }
        })
    }

    pub(in super::super) fn rewrite_record_local(&self, id: HirId, local: &mut Local) -> bool {
        if let LocalKind::Init(value) = &local.kind
            && let Some(duplicate) = self.duplicated_string(id, value)
        {
            local.ty = Some(P(utils::ty!("Option<Box<[i8]>>")));
            local.kind = LocalKind::Init(P(duplicate));
            return true;
        }
        if self.resized_arrays.copied_strings.contains(&id)
            && let LocalKind::Init(box value) = &mut local.kind
        {
            let field = pprust::expr_to_string(value);
            *value = utils::expr!("&({field}).as_deref().unwrap_or(&[]).to_vec()[..]");
            local.ty = None;
            return true;
        }
        if let Some(copy) = self.resized_arrays.record_reads.get(&id)
            && let LocalKind::Init(box value) = &mut local.kind
        {
            let expr = pprust::expr_to_string(value);
            *value = if self.resized_arrays.record_moves.contains(copy) {
                let empty = self.default_value_expr(self.tcx.typeck(id.owner).node_type(id));
                utils::expr!(
                    "::std::mem::replace(&mut {expr}, {})",
                    pprust::expr_to_string(&empty)
                )
            } else {
                utils::expr!("&{expr}")
            };
            local.ty = None;
            return true;
        }
        false
    }
}

pub(super) fn element_array<'tcx>(value: &'tcx hir::Expr<'tcx>) -> Option<&'tcx hir::Expr<'tcx>> {
    let hir::ExprKind::Unary(hir::UnOp::Deref, ptr) = value.kind else { return None };
    let hir::ExprKind::MethodCall(method, base, [_], _) = ptr.kind else { return None };
    matches!(method.ident.as_str(), "offset" | "add").then_some(base)
}
