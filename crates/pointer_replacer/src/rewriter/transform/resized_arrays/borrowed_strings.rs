//! Keep the lifetime of a string borrowed from an argument table independent
//! of the borrow of the record containing it.
use hir::ExprKind as E;

use super::*;

fn c_string_consumer(tcx: TyCtxt<'_>, call: &hir::Expr<'_>) -> bool {
    utils::hir::foreign_name(tcx, call).is_some_and(|name| {
        matches!(
            name.as_str(),
            "strlen" | "strcmp" | "strcasecmp" | "atof" | "atoll" | "atoi"
        )
    })
}

struct Prefix {
    saved: HirId,
    name: Symbol,
    write: HirId,
    use_site: HirId,
    restore: HirId,
}

// Save, terminate, read one const argument, restore. Do not change the original
// argument bytes. The temporary must live through the call, including a branch
// that chooses between the prefix and a default name.
fn prefix(tcx: TyCtxt<'_>, write: &hir::Expr<'_>, paths: &[HirId]) -> Option<Prefix> {
    let E::Assign(place, zero, _) = write.kind else { return None };
    if !matches!(hir_unwrap_casts(zero).kind, E::Lit(l) if matches!(l.node, LitKind::Char('\0') | LitKind::Byte(0)))
        && utils::hir::eval_to_int(zero, tcx) != Some(0)
    {
        return None;
    }
    let E::Unary(UnOp::Deref, ptr) = place.kind else { return None };
    let E::MethodCall(_, field, [_], _) = ptr.kind else { return None };
    let hir::Node::Stmt(stmt) = tcx.parent_hir_node(write.hir_id) else { return None };
    if !matches!(stmt.kind, hir::StmtKind::Semi(_)) {
        return None;
    }
    let start = stmt.hir_id;
    let hir::Node::Block(block) = tcx.parent_hir_node(start) else { return None };
    let pos = block.stmts.iter().position(|s| s.hir_id == start)?;
    let [use_stmt, restore, ..] = block.stmts.get(pos + 1..)? else { return None };
    let hir::StmtKind::Semi(assignment) = restore.kind else { return None };
    let E::Assign(dst, old, _) = assignment.kind else { return None };
    let saved = utils::hir::local_id(old)?;
    let hir::Node::LetStmt(binding) = tcx.parent_hir_node(saved) else { return None };
    let save = tcx.parent_hir_id(binding.hir_id);
    if !block.stmts[..pos].iter().any(|s| s.hir_id == save)
        || !same_place(place, dst)
        || !same_place(place, binding.init?)
        || path_uses(tcx, Res::Local(saved)).len() != 1
    {
        return None;
    }
    // Re-evaluating a place is valid only while its base and index stay fixed.
    let interval = binding.span.hi()..restore.span.lo();
    for local in hir_local_ids_in_expr(place) {
        for path in path_uses(tcx, Res::Local(local)) {
            if interval.contains(&tcx.hir_span(path).lo())
                && let Some(e) = parent_expr(tcx, path)
                && let E::Assign(dst, ..)
                | E::AssignOp(_, dst, _)
                | E::AddrOf(_, Mutability::Mut, dst) = e.kind
                && dst.hir_id == path
            {
                return None;
            }
        }
    }
    let mut reads = paths
        .iter()
        .copied()
        .filter(|&path| tcx.hir_parent_iter(path).any(|(p, _)| p == use_stmt.hir_id));
    let use_site = reads.next()?;
    if reads.next().is_some() || !same_place(field, tcx.hir_expect_expr(use_site)) {
        return None;
    }
    let (call, arg) = tcx.hir_parent_iter(use_site).find_map(|(_, n)| {
        let hir::Node::Expr(e) = n else { return None };
        let E::Call(_, args) = e.kind else { return None };
        Some((
            e,
            args.iter().find(|a| {
                a.hir_id == use_site || tcx.hir_parent_iter(use_site).any(|(p, _)| p == a.hir_id)
            })?,
        ))
    })?;
    if !matches!(tcx.typeck(arg.hir_id.owner).expr_ty_adjusted(arg).kind(),ty::RawPtr(t,Mutability::Not) if *t==tcx.types.i8)
        || !matches!(
            utils::hir::foreign_name(tcx, call)?.as_str(),
            "inotify_add_watch" | "stat" | "lstat" | "open" | "access" | "strcmp" | "strlen"
        )
    {
        return None;
    }
    Some(Prefix {
        saved: save,
        name: tcx.hir_name(saved),
        write: start,
        use_site,
        restore: restore.hir_id,
    })
}

impl<'tcx> TransformVisitor<'_, 'tcx> {
    pub(super) fn infer_record_strings(&mut self, collector: &Collector<'tcx>) {
        for (&place, array) in &collector.arrays {
            if let Place::Field(slot) = place {
                self.record_string_field(slot, array);
            }
        }
    }

    fn record_string_field(&mut self, slot: StructFieldSlot, array: &Array<'tcx>) -> Option<()> {
        let tcx = self.tcx;
        if self.field_ptr_kind(slot).is_some()
            || self.c_exposed_abi_fields.contains(&slot)
            || self.c_exposed_thin_abi_fields.contains(&slot)
            || self.c_exposed_cursor_abi_fields.contains(&slot)
            || tcx.generics_of(slot.struct_did).count() != 0
            || !array.resizes.is_empty()
            || !array.releases.is_empty()
        {
            return None;
        }
        let [src] = array.initializers.as_slice() else { return None };
        let E::Unary(UnOp::Deref, ptr) = src.kind else { return None };
        let E::MethodCall(method, table, [_], _) = ptr.kind else { return None };
        if !matches!(parent_expr(tcx, src.hir_id)?.kind, E::Assign(..))
            || !matches!(method.ident.as_str(), "offset" | "add")
            || !matches!(tcx.typeck(src.hir_id.owner).expr_ty(src).kind(),ty::RawPtr(elem,_) if *elem==tcx.types.i8)
        {
            return None;
        }
        let local = hir_unwrapped_local_id(table)?;
        if !matches!(self.effective_ptr_kind(local), Some(PtrKind::Slice(_))) {
            return None;
        }
        let mut prefixes: Vec<Prefix> = Vec::new();

        let mut terminated = false;
        for &id in &array.uses {
            let path = tcx.hir_expect_expr(id);
            let parent = parent_expr(tcx, id).unwrap_or(path);
            match parent.kind {
                E::Assign(lhs, _, _) if lhs.hir_id == id => {}
                E::MethodCall(m, _, [arg], _)
                    if m.ident.as_str() == "offset_from" && arg.hir_id == id => {}
                E::MethodCall(m, _, [_], _) if matches!(m.ident.as_str(), "offset" | "add") => {
                    let use_site = parent_expr(tcx, parent.hir_id)?;
                    if matches!(use_site.kind, E::Unary(UnOp::Deref, _)) {
                        match self.expr_ctx(use_site) {
                            ExprCtx::Rvalue => {}
                            ExprCtx::Lvalue => {
                                let assign = parent_expr(tcx, use_site.hir_id)?;
                                if !prefixes
                                    .iter()
                                    .any(|p| p.restore == tcx.parent_hir_id(assign.hir_id))
                                {
                                    prefixes.push(prefix(tcx, assign, &array.uses)?);
                                }
                            }
                            _ => return None,
                        }
                    } else if !matches!(use_site.kind, E::Call(..))
                        || !matches!(
                            tcx.typeck(id.owner).expr_ty_adjusted(parent).kind(),
                            ty::RawPtr(_, Mutability::Not)
                        )
                    {
                        return None;
                    }
                }
                E::Call(..)
                    if matches!(
                        tcx.typeck(id.owner).expr_ty_adjusted(path).kind(),
                        ty::RawPtr(_, Mutability::Not)
                    ) =>
                {
                    terminated |= c_string_consumer(tcx, parent);
                }
                _ if prefixes.iter().any(|p| p.use_site == id) => {}
                _ => {
                    let output = sole_return_value(tcx, id.owner.def_id)?;
                    let direct =
                        |e| array_views::tail(e).is_some_and(|v| hir_unwrap_casts(v).hir_id == id);
                    if !direct(output)
                        && !matches!(output.kind,E::If(_,l,Some(r)) if direct(l) || direct(r))
                    {
                        return None;
                    }
                    let binding = hir_projection_root_local_id(path)?;
                    param_index_for_binding(tcx, binding)?;
                }
            }
        }
        if !terminated {
            return None;
        }
        for prefix in prefixes {
            self.byte_slice_arrays
                .argument_statements
                .insert(prefix.saved, None);
            self.byte_slice_arrays
                .argument_statements
                .insert(prefix.restore, None);
            self.byte_slice_arrays
                .replacements
                .insert(prefix.use_site, utils::expr!("{}", prefix.name));
            self.resized_arrays
                .prefixes
                .insert(prefix.write, prefix.name);
        }
        self.array_views.c_strings.insert(src.hir_id);
        self.resized_arrays
            .fields
            .insert(slot, PtrKind::Slice(false));
        let lifetime = Symbol::intern(&format!("text{}", slot.field_index));
        self.lifetime_plans
            .structs
            .entry(slot.struct_did)
            .or_default()
            .field_lifetimes
            .insert(slot.field_index, lifetime);
        Some(())
    }

    // A string in a borrowed field outlives the borrow of its record. An
    // owned buffer, on the other hand, is only valid while the receiver is
    // borrowed. A literal default is compatible with either lifetime.
    pub(in crate::rewriter::transform) fn string_field_source(
        &mut self,
        did: LocalDefId,
    ) -> Option<(usize, Option<Symbol>)> {
        let tcx = self.tcx;
        let sig = self.sig_decs.data.get(&did)?;
        let output = sole_return_value(tcx, did)?;
        if !matches!(tcx.typeck(did).expr_ty_adjusted(output).kind(), ty::RawPtr(b,_) if *b==tcx.types.i8)
        {
            return None;
        }
        let (field, fallback) = if let E::If(_, yes, Some(no)) = output.kind {
            let (yes, no) = (array_views::tail(yes)?, array_views::tail(no)?);
            if matches!(hir_unwrap_casts(yes).kind, E::Field(..)) {
                (yes, Some(no))
            } else {
                (no, Some(yes))
            }
        } else {
            (output, None)
        };
        if let Some(other) = fallback {
            let source = hir_unwrap_casts(other);
            if !matches!(source.kind,E::Lit(l) if matches!(&l.node,LitKind::ByteStr(s,_) if s.last()==Some(&0)))
                && !hir_call_matches_foreign_name(tcx, source, "gettext")
            {
                return None;
            }
        }
        let source = hir_unwrap_casts(field);
        let slot = hir_struct_field_slot(tcx, source)?;
        if fallback.is_none() && !self.resized_arrays.fields.contains_key(&slot) {
            return None;
        }
        let id = hir_projection_root_local_id(source)?;
        let (_, index) = param_index_for_binding(tcx, id)?;
        if !matches!(
            sig.input_decs[index],
            Some(PtrKind::Ref(_) | PtrKind::OptRef(_))
        ) {
            return None;
        }
        let mut calls = Vec::new();
        for site in path_uses(tcx, Res::Def(DefKind::Fn, did.to_def_id())) {
            let call = parent_expr(tcx, site)?;
            if hir_called_local_fn(tcx, call) != Some(did) {
                return None;
            }
            calls.push(call);
        }
        let stored = self.field_ptr_kind(slot);
        let borrowed_lifetime = match stored {
            Some(PtrKind::Slice(false)) => Some(self.field_lifetime(slot)?),
            Some(PtrKind::Slice(true) | PtrKind::BoxedSlice | PtrKind::OptBoxedSlice)
                if fallback.is_some() =>
            {
                None
            }
            // A guarded raw field still needs one CStr conversion. Require an
            // unbounded string consumer before assuming a terminating zero.
            None if fallback.is_some()
                && calls.iter().any(|call| {
                    parent_expr(tcx, call.hir_id).is_some_and(|e| c_string_consumer(tcx, e))
                }) =>
            {
                self.array_views.c_strings.insert(field.hir_id);
                None
            }
            _ => return None,
        };
        if let Some(other) = fallback
            && hir_call_matches_foreign_name(tcx, hir_unwrap_casts(other), "gettext")
        {
            self.array_views.c_strings.insert(other.hir_id);
        }
        if borrowed_lifetime.is_some() {
            for call in calls {
                if let Some(binding) = self.stored_result_binding(call) {
                    self.set_ownership_binding(
                        binding,
                        PtrKind::Slice(false),
                        DecisionReason::ReturnBorrowLifetimePlan,
                    );
                }
            }
        }
        Some((index, borrowed_lifetime))
    }

    fn stored_result_binding(&self, call: &hir::Expr<'tcx>) -> Option<HirId> {
        let tcx = self.tcx;
        let id = array_views::view_binding(tcx, call.hir_id)?;
        let hir::Node::LetStmt(decl) = tcx.parent_hir_node(id) else { return None };
        if !matches!(self.effective_ptr_kind(id), Some(PtrKind::Raw(false)))
            || byte_slice_arrays::captured(tcx, id)
        {
            return None;
        }
        let init = decl.init?;
        if init.hir_id != call.hir_id && !hir_is_null_like_ptr_arg(tcx, init) {
            return None;
        }
        for path in path_uses(tcx, Res::Local(id)) {
            if !matches!(parent_expr(tcx,path)?.kind,E::Assign(lhs,rhs,_) if lhs.hir_id==path && rhs.hir_id==call.hir_id)
                && !self.shared_call_arg(path)
            {
                return None;
            }
        }
        Some(id)
    }

    pub(in crate::rewriter::transform) fn string_prefix(&mut self, s: &Stmt) -> Option<Stmt> {
        let id = self.ast_to_hir.local_map.get(&s.id)?;
        let name = *self.resized_arrays.prefixes.get(id)?;
        let StmtKind::Semi(e) = &s.kind else { return None };
        let ExprKind::Assign(dst, _, _) = &e.kind else { return None };
        let ExprKind::Unary(UnOp::Deref, p) = &unwrap_paren(dst).kind else { return None };
        let ExprKind::MethodCall(m) = &unwrap_paren(p).kind else { return None };
        let mut base = m.receiver.clone();
        self.visit_expr(&mut base);
        if let Some(view) = self.raw_field_slice_view(&base, false) {
            *base = view;
        }
        let src = pprust::expr_to_string(&base);
        let len = pprust::expr_to_string(&m.args[0]);
        Some(utils::stmt!(
            "let {name} = {{ let mut bytes = ({src})[..({len}) as usize].to_vec(); bytes.push(0); bytes }};"
        ))
    }
}
