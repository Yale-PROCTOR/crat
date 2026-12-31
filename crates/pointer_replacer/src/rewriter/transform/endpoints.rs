//! A loop can compare a slice's address against an end sentinel. The end
//! may be one past the array, and a look-ahead bound may precede its start.
//! Do not materialize a reference or index into the array at either position.
use super::*;

// A copy advanced only to measure its distance from the original can
// count signed elements directly, even beyond the end of a borrowed view.
pub(super) fn distance_only(tcx: TyCtxt<'_>, id: HirId, init: &hir::Expr<'_>) -> Option<()> {
    use hir::ExprKind as E;
    let origin = utils::hir::local_id(init)?;
    let typeck = tcx.typeck(id.owner);
    let ty::RawPtr(elem, _) = typeck.node_type(id).kind() else { return None };
    if !elem.is_numeric()
        || origin.owner != id.owner
        || typeck.expr_ty(init) != typeck.node_type(id)
    {
        return None;
    }
    let mut measured = false;
    for path in path_uses(tcx, Res::Local(id)) {
        let parent = parent_expr(tcx, path)?;
        match parent.kind {
            E::Assign(lhs, rhs, _)
                if lhs.hir_id == path
                    && matches!(rhs.kind, E::MethodCall(m, p, [_], _)
                    if m.ident.as_str() == "offset" && utils::hir::local_id(p) == Some(id)) => {}
            E::MethodCall(m, p, [arg], _) if p.hir_id == path => match m.ident.as_str() {
                "offset_from" if utils::hir::local_id(arg) == Some(origin) => measured = true,
                "offset"
                    if matches!(parent_expr(tcx, parent.hir_id)?.kind,
                    E::Assign(lhs, _, _) if utils::hir::local_id(lhs) == Some(id)) => {}
                _ => return None,
            },
            _ => return None,
        }
    }
    if !measured || byte_slice_arrays::captured(tcx, id) || byte_slice_arrays::captured(tcx, origin)
    {
        return None;
    }
    // The origin may have moved before entering the endpoint's block.
    // Reject rebinding inside it and any escape of the pointer slot.
    let (scope, _) = tcx
        .hir_parent_iter(id)
        .find(|(_, node)| matches!(node, hir::Node::Block(_)))?;
    for path in path_uses(tcx, Res::Local(origin)) {
        if path == init.hir_id {
            continue;
        }
        match parent_expr(tcx, path)?.kind {
            E::Assign(lhs, _, _)
                if lhs.hir_id != path
                    || !tcx.hir_parent_id_iter(path).any(|parent| parent == scope) => {}
            E::MethodCall(..)
                if typeck
                    .expr_ty_adjusted(tcx.hir_expect_expr(path))
                    .is_raw_ptr() => {}
            E::Call(..) | E::Binary(..) | E::Unary(..) | E::Cast(..) | E::Ret(..) => {}
            _ => return None,
        }
    }
    Some(())
}

impl<'tcx> TransformVisitor<'_, 'tcx> {
    // A raw field may still supply a bounded view when the next statement
    // sets the scan limit. Only use a non-dereferenced end sentinel, and
    // only replay a count that does not depend on the cursor itself.
    pub(super) fn infer_scan_extent(&mut self, first: &Stmt, next: &Stmt) -> Option<()> {
        let tcx = self.tcx;
        let (StmtKind::Let(start), StmtKind::Let(end)) = (&first.kind, &next.kind) else {
            return None;
        };
        let (LocalKind::Init(data), LocalKind::Init(limit)) = (&start.kind, &end.kind) else {
            return None;
        };
        let ExprKind::MethodCall(call) = &limit.kind else { return None };
        let [len] = &call.args[..] else { return None };
        let start = self.ast_to_hir.get_let_stmt(start.id, tcx)?;
        let end = self.ast_to_hir.get_let_stmt(end.id, tcx)?;
        let slot = hir_struct_field_slot(tcx, start.init?)?;
        if self.field_ptr_kind(slot).is_some() || utils::ast::has_side_effects(len) {
            return None;
        }
        let id = start.pat.hir_id;
        let limit = self.measured_scan_limit(id, end)?;
        let mut len = len.clone();
        self.visit_expr(&mut len);
        self.scan_extents.insert(
            data.id,
            format!("({}).max(0) as usize", pprust::expr_to_string(&len)),
        );
        self.set_ownership_binding(
            id,
            PtrKind::SliceCursor(false),
            DecisionReason::ArrayBorrowPromotedShared,
        );
        self.set_ownership_binding(limit, PtrKind::Slice(false), DecisionReason::SliceEndpoint);
        Some(())
    }

    // A measured endpoint is a shared view, possibly one past the last
    // element. This proof applies to both raw storage and owned slices.
    pub(super) fn measured_scan_limit(&self, id: HirId, end: &hir::LetStmt<'_>) -> Option<HirId> {
        use hir::ExprKind as E;
        let tcx = self.tcx;
        let E::MethodCall(m, base, [count], _) = end.init?.kind else { return None };
        let limit = end.pat.hir_id;
        if !matches!(m.ident.as_str(), "offset" | "add")
            || utils::hir::local_id(base)? != id
            || !matches!(
                self.effective_ptr_kind(id)?,
                PtrKind::SliceCursor(false) | PtrKind::OptRef(false)
            )
            || !matches!(
                self.effective_ptr_kind(limit)?,
                PtrKind::Slice(false) | PtrKind::Raw(false)
            )
            || self.forced_raw_bindings.contains(&limit)
            || hir_local_ids_in_expr(count).contains(&id)
            || hir_expr_is_syntactically_negative(tcx, count)
        {
            return None;
        }
        let mut measured = false;
        for path in path_uses(tcx, Res::Local(limit)) {
            let mut parent = parent_expr(tcx, path)?;
            while matches!(parent.kind, E::Cast(..)) {
                parent = parent_expr(tcx, parent.hir_id)?;
            }
            match parent.kind {
                E::MethodCall(m, _, [arg], _)
                    if m.ident.as_str() == "offset_from"
                        && hir_unwrapped_local_id(arg) == Some(id) =>
                {
                    measured = true
                }
                E::Binary(op, _, _) if op.node.is_comparison() => {}
                E::Call(_, _) if self.shared_call_arg(path) => {}
                _ => return None,
            }
        }
        measured.then_some(limit)
    }

    pub(super) fn infer_search_suffixes(&mut self) {
        let mut promotions = vec![];
        for &result in self.ptr_kinds.keys() {
            if let Some(mut aliases) = self.search_suffixes(result) {
                aliases.remove(&result);
                promotions.push((result, PtrKind::SliceCursor(false)));
                promotions.extend(aliases.into_iter().map(|id| (id, PtrKind::Slice(false))));
            }
        }
        for (id, kind) in promotions {
            self.set_ownership_binding(id, kind, DecisionReason::ArrayBorrowPromotedShared);
        }
    }

    // A search result can advance and then become the next input. Trace
    // its sources (including any fallback) back to a single borrowed buffer.
    fn search_suffixes(&self, result: HirId) -> Option<FxHashSet<HirId>> {
        use hir::ExprKind as E;
        let tcx = self.tcx;
        let hir::Node::LetStmt(binding) = tcx.parent_hir_node(result) else { return None };
        let types = tcx.typeck(result.owner);
        let ty = types.node_type(result);
        let ty::RawPtr(elem, _) = ty.kind() else { return None };
        if !ty_is_byte_sized_raw_inner(*elem) {
            return None;
        }
        // Either initialize a new result from the search or replace the
        // input cursor itself with each successive match.
        let init = hir_unwrap_casts(binding.init?);
        let array_base = |e: &'tcx hir::Expr<'tcx>| {
            let E::MethodCall(m, a, [], _) = e.kind else { return None };
            (matches!(m.ident.as_str(), "as_ptr" | "as_mut_ptr")
                && matches!(types.expr_ty(a).kind(), ty::Array(t, _) if t == elem))
            .then_some(a)
        };
        let in_place = array_base(init).is_some();
        let call = if in_place {
            path_uses(tcx, Res::Local(result))
                .into_iter()
                .find_map(|path| {
                    let E::Assign(lhs, rhs, _) = parent_expr(tcx, path)?.kind else { return None };
                    (lhs.hir_id == path).then(|| hir_unwrap_casts(rhs))
                })?
        } else {
            init
        };
        let E::Call(_, [input, _, len]) = call.kind else { return None };
        let input = hir_unwrap_casts(input);
        let is_match = |value: &hir::Expr<'_>| hir_unwrap_casts(value).hir_id == call.hir_id;
        if utils::hir::foreign_name(tcx, call)?.as_str() != "memchr"
            || !matches!(types.expr_ty(call).kind(), ty::RawPtr(t, _) if t.is_c_void(tcx))
            || (in_place && utils::hir::local_id(input) != Some(result))
        {
            return None;
        }
        let block = |id| {
            tcx.hir_parent_iter(id)
                .find_map(|(id, node)| matches!(node, hir::Node::Block(_)).then_some(id))
        };
        let mut pending = vec![result];
        if in_place
            && let E::MethodCall(m, end, [_], _) = hir_unwrap_casts(len).kind
            && m.ident.as_str() == "offset_from"
        {
            pending.push(utils::hir::local_id(end)?);
        }
        let mut aliases = FxHashSet::default();
        let mut sources = FxHashSet::default();
        let mut reads = vec![];
        let mut root = None;
        let mut start = input.span.lo();
        let mut end = input.span.hi();
        while let Some(id) = pending.pop() {
            if !aliases.insert(id) {
                continue;
            }
            let hir::Node::LetStmt(local) = tcx.parent_hir_node(id) else { return None };
            if byte_slice_arrays::captured(tcx, id) {
                return None;
            }
            let mut values = vec![local.init?];
            start = start.min(local.span.lo());
            let scope = block(id)?;
            // Include the whole block since a loop may read the alias again.
            end = end.max(tcx.hir_span(scope).hi());
            for path in path_uses(tcx, Res::Local(id)) {
                match parent_expr(tcx, path).map(|e| e.kind) {
                    Some(E::Assign(lhs, rhs, _)) if lhs.hir_id == path => values.push(rhs),
                    // A match is nonempty, but advancing it may reach the end.
                    Some(E::MethodCall(m, _, [], _))
                        if m.ident.as_str() == "is_null"
                            && id == result
                            && is_match(values.last()?)
                            && block(path) == block(call.hir_id) => {}
                    _ => reads.push(path),
                }
            }
            if id == result && is_match(values.last()?) {
                return None;
            }
            for mut value in values {
                if is_match(value) {
                    value = input;
                }
                if let E::MethodCall(m, p, [n], _) = value.kind
                    && matches!(m.ident.as_str(), "offset" | "add")
                    && !hir_expr_is_syntactically_negative(tcx, n)
                {
                    value = p;
                }
                let array = array_base(value);
                let value = array.unwrap_or(value);
                let src = utils::hir::local_id(value)?;
                if array.is_none() && types.node_type(src) != ty {
                    return None;
                }
                sources.insert(value.hir_id);
                if array.is_some()
                    || src != result
                        && matches!(
                            self.effective_ptr_kind(src),
                            Some(PtrKind::Slice(_) | PtrKind::SliceCursor(_))
                        )
                {
                    if root.replace(src).is_some_and(|prev| prev != src) {
                        return None;
                    }
                } else {
                    pending.push(src);
                }
            }
        }
        let root = root?;
        if byte_slice_arrays::captured(tcx, root) {
            return None;
        }
        reads.extend(
            path_uses(tcx, Res::Local(root))
                .into_iter()
                .filter(|&p| (start..end).contains(&tcx.hir_span(p).lo())),
        );
        for path in reads {
            if sources.contains(&path) || self.shared_call_arg(path) {
                continue;
            }
            match parent_expr(tcx, path)?.kind {
                E::Binary(op, a, b)
                    if op.node.is_comparison()
                        && [a, b].iter().all(|e| {
                            utils::hir::local_id(e).is_some_and(|id| {
                                (in_place || id != result) && (aliases.contains(&id) || id == root)
                            })
                        }) => {}
                E::MethodCall(m, _, [_], _) if m.ident.as_str() == "offset_from" => {}
                _ => return None,
            }
        }
        Some(aliases)
    }

    pub(super) fn infer_comparison_endpoints(
        &mut self,
        program: &RustProgram<'tcx>,
        exposed: &FxHashSet<String>,
    ) {
        let tcx = self.tcx;
        let mut addresses = FxHashSet::default();
        let mut pending: Vec<&hir::Expr<'tcx>> = Vec::new();
        for &did in &program.functions {
            for param in tcx.hir_body_owned_by(did).params {
                let hir::PatKind::Binding(_, id, _, _) = param.pat.kind else { continue };
                if !self.endpoint_candidate(id) {
                    continue;
                }
                let uses = path_uses(tcx, Res::Local(id));
                if uses.is_empty()
                    || !uses.into_iter().all(|path| {
                        let Some(hir::ExprKind::Binary(op, a, b)) =
                            parent_expr(tcx, path).map(|e| e.kind)
                        else {
                            return false;
                        };
                        let other = if a.hir_id == path { b } else { a };
                        op.node.is_comparison()
                            && hir_unwrapped_local_id(other)
                                .and_then(|id| self.effective_ptr_kind(id))
                                .is_some_and(|k| {
                                    matches!(k, PtrKind::Slice(_) | PtrKind::SliceCursor(_))
                                })
                    })
                {
                    continue;
                }

                self.follow_endpoint_calls(id, exposed, &mut pending);
            }
        }
        // Work back through the caller's temporaries, stopping at the first
        // value that has any ordinary data use.
        while let Some(expr) = pending.pop() {
            if !addresses.insert(expr.hir_id) {
                continue;
            }
            if let hir::ExprKind::MethodCall(method, receiver, [_], _) = expr.kind
                && matches!(method.ident.as_str(), "offset" | "add" | "sub")
                && matches!(
                    tcx.typeck(expr.hir_id.owner).expr_ty(receiver).kind(),
                    ty::RawPtr(..)
                )
            {
                self.endpoint_offsets.insert(expr.hir_id);
                pending.push(receiver);
            }
            let Some(id) = hir_unwrapped_local_id(expr) else { continue };
            if !self.endpoint_candidate(id) {
                continue;
            }
            let uses = path_uses(tcx, Res::Local(id));
            let hir::Node::LetStmt(binding) = tcx.parent_hir_node(id) else {
                if uses.iter().all(|path| addresses.contains(path)) {
                    self.follow_endpoint_calls(id, exposed, &mut pending);
                }
                continue;
            };
            let mut values = Vec::from_iter(binding.init);
            if uses.into_iter().all(|path| {
                if addresses.contains(&path) {
                    return true;
                }
                if let Some(hir::ExprKind::Assign(lhs, rhs, _)) =
                    parent_expr(tcx, path).map(|e| e.kind)
                    && lhs.hir_id == path
                {
                    values.push(rhs);
                    return true;
                }
                false
            }) {
                self.set_ownership_binding(id, PtrKind::Raw(false), DecisionReason::SliceEndpoint);
                pending.extend(values);
            }
        }
    }

    fn endpoint_candidate(&self, id: HirId) -> bool {
        matches!(
            self.effective_ptr_kind(id),
            Some(PtrKind::Ref(false) | PtrKind::OptRef(false))
        ) && matches!(
            self.tcx.typeck(id.owner).node_type(id).kind(),
            ty::RawPtr(_, Mutability::Not)
        )
    }

    fn follow_endpoint_calls(
        &mut self,
        id: HirId,
        exposed: &FxHashSet<String>,
        pending: &mut Vec<&'tcx hir::Expr<'tcx>>,
    ) {
        let tcx = self.tcx;
        let Some((did, index)) = param_index_for_binding(tcx, id) else { return };
        if is_c_exposed_fn(tcx, did, exposed) {
            return;
        }
        let calls = path_uses(tcx, Res::Def(DefKind::Fn, did.to_def_id()));
        let Some(args) = calls
            .into_iter()
            .map(|path| {
                let hir::ExprKind::Call(func, args) = parent_expr(tcx, path)?.kind else {
                    return None;
                };
                if func.hir_id != path {
                    return None;
                }
                args.get(index)
            })
            .collect::<Option<Vec<_>>>()
        else {
            return;
        };
        if !args.is_empty() && force_signature_input_raw_for_binding(tcx, &mut self.sig_decs, id) {
            self.set_ownership_binding(id, PtrKind::Raw(false), DecisionReason::SliceEndpoint);
            pending.extend(args);
        }
    }

    // Compute the address before creating the exclusive reborrow for
    // scan(p, p.offset(n)). The first argument is just a local read.
    pub(super) fn endpoint_borrows_first_arg(&self, args: &[hir::Expr<'tcx>]) -> bool {
        let [start, end] = args else { return false };
        if self.endpoint_offsets.contains(&end.hir_id)
            && let hir::ExprKind::MethodCall(_, base, ..) = end.kind
            && let Some(id) = hir_unwrapped_local_id(start)
            && hir_unwrapped_local_id(base) == Some(id)
        {
            return matches!(
                self.effective_ptr_kind(id),
                Some(PtrKind::Slice(true) | PtrKind::SliceCursor(true))
            );
        }
        false
    }

    pub(super) fn transform_endpoint_offset(&self, expr: &mut Expr, hir: &hir::Expr<'tcx>) -> bool {
        if !self.endpoint_offsets.contains(&hir.hir_id) {
            return false;
        }
        let ExprKind::MethodCall(call) = &mut unwrap_paren_mut(expr).kind else { return false };
        let hir::ExprKind::MethodCall(method, receiver, ..) = hir.kind else { return false };
        self.transform_rhs(&mut call.receiver, receiver, PtrKind::Raw(false));
        call.seg.ident.name = Symbol::intern(&format!("wrapping_{}", method.ident));
        true
    }
}
