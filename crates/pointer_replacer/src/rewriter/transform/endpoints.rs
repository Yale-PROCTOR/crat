//! A loop can compare a slice's address against an end sentinel. The end
//! may be one past the array, and a look-ahead bound may precede its start.
//! Do not materialize a reference or index into the array at either position.
use super::*;

// Identify the storage independently of the pointer casts and the direction
// of the borrow. Indexed projections must use the same unchanged subscript.
#[derive(Clone, Copy, PartialEq, Eq)]
struct SearchBase {
    local: HirId,
    index: Option<HirId>,
    field: Option<Symbol>,
}

impl SearchBase {
    fn of(mut value: &hir::Expr<'_>) -> Option<Self> {
        use hir::ExprKind as E;
        let mut field = None;
        let mut index = None;
        if let E::Field(base, name) = value.kind {
            field = Some(name.name);
            value = base;
            if let E::Unary(UnOp::Deref, ptr) = base.kind {
                value = ptr;
                if let E::MethodCall(m, root, [i], _) = ptr.kind
                    && matches!(m.ident.as_str(), "offset" | "add")
                {
                    let i = if let E::Cast(inner, _) = i.kind {
                        inner
                    } else {
                        i
                    };
                    index = Some(utils::hir::local_id(i)?);
                    value = root;
                }
            }
        }
        Some(Self {
            local: utils::hir::local_id(value)?,
            index,
            field,
        })
    }
}

#[derive(Default)]
pub(super) struct SearchBorrows {
    pub(super) shared: FxHashSet<HirId>,
    pub(super) owners: FxHashMap<HirId, (Symbol, Stmt)>,
    pub(super) derefs: FxHashMap<HirId, Symbol>,
}

fn forward_base<'a>(tcx: TyCtxt<'_>, value: &'a hir::Expr<'a>) -> &'a hir::Expr<'a> {
    let value = hir_unwrap_casts(value);
    if let hir::ExprKind::MethodCall(m, p, [n], _) = value.kind
        && matches!(m.ident.as_str(), "offset" | "add")
        && !hir_expr_is_syntactically_negative(tcx, n)
    {
        hir_unwrap_casts(p)
    } else {
        value
    }
}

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
        let mut borrows = SearchBorrows::default();
        for &result in self.ptr_kinds.keys() {
            if let Some((aliases, nullable)) = self.search_suffixes(result, &mut borrows) {
                promotions.extend(aliases.into_iter().map(|id| {
                    let kind = if id == result && nullable {
                        PtrKind::SliceCursor(false)
                    } else {
                        PtrKind::Slice(false)
                    };
                    (id, kind)
                }));
            }
        }
        self.search_borrows = borrows;
        for (id, kind) in promotions {
            self.set_ownership_binding(id, kind, DecisionReason::ArrayBorrowPromotedShared);
        }
    }

    // A search result can advance and then become the next input. Trace
    // its sources (including any fallback) back to a single borrowed buffer.
    fn search_suffixes(
        &self,
        result: HirId,
        borrows: &mut SearchBorrows,
    ) -> Option<(FxHashSet<HirId>, bool)> {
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
        let array_base = |e: &'tcx hir::Expr<'tcx>| match e.kind {
            E::MethodCall(m, a, [], _)
                if matches!(m.ident.as_str(), "as_ptr" | "as_mut_ptr")
                    && matches!(types.expr_ty(a).kind(), ty::Array(t, _) if t == elem) =>
            {
                Some(a)
            }
            E::Field(..)
                if matches!(types.expr_ty(e).kind(), ty::RawPtr(t, _) if t == elem)
                    && self.field_ptr_kind(hir_struct_field_slot(tcx, e)?)
                        == Some(PtrKind::BoxedSlice) =>
            {
                Some(e)
            }
            _ => None,
        };
        let in_place = array_base(init).is_some()
            || utils::hir::local_id(init).is_some()
            || hir_is_null_like_ptr_arg(tcx, init);
        let call = if in_place {
            path_uses(tcx, Res::Local(result))
                .into_iter()
                .find_map(|path| {
                    let E::Assign(lhs, rhs, _) = parent_expr(tcx, path)?.kind else { return None };
                    let value = forward_base(tcx, rhs);
                    (lhs.hir_id == path && matches!(value.kind, E::Call(..))).then_some(value)
                })?
        } else {
            init
        };
        let E::Call(_, [input, _, rest @ ..]) = call.kind else { return None };
        let input = hir_unwrap_casts(input);
        let is_match = |value: &hir::Expr<'_>| hir_unwrap_casts(value).hir_id == call.hir_id;
        let symbol = utils::hir::foreign_c_symbol(tcx, utils::hir::called_function(call)?)?;
        let nullable = match (symbol.as_str(), rest) {
            ("memchr", [_]) => true,
            ("rawmemchr", []) if in_place => false,
            _ => return None,
        };
        if !matches!(types.expr_ty(call).kind(), ty::RawPtr(t, _) if t.is_c_void(tcx))
            || (in_place && utils::hir::local_id(input) != Some(result))
        {
            return None;
        }
        let block = |id| {
            tcx.hir_parent_iter(id)
                .find_map(|(id, node)| matches!(node, hir::Node::Block(_)).then_some(id))
        };
        let mut pending = vec![result];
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
            let mut limits = vec![];
            let mut values = local
                .init
                .filter(|v| !hir_is_null_like_ptr_arg(tcx, v))
                .into_iter()
                .collect::<Vec<_>>();
            let mut scope = block(id)?;
            if !in_place {
                end = end.max(tcx.hir_span(scope).hi());
            }
            for path in path_uses(tcx, Res::Local(id)) {
                // This path initialized a cursor already in the worklist.
                if sources.contains(&path) {
                    continue;
                }
                let parent = parent_expr(tcx, path)?;
                if values.is_empty() {
                    // A late initializer must dominate every use.
                    let E::Assign(lhs, _, _) = parent.kind else { return None };
                    if lhs.hir_id != path
                        || !matches!(tcx.parent_hir_node(parent.hir_id), hir::Node::Stmt(_))
                    {
                        return None;
                    }
                    scope = block(path)?;
                }
                // A use nested in a branch or loop can be repeated. Include
                // its whole statement in the block that initialized the view.
                let stmt = tcx
                    .hir_parent_id_iter(path)
                    .find(|&id| tcx.parent_hir_id(id) == scope)?;
                end = end.max(tcx.hir_span(stmt).hi());
                let limit = match parent.kind {
                    E::Assign(lhs, rhs, _) if lhs.hir_id == path => {
                        values.push(rhs);
                        continue;
                    }
                    // A match is nonempty, but advancing it may reach the end.
                    E::MethodCall(m, _, [], _)
                        if nullable
                            && m.ident.as_str() == "is_null"
                            && id == result
                            && is_match(values.last()?)
                            && block(path) == block(call.hir_id) =>
                    {
                        continue;
                    }
                    E::MethodCall(m, limit, [arg], _)
                        if in_place && m.ident.as_str() == "offset_from" && arg.hir_id == path =>
                    {
                        limit
                    }
                    // A sentinel search can also compare the result to the
                    // end of the payload before advancing past the delimiter.
                    E::Binary(op, a, b) if !nullable && op.node.is_comparison() => {
                        if a.hir_id == path { b } else { a }
                    }
                    _ => {
                        reads.push(path);
                        continue;
                    }
                };
                if let Some(limit) = hir_unwrapped_local_id(limit) {
                    pending.push(limit);
                } else {
                    limits.push(limit);
                }
            }
            if id == result && is_match(values.last()?) {
                return None;
            }
            for original in values.into_iter().chain(limits) {
                start = start.min(original.span.lo());
                let mut value = forward_base(tcx, original);
                // A rawmemchr suffix has no prefix to move back into. libc
                // also needs a literal skip when it fuses the search and step.
                if !nullable
                    && let E::MethodCall(_, _, [n], _) = hir_unwrap_casts(original).kind
                    && !matches!(n.kind, E::Lit(_))
                    && (is_match(value)
                        || !matches!(types.expr_ty(hir_unwrap_casts(n)).kind(), ty::Uint(_)))
                {
                    return None;
                }
                if is_match(value) {
                    if nullable && !is_match(original) {
                        return None;
                    }
                    value = forward_base(tcx, input);
                }
                let array = array_base(value);
                let value = array.unwrap_or(value);
                let src = SearchBase::of(value)?;
                if array.is_none() && (src.field.is_some() || types.node_type(src.local) != ty) {
                    return None;
                }
                sources.insert(value.hir_id);
                if array.is_some()
                    || !in_place
                        && src.local != result
                        && matches!(
                            self.effective_ptr_kind(src.local),
                            Some(PtrKind::Slice(_) | PtrKind::SliceCursor(_))
                        )
                {
                    if root.replace(src).is_some_and(|prev| prev != src) {
                        return None;
                    }
                } else {
                    pending.push(src.local);
                }
            }
        }
        let root = root?;
        if byte_slice_arrays::captured(tcx, root.local) {
            return None;
        }
        let live = start..end;
        if root.field.is_none() {
            reads.extend(
                path_uses(tcx, Res::Local(root.local))
                    .into_iter()
                    .filter(|&p| live.contains(&tcx.hir_span(p).lo())),
            );
        }
        for path in reads {
            if sources.contains(&path) || self.shared_call_arg(path) {
                continue;
            }
            match parent_expr(tcx, path)?.kind {
                E::Binary(op, a, b)
                    if op.node.is_comparison()
                        && [a, b].iter().all(|e| {
                            utils::hir::local_id(e).is_some_and(|id| {
                                (in_place || id != result)
                                    && (aliases.contains(&id) || id == root.local)
                            })
                        }) => {}
                E::MethodCall(m, _, [_], _) if m.ident.as_str() == "offset_from" => {}
                _ => return None,
            }
        }
        if root.field.is_some() {
            self.borrow_search_field(root, live, sources, borrows)?;
        }
        Some((aliases, nullable))
    }

    // A projected array may be read through several pointer spellings.
    // Accept only those projections plus independent scalar counters.
    fn borrow_search_field(
        &self,
        root: SearchBase,
        live: std::ops::Range<rustc_span::BytePos>,
        sources: FxHashSet<HirId>,
        borrows: &mut SearchBorrows,
    ) -> Option<()> {
        use hir::ExprKind as E;
        let tcx = self.tcx;
        let types = tcx.typeck(root.local.owner);
        if let Some(index) = root.index
            && path_uses(tcx, Res::Local(index)).into_iter().any(|p| {
                live.contains(&tcx.hir_span(p).lo())
                    && !matches!(self.expr_ctx(tcx.hir_expect_expr(p)), ExprCtx::Rvalue)
            })
        {
            return None;
        }
        let mut derefs = vec![];
        let mut writes_sibling = false;
        let uses = path_uses(tcx, Res::Local(root.local));
        for &path in &uses {
            if !live.contains(&tcx.hir_span(path).lo()) {
                continue;
            }
            let (field, base) = tcx.hir_parent_iter(path).find_map(|(_, node)| {
                let hir::Node::Expr(e) = node else { return None };
                let E::Field(base, _) = e.kind else { return None };
                Some((e, base))
            })?;
            let place = SearchBase::of(field)?;
            if place.local != root.local || place.index != root.index {
                return None;
            }
            if place == root {
                if !sources.contains(&field.hir_id) {
                    return None;
                }
            } else if types.expr_ty(field).is_scalar() {
                match self.expr_ctx(field) {
                    ExprCtx::Rvalue => {}
                    ExprCtx::Lvalue => writes_sibling = true,
                    _ => return None,
                }
            } else {
                return None;
            }
            derefs.push(base.hir_id);
        }
        // Both as_deref_mut and taking an offset borrow the whole owner.
        // Select the record once so that Rust sees its disjoint fields.
        let kind = self.effective_ptr_kind(root.local);
        if writes_sibling
            && (root.index.is_some()
                || matches!(kind, Some(PtrKind::OptBox | PtrKind::OptRef(true))))
        {
            // A previous pointer can still borrow the same collection.
            for path in uses
                .into_iter()
                .filter(|&p| tcx.hir_span(p).lo() < live.start)
            {
                if let Some(id) = tcx
                    .hir_parent_iter(path)
                    .take_while(|(_, node)| matches!(node, hir::Node::Expr(_)))
                    .find_map(|(id, _)| array_views::view_binding(tcx, id))
                    && ty_is_raw_byte_pointer(types.node_type(id))
                    && path_uses(tcx, Res::Local(id))
                        .into_iter()
                        .any(|p| tcx.hir_span(p).lo() >= live.start)
                {
                    return None;
                }
            }
            let stmt = tcx
                .hir_parent_iter(*derefs.first()?)
                .find_map(|(id, node)| matches!(node, hir::Node::Stmt(_)).then_some(id))?;
            if borrows.owners.contains_key(&stmt)
                || derefs.iter().any(|id| borrows.derefs.contains_key(id))
            {
                return None;
            }
            let mut names = super::super::epoch_split::existing_names(
                tcx,
                tcx.hir_body_owned_by(root.local.owner.def_id),
            );
            names.extend(borrows.owners.values().map(|(name, _)| name.to_string()));
            let name = super::super::epoch_split::fresh_name("__scan_owner", &mut names);
            let owner = tcx.hir_name(root.local);
            let borrow = if let Some(index) = root.index {
                let index = tcx.hir_name(index);
                let access = match kind? {
                    PtrKind::BoxedSlice | PtrKind::Slice(true) | PtrKind::SliceCursor(true) => "",
                    PtrKind::OptBoxedSlice => ".as_deref_mut().unwrap()",
                    _ => return None,
                };
                utils::stmt!("let {name} = &mut {owner}{access}[{index} as usize];")
            } else {
                utils::stmt!("let {name} = {owner}.as_deref_mut().unwrap();")
            };
            borrows.owners.insert(stmt, (name, borrow));
            borrows.derefs.extend(derefs.into_iter().map(|d| (d, name)));
        }
        borrows.shared.extend(sources);
        Some(())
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
