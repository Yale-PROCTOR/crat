//! Borrow individual elements or suffixes of a resized array. Choose shared
//! or mutable access at each use of a pointer-returning getter.
use super::*;

pub(super) struct View {
    pub(super) method: LocalDefId,
    base: Symbol,
    index: Option<Symbol>,
    optional: bool,
    calls: Vec<(HirId, bool, Option<HirId>)>,
    returns: Vec<ReturnedView>,
}

pub(super) struct ReturnedView {
    function: LocalDefId,
    input: usize,
    bindings: FxHashSet<HirId>,
}

#[derive(Default)]
pub(super) struct ArrayViews {
    methods: FxHashMap<LocalDefId, View>,
    pub(super) indexed_sources: FxHashMap<HirId, HirId>,
    pub(super) calls: FxHashMap<HirId, bool>,
    pub(super) c_strings: FxHashSet<HirId>,
    pub(super) returned: FxHashMap<LocalDefId, (usize, PtrKind)>,
}

// A C record copied into a lookup shares its allocation with the caller.
// After promotion, moving the record would drop that allocation on return.
pub(super) fn lookup_receiver(tcx: TyCtxt<'_>, field: HirId) -> Option<HirId> {
    let hir::ExprKind::Field(base, _) = tcx.hir_expect_expr(field).kind else { return None };
    let param = utils::hir::local_id(base)?;
    let (did, _) = param_index_for_binding(tcx, param)?;
    let typeck = tcx.typeck(did);
    let ty::RawPtr(elem, _) = typeck.node_type(field).kind() else { return None };
    let output = tcx
        .fn_sig(did)
        .instantiate_identity()
        .skip_binder()
        .output();
    (typeck.node_type(param).is_adt() && matches!(output.kind(), ty::RawPtr(t, _) if t == elem))
        .then_some(param)
}

fn indexed_owner(
    tcx: TyCtxt<'_>,
    value: &hir::Expr<'_>,
    slot: StructFieldSlot,
) -> Option<(HirId, HirId)> {
    let ptr = hir_unwrap_addr_of_deref(hir_unwrap_casts(value));
    let hir::ExprKind::MethodCall(m, field, [_], _) = ptr.kind else { return None };
    let hir::ExprKind::Field(base, _) = field.kind else { return None };
    if !matches!(m.ident.as_str(), "add" | "offset") || hir_struct_field_slot(tcx, field)? != slot {
        return None;
    }
    Some((utils::hir::local_id(base)?, field.hir_id))
}

pub(super) fn view_binding(tcx: TyCtxt<'_>, call: HirId) -> Option<HirId> {
    match tcx.parent_hir_node(call) {
        hir::Node::LetStmt(local) => {
            let hir::PatKind::Binding(_, id, _, None) = local.pat.kind else { return None };
            Some(id)
        }
        hir::Node::Expr(hir::Expr {
            kind: hir::ExprKind::Assign(lhs, _, _),
            ..
        }) => utils::hir::local_id(lhs),
        _ => None,
    }
}

// A saved view can also come from a raw string in the other arm of
// an if. Require a length read immediately after that assignment.
fn preceding_string(tcx: TyCtxt<'_>, binding: HirId, getter: HirId) -> Option<HirId> {
    use hir::ExprKind as E;
    let uses = path_uses(tcx, Res::Local(binding));
    let count = uses
        .iter()
        .take_while(|&&id| tcx.hir_span(id).lo() < tcx.hir_span(getter).hi())
        .count();
    let [first, second, last] = uses[..count] else { return None };
    let assign = parent_expr(tcx, first)?;
    let length = parent_expr(tcx, second)?;
    let E::Assign(dst, rhs, _) = assign.kind else { return None };
    let ty::RawPtr(elem, _) = tcx.typeck(binding.owner).expr_ty(rhs).kind() else { return None };
    if dst.hir_id != first
        || *elem != tcx.types.i8
        || !matches!(rhs.kind, E::MethodCall(..))
        || !hir_call_matches_foreign_name(tcx, length, "strlen")
    {
        return None;
    }
    tcx.hir_parent_iter(getter).find_map(|(_, node)| {
        let hir::Node::Expr(expr) = node else { return None };
        let E::If(_, then, Some(other)) = expr.kind else { return None };
        let E::Block(block, _) = then.kind else { return None };
        let [a, b, ..] = block.stmts else { return None };
        (a.span.contains(assign.span)
            && b.span.contains(length.span)
            && other.span.contains(tcx.hir_span(last)))
        .then_some(rhs.hir_id)
    })
}

fn view_receiver<'a>(call: &'a hir::Expr<'a>) -> Option<&'a hir::Expr<'a>> {
    match call.kind {
        hir::ExprKind::MethodCall(_, owner, [], _) | hir::ExprKind::Call(_, [owner]) => Some(owner),
        _ => None,
    }
}

// A scalar field read can precede the mutable view borrow in a fill.
// Keep this check shared by the owner analysis and the call rewrite.
pub(super) fn fill_view(tcx: TyCtxt<'_>, expr: &hir::Expr<'_>) -> Option<HirId> {
    let hir::ExprKind::Call(_, [dst, value, count]) = expr.kind else { return None };
    let mut view = hir_unwrap_casts(dst);
    if let hir::ExprKind::MethodCall(seg, base, [], _) = view.kind
        && seg.ident.as_str() == "cast"
        && hir_expr_ty_is_raw_ptr(tcx, base)
    {
        view = base;
    }
    let base = view_receiver(view)?;
    let count = hir_unwrap_casts(count);
    let owner = match count.kind {
        hir::ExprKind::MethodCall(method, lhs, [rhs], _)
            if method.ident.as_str() == "wrapping_sub"
                && tcx.typeck(expr.hir_id.owner).expr_ty(lhs).is_integral() =>
        {
            let (owner, _) = hir_top_level_field_projection_use(lhs)?;
            if hir_top_level_field_projection_use(rhs)?.0 != owner {
                return None;
            }
            owner
        }
        _ => hir_top_level_field_projection_use(count)?.0,
    };
    (hir_whole_ptr_root(base) == Some(owner)
        && tcx.typeck(expr.hir_id.owner).expr_ty(count).is_integral()
        && matches!(
            hir_unwrap_casts(value).kind,
            hir::ExprKind::Path(_) | hir::ExprKind::Lit(_)
        )
        && matches!(tcx.parent_hir_node(expr.hir_id), hir::Node::Stmt(_))
        && hir_call_matches_foreign_name(tcx, expr, "memset"))
    .then_some(view.hir_id)
}

pub(super) fn tail<'a>(mut e: &'a hir::Expr<'a>) -> Option<&'a hir::Expr<'a>> {
    loop {
        e = match e.kind {
            hir::ExprKind::Block(block, _) if block.stmts.is_empty() => block.expr?,
            hir::ExprKind::Block(block, _) if block.expr.is_none() => {
                let [stmt] = block.stmts else { return None };
                let hir::StmtKind::Semi(expr) = stmt.kind else { return None };
                expr
            }
            hir::ExprKind::Ret(Some(e)) => e,
            _ => return Some(e),
        };
    }
}

// The getter may be a method or a free function. Taking its address
// (or calling the method via UFCS) would keep the old signature alive.
struct Calls<'tcx> {
    tcx: TyCtxt<'tcx>,
    method: LocalDefId,
    calls: Vec<&'tcx hir::Expr<'tcx>>,
    escapes: bool,
}

impl<'tcx> Visitor<'tcx> for Calls<'tcx> {
    fn visit_expr(&mut self, e: &'tcx hir::Expr<'tcx>) {
        let did = self.method.to_def_id();
        match e.kind {
            hir::ExprKind::MethodCall(seg, ..) if seg.ident.name == self.tcx.item_name(did) => {
                if self
                    .tcx
                    .typeck(e.hir_id.owner)
                    .type_dependent_def_id(e.hir_id)
                    == Some(did)
                {
                    self.calls.push(e);
                }
            }
            hir::ExprKind::Path(ref path) => {
                if self
                    .tcx
                    .typeck(e.hir_id.owner)
                    .qpath_res(path, e.hir_id)
                    .opt_def_id()
                    == Some(did)
                {
                    if let Some(call) = parent_expr(self.tcx, e.hir_id)
                        && let hir::ExprKind::Call(callee, [_]) = call.kind
                        && callee.hir_id == e.hir_id
                        && self.tcx.def_kind(did) == DefKind::Fn
                    {
                        self.calls.push(call);
                    } else {
                        self.escapes = true;
                    }
                }
            }
            _ => {}
        }
        intravisit::walk_expr(self, e);
    }
}

impl<'tcx> TransformVisitor<'_, 'tcx> {
    pub(super) fn shared_element_view(
        &self,
        param: HirId,
        slot: StructFieldSlot,
        exposed: &FxHashSet<String>,
    ) -> Option<ReturnedView> {
        use hir::ExprKind as E;
        let tcx = self.tcx;
        let (function, input) = param_index_for_binding(tcx, param)?;
        let sig = self.sig_decs.data.get(&function)?;
        if sig.signature_locked
            || sig.output_dec != Some(PtrKind::Raw(false))
            || tcx.codegen_fn_attrs(function).contains_extern_indicator()
            || is_c_exposed_fn(tcx, function, exposed)
            || byte_slice_arrays::captured(tcx, param)
        {
            return None;
        }
        let typeck = tcx.typeck(function);
        let mut returned = FxHashSet::default();
        for value in return_values(tcx, function)? {
            if typeck.expr_ty(value).is_never() || hir_is_null_like_ptr_arg(tcx, value) {
                continue;
            }
            let (base, field) = indexed_owner(tcx, value, slot)?;
            if base != param {
                return None;
            }
            returned.insert(field);
        }
        if returned.is_empty() {
            return None;
        }
        for path in path_uses(tcx, Res::Local(param)) {
            let field = parent_expr(tcx, path)?;
            if !matches!(field.kind, E::Field(..))
                || !matches!(self.expr_ctx(field), ExprCtx::Rvalue)
            {
                return None;
            }
            if returned.contains(&field.hir_id) || typeck.expr_ty(field).is_numeric() {
                continue;
            }
            if hir_struct_field_slot(tcx, field)? != slot {
                return None;
            }
            // C2Rust passes &mut *array.offset(i) even to read-only helpers.
            let offset = parent_expr(tcx, field.hir_id)?;
            let deref = parent_expr(tcx, offset.hir_id)?;
            if !matches!(offset.kind, E::MethodCall(m, _, [_], _) if matches!(m.ident.as_str(), "add" | "offset"))
                || !matches!(deref.kind, E::Unary(UnOp::Deref, _))
            {
                return None;
            }
            match self.expr_ctx(deref) {
                ExprCtx::Rvalue => {}
                ExprCtx::ImmediatelyAddrTaken
                    if self.shared_call_arg(parent_expr(tcx, deref.hir_id)?.hir_id) => {}
                _ => return None,
            }
        }

        let mut bindings = FxHashSet::default();
        for path in path_uses(tcx, Res::Def(DefKind::Fn, function.to_def_id())) {
            let call = parent_expr(tcx, path)?;
            let E::Call(callee, args) = call.kind else { return None };
            let arg = args.get(input)?;
            let owner = utils::hir::local_id(arg)?;
            let id = view_binding(tcx, call.hir_id)?;
            let hir::Node::LetStmt(stmt) = tcx.parent_hir_node(id) else { return None };
            if callee.hir_id != path
                || byte_slice_arrays::captured(tcx, owner)
                || byte_slice_arrays::captured(tcx, id)
                || args
                    .iter()
                    .any(|a| a.hir_id != arg.hir_id && hir_local_ids_in_expr(a).contains(&owner))
                || stmt
                    .init
                    .is_some_and(|e| e.hir_id != call.hir_id && !hir_is_null_like_ptr_arg(tcx, e))
            {
                return None;
            }
            let mut start = call.span.hi();
            let mut end = start;
            let uses = path_uses(tcx, Res::Local(id));
            for &p in &uses {
                // Source order cannot bound a borrow carried across iterations.
                if tcx.hir_parent_iter(p).any(|(_, node)| {
                    matches!(node, hir::Node::Expr(e) if matches!(e.kind, E::Loop(..))
                        && !e.span.contains(stmt.span))
                }) {
                    return None;
                }
                let usage = parent_expr(tcx, p)?;
                match usage.kind {
                    E::Assign(lhs, rhs, _) if lhs.hir_id == p => {
                        if rhs.hir_id != call.hir_id && indexed_owner(tcx, rhs, slot)?.0 != owner {
                            return None;
                        }
                        start = start.min(rhs.span.hi());
                    }
                    E::MethodCall(m, _, [], _) if m.ident.as_str() == "is_null" => {}
                    E::Unary(UnOp::Deref, _) if matches!(self.expr_ctx(usage), ExprCtx::Rvalue) => {
                    }
                    _ => return None,
                }
                end = end.max(usage.span.hi());
            }
            // A branch that returns without reading the result again can
            // release the array before the successful path's last read.
            for p in path_uses(tcx, Res::Local(owner)) {
                let span = tcx.hir_span(p);
                if (start..end).contains(&span.lo())
                    && !call.span.contains(span)
                    && !tcx.hir_parent_iter(p).any(|(_, node)| {
                        let hir::Node::Block(block) = node else { return false };
                        matches!(block.stmts.last().map(|s| s.kind),
                            Some(hir::StmtKind::Semi(e)) if matches!(e.kind, E::Ret(_)))
                            && !uses.iter().any(|&id| block.span.contains(tcx.hir_span(id)))
                    })
                {
                    return None;
                }
            }
            bindings.insert(id);
        }
        (!bindings.is_empty()).then_some(ReturnedView {
            function,
            input,
            bindings,
        })
    }

    // A lookup returning the address of an element can lend it for the
    // lifetime of the input slice. All callers must use a single element.
    pub(super) fn infer_indexed_borrow(&mut self, did: LocalDefId) -> Option<()> {
        use hir::ExprKind as E;
        let tcx = self.tcx;
        let sig = self.sig_decs.data.get(&did)?;
        if sig.signature_locked || sig.output_dec != Some(PtrKind::Raw(true)) {
            return None;
        }
        let ty = tcx
            .fn_sig(did)
            .instantiate_identity()
            .skip_binder()
            .output();
        let ty::RawPtr(elem, Mutability::Mut) = *ty.kind() else { return None };
        hir_local_struct_did_from_ty(elem)?;
        let mut source = None;
        for value in return_values(tcx, did)? {
            let E::AddrOf(hir::BorrowKind::Ref, Mutability::Mut, place) =
                hir_unwrap_casts(value).kind
            else {
                return None;
            };
            let E::Unary(UnOp::Deref, pointer) = place.kind else { return None };
            let E::MethodCall(method, array, [_], _) = pointer.kind else { return None };
            let (_, index) = param_index_for_binding(tcx, hir_unwrapped_local_id(array)?)?;
            if !matches!(method.ident.as_str(), "add" | "offset")
                || sig.input_decs[index] != Some(PtrKind::Slice(true))
                || tcx.typeck(did).expr_ty(array) != ty
                || tcx.typeck(did).expr_ty(pointer) != ty
                || *source.get_or_insert(index) != index
            {
                return None;
            }
        }
        let index = source?;
        let paths = path_uses(tcx, Res::Def(DefKind::Fn, did.to_def_id()));
        if paths.is_empty() {
            return None;
        }
        let mut callers = Vec::new();
        for path in paths {
            let call = parent_expr(tcx, path)?;
            let E::Call(_, args) = call.kind else { return None };
            let array = args.get(index)?;
            let source = match array.kind {
                E::Field(..) => self
                    .resized_arrays
                    .fields
                    .get(&hir_struct_field_slot(tcx, array)?)
                    .copied(),
                E::Path(_) => self.effective_ptr_kind(hir_unwrapped_local_id(array)?),
                _ => None,
            };
            if hir_called_local_fn(tcx, call) != Some(did)
                || !matches!(source, Some(PtrKind::Slice(true) | PtrKind::BoxedSlice))
            {
                return None;
            }
            let end = if let hir::Node::LetStmt(stmt) = tcx.parent_hir_node(call.hir_id) {
                let hir::PatKind::Binding(_, id, _, _) = stmt.pat.kind else { return None };
                if byte_slice_arrays::captured(tcx, id) {
                    return None;
                }
                let uses = path_uses(tcx, Res::Local(id));
                let last = *uses.last()?;
                for p in uses {
                    match parent_expr(tcx, p)?.kind {
                        E::Unary(UnOp::Deref, _) => {}
                        E::Ret(_)
                            if p == last
                                && self.sig_decs.data.get(&id.owner.def_id)?.output_dec
                                    == Some(PtrKind::Raw(true)) => {}
                        _ => return None,
                    }
                }
                callers.push((id, array.hir_id));
                tcx.hir_span(last).hi()
            } else {
                let deref = parent_expr(tcx, call.hir_id)?;
                if !matches!(deref.kind, E::Unary(UnOp::Deref, _))
                    || !matches!(self.expr_ctx(deref), ExprCtx::Lvalue | ExprCtx::Rvalue)
                {
                    return None;
                }
                deref.span.hi()
            };
            if !resized_arrays::uninterrupted_borrow(tcx, array, end, &[]) {
                return None;
            }
        }
        let sig = self.sig_decs.data.get_mut(&did)?;
        let lifetime = *sig.input_lifetimes[index].get_or_insert_with(|| Symbol::intern("element"));
        let before = sig.output_dec;
        sig.set_output_dec(Some(PtrKind::Ref(true)));
        sig.output_lifetime = Some(lifetime);
        self.diagnostics.record(
            DecisionSubject::Return { did },
            DecisionStage::ReturnInference,
            before,
            sig.output_dec,
            DecisionReason::ReturnBorrowLifetimePlan,
            None,
        );
        for (id, array) in callers {
            self.array_views.indexed_sources.insert(id, array);
            self.set_ownership_binding(
                id,
                PtrKind::Ref(true),
                DecisionReason::ReturnBorrowLifetimePlan,
            );
        }
        Some(())
    }

    pub(super) fn shared_call_arg(&self, path: HirId) -> bool {
        self.view_use(path, None).is_some_and(|(write, _)| !write)
    }

    // An optional owner must be borrowed as a whole even to read a sibling field.
    pub(super) fn array_index_temp(
        &self,
        field: &hir::Expr<'tcx>,
        offset: &hir::Expr<'tcx>,
    ) -> Option<Symbol> {
        let owner = hir_projection_root_local_id(field)?;
        let shared_call = matches!(
            hir_unwrap_casts(offset).kind,
            hir::ExprKind::Call(_, args) if args.iter().any(|arg| {
                hir_unwrapped_local_id(arg) == Some(owner) && self.shared_call_arg(arg.hir_id)
            })
        );
        let field_read = matches!(
            self.effective_ptr_kind(owner),
            Some(PtrKind::OptBox | PtrKind::OptRef(true))
        ) && hir_field_projection_roots_in_expr(offset).contains(&owner);
        if !shared_call && !field_read {
            return None;
        }
        let mut names = [self.tcx.hir_name(owner).to_string()].into_iter().collect();
        Some(super::super::epoch_split::fresh_name("__index", &mut names))
    }

    pub(super) fn array_index_before_borrow(
        &self,
        e: &Expr,
        hir: &hir::Expr<'tcx>,
    ) -> Option<Expr> {
        let hir::ExprKind::MethodCall(seg, field, [offset], _) = hir.kind else { return None };
        if !matches!(seg.ident.as_str(), "add" | "offset") {
            return None;
        }
        let slot = self.promoted_field_slot_for_hir_field(field)?;
        let temp = self.array_index_temp(field, offset)?;
        let ExprKind::MethodCall(call) = &unwrap_paren(e).kind else { return None };
        let mut dst = pprust::expr_to_string(&call.receiver);
        match self.field_ptr_kind(slot)? {
            PtrKind::OptBoxedSlice => dst = format!("({dst}).as_deref_mut().unwrap()"),
            PtrKind::BoxedSlice | PtrKind::Slice(true) => (),
            _ => return None,
        }
        let index = pprust::expr_to_string(&call.args[0]);
        Some(utils::expr!(
            "*{{ let {temp} = ({index}) as usize; &mut ({dst})[{temp}] }}"
        ))
    }

    // Returning a candidate from an indexed search would borrow the whole
    // array across loop iterations. End the probe borrow at the predicate,
    // then borrow the matched element directly from the original parameter.
    pub(super) fn shorten_indexed_borrow(
        &self,
        body: &mut Block,
        span: rustc_span::Span,
        following: Option<&Stmt>,
    ) -> Option<()> {
        let [load, test, ..] = &mut body.stmts[..] else { return None };
        let StmtKind::Semi(assign) = &load.kind else { return None };
        let ExprKind::Assign(_, probe, _) = &assign.kind else { return None };
        let StmtKind::Expr(branch) = &mut test.kind else { return None };
        let ExprKind::If(_, then, None) = &mut branch.kind else { return None };
        let [ret] = &mut then.stmts[..] else { return None };
        let (StmtKind::Semi(ret) | StmtKind::Expr(ret)) = &mut ret.kind else { return None };
        let ExprKind::Ret(Some(value)) = &mut ret.kind else { return None };

        let tcx = self.tcx;
        let assignment = self.ast_to_hir.get_expr(assign.id, tcx)?;
        let hir::ExprKind::Assign(lhs, rhs, _) = assignment.kind else { return None };
        let candidate = hir_unwrapped_local_id(lhs)?;
        let did = candidate.owner.def_id;
        if self.effective_ptr_kind(candidate)? != PtrKind::OptRef(true)
            || self.sig_decs.data.get(&did)?.output_dec? != PtrKind::OptRef(true)
        {
            return None;
        }
        let hir::ExprKind::Ret(Some(result)) = self.ast_to_hir.get_expr(ret.id, tcx)?.kind else {
            return None;
        };
        if hir_unwrapped_local_id(result)? != candidate {
            return None;
        }
        let target = hir_unwrap_addr_of_deref(hir_unwrap_casts(rhs));
        let hir::ExprKind::MethodCall(method, array, [offset], _) = target.kind else {
            return None;
        };
        let typeck = tcx.typeck(did);
        if !matches!(method.ident.as_str(), "offset" | "add")
            || typeck.expr_ty(target) != typeck.expr_ty(lhs)
            || typeck.expr_ty(target) != typeck.expr_ty(result)
        {
            return None;
        }
        let (owner, field) = hir_array_field_ptr_alias(typeck, array)?;
        param_index_for_binding(tcx, owner)?;
        let unwrap = match self.effective_ptr_kind(owner)? {
            PtrKind::OptRef(true) => ".unwrap()",
            PtrKind::Ref(true) => "",
            _ => return None,
        };
        let index = hir_unwrapped_local_id(offset)?;
        if !typeck.node_type(index).is_integral() {
            return None;
        }
        let offset = hir_expr_verbatim_snippet(tcx, offset)?;
        let hir::ExprKind::If(guard, _, _) = self.ast_to_hir.get_expr(branch.id, tcx)?.kind else {
            return None;
        };
        // Replaying the lookup must use the same owner and index. The probe
        // is local to the iteration and cannot supply a value on fallthrough.
        let guard_ids = hir_local_ids_in_expr(guard);
        if guard_ids.contains(&owner) || guard_ids.contains(&index) {
            return None;
        }
        let mut live_out = false;
        for path in path_uses(tcx, Res::Local(candidate)) {
            let usage = tcx.hir_span(path);
            if usage.lo() >= span.hi() {
                live_out = true;
            } else if span.contains(usage)
                && path != lhs.hir_id
                && path != result.hir_id
                && !(guard.span.contains(usage) && self.borrow_only_use(path))
            {
                return None;
            }
        }
        if live_out {
            let StmtKind::Semi(next) = &following?.kind else { return None };
            let hir::ExprKind::Assign(dst, src, _) = self.ast_to_hir.get_expr(next.id, tcx)?.kind
            else {
                return None;
            };
            if hir_unwrapped_local_id(dst)? != candidate
                || hir_local_ids_in_expr(src).contains(&candidate)
            {
                return None;
            }
        }

        let name = tcx.hir_name(candidate);
        *load = utils::stmt!("let mut {name} = {};", pprust::expr_to_string(probe));
        **value = utils::expr!(
            "{}{unwrap}.{field}.get_mut(({offset}) as usize)",
            tcx.hir_name(owner)
        );
        Some(())
    }

    fn mutable_array_owner(&self, owner: HirId) -> bool {
        match self.tcx.typeck(owner.owner).node_type(owner).kind() {
            ty::Ref(_, _, m) | ty::RawPtr(_, m) => {
                m.is_mut()
                    && self
                        .effective_ptr_kind(owner)
                        .is_none_or(|kind| kind.is_mut())
            }
            _ => matches!(self.tcx.hir_node(owner), hir::Node::Pat(pat)
                if matches!(pat.kind, hir::PatKind::Binding(BindingMode(_, Mutability::Mut), ..))),
        }
    }

    // A direct use of a suffix obeys the same restrictions as a getter result.
    // Keep a saved element reference only if the borrow ends before reuse.
    pub(super) fn borrowed_array_use(&self, id: HirId) -> bool {
        if self.view_use(id, None).is_some() {
            return true;
        }
        let Some(init) = parent_expr(self.tcx, id) else { return false };
        let hir::ExprKind::MethodCall(_, base, _, _) = init.kind else { return false };
        let initializer = self.skip_identity_casts(init.hir_id);
        if base.hir_id != id
            || !matches!(self.tcx.parent_hir_node(initializer), hir::Node::LetStmt(_))
        {
            return false;
        }
        let Some(owner) = hir_projection_root_local_id(base) else { return false };
        let Some((write, Some(binding))) = self.view_use(id, Some(owner)) else { return false };
        matches!(self.effective_ptr_kind(binding), Some(PtrKind::Ref(m) | PtrKind::OptRef(m)) if m == write)
            && (!write || self.mutable_array_owner(owner))
    }

    pub(super) fn array_view(
        &self,
        slot: StructFieldSlot,
        field: HirId,
        kind: PtrKind,
        exposed: &FxHashSet<String>,
    ) -> Option<View> {
        let tcx = self.tcx;
        let method = field.owner.def_id;
        let (sig, generics) = match tcx.hir_node_by_def_id(method) {
            hir::Node::ImplItem(item) => {
                let hir::ImplItemKind::Fn(sig, _) = item.kind else { return None };
                if !sig.decl.implicit_self.has_implicit_self()
                    || tcx
                        .trait_id_of_impl(tcx.impl_of_method(method.to_def_id())?)
                        .is_some()
                {
                    return None;
                }
                (sig, item.generics)
            }
            hir::Node::Item(item) => {
                let hir::ItemKind::Fn { sig, generics, .. } = item.kind else { return None };
                if self.sig_decs.data.get(&method)?.signature_locked
                    || is_c_exposed_fn(tcx, method, exposed)
                    || tcx.def_kind(tcx.local_parent(method)) != DefKind::Mod
                {
                    return None;
                }
                (sig, generics)
            }
            _ => return None,
        };
        if generics
            .params
            .iter()
            .any(|p| !matches!(p.kind, hir::GenericParamKind::Lifetime { .. }))
            || sig.header.abi != rustc_abi::ExternAbi::Rust
            || sig.header.is_const()
            || tcx.codegen_fn_attrs(method).contains_extern_indicator()
        {
            return None;
        }
        let body = tcx.hir_body_owned_by(method);
        let [param] = body.params else { return None };
        let hir::PatKind::Binding(_, receiver, _, _) = param.pat.kind else { return None };
        let typeck = tcx.typeck(method);
        let is_method = sig.decl.implicit_self.has_implicit_self();
        let receiver_id = match typeck.node_type(receiver).kind() {
            ty::Ref(_, _, Mutability::Not) if is_method => hir_unwrapped_local_id,
            ty::RawPtr(ty, _) if hir_local_struct_did_from_ty(*ty) == Some(slot.struct_did) => {
                hir_direct_raw_deref_local_id
            }
            _ => return None,
        };
        let projection = |expr: &hir::Expr<'_>| {
            let hir::ExprKind::Field(base, name) = expr.kind else { return None };
            (receiver_id(base) == Some(receiver)).then_some(name.name)
        };
        let mut expr = tail(body.value)?;
        // An offset of zero also returns the allocation base. Only fold
        // this guard if both projections refer to the same receiver.
        let mut guard = None;
        if let hir::ExprKind::If(test, yes, Some(no)) = expr.kind {
            let hir::ExprKind::Binary(op, index, zero) = utils::hir::unwrap_drop_temps(test).kind
            else {
                return None;
            };
            if !utils::hir::is_null_pointer(tcx, zero) {
                return None;
            }
            let (suffix, base) = match op.node {
                hir::BinOpKind::Ne => (yes, no),
                hir::BinOpKind::Eq => (no, yes),
                _ => return None,
            };
            guard = Some((projection(index)?, tail(base)?));
            expr = tail(suffix)?;
        }
        let (ptr, index) = if let hir::ExprKind::MethodCall(seg, ptr, [offset], _) = expr.kind {
            // Only peel the conversion to the signed element count of offset.
            let offset = match offset.kind {
                hir::ExprKind::Cast(value, _) if seg.ident.as_str() == "offset" => value,
                _ => offset,
            };
            if !typeck.expr_ty(offset).is_usize()
                || !matches!(seg.ident.as_str(), "add" | "offset" | "wrapping_add")
            {
                return None;
            }
            (ptr, Some(projection(offset)?))
        } else {
            (expr, None)
        };
        let base = projection(ptr)?;
        if let Some((test, direct)) = guard {
            if test != index?
                || projection(direct)? != base
                || (field != ptr.hir_id && field != direct.hir_id)
            {
                return None;
            }
        } else if field != ptr.hir_id {
            return None;
        }

        let mut uses = Calls {
            tcx,
            method,
            calls: vec![],
            escapes: false,
        };
        for owner in tcx.hir_body_owners() {
            uses.visit_body(tcx.hir_body_owned_by(owner));
        }
        if uses.escapes || uses.calls.is_empty() {
            return None;
        }
        let mut calls = vec![];
        let mut returns = vec![];
        for call in uses.calls {
            let receiver = view_receiver(call)?;
            if !local_def_id_has_fn_body(tcx, tcx.hir_enclosing_body_owner(call.hir_id)) {
                return None;
            }
            let owner = hir_projection_root_local_id(receiver)?;
            let (write, alias) = if let Some(usage) = self.view_use(call.hir_id, Some(owner)) {
                usage
            } else {
                if is_c_exposed_fn(tcx, owner.owner.def_id, exposed) {
                    return None;
                }
                returns.push(self.returned_view(call, owner)?);
                (true, None)
            };
            if write && !self.mutable_array_owner(owner) {
                return None;
            }
            calls.push((call.hir_id, write, alias));
        }
        if calls.iter().any(|(_, write, _)| *write) {
            let name = Symbol::intern(&format!("{}_mut", tcx.item_name(method.to_def_id())));
            let conflict = if is_method {
                tcx.inherent_impls(slot.struct_did).iter().any(|&did| {
                    tcx.associated_items(did)
                        .in_definition_order()
                        .any(|item| item.name() == name)
                })
            } else {
                tcx.module_children_local(tcx.local_parent(method))
                    .iter()
                    .any(|item| item.ident.name == name)
            };
            if conflict {
                return None;
            }
        }
        Some(View {
            method,
            base,
            index,
            optional: kind.is_optional(),
            calls,
            returns,
        })
    }

    // A helper can first resize the allocation, then lend a writable suffix.
    // The null exits use the same empty-slice convention as slice parameters.
    fn returned_view(&self, call: &hir::Expr<'tcx>, owner: HirId) -> Option<ReturnedView> {
        use hir::ExprKind as E;
        let tcx = self.tcx;
        let (function, input) = param_index_for_binding(tcx, owner)?;
        let sig = self.sig_decs.data.get(&function)?;
        let result = parent_expr(tcx, call.hir_id)?;
        let E::MethodCall(method, base, [offset], _) = result.kind else { return None };
        let offset = hir_unwrap_casts(offset);
        let exits = return_values(tcx, function)?;
        if sig.signature_locked
            || tcx.codegen_fn_attrs(function).contains_extern_indicator()
            || hir_whole_ptr_root(view_receiver(call)?) != Some(owner)
            || sig.output_dec != Some(PtrKind::Raw(true))
            || !matches!(
                sig.input_decs[input],
                Some(PtrKind::Ref(true) | PtrKind::OptRef(true))
            )
            || base.hir_id != call.hir_id
            || !matches!(method.ident.as_str(), "add" | "offset")
            || !matches!(offset.kind, E::Path(_) | E::Lit(_))
            || !tcx.typeck(function).expr_ty(offset).is_usize()
            || !exits.iter().any(|e| e.hir_id == result.hir_id)
            || exits.iter().any(|e| {
                e.hir_id != result.hir_id && !utils::hir::is_null_pointer(tcx, hir_unwrap_casts(e))
            })
        {
            return None;
        }
        let mut bindings = FxHashSet::default();
        for path in path_uses(tcx, Res::Def(DefKind::Fn, function.to_def_id())) {
            let site = parent_expr(tcx, path)?;
            let E::Call(callee, _) = site.kind else { return None };
            if callee.hir_id != path {
                return None;
            }
            let id = view_binding(tcx, site.hir_id)?;
            if !bindings.insert(id) {
                continue;
            }
            // Reassignment starts a fresh borrow. The owner may be reused
            // after the last access to each saved view.
            let paths = path_uses(tcx, Res::Local(id));
            let block = tcx
                .hir_parent_iter(id)
                .find_map(|(id, node)| matches!(node, hir::Node::Block(_)).then_some(id))?;
            for value in utils::hir::local_values(tcx, id, &paths)? {
                let E::Call(_, args) = value.source.kind else { return None };
                let arg = args.get(input)?;
                let mut end = value.source.span.hi();
                for usage in value.reads {
                    let e = parent_expr(tcx, usage)?;
                    if !matches!(e.kind, E::MethodCall(m, _, [], _) if m.ident.as_str() == "is_null")
                    {
                        self.view_use(usage, None)?;
                    }
                    // Include the rest of a call and any loop containing it.
                    let stmt = tcx
                        .hir_parent_id_iter(usage)
                        .take_while(|&p| p != block)
                        .last()?;
                    end = end.max(tcx.hir_span(stmt).hi());
                }
                if hir_called_local_fn(tcx, value.source) != Some(function)
                    || !self.mutable_array_owner(hir_unwrapped_local_id(arg)?)
                    || !resized_arrays::uninterrupted_borrow(tcx, arg, end, &[])
                {
                    return None;
                }
            }
        }
        (!bindings.is_empty()).then_some(ReturnedView {
            function,
            input,
            bindings,
        })
    }

    // Follow at most one local binding. Reject returns, stores, unknown
    // calls, and reuses of the owner while a saved view is live.
    pub(super) fn view_use(
        &self,
        mut id: HirId,
        owner: Option<HirId>,
    ) -> Option<(bool, Option<HirId>)> {
        let tcx = self.tcx;
        let getter = id;
        let start = tcx.hir_span(id).hi();
        let source_ty = tcx.typeck(id.owner).node_type(id);
        let (alias, assignment) = loop {
            let node = tcx.parent_hir_node(id);
            if let hir::Node::LetStmt(local) = node
                && let hir::PatKind::Binding(_, local, _, None) = local.pat.kind
            {
                break (local, None);
            }
            let hir::Node::Expr(e) = node else { return None };
            match e.kind {
                hir::ExprKind::Cast(..) if hir_expr_ty_is_raw_ptr(tcx, e) => id = e.hir_id,
                hir::ExprKind::MethodCall(seg, base, [], _)
                    if base.hir_id == id
                        && seg.ident.as_str() == "cast"
                        && hir_expr_ty_is_raw_ptr(tcx, base)
                        && hir_expr_ty_is_raw_ptr(tcx, e) =>
                {
                    id = e.hir_id
                }
                hir::ExprKind::MethodCall(seg, base, [offset], _)
                    if base.hir_id == id
                        && matches!(seg.ident.as_str(), "offset" | "add")
                        && !hir_expr_is_syntactically_negative(tcx, offset) =>
                {
                    id = e.hir_id
                }
                hir::ExprKind::MethodCall(seg, _, [arg], _)
                    if arg.hir_id == id && seg.ident.as_str() == "offset_from" =>
                {
                    return Some((false, None));
                }
                hir::ExprKind::MethodCall(seg, dst, [src, _], _)
                    if seg.ident.as_str() == "copy_from_nonoverlapping"
                        && (dst.hir_id == id || src.hir_id == id)
                        && hir_expr_ty_is_raw_ptr(tcx, dst) =>
                {
                    return Some((dst.hir_id == id, None));
                }
                hir::ExprKind::Unary(hir::UnOp::Deref, _) => {
                    let write = match self.expr_ctx(e) {
                        ExprCtx::Lvalue => true,
                        ExprCtx::Rvalue => false,
                        _ => return None,
                    };
                    return Some((write, None));
                }
                hir::ExprKind::Call(_, args) => {
                    let i = args.iter().position(|arg| arg.hir_id == id)?;
                    if let Some(callee) = hir_called_local_fn(tcx, e) {
                        let kind = self
                            .sig_decs
                            .data
                            .get(&callee)?
                            .input_decs
                            .get(i)
                            .copied()
                            .flatten()?;
                        return is_borrow_like_decision(kind).then_some((kind.is_mut(), None));
                    }
                    let name = hir_call_name(e)?;
                    if !hir_call_matches_foreign_name(tcx, e, name.as_str()) {
                        return None;
                    }
                    let write = match name.as_str() {
                        "strlen" | "strcmp" | "strncmp" | "memcmp" | "printf" => false,
                        "fwrite" | "fwrite_unlocked" if i == 0 => false,
                        "strstr" => {
                            let hir::Node::LetStmt(local) = tcx.parent_hir_node(e.hir_id) else {
                                return None;
                            };
                            let hir::PatKind::Binding(_, result, _, _) = local.pat.kind else {
                                return None;
                            };
                            if !self.search_result_address(result)
                                || tcx
                                    .typeck(result.owner)
                                    .closure_min_captures
                                    .items()
                                    .any(|(_, captures)| captures.contains_key(&result))
                            {
                                return None;
                            }
                            false
                        }
                        "memcpy" | "memmove" | "memset" | "strncpy" | "strncat"
                            if matches!(tcx.parent_hir_node(e.hir_id), hir::Node::Stmt(_)) =>
                        {
                            i == 0
                        }
                        "vsnprintf" | "snprintf" if i == 0 => true,
                        _ => return None,
                    };
                    return Some((write, None));
                }
                hir::ExprKind::Assign(lhs, rhs, _) if rhs.hir_id == id => {
                    break (hir_unwrapped_local_id(lhs)?, Some(lhs.hir_id));
                }
                _ => return None,
            }
        };
        let owner = owner?;
        let hir::Node::LetStmt(stmt) = tcx.parent_hir_node(alias) else { return None };
        let typeck = tcx.typeck(alias.owner);
        if typeck.node_type(alias) != source_ty
            || (assignment.is_some()
                && stmt.init.is_some_and(|e| !hir_is_null_like_ptr_arg(tcx, e)))
        {
            return None;
        }
        // path_uses visits the enclosing body only. A captured pointer may
        // still be in use when the owner is borrowed again outside the closure.
        if typeck
            .closure_min_captures
            .items()
            .any(|(_, captures)| captures.contains_key(&alias) || captures.contains_key(&owner))
        {
            return None;
        }
        let mut write = false;
        let mut end = start;
        let mut other = false;
        for path in path_uses(tcx, Res::Local(alias)) {
            if Some(path) != assignment {
                if tcx.hir_span(path).lo() < start {
                    preceding_string(tcx, alias, getter)?;
                    other = true;
                    continue;
                }
                write |= self.view_use(path, None)?.0;
                end = end.max(tcx.hir_span(path).hi());
            }
        }
        if (other && write)
            || end == start
            || path_uses(tcx, Res::Local(owner)).iter().any(|&path| {
                let pos = tcx.hir_span(path).lo();
                start < pos && pos < end
            })
        {
            return None;
        }
        Some((write, Some(alias)))
    }

    // A non-owning C string returned by a helper can feed many string
    // comparisons. Borrow through the terminator once. Bounded reads alone
    // (e.g. strncmp) do not establish the presence of a terminator.
    pub(super) fn infer_string_comparisons(&mut self) {
        let tcx = self.tcx;
        for (id, uses) in utils::hir::Uses::collect(tcx).locals {
            if uses.len() < 2
                || !matches!(self.effective_ptr_kind(id), Some(PtrKind::Raw(_)))
                || !matches!(tcx.typeck(id.owner).node_type(id).kind(),
                    ty::RawPtr(byte, Mutability::Not) if *byte == tcx.types.i8)
            {
                continue;
            }
            let Some(values) = utils::hir::local_values(tcx, id, &uses) else { continue };
            let value = match values.as_slice() {
                [value] => value,
                [init, value]
                    if init.reads.is_empty() && hir_is_null_like_ptr_arg(tcx, init.source) =>
                {
                    value
                }
                _ => continue,
            };
            if value.reads.len() < 2
                || !matches!(value.source.kind, hir::ExprKind::Call(..))
                || !matches!(
                    self.forced_local_callee_output_kind(value.source),
                    Some(PtrKind::Raw(_))
                )
                || !value.reads.iter().all(|&path| {
                    parent_expr(tcx, path)
                        .and_then(|call| utils::hir::foreign_name(tcx, call))
                        .is_some_and(|name| {
                            matches!(name.as_str(), "strcmp" | "strcasecmp" | "strlen")
                        })
                })
            {
                continue;
            }
            self.array_views.c_strings.insert(value.source.hir_id);
            self.set_ownership_binding(
                id,
                PtrKind::Slice(false),
                DecisionReason::ArrayBorrowPromotedShared,
            );
        }
    }

    pub(super) fn install_returned_view(&mut self, returned: &ReturnedView, kind: PtrKind) {
        self.array_views
            .returned
            .insert(returned.function, (returned.input, kind));
        for &id in &returned.bindings {
            self.set_ownership_binding(id, kind, DecisionReason::ReturnBorrowLifetimePlan);
        }
    }

    pub(super) fn install_view(&mut self, view: View) {
        for returned in &view.returns {
            self.install_returned_view(returned, PtrKind::Slice(true));
        }
        for &(call, write, alias) in &view.calls {
            self.array_views.calls.insert(call, write);
            if let Some(binding) = alias {
                // A shared view can outlive a temporary Option<&mut T>. Keep
                // the full argument lifetime if the local is only read.
                if !write
                    && let hir::Node::Expr(expr) = self.tcx.hir_node(call)
                    && let Some(receiver) = view_receiver(expr)
                    && let Some(local) = hir_unwrapped_local_id(receiver)
                    && let hir::Node::LetStmt(_) = self.tcx.parent_hir_node(local)
                    && self.effective_ptr_kind(local) == Some(PtrKind::OptRef(true))
                    && path_uses(self.tcx, Res::Local(local))
                        .iter()
                        .all(|&id| id == receiver.hir_id || self.shared_call_arg(id))
                {
                    self.set_ownership_binding(
                        local,
                        PtrKind::OptRef(false),
                        DecisionReason::ArrayBorrowPromotedShared,
                    );
                }
                if let Some(rhs) = preceding_string(self.tcx, binding, call) {
                    self.array_views.c_strings.insert(rhs);
                }
                self.set_ownership_binding(
                    binding,
                    PtrKind::Slice(write),
                    if write {
                        DecisionReason::ArrayBorrowPromotedMut
                    } else {
                        DecisionReason::ArrayBorrowPromotedShared
                    },
                );
            }
        }
        self.array_views.methods.insert(view.method, view);
    }

    pub(super) fn view_items<K: Clone>(
        &self,
        item: &Item<K>,
        function: fn(&mut K) -> Option<&mut rustc_ast::Fn>,
    ) -> Option<smallvec::SmallVec<[P<Item<K>>; 1]>> {
        let method = self.ast_to_hir.global_map.get(&item.id)?;
        let view = self.array_views.methods.get(method)?;
        let name = self.tcx.item_name(method.to_def_id());
        let base = view.base;
        let index = view.index;
        let sig = self
            .tcx
            .fn_sig(*method)
            .instantiate_identity()
            .skip_binder();
        let ty::RawPtr(elem, _) = sig.output().kind() else { return None };
        let free = self.tcx.def_kind(*method) == DefKind::Fn;
        let mut items = smallvec![];
        for write in [false, true] {
            // Keep the original name for imports of a free getter.
            if (!free || write) && !view.calls.iter().any(|(_, m, _)| *m == write) {
                continue;
            }
            let suffix = if write { "_mut" } else { "" };
            let borrow = if write { "&mut " } else { "&" };
            let mut new = P(item.clone());
            let f = function(&mut new.kind)?;
            f.ident.name = Symbol::intern(&format!("{name}{suffix}"));
            let owner = if free {
                let ty::RawPtr(owner, _) = sig.inputs()[0].kind() else { return None };
                let param = &mut f.sig.decl.inputs[0];
                let PatKind::Ident(_, ident, _) = param.pat.kind else { return None };
                param.ty = P(utils::ty!("{borrow}{}", self.ty_name(*owner)));
                ident.name
            } else {
                f.sig.decl.inputs[0] = utils::param!("{borrow}self");
                rustc_span::kw::SelfLower
            };
            f.sig.decl.output = FnRetTy::Ty(P(utils::ty!("{borrow}[{elem}]")));
            let storage = if view.optional {
                format!("{owner}.{base}.as_deref{suffix}().unwrap_or({borrow}[])")
            } else {
                format!("{owner}.{base}")
            };
            let view = if let Some(index) = index {
                utils::stmt!("{borrow}{storage}[{owner}.{index}..]")
            } else if view.optional {
                utils::stmt!("{storage}")
            } else {
                utils::stmt!("{borrow}{storage}[..]")
            };
            f.body.as_mut()?.stmts = [view].into();
            items.push(new);
        }
        Some(items)
    }
}
