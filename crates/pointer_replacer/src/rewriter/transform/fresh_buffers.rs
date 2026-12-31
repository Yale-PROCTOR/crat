//! Follow fresh byte allocations through local results and optional callbacks.
//! An owner can be read, released, returned or transferred into a record.
//! Reject a whole chain if any producer or consumer cannot use that representation.
use hir::ExprKind as E;
use rustc_middle::mir::{Location, Operand, Rvalue, StatementKind};
use rustc_mir_dataflow::Analysis as _;
use utils::ir::callbacks::option_arg;

use super::*;
use crate::analyses::liveness::MaybeLiveLocals;

#[derive(Default)]
pub(super) struct FreshBuffers {
    pub(super) fields: FxHashSet<StructFieldSlot>,
    pub(super) markers: FxHashSet<HirId>,
    pub(super) callbacks: FxHashSet<HirId>,
    pub(super) callback_calls: FxHashSet<HirId>,
    pub(super) reborrows: FxHashMap<HirId, Symbol>,
    pub(super) allocations: FxHashMap<HirId, PtrKind>,
    pub(super) copies: FxHashSet<HirId>,
    pub(super) outputs: FxHashSet<LocalDefId>,
    pub(super) cursors: FxHashMap<HirId, HirId>,
}

#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
enum Slot {
    Local(HirId),
    Output(LocalDefId),
    Field(StructFieldSlot),
    Callback(HirId),
}

#[derive(Default)]
struct Flow {
    allocated: FxHashSet<Slot>,
    edges: Vec<(Slot, Slot)>,
    blocked: FxHashSet<Slot>,
    transfers: FxHashSet<HirId>,
    calls: FxHashMap<HirId, HirId>,
    getters: Vec<LocalDefId>,
    callbacks: FxHashMap<HirId, Vec<HirId>>,
    locals: FxHashSet<HirId>,
    stores: FxHashMap<HirId, (StructFieldSlot, HirId)>,
    markers: FxHashMap<HirId, (StructFieldSlot, HirId, usize)>,
    cleanups: Vec<(StructFieldSlot, HirId)>,
    reborrows: Vec<(HirId, HirId)>,
    allocators: FxHashSet<LocalDefId>,
    growers: FxHashSet<LocalDefId>,
    allocations: FxHashMap<HirId, Slot>,
    copies: FxHashMap<HirId, Slot>,
    resizes: Vec<(HirId, HirId)>,
    moves: FxHashMap<LocalDefId, FxHashSet<(HirId, rustc_span::Span)>>,
}

impl Flow {
    fn can_move(&mut self, tcx: TyCtxt<'_>, value: &hir::Expr<'_>) -> bool {
        let Some(id) = hir_unwrapped_local_id(value) else { return false };
        byte_pointer(tcx.typeck(id.owner).node_type(id))
            && self
                .moves
                .entry(id.owner.def_id)
                .or_insert_with(|| buffer_moves(tcx, id.owner.def_id))
                .contains(&(id, value.span))
    }

    fn source(&mut self, tcx: TyCtxt<'_>, dst: Slot, value: &hir::Expr<'_>) {
        if hir_is_null_like_ptr_arg(tcx, value) {
            return;
        }
        if let Some((left, right)) = alternatives(value) {
            self.source(tcx, dst, left);
            self.source(tcx, dst, right);
            return;
        }
        if let E::Block(block, _) = value.kind
            && let Some(tail) = block.expr
        {
            self.source(tcx, dst, tail);
            return;
        }
        let direct = !hir_expr_starts_with_cast(value);
        let value = hir_unwrap_casts(value);
        if let E::Call(_, [target, _]) = value.kind
            && hir_call_matches_foreign_name(tcx, value, "strcpy")
            && (matches!(hir_unwrap_casts(target).kind, E::Call(..)) || self.can_move(tcx, target))
        {
            self.copies.insert(value.hir_id, dst);
            self.source(tcx, dst, target);
            return;
        }
        if let Some(callee) = hir_called_local_fn(tcx, value)
            && self.allocators.contains(&callee)
        {
            self.allocations.insert(value.hir_id, dst);
            self.allocated.insert(dst);
            return;
        }
        if hir_is_supported_boxed_slice_allocator_root(tcx, value)
            && hir_called_local_fn(tcx, value).is_none()
        {
            self.allocated.insert(dst);
            return;
        }
        let src = if let Some(local) = hir_unwrapped_local_id(value)
            && (!matches!(dst, Slot::Local(_)) || direct && self.can_move(tcx, value))
        {
            self.transfers.insert(value.hir_id);
            Slot::Local(local)
        } else if let Some(did) = hir_called_local_fn(tcx, value) {
            self.transfers.insert(value.hir_id);
            Slot::Output(did)
        } else if let E::Call(callee, _) = value.kind
            && let E::MethodCall(m, receiver, ..) = callee.kind
            && matches!(m.ident.as_str(), "expect" | "unwrap")
            && let Some(id) = hir_unwrapped_local_id(receiver)
        {
            self.calls.insert(value.hir_id, id);
            Slot::Callback(id)
        } else {
            self.blocked.insert(dst);
            return;
        };
        self.edges.push((src, dst));
    }

    // Do not make an existing non-null owner optional unless it participates
    // in the same chain as a result which still needs its ownership recovered.
    fn affected_functions(
        &self,
        owners: &FxHashSet<Slot>,
        sigs: &SigDecisions,
    ) -> FxHashSet<LocalDefId> {
        let mut scopes = FxHashSet::default();
        for (&call, slot) in &self.allocations {
            if owners.contains(slot) {
                scopes.insert(call.owner.def_id);
            }
        }
        for &slot in owners {
            if let Slot::Output(did) = slot
                && !sigs.data[&did]
                    .output_dec
                    .is_some_and(|k| k.is_owning_box_like())
            {
                scopes.insert(did);
            }
        }
        let scope = |slot| match slot {
            Slot::Local(id) | Slot::Callback(id) => Some(id.owner.def_id),
            Slot::Output(did) => Some(did),
            Slot::Field(_) => None,
        };
        loop {
            let before = scopes.len();
            for &(src, dst) in &self.edges {
                if owners.contains(&src)
                    && let (Some(a), Some(b)) = (scope(src), scope(dst))
                    && (scopes.contains(&a) || scopes.contains(&b))
                {
                    scopes.extend([a, b]);
                }
            }
            if scopes.len() == before {
                return scopes;
            }
        }
    }

    fn owners(&self) -> FxHashSet<Slot> {
        // First prove that every candidate is downstream of an allocation.
        // Then remove connected paths that have any unknown use or source.
        let mut owned = self.allocated.clone();
        loop {
            let before = owned.len();
            for &(src, dst) in &self.edges {
                if owned.contains(&src) {
                    owned.insert(dst);
                }
            }
            if owned.len() == before {
                break;
            }
        }
        owned.retain(|s| !self.blocked.contains(s));
        loop {
            let before = owned.len();
            for &(src, dst) in &self.edges {
                if !owned.contains(&src) || !owned.contains(&dst) {
                    owned.remove(&src);
                    owned.remove(&dst);
                }
            }
            if owned.len() == before {
                return owned;
            }
        }
    }
}

pub(super) fn alternatives<'a>(
    e: &hir::Expr<'a>,
) -> Option<(&'a hir::Expr<'a>, &'a hir::Expr<'a>)> {
    let E::If(_, left, Some(right)) = e.kind else { return None };
    let E::Block(left, _) = left.kind else { return None };
    let E::Block(right, _) = right.kind else { return None };
    Some((left.expr?, right.expr?))
}

pub(super) fn conditional_parent(tcx: TyCtxt<'_>, id: HirId) -> Option<HirId> {
    let hir::Node::Block(block) = tcx.parent_hir_node(id) else { return None };
    if block.expr?.hir_id != id {
        return None;
    }
    let wrapper = parent_expr(tcx, block.hir_id)?;
    let cond = parent_expr(tcx, wrapper.hir_id)?;
    let E::If(_, left, Some(right)) = cond.kind else { return None };
    (left.hir_id == wrapper.hir_id || right.hir_id == wrapper.hir_id).then_some(cond.hir_id)
}

fn byte_pointer(ty: ty::Ty<'_>) -> bool {
    matches!(ty.kind(), ty::RawPtr(t, _) if matches!(t.kind(), ty::Int(ty::IntTy::I8)))
}

// The raw bridge only needs to know where the length comes from. Replacing
// a call also requires proving the wrapper does nothing else on success.
pub(in crate::rewriter) fn checked_allocator(
    tcx: TyCtxt<'_>,
    did: LocalDefId,
    allocators: Option<&FxHashSet<LocalDefId>>,
    resize: bool,
) -> Option<()> {
    let body = tcx.hir_maybe_body_owned_by(did)?;
    let (mut stmts, ptr, cond, failure) = utils::hir::allocation_check(body)?;
    let size = callee_input_param_binding(tcx, did, usize::from(resize))?;
    if body.params.len() != 1 + usize::from(resize) || !tcx.typeck(did).node_type(size).is_usize() {
        return None;
    }
    let mut returns = return_values(tcx, did)?;
    returns.pop()?;
    if resize
        && let [first, ..] = stmts
        && let hir::StmtKind::Expr(test) = first.kind
        && let E::If(cond, branch, None) = test.kind
    {
        let E::Block(branch, _) = branch.kind else { return None };
        let [stmt] = branch.stmts else { return None };
        let hir::StmtKind::Semi(e) = stmt.kind else { return None };
        let E::Ret(Some(call)) = e.kind else { return None };
        let E::Call(_, [bytes]) = call.kind else { return None };
        let inner = hir_called_local_fn(tcx, call)?;
        if !utils::hir::tests_null(cond, ptr)
            || returns.pop()?.hir_id != call.hir_id
            || !match allocators {
                Some(known) => known.contains(&inner),
                None => checked_allocator(tcx, inner, None, false).is_some(),
            }
            || !matches!(bytes.kind, E::Path(_))
            || hir_unwrapped_local_id(bytes) != Some(size)
        {
            return None;
        }
        stmts = &stmts[1..];
    }
    if !returns.is_empty() {
        return None;
    }
    let [alloc] = stmts else { return None };
    let call = match alloc.kind {
        hir::StmtKind::Let(binding) if !resize && binding.pat.hir_id == ptr => binding.init?,
        hir::StmtKind::Semi(e) if resize && callee_input_param_binding(tcx, did, 0)? == ptr => {
            let E::Assign(lhs, rhs, _) = e.kind else { return None };
            if hir_unwrapped_local_id(lhs)? != ptr {
                return None;
            }
            rhs
        }
        _ => return None,
    };
    let E::Call(_, args) = hir_unwrap_casts(call).kind else { return None };
    let bytes = args.last()?;
    if (resize && hir_unwrapped_local_id(args.first()?) != Some(ptr))
        || !hir_call_matches_foreign_name(tcx, call, if resize { "realloc" } else { "malloc" })
        || !matches!(bytes.kind, E::Path(_))
        || hir_unwrapped_local_id(bytes)? != size
    {
        return None;
    }
    let cond = if resize
        && let E::Binary(op, gate, test) = cond.kind
        && op.node == BinOpKind::And
    {
        let E::Binary(op, bytes, zero) = gate.kind else { return None };
        if op.node != BinOpKind::Ne
            || hir_unwrapped_local_id(bytes)? != size
            || !hir_is_null_like_ptr_arg(tcx, zero)
        {
            return None;
        }
        test
    } else {
        cond
    };
    // An extracted diagnostic needs to be callable from outside the original frame.
    if allocators.is_none() && tcx.hir_owner_nodes(ptr.owner).nodes.iter().any(|node| {
        matches!(node.node, hir::Node::Expr(e) if failure.span.contains(e.span) && utils::hir::local_id(e).is_some())
    }) {
        return None;
    }
    let exit = failure.expr.or_else(|| match failure.stmts.last()?.kind {
        hir::StmtKind::Semi(e) => Some(e),
        _ => None,
    })?;
    (utils::hir::tests_null(cond, ptr) && tcx.typeck(did).expr_ty(exit).is_never()).then_some(())
}

// A C pointer copy can move an owner only if the source is dead afterwards,
// including paths around a loop. MIR often copies into a temporary first.
pub(super) fn buffer_moves(
    tcx: TyCtxt<'_>,
    did: LocalDefId,
) -> FxHashSet<(HirId, rustc_span::Span)> {
    let body = tcx.mir_drops_elaborated_and_const_checked(did).borrow();
    let bindings: FxHashMap<_, _> = utils::ir::map_thir_to_mir(did, false, tcx)
        .binding_to_local
        .into_iter()
        .map(|(id, local)| (local, id))
        .collect();
    let mut live = MaybeLiveLocals
        .iterate_to_fixpoint(tcx, &body, None)
        .into_results_cursor(&body);
    let mut moves = FxHashSet::default();
    let mut aliases = FxHashSet::default();
    for (block, data) in body.basic_blocks.iter_enumerated() {
        for (statement_index, stmt) in data.statements.iter().enumerate() {
            if let StatementKind::Assign(box (_, Rvalue::Use(Operand::Copy(rhs)))) = &stmt.kind
                && let Some(src) = rhs.as_local()
                && let Some(&id) = bindings.get(&src)
            {
                live.seek_before_primary_effect(Location {
                    block,
                    statement_index,
                });
                let site = (id, stmt.source_info.span);
                if live.get().contains(src) {
                    aliases.insert(site);
                } else {
                    moves.insert(site);
                }
            }
        }
    }
    moves.retain(|pair| !aliases.contains(pair));
    moves
}

#[derive(Default)]
struct Uses<'tcx> {
    initializers: Vec<(HirId, &'tcx hir::Expr<'tcx>)>,
    assignments: Vec<(&'tcx hir::Expr<'tcx>, &'tcx hir::Expr<'tcx>)>,
    fields: Vec<&'tcx hir::Expr<'tcx>>,
    literals: Vec<HirId>,
}

impl<'tcx> Visitor<'tcx> for Uses<'tcx> {
    fn visit_stmt(&mut self, s: &'tcx hir::Stmt<'tcx>) {
        if let hir::StmtKind::Let(local) = s.kind
            && let hir::PatKind::Binding(_, id, _, _) = local.pat.kind
            && let Some(init) = local.init
        {
            self.initializers.push((id, init));
        }
        intravisit::walk_stmt(self, s);
    }

    fn visit_expr(&mut self, e: &'tcx hir::Expr<'tcx>) {
        match e.kind {
            E::Assign(lhs, rhs, _) => self.assignments.push((lhs, rhs)),
            E::Field(..) => self.fields.push(e),
            E::Struct(..) => self.literals.push(e.hir_id),
            _ => {}
        }
        intravisit::walk_expr(self, e);
    }
}

impl<'tcx> TransformVisitor<'_, 'tcx> {
    fn getter_targets(
        &self,
        did: LocalDefId,
        index: usize,
    ) -> Option<Vec<(LocalDefId, HirId, HirId)>> {
        let tcx = self.tcx;
        let hir::ItemKind::Fn { sig, .. } = tcx.hir_expect_item(did).kind else { return None };
        let hir::TyKind::Path(hir::QPath::Resolved(_, path)) = sig.decl.inputs.get(index)?.kind
        else {
            return None;
        };
        let [hir::GenericArg::Type(inner)] = path.segments.last()?.args().args else { return None };
        if !matches!(inner.as_unambig_ty().kind, hir::TyKind::BareFn(_)) {
            return None;
        }
        let sig = tcx.fn_sig(did).instantiate_identity().skip_binder();
        let ty = option_arg(tcx, *sig.inputs().get(index)?)?;
        if !ty.is_fn_ptr() {
            return None;
        }
        let sig = ty.fn_sig(tcx).skip_binder();
        if sig.c_variadic
            || !byte_pointer(sig.output())
            || !matches!(sig.inputs(), [input] if byte_pointer(*input))
        {
            return None;
        }
        let mut targets = vec![];
        for path in path_uses(tcx, Res::Def(DefKind::Fn, did.to_def_id())) {
            let E::Call(f, args) = parent_expr(tcx, path)?.kind else { return None };
            if f.hir_id != path {
                return None;
            }
            let arg = args.get(index)?;
            let (target, site) = callbacks::optional_target(tcx, arg)?;
            let target_sig = tcx.fn_sig(target).instantiate_identity().skip_binder();
            if target_sig.abi != sig.abi
                || target_sig.safety != sig.safety
                || !matches!(
                    self.sig_decs.data.get(&target)?.input_decs.as_slice(),
                    [Some(PtrKind::Slice(false))]
                )
                || target_sig.c_variadic
                || !matches!(target_sig.inputs(), [input] if byte_pointer(*input))
            {
                return None;
            }
            targets.push((target, site, arg.hir_id));
        }
        (!targets.is_empty()).then_some(targets)
    }

    // A choice of scratch spaces borrows the selected buffer. In particular
    // a conditional cannot move a heap owner into a local that can also
    // designate a stack array. End the loan before either source is reused.
    pub(super) fn infer_buffer_loans(&mut self) {
        let tcx = self.tcx;
        let mut loans = Vec::new();
        for &id in self.ptr_kinds.keys() {
            if !matches!(self.effective_ptr_kind(id), Some(PtrKind::Raw(true))) {
                continue;
            }
            let hir::Node::LetStmt(stmt) = tcx.parent_hir_node(id) else { continue };
            let Some(init) = stmt.init else { continue };
            let Some((a, b)) = alternatives(init) else { continue };
            let typeck = tcx.typeck(id.owner);
            let ty = typeck.node_type(id);
            if !byte_pointer(ty) {
                continue;
            }
            let source = |arm: &hir::Expr<'tcx>| {
                if typeck.expr_ty(arm) != ty {
                    return None;
                }
                match arm.kind {
                    E::MethodCall(m, base, [], _)
                        if m.ident.as_str() == "as_mut_ptr" && typeck.expr_ty(base).is_array() =>
                    {
                        hir_unwrapped_local_id(base)
                    }
                    E::Path(..) => hir_unwrapped_local_id(arm).filter(|&local| {
                        matches!(
                            self.effective_ptr_kind(local),
                            Some(PtrKind::OptBoxedSlice | PtrKind::BoxedSlice)
                        )
                    }),
                    _ => None,
                }
            };
            let (Some(left), Some(right)) = (source(a), source(b)) else { continue };
            let Some(end) = self.buffer_loan_end(id, true) else { continue };
            if [left, right].into_iter().any(|src| {
                path_uses(tcx, Res::Local(src))
                    .iter()
                    .any(|&path| (init.span.hi()..end).contains(&tcx.hir_span(path).lo()))
            }) {
                continue;
            }
            loans.push(id);
        }
        for id in loans {
            self.set_ownership_binding(
                id,
                PtrKind::Slice(true),
                DecisionReason::ArrayBorrowPromotedMut,
            );
        }
    }

    // A read in a loop can keep the loan live across the back edge.
    // Shared pointer slots may select a different source on other paths.
    pub(super) fn buffer_loan_end(
        &self,
        alias: HirId,
        writable: bool,
    ) -> Option<rustc_span::BytePos> {
        let tcx = self.tcx;
        let hir::Node::LetStmt(local) = tcx.parent_hir_node(alias) else { return None };
        if byte_slice_arrays::captured(tcx, alias) {
            return None;
        }
        let mut end = local.span.hi();
        for id in path_uses(tcx, Res::Local(alias)) {
            let usage = parent_expr(tcx, id)?;
            if tcx.hir_parent_iter(id).any(|(_, node)| {
                matches!(node, hir::Node::Expr(e) if matches!(e.kind, E::Loop(..)) && !e.span.contains(local.span))
            }) {
                return None;
            }
            if !writable && matches!(usage.kind, E::Assign(target, _, _) if target.hir_id == id) {
                continue;
            }
            if !self.buffer_use(id, PtrKind::Slice(writable)) {
                return None;
            }
            let (stmt, _) = tcx
                .hir_parent_iter(id)
                .find(|(_, node)| matches!(node, hir::Node::Stmt(_)))?;
            end = end.max(tcx.hir_span(stmt).hi());
        }
        (end > local.span.hi()).then_some(end)
    }

    // A bounded search lends the rest of the buffer to its caller. While
    // the suffix is live the owner may still be used to measure its start.
    fn search_loan(&self, input: &hir::Expr<'tcx>, result: HirId) -> bool {
        let tcx = self.tcx;
        let Some(owner) = hir_unwrapped_local_id(input) else { return false };
        if !byte_pointer(tcx.typeck(result.owner).node_type(result))
            || !matches!(
                self.effective_ptr_kind(result),
                Some(PtrKind::Slice(false) | PtrKind::SliceCursor(false))
            )
        {
            return false;
        }
        let Some(end) = self.buffer_loan_end(result, false) else { return false };
        input.span.hi() < end
            && path_uses(tcx, Res::Local(owner)).into_iter().all(|id| {
                !(input.span.hi()..end).contains(&tcx.hir_span(id).lo())
                    || matches!(parent_expr(tcx, id).map(|e| e.kind),
                    Some(E::MethodCall(m, recv, [origin], _)) if m.ident.as_str() == "offset_from"
                        && origin.hir_id == id && hir_unwrapped_local_id(recv) == Some(result))
            })
    }

    pub(super) fn buffer_use(&self, path: HirId, kind: PtrKind) -> bool {
        let path = raw_argument(self.tcx, path);
        let writable = kind.is_mut();
        let tcx = self.tcx;
        if kind.is_owning_box_like()
            && let Some(choice) = conditional_parent(tcx, path)
        {
            // Borrow a local owner through the selected arm. A temporary
            // constructed in the arm would be dropped before the call.
            return self.buffer_use(choice, PtrKind::Slice(false));
        }
        let Some(expr) = parent_expr(tcx, path) else { return false };
        match expr.kind {
            E::Unary(hir::UnOp::Deref, _) if writable => {
                ty_is_byte_sized_raw_inner(tcx.typeck(path.owner).expr_ty(expr))
                    && !matches!(
                        parent_expr(tcx, expr.hir_id).map(|e| e.kind),
                        Some(E::AddrOf(..))
                    )
            }
            E::MethodCall(m, _, [origin], _) if m.ident.as_str() == "offset_from" => {
                !writable || origin.hir_id == path
            }
            E::MethodCall(m, base, [offset], _)
                if (writable || !hir_expr_is_syntactically_negative(tcx, offset))
                    && base.hir_id == path
                    && ty_is_raw_byte_pointer(tcx.typeck(path.owner).expr_ty(expr))
                    && matches!(m.ident.as_str(), "offset" | "add") =>
            {
                self.buffer_use(expr.hir_id, kind)
            }
            E::Call(_, args) => {
                let Some(index) = args.iter().position(|a| a.hir_id == path) else { return false };
                if let Some(callee) = hir_called_local_fn(tcx, expr) {
                    // A slice parameter may lend its storage to a returned raw pointer.
                    if self
                        .lifetime_plans
                        .functions
                        .get(&callee)
                        .is_some_and(|plan| {
                            matches!(plan.input_lifetimes.get(index), Some(Some(_)))
                        })
                    {
                        return false;
                    }
                    let input = self
                        .sig_decs
                        .data
                        .get(&callee)
                        .and_then(|s| s.input_decs.get(index))
                        .copied()
                        .flatten();
                    return matches!(input, Some(PtrKind::Slice(m) | PtrKind::SliceCursor(m)) if !m || writable);
                }
                let Some(name) = hir_call_name(expr) else { return false };
                if !hir_call_matches_foreign_name(tcx, expr, name.as_str()) {
                    return false;
                }
                match name.as_str() {
                    "strcmp" | "strncmp" | "strlen" | "printf" | "fprintf" | "getpwnam" => true,
                    "strchr" | "strstr" | "memchr" | "memrchr" => {
                        let result = raw_argument(tcx, expr.hir_id);
                        let valid = |id| {
                            self.search_result_address(id)
                                || kind.is_owning_box_like()
                                    && matches!(name.as_str(), "memchr" | "memrchr")
                                    && self.search_loan(&args[0], id)
                        };
                        index != 0
                            || match tcx.parent_hir_node(result) {
                                hir::Node::Stmt(_) => true,
                                hir::Node::LetStmt(binding) => valid(binding.pat.hir_id),
                                hir::Node::Expr(parent) => match parent.kind {
                                    E::Assign(lhs, _, _) => {
                                        hir_unwrapped_local_id(lhs).is_some_and(valid)
                                    }
                                    _ => null_test(tcx, parent, result),
                                },
                                _ => false,
                            }
                    }
                    "memcpy" | "strncpy" | "strcpy" | "strcat" => {
                        index == 1
                            || (writable
                                && index == 0
                                && matches!(tcx.parent_hir_node(expr.hir_id), hir::Node::Stmt(_)))
                    }
                    "sscanf" => index < 2 || writable,
                    "sprintf" | "snprintf" => index > 0 || writable,
                    "free" => {
                        kind.is_owning_box_like() && hir_unwrapped_local_id(&args[index]).is_some()
                    }
                    _ => false,
                }
            }
            _ => null_test(tcx, expr, path),
        }
    }

    fn buffer_flows(
        &self,
        program: &RustProgram<'tcx>,
        exposed: &FxHashSet<String>,
    ) -> Option<Flow> {
        let tcx = self.tcx;
        let mut flow = Flow::default();
        let mut builders = FxHashSet::default();
        for (&owner, &cursor) in &self.fresh_buffers.cursors {
            let hir::Node::LetStmt(local) = tcx.parent_hir_node(owner) else { continue };
            let Some(init) = local.init else { continue };
            let Some(alloc) = hir_called_local_fn(tcx, init) else { continue };
            if !byte_pointer(tcx.typeck(owner.owner).node_type(owner))
                || !utils::hir::forwarding_allocator(tcx, alloc)
            {
                continue;
            }
            let hir::Node::LetStmt(borrow) = tcx.parent_hir_node(cursor) else { continue };
            let Some(path) = borrow.init else { continue };
            builders.insert(owner.owner.def_id);
            flow.allocators.insert(alloc);
            flow.transfers.insert(path.hir_id);
        }
        for &did in &program.functions {
            if tcx.hir_body_owned_by(did).params.len() == 1
                && utils::hir::forwarding_allocator(tcx, did)
            {
                flow.allocators.insert(did);
            }
        }
        for (&did, info) in &self.alloc_wrappers {
            if matches!(info, AllocWrapperInfo::Bytes { bytes_param: 0 })
                && checked_allocator(tcx, did, Some(&flow.allocators), false).is_some()
            {
                flow.allocators.insert(did);
            }
        }
        for (&did, info) in &self.alloc_wrappers {
            if matches!(
                info,
                AllocWrapperInfo::Realloc {
                    ptr_param: 0,
                    bytes_param: 1
                }
            ) && checked_allocator(tcx, did, Some(&flow.allocators), true).is_some()
            {
                flow.growers.insert(did);
            }
        }
        for &did in &program.functions {
            let sig = &self.sig_decs.data[&did];
            if sig.signature_locked || is_c_exposed_fn(tcx, did, exposed) {
                continue;
            }
            let ty = tcx.fn_sig(did).instantiate_identity().skip_binder();
            if byte_pointer(ty.output())
                && let Some(values) = return_values(tcx, did)
                && (builders.contains(&did)
                    || values
                        .iter()
                        .any(|e| crate::rewriter::global_arrays::copied_string(tcx, e).is_some())
                    || ty
                        .inputs()
                        .iter()
                        .zip(&sig.input_decs)
                        .any(|(&input, &kind)| {
                            byte_pointer(input)
                                && matches!(
                                    kind,
                                    Some(PtrKind::Slice(false) | PtrKind::SliceCursor(false))
                                )
                        }))
            {
                flow.getters.push(did);
                for value in values {
                    flow.source(tcx, Slot::Output(did), value);
                }
            }
            for (index, param) in tcx
                .hir_body_owned_by(did)
                .params
                .iter()
                .take(ty.inputs().len())
                .enumerate()
            {
                if let Some(targets) = self.getter_targets(did, index) {
                    let id = param.pat.hir_id;
                    for &(target, path, _) in &targets {
                        flow.transfers.insert(path);
                        flow.edges.push((Slot::Output(target), Slot::Callback(id)));
                    }
                    flow.callbacks
                        .insert(id, targets.iter().map(|(_, _, arg)| *arg).collect());
                }
            }
        }
        if flow.getters.is_empty() && flow.allocators.is_empty() {
            return None;
        }

        let mut uses = Uses::default();
        for &did in &program.functions {
            uses.visit_body(tcx.hir_body_owned_by(did));
        }
        for (id, init) in uses.initializers {
            if byte_pointer(tcx.typeck(id.owner).node_type(id)) {
                flow.locals.insert(id);
                flow.source(tcx, Slot::Local(id), init);
            }
        }
        for (lhs, rhs) in uses.assignments {
            if let Some(id) = hir_unwrapped_local_id(lhs)
                && flow.locals.contains(&id)
            {
                flow.transfers.insert(lhs.hir_id);
                if let Some(did) = hir_called_local_fn(tcx, rhs)
                    && flow.growers.contains(&did)
                    && let E::Call(_, [ptr, size]) = hir_unwrap_casts(rhs).kind
                    && hir_unwrapped_local_id(ptr) == Some(id)
                    && !hir_is_null_like_ptr_arg(tcx, size)
                {
                    flow.transfers.insert(hir_unwrap_casts(ptr).hir_id);
                    flow.resizes.push((id, tcx.parent_hir_id(lhs.hir_id)));
                    continue;
                }
                flow.source(tcx, Slot::Local(id), rhs);
            }
        }
        self.buffer_fields(&mut flow, uses.fields, exposed);
        for id in uses.literals {
            if let Some(struct_did) =
                hir_local_struct_did_from_ty(tcx.typeck(id.owner).node_type(id))
            {
                for (key, _) in flow.stores.values() {
                    if key.struct_did == struct_did {
                        flow.blocked.insert(Slot::Field(*key));
                    }
                }
            }
        }
        self.check_buffer_uses(&mut flow);
        Some(flow)
    }

    // Transfer exactly once into a field of the locally owned record. The
    // assignment must dominate any later uses that will borrow the field.
    fn buffer_fields(
        &self,
        flow: &mut Flow,
        fields: Vec<&'tcx hir::Expr<'tcx>>,
        exposed: &FxHashSet<String>,
    ) {
        let tcx = self.tcx;
        let mut observed = FxHashSet::default();
        for field in fields {
            if !byte_pointer(tcx.typeck(field.hir_id.owner).expr_ty(field)) {
                continue;
            }
            let Some(key) = hir_struct_field_slot(tcx, field) else { continue };
            let E::Field(base, _) = field.kind else { continue };
            let receiver = hir_direct_raw_deref_local_id(base);
            let id = raw_argument(tcx, field.hir_id);
            if let Some(parent) = parent_expr(tcx, id) {
                if let E::Assign(lhs, rhs, _) = parent.kind
                    && lhs.hir_id == id
                    && let Some(src) = hir_unwrapped_local_id(rhs)
                    && let Some((_, index)) = param_index_for_binding(tcx, src)
                    && byte_pointer(tcx.typeck(id.owner).node_type(src))
                    && !self.c_exposed_abi_fields.contains(&key)
                    && self.field_ptr_kind(key).is_none()
                {
                    flow.markers.insert(src, (key, rhs.hir_id, index));
                    flow.blocked.insert(Slot::Field(key));
                    continue;
                } else if !null_test(tcx, parent, id) {
                    observed.insert(key);
                }
                if let E::Assign(lhs, rhs, _) = parent.kind
                    && lhs.hir_id == id
                    && let Some(src) = hir_unwrapped_local_id(rhs)
                    && flow.locals.contains(&src)
                    && receiver.and_then(|r| self.effective_ptr_kind(r)) == Some(PtrKind::Box)
                    && !self.c_exposed_abi_fields.contains(&key)
                    && !self.c_exposed_thin_abi_fields.contains(&key)
                    && let hir::Node::Stmt(stmt) = tcx.parent_hir_node(parent.hir_id)
                    && let E::Block(body, _) = tcx.hir_body_owned_by(id.owner.def_id).value.kind
                    && body.stmts.iter().any(|s| s.hir_id == stmt.hir_id)
                    && !flow.stores.contains_key(&src)
                    && !flow.stores.values().any(|(saved, _)| *saved == key)
                {
                    flow.stores.insert(src, (key, stmt.hir_id));
                    flow.source(tcx, Slot::Field(key), rhs);
                    continue;
                }
                if hir_call_matches_foreign_name(tcx, parent, "free")
                    && let Some(receiver) = receiver
                    && param_index_for_binding(tcx, receiver).is_some()
                    && !is_c_exposed_fn(tcx, id.owner.def_id, exposed)
                    && !self.sig_decs.data[&id.owner.def_id].signature_locked
                    && matches!(
                        self.effective_ptr_kind(receiver),
                        Some(PtrKind::OptRef(_) | PtrKind::Ref(_))
                    )
                {
                    flow.cleanups.push((key, receiver));
                    continue;
                }
                if self.buffer_use(id, PtrKind::Slice(false)) {
                    continue;
                }
            }
            observed.insert(key);
            flow.blocked.insert(Slot::Field(key));
        }
        flow.markers
            .retain(|_, (key, _, _)| !observed.contains(key));
    }

    fn check_buffer_uses(&self, flow: &mut Flow) {
        let tcx = self.tcx;
        for &did in &flow.getters {
            for path in path_uses(tcx, Res::Def(DefKind::Fn, did.to_def_id())) {
                if !flow.transfers.contains(&path)
                    && !parent_expr(tcx, path).is_some_and(|call| {
                        flow.transfers.contains(&call.hir_id)
                            || (hir_called_local_fn(tcx, call) == Some(did)
                                && self.buffer_use(call.hir_id, PtrKind::Slice(false)))
                    })
                {
                    flow.blocked.insert(Slot::Output(did));
                }
            }
        }
        for &id in flow.callbacks.keys() {
            if byte_slice_arrays::captured(tcx, id) {
                flow.blocked.insert(Slot::Callback(id));
            }
            for path in path_uses(tcx, Res::Local(id)) {
                if !parent_expr(tcx, path)
                    .and_then(|method| parent_expr(tcx, method.hir_id))
                    .is_some_and(|call| flow.calls.get(&call.hir_id) == Some(&id))
                {
                    flow.blocked.insert(Slot::Callback(id));
                }
            }
        }
        for &id in &flow.locals {
            if byte_slice_arrays::captured(tcx, id) {
                flow.blocked.insert(Slot::Local(id));
            }
            for path in path_uses(tcx, Res::Local(id)) {
                let after_store = flow
                    .stores
                    .get(&id)
                    .filter(|(_, stmt)| tcx.hir_span(path).lo() >= tcx.hir_span(*stmt).hi());
                if flow.transfers.contains(&path) && after_store.is_none() {
                    continue;
                }
                let access = if after_store.is_none() {
                    PtrKind::OptBoxedSlice
                } else {
                    PtrKind::Slice(false)
                };
                if !self.buffer_use(path, access) {
                    flow.blocked.insert(Slot::Local(id));
                } else if let Some(&(_, stmt)) = after_store {
                    flow.reborrows.push((id, stmt));
                }
            }
        }
    }

    pub(super) fn infer_fresh_buffers(
        &mut self,
        program: &RustProgram<'tcx>,
        exposed: &FxHashSet<String>,
    ) {
        let Some(flow) = self.buffer_flows(program, exposed) else { return };
        let tcx = self.tcx;
        let owners = flow.owners();
        let scopes = flow.affected_functions(&owners, &self.sig_decs);
        if scopes.is_empty() {
            return;
        }
        let active = |id: HirId, slot| scopes.contains(&id.owner.def_id) && owners.contains(&slot);
        for (call, slot) in flow.allocations {
            if active(call, slot) {
                self.fresh_buffers
                    .allocations
                    .insert(call, PtrKind::OptBoxedSlice);
            }
        }
        for (call, slot) in flow.copies {
            if active(call, slot) {
                self.fresh_buffers.copies.insert(call);
            }
        }
        for (id, assignment) in flow.resizes {
            if active(id, Slot::Local(id)) {
                self.resized_arrays
                    .assignments
                    .insert(assignment, PtrKind::OptBoxedSlice);
            }
        }
        for &slot in &owners {
            if let Slot::Output(did) = slot
                && scopes.contains(&did)
            {
                let sig = self.sig_decs.data.get_mut(&did).unwrap();
                self.fresh_buffers.outputs.insert(did);
                let before = sig.output_dec;
                sig.set_output_dec(Some(PtrKind::OptBoxedSlice));
                self.diagnostics.record(
                    DecisionSubject::Return { did },
                    DecisionStage::ReturnInference,
                    before,
                    sig.output_dec,
                    DecisionReason::OwningArrayBoxedSlice,
                    None,
                );
            }
        }
        // A stored input used only as a null marker does not need mutable access.
        for (id, (_, store, index)) in flow.markers {
            let did = id.owner.def_id;
            if scopes.contains(&did)
                && !self.sig_decs.data[&did].signature_locked
                && !is_c_exposed_fn(tcx, did, exposed)
                && !byte_slice_arrays::captured(tcx, id)
                && matches!(self.effective_ptr_kind(id), Some(PtrKind::Raw(_)))
                && path_uses(tcx, Res::Local(id))
                    .into_iter()
                    .all(|site| site == store || self.buffer_use(site, PtrKind::Slice(false)))
            {
                self.fresh_buffers.markers.insert(store);
                self.sig_decs
                    .data
                    .get_mut(&did)
                    .unwrap()
                    .set_input_dec(index, Some(PtrKind::Slice(false)));
                self.set_ownership_binding(
                    id,
                    PtrKind::Slice(false),
                    DecisionReason::ReadOnlyByteBuffer,
                );
            }
        }
        for &slot in &owners {
            if let Slot::Callback(id) = slot
                && scopes.contains(&id.owner.def_id)
            {
                self.fn_ptr_rewrite
                    .annotation_decisions
                    .insert(id, vec![Some(PtrKind::Slice(false))]);
                self.fresh_buffers.callbacks.insert(id);
                self.callbacks.constructors.extend(&flow.callbacks[&id]);
                self.fresh_buffers.callback_calls.extend(
                    flow.calls
                        .iter()
                        .filter_map(|(&call, &source)| (id == source).then_some(call)),
                );
            }
            if let Slot::Local(id) = slot
                && scopes.contains(&id.owner.def_id)
            {
                if let Some((key, _)) = flow.stores.get(&id) {
                    self.fresh_buffers.fields.insert(*key);
                }
                self.set_ownership_binding(
                    id,
                    PtrKind::OptBoxedSlice,
                    DecisionReason::OwningArrayBoxedSlice,
                );
                if let Some(&cursor) = self.fresh_buffers.cursors.get(&id) {
                    self.set_ownership_binding(
                        cursor,
                        PtrKind::SliceCursor(true),
                        DecisionReason::ArrayNeedsCursor,
                    );
                }
                self.raw_bridge_bindings.remove(&id);
            }
        }
        for (id, stmt) in flow.reborrows {
            if owners.contains(&Slot::Local(id)) && scopes.contains(&id.owner.def_id) {
                self.fresh_buffers.reborrows.insert(stmt, tcx.hir_name(id));
            }
        }
        for (field, receiver) in flow.cleanups {
            if self.fresh_buffers.fields.contains(&field) {
                self.mutable_cleanup_receiver(receiver);
            }
        }
    }

    pub(super) fn owned_copy(&self, expr: &mut Expr, call: &hir::Expr<'tcx>) {
        let ExprKind::Call(_, args) = &mut expr.kind else { unreachable!() };
        let E::Call(_, [dst, _]) = call.kind else { unreachable!() };
        self.transform_rhs(&mut args[0], dst, PtrKind::OptBoxedSlice);
        let owner = pprust::expr_to_string(&args[0]);
        let mut names = hir_local_ids_in_expr(call)
            .into_iter()
            .map(|id| self.tcx.hir_name(id).to_string())
            .collect();
        let name = super::super::epoch_split::fresh_name("__crat_buffer", &mut names);
        *args[0] = utils::expr!("({name}).as_deref_mut().unwrap().as_mut_ptr()");
        *expr = utils::expr!(
            "{{ let mut {name} = {owner}; {}; {name} }}",
            pprust::expr_to_string(expr)
        );
    }
}

pub(super) fn raw_argument(tcx: TyCtxt<'_>, mut path: HirId) -> HirId {
    while let Some(expr) = parent_expr(tcx, path)
        && matches!(expr.kind, E::Cast(..))
        && tcx.typeck(path.owner).expr_ty(expr).is_raw_ptr()
    {
        path = expr.hir_id;
    }
    path
}

fn null_test(tcx: TyCtxt<'_>, expr: &hir::Expr<'_>, path: HirId) -> bool {
    match expr.kind {
        E::MethodCall(m, _, [], _) => m.ident.as_str() == "is_null",
        E::Binary(op, a, b) if matches!(op.node, BinOpKind::Eq | BinOpKind::Ne) => {
            hir_is_null_like_ptr_arg(tcx, if a.hir_id == path { b } else { a })
        }
        _ => false,
    }
}
