//! A pointer passed by address has one storage type across all its callers.
//! The borrow of that storage lasts for a call, while a value written into
//! it can live as long as an independent input borrow.
use super::*;

#[derive(Default)]
pub(super) struct NestedBorrows {
    pub(super) parameters: FxHashMap<(LocalDefId, usize), Ty>,
    pub(super) lifetimes: FxHashMap<LocalDefId, Vec<Symbol>>,
    pub(super) swaps: FxHashMap<LocalDefId, (Symbol, Symbol)>,
    pub(super) deferred: FxHashSet<HirId>,
    pub(super) stores: FxHashMap<HirId, PtrKind>,
    pub(super) loads: FxHashSet<HirId>,
    pub(super) projections: FxHashMap<HirId, Expr>,
}

#[derive(Default)]
struct Storage {
    slots: FxHashSet<HirId>,
    locals: FxHashSet<HirId>,
    deferred: Vec<HirId>,
    loads: FxHashSet<HirId>,
    sources: FxHashSet<HirId>,
    stores: Vec<HirId>,
    derefs: Vec<(HirId, HirId)>,
    nullable: bool,
    checks_null: bool,
    slice: bool,
    mutable: bool,
    swaps: FxHashMap<LocalDefId, (Symbol, Symbol)>,
    lifetime: Option<Symbol>,
}

fn slot_arg(tcx: TyCtxt<'_>, expr: &hir::Expr<'_>) -> Option<HirId> {
    let call = parent_expr(tcx, expr.hir_id)?;
    let hir::ExprKind::Call(_, args) = call.kind else { return None };
    let index = args.iter().position(|a| a.hir_id == expr.hir_id)?;
    callee_input_param_binding(tcx, hir_called_local_fn(tcx, call)?, index)
}

fn init(tcx: TyCtxt<'_>, id: HirId) -> Option<&hir::Expr<'_>> {
    let hir::Node::LetStmt(local) = tcx.parent_hir_node(id) else { return None };
    local.init
}

// A null initializer is dead if the first use assigns a stack address in
// the declaration's block. Leave the borrow at its original assignment.
fn first_assignment(tcx: TyCtxt<'_>, block: HirId, first: HirId) -> Option<&hir::Expr<'_>> {
    let assign = parent_expr(tcx, first)?;
    let hir::ExprKind::Assign(lhs, rhs, _) = assign.kind else { return None };
    let hir::Node::Stmt(stmt) = tcx.parent_hir_node(assign.hir_id) else { return None };
    (lhs.hir_id == first
        && tcx.parent_hir_id(stmt.hir_id) == block
        && hir_addr_local(rhs).is_some())
    .then_some(rhs)
}

fn slot_swap(tcx: TyCtxt<'_>, did: LocalDefId) -> Option<(HirId, HirId)> {
    let body = tcx.hir_body_owned_by(did);
    let hir::ExprKind::Block(block, _) = body.value.kind else { return None };
    let [first, second, third] = block.stmts else { return None };
    let hir::StmtKind::Let(tmp) = first.kind else { return None };
    let hir::StmtKind::Semi(write) = second.kind else { return None };
    let hir::StmtKind::Semi(restore) = third.kind else { return None };
    let hir::ExprKind::Assign(a, b, _) = write.kind else { return None };
    let hir::ExprKind::Assign(c, t, _) = restore.kind else { return None };
    let x = hir_direct_raw_deref_local_id(tmp.init?)?;
    let y = hir_direct_raw_deref_local_id(b)?;
    (block.expr.is_none()
        && x != y
        && hir_direct_raw_deref_local_id(a) == Some(x)
        && hir_direct_raw_deref_local_id(c) == Some(y)
        && hir_unwrapped_local_id(t) == Some(tmp.pat.hir_id))
    .then_some((x, y))
}

impl<'tcx> TransformVisitor<'_, 'tcx> {
    // All callers must agree before changing the type of an owned slot
    // or a private helper's transfer convention.
    pub(super) fn private_calls(
        &self,
        did: LocalDefId,
        exposed: &FxHashSet<String>,
    ) -> Option<Vec<&'tcx hir::Expr<'tcx>>> {
        let tcx = self.tcx;
        if self.sig_decs.data.get(&did)?.signature_locked || is_c_exposed_fn(tcx, did, exposed) {
            return None;
        }
        let mut calls = Vec::new();
        for path in path_uses(tcx, Res::Def(DefKind::Fn, did.to_def_id())) {
            let call = parent_expr(tcx, path)?;
            let hir::ExprKind::Call(callee, _) = call.kind else { return None };
            if callee.hir_id != path {
                return None;
            }
            calls.push(call);
        }
        (!calls.is_empty()).then_some(calls)
    }

    pub(super) fn slot_callers(
        &self,
        id: HirId,
        index: usize,
        exposed: &FxHashSet<String>,
    ) -> Option<Vec<&'tcx [hir::Expr<'tcx>]>> {
        let did = id.owner.def_id;
        let sig = self.sig_decs.data.get(&did)?;
        let kind = self.effective_ptr_kind(id)?;
        if sig.input_decs[index] != Some(kind)
            || !matches!(kind, PtrKind::Ref(_) | PtrKind::OptRef(_))
        {
            return None;
        }
        let mut calls = Vec::new();
        for call in self.private_calls(did, exposed)? {
            let hir::ExprKind::Call(_, args) = call.kind else { unreachable!() };
            if hir_is_null_like_ptr_arg(self.tcx, args.get(index)?) {
                if !kind.is_optional() {
                    return None;
                }
            } else {
                calls.push(args);
            }
        }
        Some(calls)
    }

    pub(super) fn infer_nested_borrows(
        &mut self,
        program: &RustProgram<'tcx>,
        exposed: &FxHashSet<String>,
    ) {
        let tcx = self.tcx;
        let mut visited = FxHashSet::default();
        for &did in &program.functions {
            for param in tcx.hir_body_owned_by(did).params {
                let id = param.pat.hir_id;
                if !matches!(tcx.typeck(did).node_type(id).kind(),ty::RawPtr(t,_) if t.is_raw_ptr())
                    || visited.contains(&id)
                {
                    continue;
                }
                let mut group = Storage::default();
                if self.collect_slots(id, &mut group, exposed).is_some()
                    && (!group.locals.is_empty() || (group.slice && !group.sources.is_empty()))
                {
                    self.apply_slots(&group);
                }
                visited.extend(group.slots);
            }
        }
    }

    fn collect_slots(
        &self,
        first: HirId,
        group: &mut Storage,
        exposed: &FxHashSet<String>,
    ) -> Option<()> {
        let tcx = self.tcx;
        let mut pending = vec![first];
        let mut forwarding = Vec::new();
        let mut typ = None;
        let mut roots = Vec::new();
        let mut reborrowed = false;
        while let Some(id) = pending.pop() {
            if !group.slots.insert(id) {
                continue;
            }
            let (did, index) = param_index_for_binding(tcx, id)?;
            let ty::RawPtr(inner, _) = tcx.typeck(did).node_type(id).kind() else { return None };
            let ty::RawPtr(base, _) = inner.kind() else { return None };
            if base.is_raw_ptr()
                || base.is_c_void(tcx)
                || *inner != *typ.get_or_insert(*inner)
                || self.output_arrays.parameters.contains_key(&id)
            {
                return None;
            }
            if matches!(inner.kind(), ty::RawPtr(_, Mutability::Mut)) {
                group.mutable |= self
                    .analysis
                    .mutability_result
                    .function_body_fact(did, index + 1, 1)
                    .is_some_and(|f| f.is_mutable());
            }
            for args in self.slot_callers(id, index, exposed)? {
                let arg = &args[index];
                if let Some(other) = hir_unwrapped_local_id(arg) {
                    pending.push(other);
                    forwarding.push((did, args));
                    continue;
                }
                let (local, _) = hir_addr_local(arg)?;
                if tcx.typeck(local.owner).node_type(local) != *inner {
                    return None;
                }
                if group.locals.insert(local) {
                    let mut init = init(tcx, local)?;
                    let block = tcx.hir_parent_id_iter(local).nth(2)?;
                    let paths = path_uses(tcx, Res::Local(local));
                    let mut paths = paths.as_slice();
                    if hir_is_null_like_ptr_arg(tcx, init) {
                        if let [first, rest @ ..] = paths
                            && let Some(rhs) = first_assignment(tcx, block, *first)
                        {
                            group.deferred.push(local);
                            paths = rest;
                            init = rhs;
                        } else {
                            group.nullable = true;
                        }
                    } else if !matches!(hir_unwrap_casts(init).kind, hir::ExprKind::AddrOf(..)) {
                        return None;
                    }
                    // Cover the entire loop or branch containing the last use.
                    let last = *paths.last()?;
                    let end = tcx
                        .hir_parent_id_iter(last)
                        .take_while(|&id| id != block)
                        .last()
                        .unwrap_or(last);
                    roots.push((local, init, tcx.hir_span(end).hi()));
                    for &path in paths {
                        let usage = parent_expr(tcx, path)?;
                        match usage.kind {
                            hir::ExprKind::AddrOf(..) => pending.push(slot_arg(tcx, usage)?),
                            hir::ExprKind::Call(..) => {
                                group.mutable |= self.slot_reborrow(local, usage, path)?;
                                reborrowed = true;
                            }
                            hir::ExprKind::Unary(hir::UnOp::Deref, _) => {
                                group.mutable |= utils::hir::is_lhs(usage, tcx)
                            }
                            hir::ExprKind::MethodCall(method, _, _, _)
                                if method.ident.as_str() == "offset_from" => {}
                            hir::ExprKind::MethodCall(method, _, [], _)
                                if method.ident.as_str() == "is_null" =>
                            {
                                group.checks_null = true
                            }
                            _ => return None,
                        }
                    }
                }
            }
            if let Some((a, b)) = slot_swap(tcx, did)
                && (a == id || b == id)
            {
                if self.effective_ptr_kind(id)? != PtrKind::Ref(true) {
                    return None;
                }
                pending.push(if a == id { b } else { a });
                group.swaps.insert(did, (tcx.hir_name(a), tcx.hir_name(b)));
                group.mutable |= matches!(inner.kind(), ty::RawPtr(_, Mutability::Mut));
                continue;
            }
            for path in path_uses(tcx, Res::Local(id)) {
                let access = parent_expr(tcx, path)?;
                match access.kind {
                    hir::ExprKind::MethodCall(method, _, [], _)
                        if method.ident.as_str() == "is_null" =>
                    {
                        continue;
                    }
                    hir::ExprKind::Call(..) => {
                        pending.push(slot_arg(tcx, tcx.hir_expect_expr(path))?);
                        continue;
                    }
                    hir::ExprKind::Unary(hir::UnOp::Deref, _) => (),
                    _ => return None,
                }
                if let hir::Node::LetStmt(local) = tcx.parent_hir_node(access.hir_id) {
                    for usage in path_uses(tcx, Res::Local(local.pat.hir_id)) {
                        let expr = parent_expr(tcx, usage)?;
                        if !matches!(expr.kind, hir::ExprKind::Unary(hir::UnOp::Deref, _))
                            || utils::hir::is_lhs(expr, tcx)
                        {
                            return None;
                        }
                    }
                    group.loads.insert(local.pat.hir_id);
                    continue;
                }
                let parent = parent_expr(tcx, access.hir_id)?;
                match parent.kind {
                    hir::ExprKind::Unary(hir::UnOp::Deref, _) => {
                        group.mutable |= utils::hir::is_lhs(parent, tcx);
                        group.derefs.push((id, parent.hir_id));
                    }
                    hir::ExprKind::Assign(lhs, rhs, _) if lhs.hir_id == access.hir_id => {
                        let rhs = hir_unwrap_casts(rhs);
                        if let Some(other) = hir_direct_raw_deref_local_id(rhs) {
                            pending.push(other);
                            continue;
                        }
                        if let Some(src) = hir_unwrapped_local_id(rhs)
                            && let Some(value) = init(tcx, src)
                        {
                            pending.push(hir_direct_raw_deref_local_id(value)?);
                            group.stores.push(lhs.hir_id);
                            continue;
                        }
                        group.stores.push(lhs.hir_id);
                        if hir_is_null_like_ptr_arg(tcx, rhs) {
                            group.nullable = true;
                            continue;
                        }
                        let src = match rhs.kind {
                            hir::ExprKind::MethodCall(m, base, [_], _)
                                if matches!(m.ident.as_str(), "add" | "offset") =>
                            {
                                group.slice = true;
                                hir_unwrapped_local_id(base)?
                            }
                            hir::ExprKind::AddrOf(_, _, field) => {
                                let hir::ExprKind::Field(base, _) = field.kind else { return None };
                                hir_unwrapped_local_id(base)
                                    .or_else(|| hir_direct_raw_deref_local_id(base))?
                            }
                            _ => hir_unwrapped_local_id(rhs)?,
                        };
                        param_index_for_binding(tcx, src)?;
                        group.sources.insert(src);
                    }
                    hir::ExprKind::Assign(lhs, _, _) => {
                        pending.push(hir_direct_raw_deref_local_id(lhs)?)
                    }
                    _ => return None,
                }
            }
        }
        if reborrowed || !group.deferred.is_empty() {
            if group.swaps.is_empty() || group.nullable {
                return None;
            }
            // Either stack value may be in either slot after a swap.
            for &(local, root, _) in &roots {
                let hir::ExprKind::AddrOf(_, m, place) = hir_unwrap_casts(root).kind else {
                    return None;
                };
                let end = roots
                    .iter()
                    .filter(|(id, _, _)| id.owner == local.owner)
                    .map(|(_, _, end)| *end)
                    .max()?;
                let typeck = tcx.typeck(local.owner);
                if group.mutable && !m.is_mut()
                    || hir_unwrapped_local_id(place).is_none()
                    || typeck.expr_ty(place) != unwrap_ptr_from_mir_ty(typeck.node_type(local))?.0
                    || byte_slice_arrays::captured(tcx, local)
                    || !resized_arrays::uninterrupted_borrow(tcx, place, end, &[])
                {
                    return None;
                }
            }
        }
        // A wrapper forwarding the slot also forwards the lifetime of each
        // stored source. No lifetime relationship is needed at a local root.
        loop {
            let n = group.sources.len();
            for &(did, args) in &forwarding {
                for (index, param) in tcx.hir_body_owned_by(did).params.iter().enumerate() {
                    if group.sources.contains(&param.pat.hir_id) {
                        let src = hir_unwrapped_local_id(args.get(index)?)?;
                        param_index_for_binding(tcx, src)?;
                        group.sources.insert(src);
                    }
                }
            }
            if n == group.sources.len() {
                break;
            }
        }
        for &source in &group.sources {
            let (did, idx) = param_index_for_binding(tcx, source)?;
            if let Some(lt) = self.sig_decs.data.get(&did)?.input_lifetimes[idx]
                && *group.lifetime.get_or_insert(lt) != lt
            {
                return None;
            }
            match self.effective_ptr_kind(source) {
                Some(PtrKind::Slice(false)) => group.slice = true,
                Some(PtrKind::Ref(_)) => (),
                Some(PtrKind::OptRef(false)) => group.nullable = true,
                _ if tcx.typeck(source.owner).node_type(source).is_ref() => (),
                _ => return None,
            }
        }
        // An empty suffix is a valid (non-null) one-past-the-end pointer.
        if group.slice && group.checks_null {
            return None;
        }
        // Copying or moving an exclusive borrow out of another slot needs
        // different ownership handling.
        if group.mutable
            && (group.nullable
                || group.slice
                || !group.stores.is_empty()
                || !group.loads.is_empty())
        {
            return None;
        }
        Some(())
    }

    fn slot_reborrow(&self, local: HirId, call: &hir::Expr<'_>, path: HirId) -> Option<bool> {
        let tcx = self.tcx;
        let param = slot_arg(tcx, tcx.hir_expect_expr(path))?;
        let (did, i) = param_index_for_binding(tcx, param)?;
        let sig = self.sig_decs.data.get(&did)?;
        let kind = sig.input_decs[i]?;
        if !matches!(
            kind,
            PtrKind::Ref(_) | PtrKind::OptRef(_) | PtrKind::Slice(_)
        ) || hir_local_id_counts_in_expr(call).get(&local) != Some(&1)
            || sig.input_lifetimes[i].is_some() && sig.input_lifetimes[i] != sig.output_lifetime
        {
            return None;
        }
        let result = tcx.typeck(local.owner).expr_ty(call);
        (result.is_unit()
            || result.is_numeric()
            || result.is_bool()
            || matches!(parent_expr(tcx, call.hir_id)?.kind,
                hir::ExprKind::MethodCall(method, _, [], _) if method.ident.as_str() == "is_null"))
        .then_some(kind.is_mut())
    }

    fn apply_slots(&mut self, group: &Storage) {
        let tcx = self.tcx;
        let kind = if group.slice {
            PtrKind::Slice(false)
        } else if group.nullable {
            PtrKind::OptRef(false)
        } else {
            PtrKind::Ref(group.mutable)
        };
        for &id in group.locals.iter().chain(&group.loads) {
            self.ptr_kinds.insert(id, kind);
            self.forced_raw_bindings.remove(&id);
            self.raw_bridge_bindings.remove(&id);
        }
        self.nested_borrows.swaps.extend(&group.swaps);
        self.nested_borrows.deferred.extend(&group.deferred);
        let stored = group.lifetime.unwrap_or_else(|| {
            Symbol::intern(&format!("stored{}", self.nested_borrows.parameters.len()))
        });
        for &id in &group.slots {
            let (did, index) = param_index_for_binding(tcx, id).unwrap();
            let (inner, _) = unwrap_ptr_from_mir_ty(tcx.typeck(did).node_type(id)).unwrap();
            let (elem, _) = unwrap_ptr_from_mir_ty(inner).unwrap();
            let outer = self.effective_ptr_kind(id).unwrap();
            let mutable = if outer.is_mut() { "mut " } else { "" };
            let lt = if !group.sources.is_empty() || group.slots.len() > 1 {
                self.nested_borrows
                    .lifetimes
                    .entry(did)
                    .or_default()
                    .push(stored);
                Some(stored)
            } else {
                None
            };
            let inner = match kind {
                PtrKind::Slice(m) => self.mk_slice_ty_with_lifetime(elem, m, lt),
                PtrKind::OptRef(m) => self.mk_opt_ref_ty_with_lifetime(elem, m, lt),
                _ => self.mk_ref_ty_with_lifetime(elem, group.mutable, lt),
            };
            let ty = format!("&{mutable}{}", pprust::ty_to_string(&inner));
            let ty = if matches!(outer, PtrKind::OptRef(_)) {
                utils::ty!("Option<{ty}>")
            } else {
                utils::ty!("{ty}")
            };
            self.nested_borrows.parameters.insert((did, index), ty);
        }
        for &id in &group.sources {
            let (did, index) = param_index_for_binding(tcx, id).unwrap();
            if let ty::Ref(_, _, m) = tcx.typeck(did).node_type(id).kind() {
                let k = PtrKind::Ref(m.is_mut());
                self.sig_decs.data.get_mut(&did).unwrap().input_decs[index] = Some(k);
                self.ptr_kinds.insert(id, k);
            }
            self.sig_decs.data.get_mut(&did).unwrap().input_lifetimes[index] = Some(stored);
        }
        // The generic &*p code assumes the pointee is already a reference.
        if kind == PtrKind::OptRef(false) {
            for &id in &group.locals {
                for path in path_uses(tcx, Res::Local(id)) {
                    if let Some(access) = parent_expr(tcx, path)
                        && matches!(access.kind, hir::ExprKind::Unary(hir::UnOp::Deref, _))
                        && let Some(parent) = parent_expr(tcx, access.hir_id)
                        && matches!(
                            parent.kind,
                            hir::ExprKind::AddrOf(hir::BorrowKind::Ref, Mutability::Not, _)
                        )
                    {
                        self.nested_borrows
                            .projections
                            .insert(parent.hir_id, utils::expr!("{}.unwrap()", tcx.hir_name(id)));
                    }
                }
            }
        }
        for &(id, access) in &group.derefs {
            let name = tcx.hir_name(id);
            let src = match self.effective_ptr_kind(id).unwrap() {
                PtrKind::OptRef(true) if group.mutable => format!("{name}.as_deref_mut().unwrap()"),
                PtrKind::OptRef(_) => format!("{name}.as_deref().unwrap()"),
                _ => name.to_string(),
            };
            let expr = if group.slice {
                utils::expr!("(*{src})[0]")
            } else if group.nullable {
                utils::expr!("*(*{src}).unwrap()")
            } else {
                utils::expr!("**{src}")
            };
            self.nested_borrows.projections.insert(access, expr);
        }
        self.nested_borrows.loads.extend(&group.loads);
        self.nested_borrows
            .stores
            .extend(group.stores.iter().map(|&id| (id, kind)));
    }
}
