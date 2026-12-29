//! Follow fresh byte allocations through local results and optional callbacks.
//! An owner can be read, released, returned or transferred into a record.
//! Reject a whole chain if any producer or consumer cannot use that representation.
use hir::ExprKind as E;
use utils::ir::callbacks::option_arg;

use super::*;

#[derive(Default)]
pub(super) struct FreshBuffers {
    pub(super) fields: FxHashSet<StructFieldSlot>,
    pub(super) markers: FxHashSet<HirId>,
    pub(super) callbacks: FxHashSet<HirId>,
    pub(super) callback_args: FxHashSet<HirId>,
    pub(super) callback_calls: FxHashSet<HirId>,
    pub(super) reborrows: FxHashMap<HirId, Symbol>,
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
}

impl Flow {
    fn source(&mut self, tcx: TyCtxt<'_>, dst: Slot, value: &hir::Expr<'_>) {
        if hir_is_null_like_ptr_arg(tcx, value) {
            return;
        }
        if let Some((left, right)) = alternatives(value) {
            self.source(tcx, dst, left);
            self.source(tcx, dst, right);
            return;
        }
        let value = hir_unwrap_casts(value);
        if hir_is_supported_boxed_slice_allocator_root(tcx, value)
            && hir_called_local_fn(tcx, value).is_none()
        {
            self.allocated.insert(dst);
            return;
        }
        let src = if let Some(local) = hir_unwrapped_local_id(value)
            && !matches!(dst, Slot::Local(_))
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

fn byte_pointer(ty: ty::Ty<'_>) -> bool {
    matches!(ty.kind(), ty::RawPtr(t, _) if matches!(t.kind(), ty::Int(ty::IntTy::I8)))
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

// Identify a closed optional callback parameter. C2Rust may wrap Some(f as fn(...))
// in transmute when a C call adds const to both byte pointers. Neither cast is
// needed once the source and destination agree on the new signature.
fn getter_target<'tcx>(
    tcx: TyCtxt<'tcx>,
    arg: &'tcx hir::Expr<'tcx>,
) -> Option<(LocalDefId, HirId)> {
    let mut some = arg;
    if let E::Call(f, [inner]) = arg.kind
        && let ty::FnDef(def, _) = tcx.typeck(arg.hir_id.owner).expr_ty(f).kind()
        && tcx.is_diagnostic_item(rustc_span::sym::transmute, *def)
    {
        some = inner;
    }
    let E::Call(f, [target]) = some.kind else { return None };
    let E::Path(hir::QPath::Resolved(_, ctor)) = f.kind else { return None };
    let Res::Def(DefKind::Ctor(..), ctor) = ctor.res else { return None };
    if !tcx.is_lang_item(tcx.parent(ctor), LangItem::OptionSome) {
        return None;
    }
    let target = hir_unwrap_casts(target);
    let E::Path(hir::QPath::Resolved(_, path)) = target.kind else { return None };
    let Res::Def(DefKind::Fn, def) = path.res else { return None };
    Some((def.as_local()?, target.hir_id))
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
            let (target, site) = getter_target(tcx, arg)?;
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

    fn buffer_read(&self, path: HirId, writable: bool) -> bool {
        let tcx = self.tcx;
        let Some(expr) = parent_expr(tcx, path) else { return false };
        match expr.kind {
            E::Call(_, args) => {
                let Some(index) = args.iter().position(|a| a.hir_id == path) else { return false };
                if let Some(callee) = hir_called_local_fn(tcx, expr) {
                    return self
                        .sig_decs
                        .data
                        .get(&callee)
                        .and_then(|s| s.input_decs.get(index))
                        == Some(&Some(PtrKind::Slice(false)));
                }
                let Some(name) = hir_call_name(expr) else { return false };
                if !hir_call_matches_foreign_name(tcx, expr, name.as_str()) {
                    return false;
                }
                match name.as_str() {
                    "strcmp" | "strncmp" | "strlen" | "printf" | "fprintf" | "strstr" => true,
                    "sscanf" => index < 2 || writable,
                    "strcpy" | "strcat" | "sprintf" => index > 0 || writable,
                    "free" => writable,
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
        for &did in &program.functions {
            let sig = &self.sig_decs.data[&did];
            if sig.signature_locked || is_c_exposed_fn(tcx, did, exposed) {
                continue;
            }
            let ty = tcx.fn_sig(did).instantiate_identity().skip_binder();
            if byte_pointer(ty.output())
                && ty
                    .inputs()
                    .iter()
                    .zip(&sig.input_decs)
                    .any(|(&input, &kind)| {
                        byte_pointer(input) && kind == Some(PtrKind::Slice(false))
                    })
                && let Some(values) = return_values(tcx, did)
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
        if flow.getters.is_empty() {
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
                if self.buffer_read(id, false) {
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
                    && !parent_expr(tcx, path)
                        .is_some_and(|call| flow.transfers.contains(&call.hir_id))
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
                if !self.buffer_read(raw_argument(tcx, path), after_store.is_none()) {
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
        for &slot in &owners {
            if let Slot::Output(did) = slot
                && scopes.contains(&did)
            {
                let sig = self.sig_decs.data.get_mut(&did).unwrap();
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
                    .all(|site| site == store || self.buffer_read(site, false))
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
                self.fresh_buffers
                    .callback_args
                    .extend(&flow.callbacks[&id]);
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
}

fn raw_argument(tcx: TyCtxt<'_>, mut path: HirId) -> HirId {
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
