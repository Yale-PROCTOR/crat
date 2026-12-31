//! A private callback table can pass a counted array through a shared slice.
//! Check every writer of the field, every use of the targets and every
//! forwarding call before changing any of their signatures.
use utils::ir::callbacks::option_arg;

use super::*;

#[derive(Default)]
struct Table {
    fields: Vec<HirId>,
    targets: FxHashSet<LocalDefId>,
    setters: FxHashSet<(LocalDefId, usize)>,
    constructors: FxHashSet<HirId>,
    uses: FxHashSet<HirId>,
    dispatch: Vec<(HirId, StructFieldSlot)>,
    forwarded: FxHashSet<HirId>,
    parameters: FxHashSet<(LocalDefId, usize)>,
    reads: FxHashMap<HirId, bool>,
    shared: FxHashSet<(LocalDefId, usize)>,
}

struct FieldUses<'tcx> {
    tcx: TyCtxt<'tcx>,
    tables: FxHashMap<StructFieldSlot, Table>,
}

impl<'tcx> Visitor<'tcx> for FieldUses<'tcx> {
    fn visit_expr(&mut self, e: &'tcx hir::Expr<'tcx>) {
        if let E::Struct(path, fields, _) = e.kind
            && let Some(did) = hir_local_struct_did_from_qpath(self.tcx, path)
        {
            self.tables.retain(|slot, _| {
                slot.struct_did != did
                    || fields.iter().all(|f| {
                        hir_field_index_by_name(self.tcx, did, f.ident.name)
                            != Some(slot.field_index)
                            || is_none(self.tcx, f.expr)
                    })
            });
        }
        if let Some(slot) = hir_struct_field_slot(self.tcx, e)
            && let Some(table) = self.tables.get_mut(&slot)
        {
            table.fields.push(e.hir_id);
        }
        intravisit::walk_expr(self, e);
    }
}

fn is_none(tcx: TyCtxt<'_>, e: &hir::Expr<'_>) -> bool {
    let E::Path(hir::QPath::Resolved(_, path)) = e.kind else { return false };
    let Res::Def(DefKind::Ctor(..), id) = path.res else { return false };
    tcx.is_lang_item(tcx.parent(id), LangItem::OptionNone)
}

fn private(tcx: TyCtxt<'_>, did: LocalDefId, exposed: &FxHashSet<String>) -> bool {
    tcx.def_kind(did) == DefKind::Fn
        && !tcx.is_foreign_item(did)
        && !tcx.visibility(did).is_public()
        && !is_c_exposed_fn(tcx, did, exposed)
        && [rustc_span::sym::no_mangle, rustc_span::sym::export_name]
            .iter()
            .all(|&a| tcx.get_attrs(did.to_def_id(), a).next().is_none())
}

fn call_arg(tcx: TyCtxt<'_>, path: HirId) -> Option<(LocalDefId, usize)> {
    let call = parent_expr(tcx, path)?;
    let E::Call(_, args) = call.kind else { return None };
    Some((
        hir_called_local_fn(tcx, call)?,
        args.iter().position(|a| a.hir_id == path)?,
    ))
}

impl Table {
    fn registrations<'tcx>(
        &mut self,
        visitor: &TransformVisitor<'_, 'tcx>,
        index: usize,
        sig: ty::FnSig<'tcx>,
        exposed: &FxHashSet<String>,
    ) -> Option<()> {
        let tcx = visitor.tcx;
        let mut copies = FxHashSet::default();
        for &path in &self.fields {
            let parent = parent_expr(tcx, path)?;
            match parent.kind {
                E::Assign(lhs, rhs, _) if lhs.hir_id == path => {
                    if is_none(tcx, rhs) {
                        continue;
                    }
                    let id = utils::hir::local_id(rhs)?;
                    let setter = param_index_for_binding(tcx, id)?;
                    if !private(tcx, setter.0, exposed)
                        || byte_slice_arrays::captured(tcx, id)
                        || path_uses(tcx, Res::Local(id)) != [rhs.hir_id]
                    {
                        return None;
                    }
                    self.setters.insert(setter);
                }
                E::MethodCall(m, base, ..) if base.hir_id == path => match m.ident.as_str() {
                    "is_none" | "is_some" => {}
                    "expect" | "unwrap" => {
                        let call = parent_expr(tcx, parent.hir_id)?;
                        let E::Call(f, args) = call.kind else { return None };
                        if f.hir_id != parent.hir_id {
                            return None;
                        }
                        let field = paired_fields(tcx, &args[index - 1], &args[index])?;
                        self.forwarded.insert(args[index].hir_id);
                        self.dispatch.push((call.hir_id, field));
                    }
                    _ => return None,
                },
                E::Call(..) => {
                    copies.insert(path);
                }
                _ => return None,
            }
        }
        for &(did, i) in &self.setters {
            for call in visitor.private_calls(did, exposed)? {
                let E::Call(_, args) = call.kind else { unreachable!() };
                let arg = &args[i];
                if is_none(tcx, arg) || copies.remove(&arg.hir_id) {
                    continue;
                }
                let some = hir_unwrap_casts(arg);
                let (target, site) = optional_target(tcx, some)?;
                if !private(tcx, target, exposed)
                    || tcx.fn_sig(target).instantiate_identity().skip_binder() != sig
                {
                    return None;
                }
                self.targets.insert(target);
                self.uses.insert(site);
                self.constructors.insert(arg.hir_id);
            }
        }
        (copies.is_empty() && !self.targets.is_empty() && !self.dispatch.is_empty()).then_some(())
    }
}

impl<'tcx> TransformVisitor<'_, 'tcx> {
    // A helper reading a record and forwarding it to other readers need
    // not demand exclusive access to a value shared by several commands.
    fn shared_input(
        &self,
        slot: (LocalDefId, usize),
        shared: &mut FxHashSet<(LocalDefId, usize)>,
        exposed: &FxHashSet<String>,
    ) -> Option<()> {
        let (did, i) = slot;
        let tcx = self.tcx;
        let sig = self.sig_decs.data.get(&did)?;
        match *sig.input_decs.get(i)? {
            Some(PtrKind::OptRef(_)) if !sig.signature_locked && private(tcx, did, exposed) => {}
            _ => return None,
        }
        if !shared.insert(slot) {
            return Some(());
        }
        let param = callee_input_param_binding(tcx, did, i)?;
        if byte_slice_arrays::captured(tcx, param) {
            return None;
        }
        for path in path_uses(tcx, Res::Local(param)) {
            let path = self.skip_identity_casts(path);
            let parent = parent_expr(tcx, path)?;
            match parent.kind {
                E::MethodCall(m, _, [], _) if m.ident.as_str() == "is_null" => {}
                E::Unary(hir::UnOp::Deref, _) => {
                    let field = parent_expr(tcx, parent.hir_id)?;
                    if !matches!(field.kind, E::Field(..))
                        || utils::hir::is_lhs(field, tcx)
                        || matches!(
                            parent_expr(tcx, field.hir_id).map(|e| e.kind),
                            Some(E::AddrOf(..))
                        )
                    {
                        return None;
                    }
                }
                E::Call(..) => self.shared_input(call_arg(tcx, path)?, shared, exposed)?,
                _ => return None,
            }
        }
        Some(())
    }

    // An optional hook can receive an argument or null. Only allow the
    // selected pointer to flow straight into the call, never out of the handler.
    fn nullable_hook_argument(&self, value: HirId) -> Option<()> {
        let tcx = self.tcx;
        let hir::Node::Block(block) = tcx.parent_hir_node(value) else { return None };
        let arm = parent_expr(tcx, block.hir_id)?;
        let choice = parent_expr(tcx, arm.hir_id)?;
        let E::If(_, yes, Some(no)) = choice.kind else { return None };
        let E::Block(other, _) = no.kind else { return None };
        if yes.hir_id != arm.hir_id || !hir_is_null_like_ptr_arg(tcx, other.expr?) {
            return None;
        }
        let E::Call(f, args) = parent_expr(tcx, choice.hir_id)?.kind else { return None };
        let E::MethodCall(m, ..) = f.kind else { return None };
        (matches!(m.ident.as_str(), "unwrap" | "expect")
            && args.iter().any(|a| a.hir_id == choice.hir_id))
        .then_some(())
    }

    // Return whether this read needs a raw pointer at the call boundary.
    fn callback_item_use(
        &self,
        plan: &mut Table,
        value: HirId,
        exposed: &FxHashSet<String>,
        free: &FxHashMap<(LocalDefId, usize), LocalRawParamSummary>,
    ) -> Option<bool> {
        let tcx = self.tcx;
        let Some(input) = call_arg(tcx, value) else {
            return self.nullable_hook_argument(value).map(|_| true);
        };
        match *self.sig_decs.data.get(&input.0)?.input_decs.get(input.1)? {
            Some(PtrKind::OptRef(_)) => {
                self.shared_input(input, &mut plan.shared, exposed)?;
                plan.forwarded.insert(value);
                Some(false)
            }
            // Unconverted helpers are assumed to borrow the record during
            // this call. Reject direct writes and transitive deallocation.
            Some(PtrKind::Raw(_)) | None => {
                let id = callee_input_param_binding(tcx, input.0, input.1)?;
                if !private(tcx, input.0, exposed)
                    || free.get(&input) != Some(&LocalRawParamSummary::BorrowOnly)
                    || byte_slice_arrays::captured(tcx, id)
                {
                    return None;
                }
                for path in path_uses(tcx, Res::Local(id)) {
                    let path = self.skip_identity_casts(path);
                    let Some(e) = parent_expr(tcx, path) else { continue };
                    match e.kind {
                        E::Unary(hir::UnOp::Deref, _) if utils::hir::is_lhs(e, tcx) => return None,
                        E::Assign(_, rhs, _) if rhs.hir_id == path => return None,
                        E::Call(..) if hir_called_local_fn(tcx, e).is_none() => return None,
                        E::Ret(_) | E::AddrOf(..) | E::Struct(..) => return None,
                        _ => {}
                    }
                }
                Some(true)
            }
            _ => None,
        }
    }

    fn counted_uses(
        &self,
        plan: &mut Table,
        index: usize,
        exposed: &FxHashSet<String>,
        free: &FxHashMap<(LocalDefId, usize), LocalRawParamSummary>,
    ) -> Option<()> {
        let tcx = self.tcx;
        let mut todo: Vec<_> = plan.targets.iter().map(|&did| (did, index)).collect();
        while let Some((did, i)) = todo.pop() {
            if !plan.parameters.insert((did, i)) {
                continue;
            }
            if !private(tcx, did, exposed) || i == 0 {
                return None;
            }
            let arg = callee_input_param_binding(tcx, did, i)?;
            let count = callee_input_param_binding(tcx, did, i - 1)?;
            if byte_slice_arrays::captured(tcx, arg) {
                return None;
            }
            for site in path_uses(tcx, Res::Local(arg)) {
                if let Some((dest, pos)) = call_arg(tcx, site) {
                    let E::Call(f, args) = parent_expr(tcx, site)?.kind else { return None };
                    if pos == 0 || utils::hir::local_id(&args[pos - 1]) != Some(count) {
                        return None;
                    }
                    plan.uses.insert(f.hir_id);
                    plan.forwarded.insert(site);
                    todo.push((dest, pos));
                    continue;
                }
                let read = byte_slice_arrays::element(tcx, site)?;
                let value = self.skip_identity_casts(read.hir_id);
                let raw = self.callback_item_use(plan, value, exposed, free)?;
                plan.reads.insert(read.hir_id, raw);
            }
        }
        for &(did, _) in &plan.parameters {
            if path_uses(tcx, Res::Def(DefKind::Fn, did.to_def_id()))
                .iter()
                .any(|id| !plan.uses.contains(id))
            {
                return None;
            }
        }
        (!plan.reads.is_empty()).then_some(())
    }

    pub(in super::super) fn infer_counted_callbacks(
        &mut self,
        program: &RustProgram<'tcx>,
        exposed: &FxHashSet<String>,
        free: &FxHashMap<(LocalDefId, usize), LocalRawParamSummary>,
    ) {
        let tcx = self.tcx;
        let mut uses = FieldUses {
            tcx,
            tables: FxHashMap::default(),
        };
        for &did in &program.structs {
            let adt = tcx.adt_def(did);
            if !adt.is_struct() || tcx.generics_of(did).count() != 0 {
                continue;
            }
            for (field_index, field) in adt.non_enum_variant().fields.iter().enumerate() {
                let slot = StructFieldSlot {
                    struct_did: did,
                    field_index,
                };
                if self.c_exposed_abi_fields.contains(&slot)
                    || self.c_exposed_thin_abi_fields.contains(&slot)
                {
                    continue;
                }
                let Some(cb) = option_arg(tcx, tcx.type_of(field.did).instantiate_identity())
                else {
                    continue;
                };
                if cb.is_fn_ptr() && counted_input(tcx, cb.fn_sig(tcx).skip_binder()).is_some() {
                    uses.tables.insert(slot, Table::default());
                }
            }
        }
        if uses.tables.is_empty() {
            return;
        }
        for did in tcx.hir_body_owners() {
            uses.visit_body(tcx.hir_body_owned_by(did))
        }
        for (slot, mut plan) in uses.tables {
            let field = &tcx.adt_def(slot.struct_did).non_enum_variant().fields
                [FieldIdx::from_usize(slot.field_index)];
            let cb = option_arg(tcx, tcx.type_of(field.did).instantiate_identity()).unwrap();
            let sig = cb.fn_sig(tcx).skip_binder();
            let (index, element) = counted_input(tcx, sig).unwrap();
            if plan.registrations(self, index, sig, exposed).is_none()
                || self.counted_uses(&mut plan, index, exposed, free).is_none()
            {
                continue;
            }
            let view = format!("&[Option<&{}>]", self.anonymous_ty_name(element));
            let inputs = sig
                .inputs()
                .iter()
                .enumerate()
                .map(|(i, &ty)| {
                    if i == index {
                        view.clone()
                    } else {
                        self.anonymous_ty_name(ty)
                    }
                })
                .collect::<Vec<_>>()
                .join(", ");
            let output = self.anonymous_ty_name(sig.output());
            let callback = utils::ty!("Option<unsafe fn({inputs}) -> {output}>");
            self.callbacks.fields.insert(slot, callback.clone());
            for setter in plan.setters {
                self.nested_borrows
                    .parameters
                    .insert(setter, callback.clone());
            }
            for (did, i) in plan.shared {
                let local = callee_input_param_binding(tcx, did, i).unwrap();
                let kind = PtrKind::OptRef(false);
                self.set_ownership_binding(local, kind, DecisionReason::FnPtrGroupDecision);
                self.sig_decs
                    .data
                    .get_mut(&did)
                    .unwrap()
                    .set_input_dec(i, Some(kind));
            }
            for param in plan.parameters {
                self.nested_borrows
                    .parameters
                    .insert(param, utils::ty!("{view}"));
            }
            self.callbacks.constructors.extend(plan.constructors);
            self.callbacks.handlers.extend(plan.targets);
            self.callbacks.forwarded.extend(plan.forwarded);
            for (id, field) in plan.dispatch {
                self.callbacks
                    .calls
                    .insert(id, (index, self.field_ptr_kind(field)));
            }
            self.callbacks.reads.extend(plan.reads);
        }
    }
}

fn counted_input<'tcx>(tcx: TyCtxt<'tcx>, sig: ty::FnSig<'tcx>) -> Option<(usize, ty::Ty<'tcx>)> {
    if sig.c_variadic || !sig.safety.is_unsafe() {
        return None;
    }
    sig.inputs().windows(2).enumerate().find_map(|(i, pair)| {
        let ty::RawPtr(inner, _) = pair[1].kind() else { return None };
        let ty::RawPtr(record, _) = inner.kind() else { return None };
        (pair[0] == tcx.types.usize && raw_pointer_pointee_is_local_struct(tcx, *inner))
            .then_some((i + 1, *record))
    })
}
