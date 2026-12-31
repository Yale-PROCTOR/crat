//! Keep callback parameter decisions consistent across forwarders,
//! registrations, function pointer storage and indirect calls.
use hir::ExprKind as E;

use super::*;

mod counted;

#[derive(Default)]
pub(super) struct Callbacks {
    pub(super) constructors: FxHashSet<HirId>,
    pub(super) fields: FxHashMap<StructFieldSlot, Ty>,
    pub(super) handlers: FxHashSet<LocalDefId>,
    pub(super) forwarded: FxHashSet<HirId>,
    calls: FxHashMap<HirId, (usize, Option<PtrKind>)>,
    reads: FxHashMap<HirId, bool>,
}

impl Callbacks {
    // Keep the vector of borrowed values alive for exactly this call. The
    // table stores raw slots, so none of the pointees need to move or clone.
    pub(super) fn dispatch(&self, id: HirId, args: &mut [P<Expr>]) {
        let Some(&(index, kind)) = self.calls.get(&id) else { return };
        let (values, start) = match &unwrap_paren(&args[index]).kind {
            ExprKind::MethodCall(call) => (&call.receiver, pprust::expr_to_string(&call.args[0])),
            _ => (&args[index], "0".to_owned()),
        };
        let count = match &unwrap_paren(&args[index - 1]).kind {
            ExprKind::MethodCall(call) => &call.receiver,
            ExprKind::Binary(_, n, _) => n,
            _ => &args[index - 1],
        };
        let len = pprust::expr_to_string(count);
        let values = pprust::expr_to_string(values);
        let slice = match kind {
            Some(PtrKind::OptBoxedSlice) => {
                format!("({values}).as_deref().unwrap_or_default()[..{len}]")
            }
            Some(PtrKind::BoxedSlice | PtrKind::Slice(_)) => format!("({values})[..{len}]"),
            _ => format!(
                "(if {len} == 0 {{ &[][..] }} else {{ std::slice::from_raw_parts({values}, {len}) }})"
            ),
        };
        args[index] = P(utils::expr!(
            "&{slice}[({start}) as usize..].iter().map(|p| p.as_ref()).collect::<Vec<_>>()"
        ));
    }

    pub(super) fn rewrite_read(&self, e: &mut Expr, map: &AstToHir) -> bool {
        if self.reads.is_empty() {
            return false;
        }
        let Some(raw) = map.local_map.get(&e.id).and_then(|id| self.reads.get(id)) else {
            return false;
        };
        let ExprKind::Unary(UnOp::Deref, ptr) = &e.kind else { return false };
        let (base, index) = match &unwrap_paren(ptr).kind {
            ExprKind::MethodCall(call) => (&call.receiver, pprust::expr_to_string(&call.args[0])),
            _ => (ptr, "0".to_string()),
        };
        let item = format!("{}[({index}) as usize]", pprust::expr_to_string(base));
        *e = if *raw {
            utils::expr!(
                "{item}.map_or(std::ptr::null_mut(), |v| std::ptr::from_ref(v).cast_mut())"
            )
        } else {
            utils::expr!("{item}")
        };
        true
    }
}

impl<'tcx> TransformVisitor<'_, 'tcx> {
    pub(super) fn infer_callback_contexts(
        &mut self,
        program: &RustProgram<'tcx>,
        exposed: &FxHashSet<String>,
    ) {
        let tcx = self.tcx;
        let mut forwarded = FxHashMap::default();
        loop {
            let count = forwarded.len();
            for &did in &program.functions {
                let body = tcx.hir_body_owned_by(did);
                if !body.params.iter().any(|p| {
                    self.fn_ptr_rewrite
                        .annotation_decisions
                        .contains_key(&p.pat.hir_id)
                }) || self
                    .sig_decs
                    .data
                    .get(&did)
                    .is_none_or(|s| s.signature_locked)
                    || self.fn_ptr_rewrite.direct_rewrite.contains(&did)
                    || is_c_exposed_fn(tcx, did, exposed)
                {
                    continue;
                }
                for (index, param) in body.params.iter().enumerate() {
                    let id = param.pat.hir_id;
                    if !forwarded.contains_key(&(did, index))
                        && tcx.typeck(did).node_type(id).is_raw_ptr()
                        && let Some(kind) = self.context_kind(id, &forwarded)
                    {
                        forwarded.insert((did, index), kind);
                        self.ptr_kinds.insert(id, kind);
                        self.forced_raw_bindings.remove(&id);
                        self.sig_decs.data.get_mut(&did).unwrap().input_decs[index] = Some(kind);
                        record_signature_input_event(
                            &mut self.diagnostics,
                            tcx,
                            &self.sig_decs,
                            did,
                            index,
                            DecisionReason::FnPtrGroupDecision,
                        );
                    }
                }
            }
            if count == forwarded.len() {
                break;
            }
        }
    }

    fn context_kind(
        &self,
        id: HirId,
        forwarded: &FxHashMap<(LocalDefId, usize), PtrKind>,
    ) -> Option<PtrKind> {
        let tcx = self.tcx;
        if tcx
            .typeck(id.owner)
            .closure_min_captures
            .items()
            .any(|(_, c)| c.contains_key(&id))
        {
            return None;
        }
        let mut kind = None;
        for path in path_uses(tcx, Res::Local(id)) {
            let call = parent_expr(tcx, path)?;
            let hir::ExprKind::Call(func, args) = call.kind else { return None };
            let index = args.iter().position(|a| a.hir_id == path)?;
            let expected = if let Some(f) = hir_called_local_fn(tcx, call) {
                *forwarded.get(&(f, index))?
            } else {
                (*self.callback_decisions(func)?.get(index)?)?
            };
            if !matches!(expected, PtrKind::Ref(false) | PtrKind::OptRef(false))
                || *kind.get_or_insert(expected) != expected
            {
                return None;
            }
        }
        kind
    }
}

// Identify a closed optional callback parameter. C2Rust may wrap Some(f as fn(...))
// in transmute when a C call adds const to both byte pointers. Neither cast is
// needed once the source and destination agree on the new signature.
pub(super) fn optional_target<'tcx>(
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

// A read of the count field has no side effects. Only accept the same
// owner on both sides, including corresponding suffixes (n - k, p + k).
pub(super) fn paired_fields(
    tcx: TyCtxt<'_>,
    count: &hir::Expr<'_>,
    ptr: &hir::Expr<'_>,
) -> Option<StructFieldSlot> {
    let (count, ptr) = match ptr.kind {
        E::MethodCall(m, base, [off], _) if matches!(m.ident.as_str(), "add" | "offset") => {
            let (n, sub) = match count.kind {
                E::MethodCall(m, n, [sub], _) if m.ident.as_str() == "wrapping_sub" => (n, sub),
                E::Binary(op, n, sub) if op.node == BinOpKind::Sub => (n, sub),
                _ => return None,
            };
            let start = utils::hir::eval_to_int(off, tcx)?;
            if start < 0 || start != utils::hir::eval_to_int(sub, tcx)? {
                return None;
            }
            (n, base)
        }
        _ => (count, ptr),
    };
    let owner = |e: &hir::Expr<'_>| {
        let E::Field(base, _) = e.kind else { return None };
        utils::hir::local_id(base).or_else(|| hir_direct_raw_deref_local_id(base))
    };
    (owner(count)? == owner(ptr)?).then_some(())?;
    hir_struct_field_slot(tcx, ptr)
}
