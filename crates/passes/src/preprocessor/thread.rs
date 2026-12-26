use super::*;

// Restore the typed call before the argument's ownership is inferred.
pub(super) fn workers(tcx: TyCtxt<'_>, ctx: &HirCtx) -> FxHashMap<HirId, LocalDefId> {
    ctx.thread_creates
        .iter()
        .filter_map(|&id| Some((id, worker(tcx, ctx, tcx.hir_expect_expr(id))?)))
        .collect()
}

fn local(expr: &hir::Expr<'_>) -> Option<HirId> {
    let hir::ExprKind::Path(QPath::Resolved(_, path)) = expr.kind else { return None };
    let Res::Local(id) = path.res else { return None };
    Some(id)
}

fn worker<'tcx>(
    tcx: TyCtxt<'tcx>,
    ctx: &HirCtx,
    call: &'tcx hir::Expr<'tcx>,
) -> Option<LocalDefId> {
    let hir::ExprKind::Call(_, [handle, attrs, callback, arg]) = call.kind else { return None };
    let hir::ExprKind::AddrOf(_, Mutability::Mut, handle) = handle.kind else { return None };
    let hir::ExprKind::Cast(null, _) = attrs.kind else { return None };
    let hir::ExprKind::Lit(lit) = null.kind else { return None };
    if ctx.bound_occurrences.get(&local(handle)?)?.len() != 1
        || !matches!(lit.node, LitKind::Int(n, _) if n.0 == 0)
    {
        return None;
    }
    // C2Rust can wrap the function item in Some and transmute it through void *.
    let mut callback = callback;
    let did = loop {
        match callback.kind {
            hir::ExprKind::Cast(inner, _) => callback = inner,
            hir::ExprKind::Call(callee, [inner]) => {
                let hir::ExprKind::Path(QPath::Resolved(_, path)) = callee.kind else {
                    return None;
                };
                match path.res {
                    Res::Def(DefKind::Ctor(..), id)
                        if tcx.is_lang_item(tcx.parent(id), hir::LangItem::OptionSome) => {}
                    Res::Def(DefKind::Fn, id)
                        if !id.is_local() && tcx.item_name(id) == sym::transmute => {}
                    _ => return None,
                }
                callback = inner;
            }
            hir::ExprKind::Path(QPath::Resolved(_, path)) => {
                let Res::Def(DefKind::Fn, id) = path.res else { return None };
                break id.as_local()?;
            }
            _ => return None,
        }
    };
    if ctx.function_uses.get(&did) != Some(&1)
        || tcx.is_foreign_item(did)
        || !tcx
            .fn_sig(did)
            .instantiate_identity()
            .skip_binder()
            .output()
            .is_unit()
    {
        return None;
    }
    let body = tcx.hir_body_owned_by(did);
    let [param] = body.params else { return None };
    let hir::PatKind::Binding(_, param, _, None) = param.pat.kind else { return None };
    let hir::ExprKind::Block(block, _) = body.value.kind else { return None };
    let hir::StmtKind::Let(binding) = block.stmts.first()?.kind else { return None };
    let hir::PatKind::Binding(_, value, _, None) = binding.pat.kind else { return None };
    let inner = tcx.typeck(did);
    let ty = inner.node_type(value);
    if binding.ty.is_none()
        || !ty.is_integral()
        || !inner.node_type(param).is_raw_ptr()
        || ctx.bound_occurrences.get(&param)?.len() != 1
    {
        return None;
    }
    let size = ty.int_size_and_signed(tcx).0;
    if size > tcx.data_layout.pointer_size {
        return None;
    }
    // Only discard casts that transmit every bit of the integer in both directions.
    let peel = |mut expr: &'tcx hir::Expr<'tcx>| {
        let types = tcx.typeck(expr.hir_id.owner);
        while let hir::ExprKind::Cast(next, _) = expr.kind {
            let cast = types.expr_ty(expr);
            if !cast.is_integral() || cast.int_size_and_signed(tcx).0 < size {
                return None;
            }
            expr = next;
        }
        Some(expr)
    };
    let hir::ExprKind::Cast(sent, _) = arg.kind else { return None };
    let source = peel(sent)?;
    local(source)?;
    if tcx.typeck(call.hir_id.owner).expr_ty(source) != ty || local(peel(binding.init?)?)? != param
    {
        return None;
    }
    Some(did)
}

pub(super) fn rewrite_worker(func: &mut Fn) {
    let StmtKind::Let(binding) = func.body.as_mut().unwrap().stmts.remove(0).kind else {
        unreachable!()
    };
    func.sig.header.ext = Extern::None;
    let arg = &mut func.sig.decl.inputs[0];
    arg.pat = binding.pat;
    arg.ty = binding.ty.unwrap();
}

pub(super) fn spawn(args: &[P<Expr>]) -> Expr {
    let mut worker = unwrap_cast_and_paren(&args[2]);
    while let ExprKind::Call(_, inner) = &worker.kind {
        worker = unwrap_cast_and_paren(&inner[0]);
    }
    let worker = pprust::expr_to_string(worker);
    let value = pprust::expr_to_string(unwrap_cast_and_paren(&args[3]));
    expr!(
        "::std::thread::Builder::new().spawn(move || {worker}({value})).map_or_else(|e| e.raw_os_error().unwrap_or(1), |_| 0)"
    )
}
