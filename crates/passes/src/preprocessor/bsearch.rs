use super::*;

pub(super) fn searches(tcx: TyCtxt<'_>, ctx: &HirCtx) -> FxHashMap<HirId, LocalDefId> {
    ctx.searches
        .iter()
        .filter_map(|&id| search(tcx, ctx, tcx.hir_expect_expr(id)))
        .collect()
}

fn peel<'tcx>(mut expr: &'tcx hir::Expr<'tcx>) -> &'tcx hir::Expr<'tcx> {
    while let hir::ExprKind::Cast(inner, _) = expr.kind {
        expr = inner;
    }
    expr
}

// The key, array, element size, result and both casted comparator arguments
// must describe the same type. A heterogeneous comparator stays in C.
fn search<'tcx>(
    tcx: TyCtxt<'tcx>,
    ctx: &HirCtx,
    call: &'tcx hir::Expr<'tcx>,
) -> Option<(HirId, LocalDefId)> {
    let hir::ExprKind::Call(_, [key, base, _, size, cmp]) = call.kind else { return None };
    let hir::Node::Expr(result) = tcx.parent_hir_node(call.hir_id) else { return None };
    let hir::ExprKind::Cast(..) = result.kind else { return None };
    let types = tcx.typeck(call.hir_id.owner);
    let ty::RawPtr(element, mutability) = types.expr_ty(result).kind() else { return None };
    let hir::ExprKind::AddrOf(_, _, key) = peel(key).kind else { return None };
    let hir::ExprKind::MethodCall(method, array, [], _) = peel(base).kind else { return None };
    local(key)?;
    local(array)?;
    let hir::ExprKind::Call(size_of, []) = size.kind else { return None };
    let ty::FnDef(def, generics) = types.expr_ty(size_of).kind() else { return None };
    let accessor = if mutability.is_mut() {
        "as_mut_ptr"
    } else {
        "as_ptr"
    };
    if method.ident.name.as_str() != accessor
        || !matches!(types.expr_ty(array).kind(), ty::Array(t, _) if t == element)
        || types.expr_ty(key) != *element
        || !tcx.is_diagnostic_item(sym::mem_size_of, *def)
        || generics.type_at(0) != *element
    {
        return None;
    }
    let hir::ExprKind::Call(ctor, [cmp]) = cmp.kind else { return None };
    let hir::ExprKind::Path(QPath::Resolved(_, path)) = ctor.kind else { return None };
    let Res::Def(DefKind::Ctor(..), ctor) = path.res else { return None };
    let hir::ExprKind::Path(QPath::Resolved(_, path)) = peel(cmp).kind else { return None };
    let Res::Def(DefKind::Fn, cmp) = path.res else { return None };
    let cmp = cmp.as_local()?;
    if !tcx.is_lang_item(tcx.parent(ctor), hir::LangItem::OptionSome)
        || ctx.function_uses.get(&cmp)?.len() != 1
        || tcx.is_foreign_item(cmp)
    {
        return None;
    }
    let body = tcx.hir_body_owned_by(cmp);
    let hir::ExprKind::Block(block, _) = body.value.kind else { return None };
    if body.params.len() != 2 || block.stmts.len() < 2 {
        return None;
    }
    for (param, stmt) in body.params.iter().zip(block.stmts) {
        let hir::PatKind::Binding(_, raw, _, _) = param.pat.kind else { return None };
        let hir::StmtKind::Let(binding) = stmt.kind else { return None };
        let hir::PatKind::Binding(_, typed, _, _) = binding.pat.kind else { return None };
        if !matches!(binding.ty?.kind, hir::TyKind::Ptr(_))
            || !matches!(tcx.typeck(cmp).node_type(typed).kind(), ty::RawPtr(t, _) if t == element)
            || local(peel(binding.init?))? != raw
            || ctx.bound_occurrences.get(&raw)?.len() != 1
        {
            return None;
        }
        for &id in ctx.bound_occurrences.get(&typed)? {
            let hir::Node::Expr(deref) = tcx.parent_hir_node(id) else { return None };
            if !matches!(deref.kind, hir::ExprKind::Unary(UnOp::Deref, _))
                || is_lhs_or_addr_of(deref, tcx)
            {
                return None;
            }
        }
    }
    Some((result.hir_id, cmp))
}

pub(super) fn rewrite_comparator(func: &mut Fn) {
    func.sig.header.ext = Extern::None;
    for param in &mut func.sig.decl.inputs {
        let StmtKind::Let(binding) = func.body.as_mut().unwrap().stmts.remove(0).kind else {
            unreachable!()
        };
        let TyKind::Ptr(pointee) = binding.ty.unwrap().kind else { unreachable!() };
        param.pat = binding.pat;
        param.ty = P(ty!("&{}", pprust::ty_to_string(&pointee.ty)));
    }
}

pub(super) fn rewrite_call(expr: &Expr) -> Expr {
    let ExprKind::Call(_, args) = &unwrap_cast_and_paren(expr).kind else { unreachable!() };
    let ExprKind::AddrOf(_, _, key) = &unwrap_cast_and_paren(&args[0]).kind else { unreachable!() };
    let ExprKind::MethodCall(base) = &unwrap_cast_and_paren(&args[1]).kind else { unreachable!() };
    let ExprKind::Call(_, some) = &unwrap_paren(&args[4]).kind else { unreachable!() };
    let cmp = pprust::expr_to_string(unwrap_cast_and_paren(&some[0]));
    let key = pprust::expr_to_string(key);
    let array = pprust::expr_to_string(&base.receiver);
    let (borrow, ptr) = if base.seg.ident.as_str() == "as_mut_ptr" {
        ("&mut ", "*mut")
    } else {
        ("&", "*const")
    };
    let n = pprust::expr_to_string(&args[2]);
    // C passes the key first. Rust asks how the candidate compares to the key.
    expr!(
        "if let Ok(___idx) = {array}[..{n}].binary_search_by(|___row|
            {cmp}(&{key}, ___row).cmp(&0).reverse()) {{
            {borrow}{array}[___idx] as {ptr} _
        }} else {{ 0 as {ptr} _ }}"
    )
}
