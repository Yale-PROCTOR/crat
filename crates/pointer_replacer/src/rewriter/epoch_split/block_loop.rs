// A forward cursor retains a read-only view of its last completed block.
// Partition the remaining input before borrowing either block so the next
// pointer analysis sees separate sources for the arguments of the call.
use rustc_ast as ast;
use rustc_hash::{FxHashMap, FxHashSet};
use rustc_hir::{
    self as hir, ExprKind as E, HirId, Mutability,
    def::{DefKind, Res},
};
use rustc_middle::ty::{self, TyCtxt};
use utils::ir::{mir_ty_to_string, path_uses};

use super::{
    Config, binding, callers, captured, disjoint::Splits, existing_names, fresh_name, parent,
};
use crate::analyses::type_qualifier::foster::fatness::array_dimensions;

fn expression<'a>(stmt: &hir::Stmt<'a>) -> Option<&'a hir::Expr<'a>> {
    match stmt.kind {
        hir::StmtKind::Expr(e) | hir::StmtKind::Semi(e) => Some(e),
        _ => None,
    }
}

fn uncast<'a>(mut e: &'a hir::Expr<'a>) -> &'a hir::Expr<'a> {
    while let E::Cast(inner, _) = e.kind {
        e = inner;
    }
    e
}

fn local(e: &hir::Expr<'_>) -> Option<HirId> {
    binding(uncast(e))
}

fn size(tcx: TyCtxt<'_>, e: &hir::Expr<'_>) -> Option<u64> {
    let bits = match e.kind {
        E::Cast(inner, _) => {
            let ty = tcx.typeck(e.hir_id.owner).expr_ty(e);
            if ty == tcx.types.usize || ty == tcx.types.isize {
                return size(tcx, inner);
            }
            return None;
        }
        E::Lit(lit) => {
            let ast::LitKind::Int(v, _) = lit.node else { return None };
            v.get()
        }
        E::Path(hir::QPath::Resolved(_, path)) => {
            let Res::Def(DefKind::Const, def) = path.res else { return None };
            let value = tcx.const_eval_poly(def).ok()?.try_to_scalar_int()?;
            if tcx.type_of(def).instantiate_identity().is_signed() && value.to_int(value.size()) < 0
            {
                return None;
            }
            value.to_bits(value.size())
        }
        _ => return None,
    };
    u64::try_from(bits).ok().filter(|v| *v <= isize::MAX as u64)
}

fn while_body<'a>(e: &hir::Expr<'a>) -> Option<(&'a hir::Expr<'a>, &'a hir::Block<'a>)> {
    let E::Loop(block, _, hir::LoopSource::While, _) = e.kind else { return None };
    let E::If(cond, yes, _) = block.expr?.kind else { return None };
    let E::Block(body, _) = yes.kind else { return None };
    Some((utils::hir::unwrap_drop_temps(cond), body))
}

fn unsigned_index(tcx: TyCtxt<'_>, e: &hir::Expr<'_>) -> Option<HirId> {
    let id = local(e)?;
    let typeck = tcx.typeck(id.owner);
    let src = typeck.node_type(id);
    if !matches!(src.kind(), ty::Uint(_)) {
        return None;
    }
    if let E::Cast(inner, _) = e.kind {
        let dst = typeck.expr_ty(e);
        if matches!(inner.kind, E::Cast(..))
            || !dst.is_integral()
            || utils::ir::ty_size(dst, id.owner.def_id, tcx)
                <= utils::ir::ty_size(src, id.owner.def_id, tcx)
        {
            return None;
        }
    }
    Some(id)
}

fn bounded(tcx: TyCtxt<'_>, index: &hir::Expr<'_>, width: u64) -> Option<()> {
    if let Some(i) = size(tcx, index) {
        return (i < width).then_some(());
    }
    let id = unsigned_index(tcx, index)?;
    if captured(tcx, id) {
        return None;
    }
    let (cond, body) = tcx.hir_parent_iter(index.hir_id).find_map(|(_, node)| {
        let hir::Node::Expr(e) = node else { return None };
        while_body(e)
    })?;
    let E::Binary(op, l, r) = cond.kind else { return None };
    if op.node != hir::BinOpKind::Lt || unsigned_index(tcx, l)? != id || size(tcx, r)? > width {
        return None;
    }
    for path in path_uses(tcx, Res::Local(id)) {
        let hir::Node::Expr(e) = tcx.hir_node(path) else {
            return None;
        };
        if matches!(parent(tcx, path)?.kind, E::AddrOf(..))
            || (body.span.contains(e.span)
                && e.span.lo() < index.span.lo()
                && utils::hir::is_lhs(e, tcx))
        {
            return None;
        }
    }
    Some(())
}

fn arguments<'a>(
    tcx: TyCtxt<'a>,
    call: &'a hir::Expr<'a>,
) -> Option<impl Iterator<Item = (&'a hir::Expr<'a>, HirId)>> {
    let E::Call(f, args) = call.kind else { return None };
    let typeck = tcx.typeck(call.hir_id.owner);
    let ty::FnDef(def, _) = typeck.expr_ty(f).kind() else { return None };
    let target = def.as_local()?;
    if tcx.def_kind(target) != DefKind::Fn
        || tcx.is_foreign_item(*def)
        || !typeck.expr_ty(call).is_unit()
    {
        return None;
    }
    let callee = tcx.hir_body_owned_by(target);
    Some(args.iter().zip(callee.params.iter().map(|p| p.pat.hir_id)))
}

// For scalar parameters, every access must be a direct dereference or a
// bounded index. A pointer to a fixed array describes its own extent.
fn fits<'tcx>(
    tcx: TyCtxt<'tcx>,
    param: HirId,
    elem: ty::Ty<'tcx>,
    width: u64,
    previous: bool,
    checked: &mut FxHashSet<HirId>,
) -> Option<()> {
    if !checked.insert(param) {
        return Some(());
    }
    let ty::RawPtr(inner, m) = tcx.typeck(param.owner).node_type(param).kind() else { return None };
    if captured(tcx, param) || previous && m.is_mut() {
        return None;
    }
    if *inner != elem {
        let n = array_dimensions(tcx, elem, *inner)?
            .into_iter()
            .try_fold(1u64, u64::checked_mul)?;
        if n > width {
            return None;
        }
    }
    for path in path_uses(tcx, Res::Local(param)) {
        let mut use_expr = parent(tcx, path)?;
        // Follow the complete pointer through local helpers. Fixed arrays
        // must be used in place, without stepping to a second array.
        if let E::Call(..) = use_expr.kind {
            let (_, next) = arguments(tcx, use_expr)?.find(|(a, _)| a.hir_id == path)?;
            fits(tcx, next, elem, width, previous, checked)?;
            continue;
        }
        if *inner == elem
            && let E::MethodCall(method, receiver, [index], _) = use_expr.kind
            && receiver.hir_id == path
            && matches!(method.ident.as_str(), "offset" | "add")
        {
            bounded(tcx, index, width)?;
            use_expr = parent(tcx, use_expr.hir_id)?;
        }
        if !matches!(use_expr.kind, E::Unary(hir::UnOp::Deref, _))
            || matches!(
                parent(tcx, use_expr.hir_id).map(|e| e.kind),
                Some(E::AddrOf(..))
            )
        {
            return None;
        }
    }
    Some(())
}

fn array_base<'a>(e: &'a hir::Expr<'a>) -> Option<&'a hir::Expr<'a>> {
    let E::MethodCall(method, recv, [], _) = uncast(e).kind else { return None };
    matches!(method.ident.as_str(), "as_mut_ptr" | "as_ptr").then_some(recv)
}

fn same_place(a: &hir::Expr<'_>, b: &hir::Expr<'_>) -> bool {
    match (a.kind, b.kind) {
        (E::Field(x, f), E::Field(y, g)) => f.name == g.name && same_place(x, y),
        (E::Unary(hir::UnOp::Deref, x), E::Unary(hir::UnOp::Deref, y)) => same_place(x, y),
        _ => local(a).is_some() && local(a) == local(b),
    }
}

fn plan_loop<'tcx>(
    tcx: TyCtxt<'tcx>,
    body: &hir::Body<'tcx>,
    b: &hir::Block<'tcx>,
    after: Option<&hir::Expr<'tcx>>,
    config: &Config,
    plan: &mut Splits,
) -> Option<()> {
    let statements = &b.stmts;
    let (advance, current, width) = statements.iter().enumerate().find_map(|(i, s)| {
        let E::Assign(lhs, rhs, _) = expression(s)?.kind else { return None };
        let E::MethodCall(method, base, [step], _) = rhs.kind else { return None };
        let id = local(lhs)?;
        if local(base) != Some(id) || !matches!(method.ident.as_str(), "offset" | "add") {
            return None;
        }
        Some((i, id, size(tcx, step)?))
    })?;
    let owner = current.owner.def_id;
    let typeck = tcx.typeck(owner);
    let ty::RawPtr(elem, Mutability::Mut) = typeck.node_type(current).kind() else { return None };
    let index = body.params.iter().position(|p| p.pat.hir_id == current)?;
    if width == 0 || !elem.is_numeric() {
        return None;
    }
    let (save, prev) = statements.iter().enumerate().find_map(|(i, s)| {
        let E::Assign(lhs, rhs, _) = expression(s)?.kind else { return None };
        (local(rhs) == Some(current)).then_some((i, local(lhs)?))
    })?;
    let hir::Node::LetStmt(decl) = tcx.parent_hir_node(prev) else { return None };
    if captured(tcx, current)
        || captured(tcx, prev)
        || !matches!(typeck.node_type(prev).kind(), ty::RawPtr(t, _) if t == elem)
    {
        return None;
    }
    let init = decl.init?;
    let mut names = existing_names(tcx, body);
    let chunk = fresh_name("block", &mut names);
    let rest = fresh_name("rest", &mut names);
    let p = tcx.hir_name(current);
    let q = tcx.hir_name(prev);
    let mut edits = FxHashMap::default();
    let seeded = local(init) == Some(current);
    // The save reads the current pointer once and the advance twice
    // (assignment target and receiver). Account for every other use below.
    let mut p_uses = 3 + usize::from(seeded);
    let mut q_uses = 1;
    let start = usize::from(seeded);
    let (initial, split) = if seeded {
        // The first advance skips a block that is already complete. An
        // empty loop need not have even that many elements available.
        if advance != 0 || save == 0 {
            return None;
        }
        (
            utils::stmt!("let (mut {q}, mut {p}) = {p}.split_at_mut({p}.len().min({width}));"),
            utils::stmt!("let ({chunk}, {rest}) = {p}.split_at_mut({p}.len().min({width}));"),
        )
    } else {
        if advance != save + 1 {
            return None;
        }
        let seed = array_base(init)?;
        let ty::Array(t, n) = typeck.expr_ty(seed).kind() else { return None };
        if *t != *elem || n.try_to_target_usize(tcx)? != width {
            return None;
        }
        let place = tcx.sess.source_map().span_to_snippet(seed.span).ok()?;
        // Retain the final copy back to the original array. When no
        // block was processed the read is a copy of the seed itself.
        if let Some(copy) = after
            && let E::Call(f, [dest, src, bytes]) = copy.kind
            && local(src) == Some(prev)
        {
            let ty::FnDef(def, _) = typeck.expr_ty(f).kind() else { return None };
            if !tcx.is_foreign_item(*def)
                || !matches!(tcx.item_name(*def).as_str(), "memcpy" | "memmove")
                || !same_place(seed, array_base(dest)?)
                || size(tcx, bytes)? != width.checked_mul(utils::ir::ty_size(*elem, owner, tcx))?
            {
                return None;
            }
            edits.insert(copy.hir_id, utils::expr!("{place} = *{q}"));
            q_uses += 1;
        }
        (
            utils::stmt!("let mut {q} = &({place});"),
            utils::stmt!(
                "let ({chunk}, {rest}) = {p}.split_first_chunk_mut::<{width}>().unwrap();"
            ),
        )
    };
    let mut paired = false;
    for stmt in &statements[start..save] {
        let mut seen = FxHashSet::default();
        for (arg, param) in arguments(tcx, expression(stmt)?)? {
            let Some(id) = local(arg) else { continue };
            if id != prev && id != current {
                continue;
            }
            if !seen.insert(id) {
                return None;
            }
            fits(
                tcx,
                param,
                *elem,
                width,
                id == prev,
                &mut FxHashSet::default(),
            )?;
            let access = if id == prev {
                q_uses += 1;
                utils::expr!("{q}.as_ptr()")
            } else {
                p_uses += 1;
                utils::expr!("{chunk}.as_mut_ptr()")
            };
            edits.insert(uncast(arg).hir_id, access);
        }
        paired |= seen.len() == 2;
    }
    if !paired
        || p_uses != path_uses(tcx, Res::Local(current)).len()
        || q_uses != path_uses(tcx, Res::Local(prev)).len()
    {
        return None;
    }
    for caller in callers(tcx, owner, config)? {
        let E::Call(_, args) = caller.kind else { return None };
        let arg = args.get(index)?;
        let E::MethodCall(method, base, [], _) = arg.kind else { return None };
        let ty = tcx.typeck(arg.hir_id.owner).expr_ty(base);
        if method.ident.as_str() != "as_mut_ptr"
            || !matches!(ty.peel_refs().kind(), ty::Array(t, _) | ty::Slice(t) if t == elem)
        {
            return None;
        }
        let root = utils::hir::lhs_base(base);
        if path_uses(tcx, Res::Local(local(root)?))
            .iter()
            .any(|&id| id != root.hir_id && caller.span.contains(tcx.hir_span(id)))
        {
            return None;
        }
        let place = tcx.sess.source_map().span_to_snippet(base.span).ok()?;
        let borrow = if ty.is_ref() {
            utils::expr!("{place}")
        } else {
            utils::expr!("&mut ({place})")
        };
        edits.insert(arg.hir_id, borrow);
    }
    edits.insert(
        expression(&statements[save])?.hir_id,
        utils::expr!("{q} = {chunk}"),
    );
    edits.insert(
        expression(&statements[advance])?.hir_id,
        utils::expr!("{p} = {rest}"),
    );
    plan.params.insert(
        current,
        utils::ty!("&mut [{}]", mir_ty_to_string(*elem, tcx)),
    );
    plan.lets.insert(decl.hir_id, initial);
    plan.starts.insert(b.hir_id, split);
    plan.exprs.extend(edits);
    Some(())
}

pub(super) fn collect(config: &Config, tcx: TyCtxt<'_>, plan: &mut Splits) {
    for did in tcx.hir_body_owners() {
        if tcx.def_kind(did) != DefKind::Fn {
            continue;
        }
        let body = tcx.hir_body_owned_by(did);
        let E::Block(outer, _) = body.value.kind else { continue };
        let mut stmts = outer
            .stmts
            .iter()
            .filter_map(expression)
            .chain(outer.expr)
            .peekable();
        while let Some(e) = stmts.next() {
            if let Some((_, b)) = while_body(e)
                && plan_loop(tcx, body, b, stmts.peek().copied(), config, plan).is_some()
            {
                break;
            }
        }
    }
}
