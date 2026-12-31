//! A table pointer saved before growth can point either to the old allocation
//! or to a single inline record. Grow the field directly and select the one
//! stable element only after growth, when its borrow can stay live.
use rustc_ast::{Expr, Stmt};
use rustc_hash::FxHashMap;
use rustc_hir::{self as hir, ExprKind as E, HirId, StmtKind as S, UnOp, def::Res};
use rustc_middle::ty::{self, TyCtxt};
use rustc_span::Symbol;
use utils::{hir::unwrap_drop_temps, ir::path_uses};

use super::{PointerEpochSplitPlan, binding, captured, parent, pure_arm};

#[derive(Default)]
pub(super) struct Tables {
    pub(super) replace: FxHashMap<HirId, Expr>,
    pub(super) before: FxHashMap<HirId, Stmt>,
}

impl Tables {
    // Only projections that will become the same post-growth local can be
    // reused as the destination of an allocation and read back as a view.
    pub(super) fn selected_element(&self, e: &hir::Expr<'_>) -> Option<HirId> {
        self.replace.get(&e.hir_id)?;
        Some(offset(e)?.0)
    }
}

fn offset(e: &hir::Expr<'_>) -> Option<(HirId, HirId, Symbol)> {
    let E::MethodCall(m, base, [index], _) = e.kind else { return None };
    if !matches!(m.ident.as_str(), "offset" | "add") {
        return None;
    }
    let idx = if let E::Cast(i, _) = index.kind {
        i
    } else {
        index
    };
    Some((binding(base)?, binding(idx)?, m.ident.name))
}

fn field(e: &hir::Expr<'_>) -> Option<(HirId, Symbol)> {
    let E::Field(base, name) = e.kind else { return None };
    let E::Unary(UnOp::Deref, ptr) = base.kind else { return None };
    Some((binding(ptr)?, name.name))
}

fn address<'a>(e: &'a hir::Expr<'a>) -> Option<&'a hir::Expr<'a>> {
    let e = if let E::Cast(addr, _) = e.kind {
        addr
    } else {
        e
    };
    let E::AddrOf(_, hir::Mutability::Mut, val) = e.kind else { return None };
    Some(val)
}

pub(super) fn collect<'tcx>(
    tcx: TyCtxt<'tcx>,
    block: &'tcx hir::Block<'tcx>,
    local: &'tcx hir::LetStmt<'tcx>,
    plan: &mut PointerEpochSplitPlan,
) -> Option<()> {
    let E::If(cond, heap, Some(inline)) = local.init?.kind else { return None };
    let E::Unary(UnOp::Not, test) = unwrap_drop_temps(cond).kind else { return None };
    let E::MethodCall(m, base, [], _) = test.kind else { return None };
    let (owner, table) = field(base)?;
    let inline = address(pure_arm(inline)?)?;
    let (other, fallback) = field(inline)?;
    let hir::PatKind::Binding(_, alias, name, _) = local.pat.kind else { return None };
    let types = tcx.typeck(alias.owner);
    let ty = types.node_type(alias);
    if owner != other
        || m.ident.as_str() != "is_null"
        || field(pure_arm(heap)?)? != (owner, table)
        || !matches!(ty.kind(), ty::RawPtr(elem, hir::Mutability::Mut) if *elem == types.expr_ty(inline))
        || ty != types.expr_ty(base)
        || captured(tcx, owner)
        || captured(tcx, alias)
    {
        return None;
    }

    // The checked call and publication must be adjacent, whether the temporary
    // or the field receives the new allocation first.
    let paths = path_uses(tcx, Res::Local(alias));
    let write = paths.iter().find_map(|&path| {
        let assign = parent(tcx, path)?;
        matches!(assign.kind, E::Assign(dst, _, _) if dst.hir_id == path).then_some(assign)
    })?;
    let hir::Node::Block(body) = tcx.parent_hir_node(tcx.parent_hir_id(write.hir_id)) else {
        return None;
    };
    let branch = parent(tcx, body.hir_id)?;
    let growth = parent(tcx, branch.hir_id)?;
    let E::If(_, yes, None) = growth.kind else { return None };
    if yes.hir_id != branch.hir_id {
        return None;
    }
    let pos = block
        .stmts
        .iter()
        .position(|s| matches!(s.kind, S::Expr(e) | S::Semi(e) if e.hir_id == growth.hir_id))?;
    let S::Let(first) = block.stmts.get(pos + 1)?.kind else { return None };
    let E::Field(row, _) = first.init?.kind else { return None };
    let E::Unary(UnOp::Deref, at) = row.kind else { return None };
    let selected @ (source, idx, method) = offset(at)?;
    if source != alias || !types.node_type(idx).is_integral() || !super::unchanged(tcx, idx) {
        return None;
    }

    let (lhs, saved, publish, read) = body.stmts.windows(2).find_map(|pair| {
        let (S::Semi(first), S::Semi(next)) = (pair[0].kind, pair[1].kind) else { return None };
        let E::Assign(lhs, call, _) = first.kind else { return None };
        let E::Assign(dst, src, _) = next.kind else { return None };
        let E::Call(_, [old, ..]) = call.kind else { return None };
        let ok = if first.hir_id == write.hir_id {
            field(dst)? == (owner, table) && binding(src)? == alias
        } else {
            next.hir_id == write.hir_id
                && field(lhs)? == (owner, table)
                && field(src)? == (owner, table)
        };
        if !ok || field(old)? != (owner, table) {
            return None;
        }
        super::super::growth::checked_growth(tcx, call)?;
        Some((lhs, dst, next, src))
    })?;

    let root = tcx.hir_name(owner);
    let table_expr = format!("(*{root}).{table}");
    let mut replace = Vec::new();
    for path in paths {
        if path == read.hir_id || path == saved.hir_id {
            continue;
        }
        let use_site = parent(tcx, path)?;
        let span = tcx.hir_span(path);
        if path == lhs.hir_id {
            replace.push((path, utils::expr!("{table_expr}")));
        } else if span.lo() > growth.span.hi() {
            if offset(use_site)? != selected {
                return None;
            }
            let deref = parent(tcx, use_site.hir_id)?;
            if !matches!(deref.kind, E::Unary(UnOp::Deref, _))
                || !matches!(parent(tcx, deref.hir_id)?.kind, E::Field(..))
            {
                return None;
            }
            replace.push((use_site.hir_id, utils::expr!("{name}")));
        } else if span.lo() > publish.span.hi() {
            let replacement = match use_site.kind {
                E::Unary(UnOp::Deref, _) if utils::hir::is_lhs(use_site, tcx) => {
                    utils::expr!("{table_expr}.offset(0)")
                }
                E::MethodCall(m, recv, [_], _)
                    if recv.hir_id == path && matches!(m.ident.as_str(), "offset" | "add") =>
                {
                    utils::expr!("{table_expr}")
                }
                _ => return None,
            };
            replace.push((path, replacement));
        } else {
            let E::Binary(op, left, right) = use_site.kind else { return None };
            if op.node != hir::BinOpKind::Eq
                || left.hir_id != path
                || field(address(right)?)? != (owner, fallback)
            {
                return None;
            }
            replace.push((use_site.hir_id, utils::expr!("{table_expr}.is_null()")));
        }
    }

    // Until the delayed selection, a second write could make it refer to
    // different storage. Sibling fields and the saved discriminator are fine.
    for path in path_uses(tcx, Res::Local(owner)) {
        if !(local.span.hi()..growth.span.hi()).contains(&tcx.hir_span(path).lo()) {
            continue;
        }
        let deref = parent(tcx, path)?;
        let p = parent(tcx, deref.hir_id)?;
        let (_, f) = field(p)?;
        if f == table
            && p.hir_id != lhs.hir_id
            && p.hir_id != saved.hir_id
            && (utils::hir::is_lhs(p, tcx)
                || matches!(parent(tcx, p.hir_id).map(|e| e.kind), Some(E::AddrOf(..))))
        {
            return None;
        }
    }
    let index = tcx.hir_name(idx);
    let cast = if method.as_str() == "offset" {
        "isize"
    } else {
        "usize"
    };
    let ty = utils::ir::mir_ty_to_string(ty, tcx);
    let decl = utils::stmt!(
        "let mut {name}: {ty} = if !{table_expr}.is_null() {{
            &mut *{table_expr}.{method}({index} as {cast}) as {ty}
        }} else {{ &mut (*{root}).{fallback} }};"
    );
    plan.saved_tables.replace.extend(replace);
    plan.saved_tables.before.insert(first.hir_id, decl);
    plan.original_inits_to_remove
        .extend([local.hir_id, publish.hir_id]);
    Some(())
}
