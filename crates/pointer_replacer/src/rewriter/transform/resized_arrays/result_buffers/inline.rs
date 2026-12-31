//! A record copied into row zero can be moved when the old copy becomes
//! inaccessible as soon as the table is allocated.
use hir::StmtKind as S;

use super::*;

pub(super) fn transferred<'tcx>(
    visitor: &TransformVisitor<'_, 'tcx>,
    source: HirId,
    assign: &'tcx hir::Expr<'tcx>,
    array: &'tcx hir::Expr<'tcx>,
) -> Option<()> {
    let tcx = visitor.tcx;
    let E::Assign(dst, value, _) = assign.kind else { return None };
    let stmt = tcx.parent_hir_id(assign.hir_id);
    let hir::Node::Block(block) = tcx.parent_hir_node(stmt) else { return None };
    let idx = block.stmts.iter().position(|s| s.hir_id == stmt)?;
    if let Some(next) = block.stmts.get(idx + 1) {
        let S::Semi(reset) = next.kind else { return None };
        let E::Assign(place, _, _) = reset.kind else { return None };
        return same_place(place, value).then_some(());
    }

    // Without an explicit reset, require a guard saved while the table
    // was still empty, followed by checked growth of the same field.
    let E::Unary(UnOp::Deref, ptr) = dst.kind else { return None };
    let E::MethodCall(_, base, [index], _) = ptr.kind else { return None };
    let body = parent_expr(tcx, block.hir_id)?;
    let branch = parent_expr(tcx, body.hir_id)?;
    let E::If(cond, yes, None) = branch.kind else { return None };
    let guard = hir_unwrapped_local_id(utils::hir::unwrap_drop_temps(cond))?;
    let hir::Node::LetStmt(saved) = tcx.parent_hir_node(guard) else { return None };
    let E::MethodCall(test, old, [], _) = saved.init?.kind else { return None };
    if idx != 0
        || block.expr.is_some()
        || yes.hir_id != body.hir_id
        || utils::hir::eval_to_int(index, tcx) != Some(0)
        || !same_place(base, array)
        || test.ident.as_str() != "is_null"
        || !same_place(old, array)
        || path_uses(tcx, Res::Local(guard)).len() != 1
    {
        return None;
    }
    let preceding = match tcx.parent_hir_node(branch.hir_id) {
        hir::Node::Block(outer) => outer.stmts,
        hir::Node::Stmt(stmt) => {
            let hir::Node::Block(outer) = tcx.parent_hir_node(stmt.hir_id) else { return None };
            let pos = outer.stmts.iter().position(|s| s.hir_id == stmt.hir_id)?;
            &outer.stmts[..pos]
        }
        _ => return None,
    };
    let (growth, earlier) = preceding.split_last()?;
    let S::Semi(expr) = growth.kind else { return None };
    let E::Assign(table, call, _) = expr.kind else { return None };
    let E::Call(_, [prior, ..]) = call.kind else { return None };
    if !same_place(table, array)
        || !same_place(prior, array)
        || !earlier
            .iter()
            .rev()
            .take_while(|s| matches!(s.kind, S::Let(..)))
            .any(|s| matches!(s.kind, S::Let(l) if l.hir_id == saved.hir_id))
    {
        return None;
    }
    growth::checked_growth(tcx, call)?;

    // Apart from the selected row, allow only a checked cleanup borrow.
    // An independent read or escaping address makes the copy observable.
    let inline = hir_struct_field_slot(tcx, value)?;
    let table = hir_struct_field_slot(tcx, array)?;
    for use_site in utils::hir::Uses::collect(tcx).fields {
        if use_site.hir_id == value.hir_id
            || hir_struct_field_slot(tcx, use_site) != Some(inline)
            || utils::hir::is_lhs(use_site, tcx)
        {
            continue;
        }
        let addr = parent_expr(tcx, use_site.hir_id)?;
        let E::AddrOf(..) = addr.kind else { return None };
        let (test, heap) = tcx.hir_parent_iter(addr.hir_id).find_map(|(_, node)| {
            let hir::Node::Expr(expr) = node else { return None };
            let E::If(test, yes, Some(no)) = expr.kind else { return None };
            (hir_unwrap_casts(no.peel_blocks()).hir_id == addr.hir_id)
                .then_some((test, yes.peel_blocks()))
        })?;
        if use_site.hir_id != source {
            visitor.cleanup_slice(heap.hir_id)?;
        }
        let selected = nonnull_test(test)?;
        if hir_struct_field_slot(tcx, selected)? != table
            || field(selected)?.0 != field(use_site)?.0
        {
            return None;
        }
    }
    Some(())
}
