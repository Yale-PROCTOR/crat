//! A table of individually allocated records owns the entries as well as
//! the table. Analyze transfers before changing any of the connected locals.
use hir::ExprKind as E;
use rustc_ast_pretty::pprust::expr_to_string as print;

use super::*;
use crate::rewriter::{
    epoch_split::captured,
    growth::{checked_allocation, checked_growth, element_width},
};

#[derive(Default)]
struct Plan {
    rows: FxHashSet<HirId>,
    owners: FxHashSet<HirId>,
    borrows: FxHashSet<HirId>,
    allocations: FxHashSet<HirId>,
    stores: FxHashSet<HirId>,
    compactions: FxHashSet<HirId>,
}

fn offset<'tcx>(e: &'tcx hir::Expr<'tcx>) -> Option<(HirId, &'tcx hir::Expr<'tcx>)> {
    let E::MethodCall(method, base, [index], _) = hir_unwrap_casts(e).kind else { return None };
    matches!(method.ident.as_str(), "offset" | "add")
        .then_some((hir_unwrapped_local_id(base)?, index))
}

fn row<'tcx>(e: &'tcx hir::Expr<'tcx>) -> Option<(HirId, &'tcx hir::Expr<'tcx>)> {
    let E::Unary(UnOp::Deref, p) = e.kind else { return None };
    offset(p)
}

fn free_arg(tcx: TyCtxt<'_>, e: &hir::Expr<'_>) -> bool {
    let Some(mut parent) = parent_expr(tcx, e.hir_id) else { return false };
    while let E::Cast(..) = parent.kind {
        let Some(next) = parent_expr(tcx, parent.hir_id) else { return false };
        parent = next;
    }
    hir_call_matches_foreign_name(tcx, parent, "free")
}

fn surrounding(tcx: TyCtxt<'_>, id: HirId) -> Option<(&[hir::Stmt<'_>], &[hir::Stmt<'_>])> {
    let hir::Node::Stmt(stmt) = tcx.parent_hir_node(id) else { return None };
    let hir::Node::Block(block) = tcx.parent_hir_node(stmt.hir_id) else { return None };
    let pos = block.stmts.iter().position(|s| s.hir_id == stmt.hir_id)?;
    Some((&block.stmts[..pos], &block.stmts[pos + 1..]))
}

fn statement<'tcx>(s: &hir::Stmt<'tcx>) -> Option<&'tcx hir::Expr<'tcx>> {
    match s.kind {
        hir::StmtKind::Expr(e) | hir::StmtKind::Semi(e) => Some(e),
        _ => None,
    }
}

// A move, unlike memmove, removes the old entries. Accept a shrinking
// live interval [begin, end) re-based at zero or, away from a loop,
// subsequent accesses entirely within a fixed destination prefix.
fn compacts(
    tcx: TyCtxt<'_>,
    array: &Array<'_>,
    call: &hir::Expr<'_>,
    start: &hir::Expr<'_>,
    len: &hir::Expr<'_>,
) -> bool {
    let Some((before, after)) = surrounding(tcx, call.hir_id) else { return false };
    if let Some(begin) = hir_unwrapped_local_id(start)
        && let Some(end) = hir_unwrapped_local_id(len)
        && begin != end
        && let Some(prev) = before.last().and_then(statement)
        && let E::Assign(dst, diff, _) = prev.kind
        && hir_unwrapped_local_id(dst) == Some(end)
        && let E::MethodCall(m, hi, [lo], _) = hir_unwrap_casts(diff).kind
        && m.ident.as_str() == "wrapping_sub"
        && hir_unwrapped_local_id(hi) == Some(end)
        && hir_unwrapped_local_id(lo) == Some(begin)
        && let Some(next) = after.first().and_then(statement)
        && let E::Assign(cursor, zero, _) = next.kind
        && hir_unwrapped_local_id(cursor) == Some(begin)
        && utils::hir::eval_to_int(zero, tcx) == Some(0)
    {
        return true;
    }
    if tcx
        .hir_parent_iter(call.hir_id)
        .any(|(_, node)| matches!(node, hir::Node::Expr(e) if matches!(e.kind,E::Loop(..))))
    {
        return false;
    }
    let bound = utils::hir::eval_to_int(len, tcx);
    array.uses.iter().all(|&id| {
        tcx.hir_span(id).lo() < call.span.hi()
            || free_arg(tcx, tcx.hir_expect_expr(id))
            || parent_expr(tcx, id).and_then(offset).is_some_and(|(_, i)| {
                bound.is_some_and(|n| {
                    utils::hir::eval_to_int(i, tcx).is_some_and(|index| (0..n).contains(&index))
                })
            })
    })
}

// A transfer to a replacement table must be followed by releasing the
// old table and rebinding it. A loop may transfer one live interval
// linearly or from a ring, using the advancing destination index.
fn replaces(tcx: TyCtxt<'_>, assign: &hir::Expr<'_>, src: HirId, dst: HirId) -> Option<()> {
    if src == dst {
        return None;
    }
    let (_, mut after) = surrounding(tcx, assign.hir_id)?;
    if let [advance] = after {
        let E::Assign(lhs, rhs, _) = assign.kind else { return None };
        let i = hir_unwrapped_local_id(row(lhs)?.1)?;
        let index = hir_unwrap_casts(row(rhs)?.1);
        if hir_unwrapped_local_id(index) != Some(i) {
            let E::MethodCall(rem, sum, [_], _) = index.kind else { return None };
            let E::MethodCall(add, _, [arg], _) = sum.kind else { return None };
            if rem.ident.as_str() != "wrapping_rem"
                || add.ident.as_str() != "wrapping_add"
                || hir_unwrapped_local_id(arg) != Some(i)
            {
                return None;
            }
        }
        let E::Assign(cursor, next, _) = statement(advance)?.kind else { return None };
        let E::MethodCall(m, old, [one], _) = hir_unwrap_casts(next).kind else { return None };
        if hir_unwrapped_local_id(cursor) != Some(i)
            || m.ident.as_str() != "wrapping_add"
            || hir_unwrapped_local_id(old) != Some(i)
            || utils::hir::eval_to_int(one, tcx) != Some(1)
        {
            return None;
        }
        let loop_expr = tcx
            .hir_parent_iter(assign.hir_id)
            .find_map(|(_, n)| match n {
                hir::Node::Expr(e) if matches!(e.kind, E::Loop(..)) => Some(e),
                _ => None,
            })?;
        let E::Loop(block, _, hir::LoopSource::While, _) = loop_expr.kind else { return None };
        let E::If(cond, body, _) = block.expr?.kind else { return None };
        let E::Block(body, _) = body.kind else { return None };
        if body.stmts.len() != 2
            || statement(&body.stmts[0])?.hir_id != assign.hir_id
            || body.expr.is_some()
            || path_uses(tcx, Res::Local(src))
                .into_iter()
                .any(|u| cond.span.contains(tcx.hir_span(u)))
        {
            return None;
        }
        after = surrounding(tcx, loop_expr.hir_id)?.1;
    }
    let [release, replace, ..] = after else { return None };
    release_and_replace(tcx, release, statement(replace)?, src, dst)
}

fn release_and_replace(
    tcx: TyCtxt<'_>,
    release: &hir::Stmt<'_>,
    replace: &hir::Expr<'_>,
    src: HirId,
    dst: HirId,
) -> Option<()> {
    let free = statement(release)?;
    let E::Call(_, [old]) = free.kind else { return None };
    let E::Assign(lhs, rhs, _) = replace.kind else { return None };
    (hir_call_matches_foreign_name(tcx, free, "free")
        && hir_unwrapped_local_id(old) == Some(src)
        && utils::hir::local_id(lhs) == Some(src)
        && utils::hir::local_id(rhs) == Some(dst))
    .then_some(())
}

// Copyable records need no per-row moves. Only the two backing
// allocations change hands after the copy.
pub(super) fn replaces_array(tcx: TyCtxt<'_>, old: HirId, rhs: &hir::Expr<'_>) -> Option<()> {
    if !array_pointer(tcx, tcx.typeck(old.owner).node_type(old), false) {
        return None;
    }
    let src = utils::hir::local_id(rhs)?;
    let assign = parent_expr(tcx, rhs.hir_id)?;
    let (before, _) = surrounding(tcx, assign.hir_id)?;
    release_and_replace(tcx, before.last()?, assign, old, src)?;
    fresh_buffers::buffer_moves(tcx, old.owner.def_id)
        .contains(&(src, rhs.span))
        .then_some(())
}

// A popped pointer must leave its old slot empty. C2Rust may use a
// temporary for the previous index when clearing table[first++].
fn cleared(tcx: TyCtxt<'_>, assign: HirId, table: HirId, index: &hir::Expr<'_>) -> bool {
    let first = hir_unwrapped_local_id(index);
    let Some((_, after)) = surrounding(tcx, assign) else { return false };
    let mut saved = first;
    for next in after {
        match next.kind {
            hir::StmtKind::Let(local)
                if first.is_some() && local.init.and_then(hir_unwrapped_local_id) == first =>
            {
                let hir::PatKind::Binding(_, id, _, _) = local.pat.kind else { return false };
                saved = Some(id);
            }
            hir::StmtKind::Semi(e) => {
                let E::Assign(lhs, rhs, _) = e.kind else { return false };
                if saved != first
                    && hir_unwrapped_local_id(lhs) == first
                    && !hir_local_ids_in_expr(rhs).contains(&table)
                {
                    continue;
                }
                return row(lhs).is_some_and(|(t, i)| {
                    t == table
                        && match saved {
                            Some(id) => hir_unwrapped_local_id(i) == Some(id),
                            None => utils::hir::eval_to_int(index, tcx)
                                .is_some_and(|old| utils::hir::eval_to_int(i, tcx) == Some(old)),
                        }
                }) && hir_is_null_like_ptr_arg(tcx, rhs);
            }
            _ => return false,
        }
    }
    false
}

impl Plan {
    fn record_source<'tcx>(
        &mut self,
        tcx: TyCtxt<'tcx>,
        elem: ty::Ty<'tcx>,
        rhs: &hir::Expr<'tcx>,
    ) -> Option<()> {
        if hir_is_null_like_ptr_arg(tcx, rhs) {
            return Some(());
        }
        let call = hir_unwrap_casts(rhs);
        if hir_supports_scalar_box_allocator_root(tcx, elem, call)
            && hir_called_local_fn(tcx, call).is_none()
        {
            return Some(());
        }
        if !matches!(call.kind, E::Call(_, [width]) if element_width(tcx, width, elem))
            || !hir_called_local_fn(tcx, call)
                .is_some_and(|did| utils::hir::forwarding_allocator(tcx, did))
        {
            return None;
        }
        self.allocations.insert(call.hir_id);
        Some(())
    }

    // Collect every projection and allocation of the outer table. A
    // replacement table may itself receive individual rows from the old one.
    fn table<'tcx>(
        &mut self,
        tcx: TyCtxt<'tcx>,
        table: HirId,
        tables: &[HirId],
        array: &Array<'tcx>,
        moves: &FxHashSet<(HirId, rustc_span::Span)>,
    ) -> Option<()> {
        let hir::Node::LetStmt(local) = tcx.parent_hir_node(table) else { return None };
        let init = hir_unwrap_casts(local.init?);
        let typeck = tcx.typeck(table.owner);
        let ty::RawPtr(slot, _) = *typeck.node_type(table).kind() else { return None };
        if !array_pointer(tcx, slot, false) || captured(tcx, table) {
            return None;
        }
        match init.kind {
            E::Call(_, [_, width])
                if element_width(tcx, width, slot) && checked_allocation(tcx, init).is_some() => {}
            E::Call(_, [p, .., width])
                if hir_is_null_like_ptr_arg(tcx, p)
                    && element_width(tcx, width, slot)
                    && checked_growth(tcx, init).is_some() => {}
            _ if hir_is_null_like_ptr_arg(tcx, init) && grows_from_empty(tcx, array) => {}
            _ => return None,
        }
        for &path in &array.uses {
            let mut usage = parent_expr(tcx, path)?;
            if matches!(usage.kind, E::Cast(..)) {
                usage = parent_expr(tcx, usage.hir_id)?;
            }
            if array
                .resizes
                .iter()
                .any(|&(a, c)| [a, c].contains(&usage.hir_id))
                || free_arg(tcx, tcx.hir_expect_expr(path))
            {
                continue;
            }
            if let E::Assign(lhs, rhs, _) = usage.kind
                && let Some(to) = utils::hir::local_id(lhs)
                && let Some(from) = utils::hir::local_id(rhs)
                && tables.contains(&to)
                && tables.contains(&from)
                && moves.contains(&(from, rhs.span))
            {
                self.stores.insert(usage.hir_id);
                continue;
            }
            if let Some(parent) = parent_expr(tcx, usage.hir_id)
                && let E::Cast(..) = parent.kind
                && offset(usage).is_some()
            {
                usage = parent_expr(tcx, parent.hir_id)?
            }
            if let E::Call(_, [dst, src, n]) = usage.kind
                && hir_call_matches_foreign_name(tcx, usage, "memmove")
                && matches!(tcx.parent_hir_node(usage.hir_id), hir::Node::Stmt(_))
                && hir_unwrapped_local_id(dst) == Some(table)
                && let Some((from, start)) = offset(src)
                && from == table
                && let E::MethodCall(m, count, [width], _) = n.kind
                && m.ident.as_str() == "wrapping_mul"
                && element_width(tcx, width, slot)
                && compacts(tcx, array, usage, start, count)
            {
                self.compactions.insert(usage.hir_id);
                continue;
            }
            let e = parent_expr(tcx, usage.hir_id)?;
            if row(e)?.0 != table {
                return None;
            }
            self.rows.insert(e.hir_id);
        }

        Some(())
    }

    fn analyze<'tcx>(
        tcx: TyCtxt<'tcx>,
        elem: ty::Ty<'tcx>,
        tables: &[HirId],
        arrays: &FxHashMap<Place, Array<'tcx>>,
    ) -> Option<Self> {
        let mut plan = Self::default();
        let moves = fresh_buffers::buffer_moves(tcx, tables[0].owner.def_id);
        for &table in tables {
            plan.table(tcx, table, tables, &arrays[&Place::Local(table)], &moves)?;
        }
        let mut uses = plan.rows.iter().copied().collect::<Vec<_>>();
        while let Some(path) = uses.pop() {
            let value = tcx.hir_expect_expr(path);
            if free_arg(tcx, value) {
                continue;
            }
            if let hir::Node::LetStmt(local) = tcx.parent_hir_node(path)
                && let hir::PatKind::Binding(_, id, _, _) = local.pat.kind
                && let Some((table, _)) = row(value)
                && matches!(
                    tcx.typeck(id.owner).node_type(id).kind(),
                    ty::RawPtr(_, Mutability::Not)
                )
            {
                let reads = path_uses(tcx, Res::Local(id));
                if !reads.iter().all(|&r| {
                    matches!(
                        parent_expr(tcx, r).map(|x| x.kind),
                        Some(E::Unary(UnOp::Deref, _))
                    )
                }) {
                    return None;
                }
                let last = reads.iter().map(|&r| tcx.hir_span(r).hi()).max()?;
                if arrays[&Place::Local(table)]
                    .uses
                    .iter()
                    .any(|&u| (value.span.hi()..last).contains(&tcx.hir_span(u).lo()))
                {
                    return None;
                }
                plan.borrows.insert(id);
                continue;
            }
            let usage = parent_expr(tcx, path)?;
            if matches!(usage.kind, E::Unary(UnOp::Deref, _))
                && matches!(parent_expr(tcx, usage.hir_id)?.kind, E::Field(..))
            {
                continue;
            }
            let E::Assign(lhs, rhs, _) = usage.kind else { return None };
            if !plan.stores.insert(usage.hir_id) {
                continue;
            }
            for e in [lhs, rhs] {
                if plan.rows.contains(&e.hir_id) {
                    continue;
                }
                if let Some(id) = utils::hir::local_id(e) {
                    if e.hir_id == rhs.hir_id && !moves.contains(&(id, e.span)) {
                        return None;
                    }
                    if plan.owners.insert(id) {
                        let hir::Node::LetStmt(local) = tcx.parent_hir_node(id) else {
                            return None;
                        };
                        if captured(tcx, id)
                            || !matches!(tcx.typeck(id.owner).node_type(id).kind(), ty::RawPtr(e, Mutability::Mut) if *e==elem)
                        {
                            return None;
                        }
                        plan.record_source(tcx, elem, local.init?)?;
                        uses.extend(path_uses(tcx, Res::Local(id)));
                    }
                } else if e.hir_id == rhs.hir_id {
                    plan.record_source(tcx, elem, e)?;
                } else {
                    return None;
                }
            }
            if let Some((src, index)) = row(rhs) {
                let replaced =
                    row(lhs).is_some_and(|(dst, _)| replaces(tcx, usage, src, dst).is_some());
                if !replaced && !cleared(tcx, usage.hir_id, src, index) {
                    return None;
                }
            }
        }
        (!plan.rows.is_empty() && !plan.stores.is_empty()).then_some(plan)
    }
}

impl<'tcx> TransformVisitor<'_, 'tcx> {
    pub(super) fn infer_record_rows(&mut self, collector: &Collector<'tcx>) {
        let tcx = self.tcx;
        let mut groups = FxHashMap::default();
        for &place in collector.arrays.keys() {
            if let Place::Local(id) = place
                && let Some(elem) = row_element(tcx.typeck(id.owner).node_type(id))
                && elem.is_adt()
                && matches!(tcx.parent_hir_node(id), hir::Node::LetStmt(_))
            {
                groups
                    .entry((id.owner, elem))
                    .or_insert_with(Vec::new)
                    .push(id);
            }
        }
        for ((_, elem), tables) in groups {
            let Some(plan) = Plan::analyze(tcx, elem, &tables, &collector.arrays) else { continue };
            for &table in &tables {
                self.raw_bridge_bindings.remove(&table);
                self.set_ownership_binding(
                    table,
                    PtrKind::BoxedSlice,
                    DecisionReason::OwningArrayBoxedSlice,
                );
                self.resized_arrays
                    .tables
                    .insert(table, format!("Option<Box<{}>>", self.ty_name(elem)));
                for &(assign, _) in &collector.arrays[&Place::Local(table)].resizes {
                    self.resized_arrays
                        .assignments
                        .insert(assign, PtrKind::BoxedSlice);
                }
            }
            for (ids, kind) in [
                (plan.borrows, PtrKind::Ref(false)),
                (plan.owners, PtrKind::OptBox),
            ] {
                for id in ids {
                    self.raw_bridge_bindings.remove(&id);
                    self.set_ownership_binding(id, kind, DecisionReason::OwningArrayBoxedSlice);
                }
            }
            self.resized_arrays
                .rows
                .extend(plan.rows.into_iter().map(|id| (id, PtrKind::OptBox)));
            self.resized_arrays.slot_stores.extend(plan.stores);
            self.resized_arrays.compactions.extend(plan.compactions);
            self.fresh_buffers
                .allocations
                .extend(plan.allocations.into_iter().map(|id| (id, PtrKind::OptBox)));
        }
    }

    pub(in super::super) fn rewrite_table_init(&self, local: &mut Local, init: &hir::Expr<'tcx>) {
        let init = hir_unwrap_casts(init);
        let LocalKind::Init(e) = &local.kind else { unreachable!() };
        let call = unwrap_cast_and_paren(e);
        let result = if let Some(size) = checked_growth(self.tcx, init) {
            self.resized_arrays
                .growth_helpers
                .borrow_mut()
                .insert(size.did);
            size.render(self.tcx, call, "None::<Box<[_]>>", "None")
        } else if let Some(alloc) = checked_allocation(self.tcx, init) {
            alloc.render(self.tcx, call, "None")
        } else {
            utils::expr!("Box::default()")
        };
        local.kind = LocalKind::Init(P(result));
    }

    pub(in super::super) fn rewrite_slot_store(
        &self,
        assignment: &hir::Expr<'tcx>,
        rhs: &mut Expr,
    ) -> bool {
        if !self.resized_arrays.slot_stores.contains(&assignment.hir_id) {
            return false;
        }
        let E::Assign(_, value, _) = assignment.kind else { unreachable!() };
        if self.resized_arrays.rows.contains_key(&value.hir_id) {
            *rhs = utils::expr!("({}).take()", print(rhs));
        } else if utils::hir::local_id(value).is_none() {
            self.transform_rhs(rhs, value, PtrKind::OptBox);
        }
        true
    }

    pub(in super::super) fn compact_rows(
        &self,
        call: &hir::Expr<'tcx>,
        args: &[P<Expr>],
    ) -> Option<Expr> {
        if !self.resized_arrays.compactions.contains(&call.hir_id) {
            return None;
        }
        let ExprKind::MethodCall(src) = &unwrap_cast_and_paren(&args[1]).kind else {
            unreachable!()
        };
        let ExprKind::MethodCall(bytes) = &unwrap_cast_and_paren(&args[2]).kind else {
            unreachable!()
        };
        // A compacting move leaves obsolete pointer copies outside
        // the live interval. Rotate the vacant prefix there instead.
        Some(utils::expr!(
            "{{ let __start = ({}) as usize; let __end = __start + ({} as usize); {}[..__end].rotate_left(__start) }}",
            print(&src.args[0]),
            print(&bytes.receiver),
            print(unwrap_cast_and_paren(&args[0]))
        ))
    }
}
