//! Two selectors can independently address a byte owner and capacity in
//! the same row. Select that row once and borrow its disjoint fields.
use utils::hir::{eval_to_int, local_id, unwrap_drop_temps};

use super::*;

pub(in super::super) enum ResultStatement {
    Replace(Option<Stmt>),
    Allocate(Symbol, growth::Allocation),
}

type Edits = FxHashMap<HirId, ResultStatement>;

struct Selection<'a> {
    binding: HirId,
    inline: &'a hir::Expr<'a>,
    indexed: &'a hir::Expr<'a>,
    table: &'a hir::Expr<'a>,
    index: HirId,
    shift: i32,
    declaration: HirId,
    change: Option<HirId>,
}

fn address<'a>(e: &'a hir::Expr<'a>) -> Option<&'a hir::Expr<'a>> {
    let E::AddrOf(_, Mutability::Mut, place) = hir_unwrap_casts(e).kind else { return None };
    Some(place)
}

fn selection<'a>(
    tcx: TyCtxt<'a>,
    collector: &Collector<'a>,
    binding: HirId,
) -> Option<Selection<'a>> {
    let storage = collector.arrays.get(&Place::Local(binding))?;
    let hir::Node::LetStmt(decl) = tcx.parent_hir_node(binding) else { return None };
    let declaration = tcx.parent_hir_id(decl.hir_id);
    let (inline, indexed, cond, change) = match storage.initializers.as_slice() {
        [init] => {
            let E::If(test, yes, Some(no)) = init.kind else { return None };
            (
                address(pure_arm(no)?)?,
                address(pure_arm(yes)?)?,
                test,
                None,
            )
        }
        [first, second] => {
            let switch = parent_expr(tcx, second.hir_id)?;
            let E::Assign(lhs, _, _) = switch.kind else { return None };
            if local_id(lhs)? != binding {
                return None;
            }
            let stmt = tcx.parent_hir_id(switch.hir_id);
            let hir::Node::Block(block) = tcx.parent_hir_node(stmt) else { return None };
            let yes = parent_expr(tcx, block.hir_id)?;
            let E::If(test, branch, None) = parent_expr(tcx, yes.hir_id)?.kind else { return None };
            if branch.hir_id != yes.hir_id {
                return None;
            }
            (address(first)?, address(second)?, test, Some(stmt))
        }
        _ => return None,
    };
    let types = tcx.typeck(binding.owner);
    let ty::RawPtr(elem, Mutability::Mut) = *types.node_type(binding).kind() else { return None };
    if types.expr_ty(inline) != elem
        || types.expr_ty(indexed) != elem
        || byte_slice_arrays::captured(tcx, binding)
    {
        return None;
    }
    let E::Binary(op, index, zero) = unwrap_drop_temps(cond).kind else { return None };
    if op.node != BinOpKind::Ne || eval_to_int(zero, tcx)? != 0 {
        return None;
    }
    let index = local_id(index)?;
    let E::Field(row, _) = indexed.kind else { return None };
    let table = element_strings::element_array(row)?;
    let E::Unary(_, offset) = row.kind else { return None };
    let E::MethodCall(_, _, [n], _) = offset.kind else { return None };
    let mut n = n;
    while let E::Cast(inner, _) = n.kind {
        let ty = tcx.typeck(n.hir_id.owner).expr_ty(n);
        if ty != tcx.types.usize && ty != tcx.types.isize {
            return None;
        }
        n = inner;
    }
    let (base, shift) = if let E::Binary(op, n, amount) = n.kind {
        if op.node != BinOpKind::Sub || !matches!(amount.kind, E::Lit(_)) {
            return None;
        }
        (n, eval_to_int(amount, tcx)?)
    } else {
        (n, 0)
    };
    if local_id(base)? != index || shift < 0 {
        return None;
    }
    Some(Selection {
        binding,
        inline,
        indexed,
        table,
        index,
        shift,
        declaration,
        change,
    })
}

fn adjacent(tcx: TyCtxt<'_>, a: HirId, b: HirId) -> bool {
    let hir::Node::Block(block) = tcx.parent_hir_node(a) else { return false };
    block
        .stmts
        .array_windows()
        .any(|[x, y]| (x.hir_id == a && y.hir_id == b) || (y.hir_id == a && x.hir_id == b))
}

fn paired_selection(
    tcx: TyCtxt<'_>,
    value: &Selection<'_>,
    capacity: &Selection<'_>,
    optional: bool,
    edits: &mut Edits,
) -> Option<HirId> {
    let (parent, first) = field(value.inline)?;
    let (base, count) = field(capacity.inline)?;
    let (table_owner, table) = field(value.table)?;
    if base != parent
        || table_owner != parent
        || field(capacity.table)? != (parent, table)
        || value.index != capacity.index
        || !unchanged(tcx, value.index)
        || value.shift != capacity.shift
        || !adjacent(tcx, value.declaration, capacity.declaration)
    {
        return None;
    }
    let end = tcx.hir_body_owned_by(parent.owner.def_id).value.span.hi();
    let uses = [value.table.hir_id, capacity.table.hir_id];
    for place in [value.table, capacity.table, value.inline, capacity.inline] {
        if !uninterrupted_borrow(tcx, place, end, &uses) {
            return None;
        }
    }
    let E::Field(_, data) = value.indexed.kind else { return None };
    let E::Field(_, size) = capacity.indexed.kind else { return None };
    let base = tcx.hir_name(parent);
    let name = tcx.hir_name(value.binding);
    let cap = tcx.hir_name(capacity.binding);
    let index = tcx.hir_name(value.index);
    let n = if value.shift == 0 {
        index.to_string()
    } else {
        format!("({index} - {})", value.shift)
    };
    let unwrap = if optional {
        ".as_deref_mut().unwrap()"
    } else {
        ""
    };
    let indexed = format!(
        "{{ let ___row = &mut {base}.{table}{unwrap}[{n} as usize]; (&mut ___row.{data}, &mut ___row.{size}) }}"
    );
    let inline = format!("(&mut {base}.{first}, &mut {base}.{count})");
    let declaration = match (value.change, capacity.change) {
        (None, None) => {
            utils::stmt!("let ({name}, {cap}) = if {index} != 0 {indexed} else {{ {inline} }};")
        }
        (Some(a), Some(b)) if adjacent(tcx, a, b) => {
            edits.insert(
                a,
                ResultStatement::Replace(Some(utils::stmt!("({name}, {cap}) = {indexed};"))),
            );
            edits.insert(b, ResultStatement::Replace(None));
            utils::stmt!("let (mut {name}, mut {cap}) = {inline};")
        }
        _ => return None,
    };
    edits.insert(
        value.declaration,
        ResultStatement::Replace(Some(declaration)),
    );
    edits.insert(capacity.declaration, ResultStatement::Replace(None));
    Some(parent)
}

fn assignment<'tcx>(
    stmt: &'tcx hir::Stmt<'tcx>,
) -> Option<(&'tcx hir::Expr<'tcx>, &'tcx hir::Expr<'tcx>)> {
    let hir::StmtKind::Semi(e) = stmt.kind else { return None };
    let E::Assign(dst, src, _) = e.kind else { return None };
    Some((dst, src))
}

// The epoch splitter has normalized a possible handoff so the allocation
// goes directly into the owner. Preserve the release before the allocation.
fn replacement(
    tcx: TyCtxt<'_>,
    owner: HirId,
    view: HirId,
    refresh: &hir::Expr<'_>,
    edits: &mut Edits,
) -> Option<(HirId, Vec<HirId>)> {
    let update = parent_expr(tcx, refresh.hir_id)?;
    let stmt = tcx.parent_hir_id(update.hir_id);
    let hir::Node::Block(block) = tcx.parent_hir_node(stmt) else { return None };
    let i = block.stmts.iter().position(|s| s.hir_id == stmt)?;
    let [save, release, allocate] = block.stmts.get(i.checked_sub(3)?..i)? else { return None };
    let (dst, size) = assignment(save)?;
    let capacity = hir_direct_raw_deref_local_id(dst)?;
    let hir::StmtKind::Semi(free) = release.kind else { return None };
    let E::Call(_, [old]) = free.kind else { return None };
    let old = hir_unwrap_casts(old);
    let (new, alloc) = assignment(allocate)?;
    let E::Call(_, [len]) = alloc.kind else { return None };
    if !hir_call_matches_foreign_name(tcx, free, "free")
        || !same_place(old, refresh)
        || !same_place(new, refresh)
        || local_id(size)? != local_id(len)?
    {
        return None;
    }
    let alloc = growth::checked_allocation(tcx, alloc)?;
    let slot = tcx.hir_name(owner);
    let bytes = tcx.hir_name(view);
    edits.insert(
        release.hir_id,
        ResultStatement::Replace(Some(utils::stmt!("drop({slot}.take());"))),
    );
    edits.insert(allocate.hir_id, ResultStatement::Allocate(slot, alloc));
    edits.insert(
        stmt,
        ResultStatement::Replace(Some(utils::stmt!(
            "{bytes} = {slot}.as_deref_mut().unwrap();"
        ))),
    );
    Some((capacity, vec![old.hir_id, new.hir_id, refresh.hir_id]))
}

impl<'tcx> TransformVisitor<'_, 'tcx> {
    pub(in super::super::super) fn result_statement(&mut self, s: &Stmt) -> Option<Option<Stmt>> {
        if self.resized_arrays.result_statements.is_empty() {
            return None;
        }
        let id = self.ast_to_hir.local_map.get(&s.id)?;
        match self.resized_arrays.result_statements.remove(id)? {
            ResultStatement::Replace(value) => Some(value),
            ResultStatement::Allocate(slot, alloc) => {
                let StmtKind::Semi(e) = &s.kind else { return None };
                let ExprKind::Assign(_, rhs, _) = &e.kind else { return None };
                let bytes = alloc.render(self.tcx, rhs, "0i8");
                Some(Some(utils::stmt!(
                    "*{slot} = Some({});",
                    pprust::expr_to_string(&bytes)
                )))
            }
        }
    }

    pub(super) fn paired_result_fields(
        &mut self,
        collector: &Collector<'tcx>,
        exposed: &FxHashSet<String>,
        output: &hir::Expr<'tcx>,
        alias: HirId,
        scratch: &hir::Expr<'tcx>,
        refreshed: &hir::Expr<'tcx>,
    ) -> Option<()> {
        let tcx = self.tcx;
        let view = hir_unwrapped_local_id(output)?;
        let mut edits = Edits::default();
        let (count, mut allowed) = replacement(tcx, alias, view, refreshed, &mut edits)?;
        let owner = selection(tcx, collector, alias)?;
        let capacity = selection(tcx, collector, count)?;
        let ty = tcx.typeck(alias.owner);
        if !matches!(ty.node_type(count).kind(), ty::RawPtr(t, Mutability::Mut) if *t == tcx.types.usize)
        {
            return None;
        }
        let optional = match self.field_ptr_kind(hir_struct_field_slot(tcx, owner.table)?)? {
            PtrKind::OptBoxedSlice => true,
            PtrKind::BoxedSlice => false,
            _ => return None,
        };
        let parent = paired_selection(tcx, &owner, &capacity, optional, &mut edits)?;
        if self.effective_ptr_kind(parent) != Some(PtrKind::Ref(true)) {
            return None;
        }
        let source = param_index_for_binding(tcx, parent)?.1;
        let mut slots = vec![];
        for place in [owner.inline, owner.indexed] {
            let slot = hir_struct_field_slot(tcx, place)?;
            let storage = collector.arrays.get(&Place::Field(slot))?;
            if !self.result_field_supported(slot, storage, None, |id| id == place.hir_id)
                || !storage
                    .initializers
                    .iter()
                    .all(|e| hir_is_null_like_ptr_arg(tcx, e))
            {
                return None;
            }
            slots.push(slot);
        }
        let hir::Node::LetStmt(decl) = tcx.parent_hir_node(view) else { return None };
        let init = decl.init?;
        let fallback = self.fallback_array(view, scratch, parent, refreshed, None)?;
        let slot = tcx.hir_name(alias);
        let bytes = tcx.hir_name(view);
        let initial = if let E::If(test, _, Some(other)) = init.kind {
            let FallbackGuard {
                check,
                recv,
                flag: Some(flag),
            } = fallback_guard(tcx, test)?
            else {
                return None;
            };
            let hir::Node::LetStmt(stmt) = tcx.parent_hir_node(flag) else { return None };
            let E::Binary(op, n, zero) = check.kind else { return None };
            if op.node != BinOpKind::Eq
                || local_id(n)? != owner.index
                || eval_to_int(zero, tcx)? != 0
                || !same_place(recv, refreshed)
            {
                return None;
            }
            allowed.extend([recv.hir_id, pure_arm(other)?.hir_id]);
            let flag = tcx.hir_name(flag);
            let index = tcx.hir_name(owner.index);
            edits.insert(
                tcx.parent_hir_id(stmt.hir_id),
                ResultStatement::Replace(Some(utils::stmt!(
                    "let {flag} = {index} == 0 && {slot}.is_none();"
                ))),
            );
            format!("match {slot}.as_deref_mut() {{ Some(bytes) => bytes, None => {fallback} }}")
        } else {
            allowed.push(init.hir_id);
            format!("{slot}.as_deref_mut().unwrap_or(&mut [])")
        };
        for selector in [&owner, &capacity] {
            for &id in &collector.arrays.get(&Place::Local(selector.binding))?.uses {
                let op = parent_expr(tcx, id)?;
                if matches!(op.kind, E::Assign(lhs, _, _) if lhs.hir_id == id)
                    && Some(tcx.parent_hir_id(op.hir_id)) == selector.change
                {
                    continue;
                }
                if !matches!(op.kind, E::Unary(UnOp::Deref, _))
                    || (selector.binding == alias && !allowed.contains(&op.hir_id))
                    || matches!(
                        parent_expr(tcx, op.hir_id).map(|e| e.kind),
                        Some(E::AddrOf(..))
                    )
                {
                    return None;
                }
            }
        }
        edits.insert(
            tcx.parent_hir_id(decl.hir_id),
            ResultStatement::Replace(Some(utils::stmt!(
                "let mut {bytes}: &mut [i8] = {initial};"
            ))),
        );
        self.install_result_view(output, vec![source], exposed, slot.as_str(), &fallback)?;
        for slot in slots {
            self.resized_arrays
                .fields
                .insert(slot, PtrKind::OptBoxedSlice);
        }
        self.resized_arrays.result_statements.extend(edits);
        Some(())
    }
}
