//! Recover enums from complete tagged literals without tracing their storage.

use rustc_abi::FieldIdx;
use rustc_ast::LitKind;
use rustc_hash::{FxHashMap, FxHashSet};
use rustc_hir::{
    BinOpKind, Expr, ExprKind, HirId, ItemKind, Node, QPath, StmtKind, VariantData,
    def::{DefKind, Res},
    intravisit::{self, Visitor},
};
use rustc_middle::{
    mir::ConstValue,
    ty::{TyCtxt, TyKind},
};
use rustc_span::{Ident, Symbol, def_id::LocalDefId};
use utils::{expr, item};

use crate::util::suggestion::{AstEdit::*, AstSuggestions};

pub(super) struct Uses<'tcx> {
    tcx: TyCtxt<'tcx>,
    literals: FxHashMap<LocalDefId, Vec<&'tcx Expr<'tcx>>>,
    fields: FxHashMap<LocalDefId, Vec<&'tcx Expr<'tcx>>>,
}

impl<'tcx> Uses<'tcx> {
    pub(super) fn collect(tcx: TyCtxt<'tcx>) -> Self {
        let mut uses = Self {
            tcx,
            literals: FxHashMap::default(),
            fields: FxHashMap::default(),
        };
        for owner in tcx.hir_body_owners() {
            uses.visit_body(tcx.hir_body_owned_by(owner));
        }
        uses
    }

    pub(super) fn accesses_member(&self, union: LocalDefId) -> bool {
        self.fields.contains_key(&union)
    }
}

impl<'tcx> Visitor<'tcx> for Uses<'tcx> {
    fn visit_expr(&mut self, expr: &'tcx Expr<'tcx>) {
        intravisit::walk_expr(self, expr);
        let (base, uses) = match expr.kind {
            ExprKind::Struct(..) => (expr, &mut self.literals),
            ExprKind::Field(base, _) => (base, &mut self.fields),
            _ => return,
        };
        let ty = self.tcx.typeck(base.hir_id.owner).expr_ty(base).peel_refs();
        if let TyKind::Adt(adt, _) = ty.kind()
            && let Some(id) = adt.did().as_local()
        {
            uses.entry(id).or_default().push(expr);
        }
    }
}

fn constant(tcx: TyCtxt<'_>, expr: &Expr<'_>) -> Option<u128> {
    match expr.kind {
        ExprKind::Lit(lit) => {
            let LitKind::Int(n, _) = lit.node else { return None };
            Some(n.get())
        }
        ExprKind::Path(QPath::Resolved(_, path)) => {
            let Res::Def(DefKind::Const, id) = path.res else { return None };
            let ConstValue::Scalar(v) = tcx.const_eval_poly(id).ok()? else { return None };
            let n = v.try_to_scalar_int().ok()?;
            Some(n.to_bits(n.size()))
        }
        _ => None,
    }
}

// Combine a tag test and the immediately guarded load of the matching
// member. Use binding identity, so a different object cannot supply it.
fn guarded_read<'tcx>(
    tcx: TyCtxt<'tcx>,
    field: &'tcx Expr<'tcx>,
    payload: Symbol,
    mapping: &FxHashMap<u128, Symbol>,
    name: Ident,
    edits: &mut AstSuggestions<'tcx>,
) -> Option<HirId> {
    let source = |span| tcx.sess.source_map().span_to_snippet(span).ok();
    let ExprKind::Field(base, _) = field.kind else { return None };
    let Node::Expr(test) = tcx.parent_hir_node(field.hir_id) else { return None };
    let ExprKind::Binary(op, lhs, rhs) = test.kind else { return None };
    if op.node != BinOpKind::Eq {
        return None;
    }
    let other = if field.hir_id == lhs.hir_id { rhs } else { lhs };
    let member = mapping.get(&constant(tcx, other)?)?;
    let (_, Node::Expr(branch)) = tcx.hir_parent_iter(test.hir_id).find(
        |(_, node)| !matches!(node, Node::Expr(e) if matches!(e.kind, ExprKind::DropTemps(_))),
    )?
    else {
        return None;
    };
    let ExprKind::If(_, then, _) = branch.kind else { return None };
    let ExprKind::Block(block, _) = then.kind else { return None };
    let stmt = block.stmts.first()?;
    let StmtKind::Let(local) = stmt.kind else { return None };
    let read = local.init?;
    let ExprKind::Field(inner, variant) = read.kind else { return None };
    let ExprKind::Field(obj, slot) = inner.kind else { return None };
    let ExprKind::Path(QPath::Resolved(_, a)) = obj.kind else { return None };
    let ExprKind::Path(QPath::Resolved(_, b)) = base.kind else { return None };
    if slot.name != payload || variant.name != *member || a.res != b.res || local.ty.is_some() {
        return None;
    }
    let pat = source(local.pat.span)?;
    let place = source(inner.span)?;
    let condition = expr!("if let {name}::{member}({pat}) = {place} {{}}");
    let rustc_ast::ExprKind::If(cond, ..) = condition.kind else { return None };
    edits.add(test.span, ReplaceExpr(*cond));
    edits.add(stmt.span, RemoveStmt);
    Some(read.hir_id)
}

pub(super) fn plan<'tcx>(
    uses: &Uses<'tcx>,
    parent: LocalDefId,
    index: FieldIdx,
    union: LocalDefId,
    candidates: &FxHashSet<FieldIdx>,
    edits: &mut AstSuggestions<'tcx>,
) -> Option<()> {
    let tcx = uses.tcx;
    let record = tcx.hir_expect_item(parent);
    let ItemKind::Struct(_, _, VariantData::Struct { fields, .. }) = record.kind else {
        return None;
    };
    let payload = fields[index.as_usize()].ident.name;
    let def = tcx.hir_expect_item(union);
    let ItemKind::Union(name, _, data) = def.kind else { return None };
    let variants = data.fields();
    let source = |span| tcx.sess.source_map().span_to_snippet(span).ok();
    let mut constructors = Vec::new();
    for &expr in uses.literals.get(&parent)? {
        let ExprKind::Struct(_, members, _) = expr.kind else { return None };
        let init = members.iter().find(|f| f.ident.name == payload)?.expr;
        let ExprKind::Struct(_, [active], _) = init.kind else { return None };
        constructors.push((expr, members, init, active));
    }
    if constructors.len() != uses.literals.get(&union)?.len() {
        return None;
    }

    // Require a one-to-one mapping for all members, independent of any
    // incidental flags initialized alongside the payload.
    let mut tags = candidates.iter().filter_map(|idx| {
        let tag = &fields[idx.as_usize()];
        let mut mapping = FxHashMap::default();
        for &(_, members, _, active) in &constructors {
            let value = members.iter().find(|f| f.ident.name == tag.ident.name)?;
            let n = constant(tcx, value.expr)?;
            if mapping
                .insert(n, active.ident.name)
                .is_some_and(|old| old != active.ident.name)
            {
                return None;
            }
        }
        (mapping.len() == variants.len()
            && mapping.values().collect::<FxHashSet<_>>().len() == variants.len())
        .then_some((tag, mapping))
    });
    let (tag, mapping) = tags.next()?;
    if tags.next().is_some() {
        return None;
    }
    let mut declarations = String::new();
    for field in variants {
        declarations.push_str(&format!("{}({}),", field.ident, source(field.ty.span)?));
    }
    edits.add(
        def.span,
        ReplaceItem(item!("pub enum {name} {{ {declarations} }}")),
    );
    edits.add(record.span, RemoveFieldDef(tag.span));
    for (expr, members, init, active) in constructors {
        let value = members.iter().find(|f| f.ident.name == tag.ident.name)?;
        edits.add(expr.span, RemoveExprField(value.span));
        let arg = source(active.expr.span)?;
        edits.add(
            init.span,
            ReplaceExpr(expr!("{name}::{}({arg})", active.ident)),
        );
    }

    let mut guarded = FxHashSet::default();
    for &field in uses.fields.get(&parent)? {
        let ExprKind::Field(_, id) = field.kind else { return None };
        if id.name == payload
            && !matches!(tcx.parent_hir_node(field.hir_id),
            Node::Expr(e) if matches!(e.kind, ExprKind::Field(..)))
        {
            return None;
        }
        if id.name != tag.ident.name {
            continue;
        }
        guarded.insert(guarded_read(tcx, field, payload, &mapping, name, edits)?);
    }
    if guarded.is_empty() {
        return None;
    }

    for &access in uses.fields.get(&union)? {
        let ExprKind::Field(base, member) = access.kind else { return None };
        if guarded.contains(&access.hir_id) {
            continue;
        }
        // Updating a subfield preserves the variant. Check that it is
        // active and evaluate the destination just once.
        let Node::Expr(field) = tcx.parent_hir_node(access.hir_id) else { return None };
        let ExprKind::Field(..) = field.kind else { return None };
        let Node::Expr(store) = tcx.parent_hir_node(field.hir_id) else { return None };
        let ExprKind::Assign(dst, _, _) = store.kind else { return None };
        if dst.hir_id != field.hir_id {
            return None;
        }
        let place = source(base.span)?;
        edits.add(
            access.span,
            ReplaceExpr(expr!(
                "(match &mut {place} {{ {name}::{member}(value) => value, _ => unreachable!() }})"
            )),
        );
    }
    Some(())
}

#[cfg(test)]
mod tests {
    use utils::compilation::run_compiler_on_str;

    use super::*;

    const SOURCE: &str = r#"
mod tree {
    const LEAF: u32 = 3;
    const EDGE: u32 = 8;
    #[derive(Clone, Copy)]
    pub struct Link { pub next: usize }
    pub union Data { pub int: i32, pub edge: Link }
    pub struct Node { pub seen: u8, pub data: Data, pub kind: u32 }
    pub fn leaf(n: i32) -> Node {
        Node { kind: LEAF, data: Data { int: n }, seen: 0 }
    }
    pub fn edge(next: usize) -> Node {
        Node { seen: 0, kind: EDGE, data: Data { edge: Link { next } } }
    }
    pub unsafe fn visit(n: &Node, other: &Node) -> usize {
        if EDGE == n.kind {
            let link = n.data.edge;
            return link.next;
        }
        0
    }
    pub unsafe fn change(nodes: &mut [Node], i: usize) {
        nodes[i].data.edge.next = i;
    }
}
"#;

    fn rewrite(code: &str) -> Option<String> {
        run_compiler_on_str(code, |tcx| {
            let find = |name: &str| {
                tcx.hir_free_items().map(|i| i.owner_id.def_id).find(|&id| {
                    tcx.opt_item_name(id.to_def_id())
                        .is_some_and(|item| item.as_str() == name)
                })
            };
            let mut edits = AstSuggestions::new(tcx.sess.source_map());
            let tags = [FieldIdx::from_u32(0), FieldIdx::from_u32(2)]
                .into_iter()
                .collect();
            plan(
                &Uses::collect(tcx),
                find("Node")?,
                FieldIdx::from_u32(1),
                find("Data")?,
                &tags,
                &mut edits,
            )?;
            Some(super::super::render_edits(tcx, edits).0.pop()?.1)
        })
        .unwrap()
    }

    #[test]
    fn initializing_opaque_union_storage_is_not_a_member_access() {
        let code = "pub union Storage { pub x: u32, pub bytes: [u8; 4] }
                    pub fn new() -> Storage { Storage { x: 0 } }";
        run_compiler_on_str(code, |tcx| {
            let id = tcx
                .hir_free_items()
                .find(|&i| matches!(tcx.hir_item(i).kind, ItemKind::Union(..)))
                .unwrap()
                .owner_id
                .def_id;
            assert!(!Uses::collect(tcx).accesses_member(id));
        })
        .unwrap();
    }

    #[test]
    fn tagged_literals_and_mutable_projections_use_the_enum() {
        let code = rewrite(SOURCE).unwrap().replace("unsafe fn", "fn");
        run_compiler_on_str(&code, utils::type_check).expect(&code);
        for expected in [
            "enum Data",
            "Data::int(n)",
            "if let Data::edge(link)",
            "match &mut nodes[i].data",
        ] {
            assert!(code.contains(expected), "{code}");
        }
        for forbidden in [
            "kind:",
            ".kind",
            "union Data",
            "unsafe",
            "transmute",
            "*mut",
        ] {
            assert!(!code.contains(forbidden), "{code}");
        }
    }

    #[test]
    fn rejects_conflicting_tags_unguarded_reads_and_active_member_changes() {
        for code in [
            SOURCE.replace("EDGE: u32 = 8", "EDGE: u32 = 3"),
            SOURCE.replace("n.data.edge", "other.data.edge"),
            SOURCE.replace("EDGE == n.kind", "LEAF == n.kind"),
            SOURCE.replace("return link.next", "return n.data.int as usize"),
            SOURCE.replace("nodes[i].data.edge.next = i", "nodes[i].data.int = 0"),
            SOURCE.replace("nodes[i].data.edge.next = i", "let data = &nodes[i].data;"),
            SOURCE.replace("seen: 0, kind: EDGE", "seen: 1, kind: EDGE"),
        ] {
            assert!(rewrite(&code).is_none(), "{code}");
        }
    }
}
