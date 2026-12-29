//! Split one allocation into disjoint halves while retaining dynamic indexing.
use rustc_ast::Stmt;
use rustc_hash::{FxHashMap, FxHashSet};
use rustc_hir::{self as hir, ExprKind as E, HirId, def::Res};
use rustc_middle::ty::{self, TyCtxt};
use utils::ir::path_uses;

use super::{binding as local, captured, parent};

#[derive(Default)]
pub(super) struct Partitions {
    pub(super) statements: FxHashMap<HirId, Stmt>,
    pub(super) arguments: FxHashMap<HirId, &'static str>,
}

fn literal(e: &hir::Expr<'_>, n: u128) -> bool {
    matches!(e.kind, E::Lit(l) if matches!(l.node, rustc_ast::LitKind::Int(v, _) if v == n))
}

fn uncast<'a>(e: &'a hir::Expr<'a>) -> &'a hir::Expr<'a> {
    if let E::Cast(x, _) = e.kind { x } else { e }
}

fn foreign<'a>(tcx: TyCtxt<'_>, e: &'a hir::Expr<'a>, name: &str) -> Option<&'a [hir::Expr<'a>]> {
    let E::Call(f, args) = uncast(e).kind else { return None };
    let ty::FnDef(did, _) = tcx.typeck(f.hir_id.owner).expr_ty(f).kind() else { return None };
    (tcx.is_foreign_item(*did) && tcx.item_name(*did).as_str() == name).then_some(args)
}

// Assume each helper stays within the selected row, including when
// passed a suffix. Reject calls that also borrow a row in another
// argument, even in a nested call evaluated before this borrow ends.
fn argument(tcx: TyCtxt<'_>, row: HirId, calls: &mut FxHashSet<HirId>) -> Option<&'static str> {
    let typeck = tcx.typeck(row.owner);
    let mut arg = tcx.hir_expect_expr(row);
    let mut call = parent(tcx, row)?;
    if let E::MethodCall(m, r, [_], _) = call.kind
        && r.hir_id == row
        && matches!(m.ident.as_str(), "offset" | "add")
    {
        arg = call;
        call = parent(tcx, arg.hir_id)?;
    }
    let E::Call(func, _) = call.kind else { return None };
    let ty::FnDef(did, _) = typeck.expr_ty(func).kind() else { return None };
    let ty::RawPtr(_, m) = typeck.expr_ty_adjusted(arg).kind() else { return None };
    let result = typeck.expr_ty(call);
    if !did.is_local()
        || tcx.is_foreign_item(*did)
        || !(result.is_unit() || result.is_integral() || result.is_bool())
    {
        return None;
    }
    for (id, node) in tcx.hir_parent_iter(row) {
        if let hir::Node::Expr(e) = node
            && matches!(e.kind, E::Call(..) | E::MethodCall(..))
            && !calls.insert(id)
        {
            return None;
        }
    }
    Some(if m.is_mut() { "as_mut_ptr" } else { "as_ptr" })
}

impl Partitions {
    pub(super) fn collect(
        &mut self,
        tcx: TyCtxt<'_>,
        block: &hir::Block<'_>,
        remove: &mut FxHashSet<HirId>,
    ) -> Option<()> {
        let hir::StmtKind::Semi(cleanup) = block.stmts.last()?.kind else { return None };
        let [arg] = foreign(tcx, cleanup, "free")? else { return None };
        let arg = uncast(arg);
        let E::Index(t, _, _) = arg.kind else { return None };
        let table = local(t)?;
        let hir::Node::LetStmt(stmt) = tcx.parent_hir_node(table) else { return None };
        let start = block.stmts.iter().position(
            |s| matches!(s.kind, hir::StmtKind::Let(decl) if decl.hir_id == stmt.hir_id),
        )? + 1;
        let name = tcx.hir_name(table);
        let typeck = tcx.typeck(table.owner);
        let ty::Array(ptr, len) = typeck.node_type(table).kind() else { return None };
        let ty::RawPtr(elem, hir::Mutability::Mut) = ptr.kind() else { return None };
        if len.try_to_target_usize(tcx) != Some(2)
            || ![tcx.types.i8, tcx.types.u8].contains(elem)
            || captured(tcx, table)
        {
            return None;
        }

        // Two halves of a single allocation. Match the same width in
        // the allocation and the formation of the second row.
        let E::Repeat(null, _) = stmt.init?.kind else { return None };
        let hir::StmtKind::Semi(first) = block.stmts.get(start)?.kind else { return None };
        let hir::StmtKind::Semi(second) = block.stmts.get(start + 1)?.kind else { return None };
        let E::Assign(low, bytes, _) = first.kind else { return None };
        let E::Assign(high, start, _) = second.kind else { return None };
        let E::MethodCall(method, base, [offset], _) = start.kind else { return None };
        let width = local(uncast(offset))?;
        let slot = |e: &hir::Expr<'_>, i| matches!(e.kind, E::Index(t, index, _) if local(t) == Some(table) && literal(index, i));
        if !super::is_null_init(null)
            || !slot(low, 0)
            || !slot(high, 1)
            || !slot(base, 0)
            || !slot(arg, 0)
            || !matches!(method.ident.as_str(), "offset" | "add")
            || typeck.node_type(width) != tcx.types.usize
        {
            return None;
        }
        let (a, b) = if let Some([size]) = foreign(tcx, bytes, "malloc") {
            match size.kind {
                E::Binary(op, a, b) if op.node == hir::BinOpKind::Mul => (a, b),
                E::MethodCall(m, a, [b], _) if m.ident.as_str() == "wrapping_mul" => (a, b),
                _ => return None,
            }
        } else if let Some([a, b]) = foreign(tcx, bytes, "calloc") {
            (a, b)
        } else {
            let E::Call(f, [a, b]) = uncast(bytes).kind else { return None };
            let ty::FnDef(did, _) = typeck.expr_ty(f).kind() else { return None };
            if !utils::hir::forwarding_allocator(tcx, did.as_local()?) {
                return None;
            }
            (a, b)
        };
        if !(literal(a, 2) && local(b) == Some(width) || literal(b, 2) && local(a) == Some(width)) {
            return None;
        }
        let mut arguments = Vec::new();
        let mut calls = FxHashSet::default();
        for path in path_uses(tcx, Res::Local(table)) {
            let index = parent(tcx, path)?;
            if [low, high, base, arg]
                .iter()
                .any(|e| e.hir_id == index.hir_id)
            {
                continue;
            }
            let E::Index(t, _, _) = index.kind else { return None };
            if t.hir_id != path
                || index.span.lo() < second.span.hi()
                || index.span.hi() > cleanup.span.lo()
            {
                return None;
            }
            arguments.push((index.hir_id, argument(tcx, index.hir_id, &mut calls)?));
        }
        let mut names = super::existing_names(tcx, tcx.hir_body_owned_by(table.owner.def_id));
        let owner = super::fresh_name("__crat_storage", &mut names);
        let n = tcx.hir_name(width);
        self.statements.insert(
            first.hir_id,
            utils::stmt!("let mut {owner} = ::std::iter::repeat_n(0{elem}, usize::checked_mul(2, {n}).unwrap()).collect::<Vec<_>>().into_boxed_slice();"),
        );
        self.statements.insert(
            second.hir_id,
            utils::stmt!(
                "let mut {name} = {{ let (low, high) = {owner}.split_at_mut({n}); [low, high] }};"
            ),
        );
        self.statements
            .insert(cleanup.hir_id, utils::stmt!("::std::mem::drop({owner});"));
        self.arguments.extend(arguments);
        remove.insert(stmt.hir_id);
        Some(())
    }
}
