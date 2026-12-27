//! Recover the backing storage of local byte buffer tables. Keep dynamic
//! indexing and let the regular pointer pass borrow each selected row.
use rustc_ast::Stmt;
use rustc_hash::{FxHashMap, FxHashSet};
use rustc_hir::{self as hir, ExprKind as E, HirId, def::Res};
use rustc_middle::ty::{self, TyCtxt};
use utils::ir::path_uses;

use super::{binding as local, captured, parent};

#[derive(Default)]
pub(super) struct Partitions {
    pub(super) statements: FxHashMap<HirId, Stmt>,
    pub(super) arguments: FxHashMap<HirId, (Option<String>, &'static str)>,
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
        let table = match arg.kind {
            E::Index(t, index, _) if literal(index, 0) => local(t)?,
            _ => local(arg)?,
        };
        let hir::Node::LetStmt(stmt) = tcx.parent_hir_node(table) else { return None };
        let start = block.stmts.iter().position(
            |s| matches!(s.kind, hir::StmtKind::Let(decl) if decl.hir_id == stmt.hir_id),
        )? + 1;
        let name = tcx.hir_name(table);
        let typeck = tcx.typeck(table.owner);
        let ptr = match typeck.node_type(table).kind() {
            ty::Array(ptr, len) if len.try_to_target_usize(tcx) == Some(2) => *ptr,
            ty::RawPtr(ptr, hir::Mutability::Mut) if local(arg) == Some(table) => *ptr,
            _ => return None,
        };
        let ty::RawPtr(elem, hir::Mutability::Mut) = ptr.kind() else { return None };
        if ![tcx.types.i8, tcx.types.u8].contains(elem) || captured(tcx, table) {
            return None;
        }
        if super::is_null_init(stmt.init?) {
            self.rows(tcx, table, ptr, *elem, arg.hir_id)?;
            self.statements.insert(
                stmt.hir_id,
                utils::stmt!("let mut {name}: Box<[Box<[{elem}]>]> = Box::default();"),
            );
            self.statements
                .insert(cleanup.hir_id, utils::stmt!("::std::mem::drop({name});"));
            return Some(());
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
        } else {
            let [a, b] = foreign(tcx, bytes, "calloc")? else { return None };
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
            arguments.push((
                index.hir_id,
                (None, argument(tcx, index.hir_id, &mut calls)?),
            ));
        }
        let mut names = super::existing_names(tcx, tcx.hir_body_owned_by(table.owner.def_id));
        let owner = super::fresh_name("__crat_storage", &mut names);
        let n = tcx.hir_name(width);
        self.statements.insert(
            first.hir_id,
            utils::stmt!("let mut {owner} = ::std::iter::repeat_n(0{elem}, 2 * {n}).collect::<Vec<_>>().into_boxed_slice();"),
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

    // Alternatively, one self-resizing table holds individually allocated
    // rows. Empty boxes stand for uninitialized or released slots.
    fn rows<'tcx>(
        &mut self,
        tcx: TyCtxt<'tcx>,
        table: HirId,
        ptr: ty::Ty<'tcx>,
        elem: ty::Ty<'tcx>,
        cleanup: HirId,
    ) -> Option<()> {
        let paths = path_uses(tcx, Res::Local(table));
        let name = tcx.hir_name(table);
        let typeck = tcx.typeck(table.owner);
        let resize = paths.iter().find_map(|&id| {
            let e = parent(tcx, id)?;
            matches!(e.kind, E::Assign(lhs, _, _) if lhs.hir_id == id).then_some(e)
        })?;
        let E::Assign(lhs, rhs, _) = resize.kind else { return None };
        let [old, count, bytes] = foreign(tcx, rhs, "reallocarray")? else { return None };
        let E::Call(f, []) = bytes.kind else { return None };
        let ty::FnDef(did, args) = typeck.expr_ty(f).kind() else { return None };
        if local(uncast(old)) != Some(table)
            || !tcx.is_diagnostic_item(rustc_span::sym::mem_size_of, *did)
            || args.type_at(0) != ptr
        {
            return None;
        }
        let n = tcx.hir_name(local(count)?);
        let mut statements = Vec::new();
        let mut arguments = Vec::new();
        let mut calls = FxHashSet::default();
        let mut allocated = false;
        for path in paths {
            if [lhs.hir_id, uncast(old).hir_id, cleanup].contains(&path) {
                continue;
            }
            let offset = parent(tcx, path)?;
            let E::MethodCall(m, receiver, [i], _) = offset.kind else { return None };
            let index = local(uncast(i))?;
            let row = parent(tcx, offset.hir_id)?;
            if receiver.hir_id != path
                || !matches!(m.ident.as_str(), "add" | "offset")
                || typeck.node_type(index) != tcx.types.usize
                || !matches!(row.kind, E::Unary(hir::UnOp::Deref, _))
                || row.span.hi() > tcx.hir_span(cleanup).lo()
            {
                return None;
            }
            let base = format!("{name}[{}]", tcx.hir_name(index));
            let usage = parent(tcx, row.hir_id)?;
            if let E::Assign(dst, rhs, _) = usage.kind
                && dst.hir_id == row.hir_id
            {
                let [size] = foreign(tcx, rhs, "malloc")? else { return None };
                let E::Path(hir::QPath::Resolved(_, p)) = uncast(size).kind else { return None };
                let [seg] = p.segments else { return None };
                let size = seg.ident;
                statements.push((
                    usage.hir_id,
                    utils::stmt!("{base} = ::std::iter::repeat_n(0{elem}, {size} as usize).collect::<Vec<_>>().into_boxed_slice();"),
                ));
                allocated = true;
            } else if let E::Cast(..) = usage.kind {
                let call = parent(tcx, usage.hir_id)?;
                let [_] = foreign(tcx, call, "free")? else { return None };
                statements.push((
                    call.hir_id,
                    utils::stmt!("::std::mem::drop(::std::mem::take(&mut {base}));"),
                ));
            } else {
                arguments.push((
                    row.hir_id,
                    (
                        Some(format!("{base}[..]")),
                        argument(tcx, row.hir_id, &mut calls)?,
                    ),
                ));
            }
        }
        if !allocated {
            return None;
        }
        for id in statements.iter().map(|(id, _)| *id).chain([resize.hir_id]) {
            let hir::Node::Stmt(stmt) = tcx.parent_hir_node(id) else { return None };
            if !matches!(stmt.kind, hir::StmtKind::Semi(_)) {
                return None;
            }
        }
        self.statements.insert(
            resize.hir_id,
            utils::stmt!(
                "{name} = {{ let mut {name} = ::std::mem::take(&mut {name}).into_vec();
                        {name}.resize_with({n}, Box::default);
                        {name}.into_boxed_slice() }};"
            ),
        );
        self.statements.extend(statements);
        self.arguments.extend(arguments);
        Some(())
    }
}
