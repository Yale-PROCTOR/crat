//! A delimiter overwritten with NUL separates two C strings. Keep the
//! terminator on both halves, reserving an empty slice for a missing suffix.
use rustc_hir::{BinOpKind, ExprKind as E, StmtKind as S, UnOp};
use utils::hir::unwrap_drop_temps;

use super::*;

fn byte(e: &hir::Expr<'_>) -> Option<i8> {
    let E::Lit(lit) = hir_unwrap_casts(e).kind else { return None };
    match lit.node {
        LitKind::Char(c) => Some(c as i8),
        LitKind::Byte(b) => Some(b as i8),
        LitKind::Int(n, _) => Some(n.0 as i8),
        _ => None,
    }
}

fn present(cond: &hir::Expr<'_>, suffix: HirId) -> bool {
    let E::Unary(UnOp::Not, test) = unwrap_drop_temps(cond).kind else { return false };
    matches!(test.kind, E::MethodCall(method, p, [], _)
        if method.ident.as_str() == "is_null" && hir_unwrapped_local_id(p) == Some(suffix))
}

// A missing suffix is represented by &[], whose as_ptr() would be non-null.
// Require a guarding test on the left of && or on entry to an if body.
fn guarded_read(tcx: TyCtxt<'_>, id: HirId, suffix: HirId) -> bool {
    let span = tcx.hir_span(id);
    tcx.hir_parent_iter(id).any(|(_, node)| {
        let hir::Node::Expr(e) = node else { return false };
        let mut cond = match e.kind {
            E::If(cond, yes, _) if yes.span.contains(span) => unwrap_drop_temps(cond),
            E::Binary(op, lhs, rhs) if op.node == BinOpKind::And && rhs.span.contains(span) => lhs,
            _ => return false,
        };
        while let E::Binary(op, lhs, _) = cond.kind
            && op.node == BinOpKind::And
        {
            cond = lhs;
        }
        present(cond, suffix)
    })
}

// Match the whole guarded write and advance. Dropping a branch with any
// additional work would lose its side effects.
fn guarded_cut(tcx: TyCtxt<'_>, guard: &hir::Expr<'_>, suffix: HirId) -> Option<()> {
    let E::If(cond, yes, None) = guard.kind else { return None };
    let E::Block(block, _) = yes.kind else { return None };
    let [write, advance] = block.stmts else { return None };
    let (S::Semi(write), S::Semi(advance)) = (write.kind, advance.kind) else { return None };
    let E::Assign(dest, nul, _) = write.kind else { return None };
    let E::Unary(UnOp::Deref, dest) = dest.kind else { return None };
    let E::Assign(lhs, rhs, _) = advance.kind else { return None };
    let E::MethodCall(step, base, [n], _) = rhs.kind else { return None };
    (block.expr.is_none()
        && present(cond, suffix)
        && tcx.typeck(suffix.owner).expr_ty(nul) == tcx.types.i8
        && byte(nul)? == 0
        && matches!(step.ident.as_str(), "offset" | "add")
        && hir_is_literal_one(tcx, n)
        && [dest, lhs, base]
            .iter()
            .all(|e| matches!(e.kind, E::Path(_)) && hir_unwrapped_local_id(e) == Some(suffix)))
    .then_some(())
}

impl ByteSliceArrays {
    pub(super) fn split_argument(
        &mut self,
        visitor: &TransformVisitor<'_, '_>,
        param: HirId,
        assign: &hir::Expr<'_>,
        first: HirId,
        read: &hir::Expr<'_>,
    ) -> Option<()> {
        // A forwarding caller could read the argument after the delimiter store.
        if self.parameters.len() != 1 {
            return None;
        }
        let tcx = visitor.tcx;
        let hir::Node::Stmt(stmt) = tcx.parent_hir_node(assign.hir_id) else { return None };
        let hir::Node::Block(block) = tcx.parent_hir_node(stmt.hir_id) else { return None };
        let pos = block.stmts.iter().position(|s| s.hir_id == stmt.hir_id)?;
        let [find, check, ..] = &block.stmts[pos + 1..] else { return None };
        let S::Semi(search) = find.kind else { return None };
        let (S::Expr(guard) | S::Semi(guard)) = check.kind else { return None };
        let E::Assign(lhs, call, _) = search.kind else { return None };
        let E::Call(_, [source, delim]) = call.kind else { return None };
        let second = hir_unwrapped_local_id(lhs)?;
        let delim = byte(delim)?;
        if first == second
            || delim == 0
            || hir_unwrapped_local_id(source) != Some(first)
            || !hir_call_matches_foreign_name(tcx, call, "strchr")
        {
            return None;
        }
        guarded_cut(tcx, guard, second)?;

        // path_uses skips nested closure bodies.
        if tcx
            .typeck(param.owner)
            .closure_min_captures
            .items()
            .any(|(_, captures)| {
                [param, first, second]
                    .iter()
                    .any(|id| captures.contains_key(id))
            })
        {
            return None;
        }
        // Do not hide the mutation from a subsequent read through the array.
        let index = element_index(read)?;
        for path in path_uses(tcx, Res::Local(param)) {
            let other = element(tcx, path)?;
            if other.hir_id == read.hir_id {
                continue;
            }
            let i = element_index(other)?;
            if i == index
                || i < index && matches!(parent_expr(tcx, other.hir_id)?.kind, E::AddrOf(..))
            {
                return None;
            }
        }
        for binding in [first, second] {
            let hir::Node::LetStmt(local) = tcx.parent_hir_node(binding) else { return None };
            let mut parents = tcx.hir_parent_id_iter(local.hir_id);
            let declaration = parents.next()?;
            if parents.next()? != block.hir_id || !hir_is_null_like_ptr_arg(tcx, local.init?) {
                return None;
            }
            self.split_statements.insert(declaration, None);
            let name = tcx.hir_name(binding);
            for id in path_uses(tcx, Res::Local(binding)) {
                let span = tcx.hir_span(id);
                if [assign, search, guard]
                    .iter()
                    .any(|e| e.span.contains(span))
                {
                    continue;
                }
                if span.lo() < guard.span.hi() {
                    return None;
                }
                let usage = parent_expr(tcx, id)?;
                if let E::MethodCall(m, _, [], _) = usage.kind
                    && m.ident.as_str() == "is_null"
                {
                    self.replacements
                        .insert(usage.hir_id, utils::expr!("{name}.is_empty()"));
                } else if binding == second && !guarded_read(tcx, id, second) {
                    return None;
                } else if let Some(e) = element(tcx, id) {
                    if !matches!(visitor.expr_ctx(e), ExprCtx::Rvalue) || element_index(e)? != 0 {
                        return None;
                    }
                    self.replacements
                        .insert(e.hir_id, utils::expr!("{name}[0]"));
                } else {
                    string_read(tcx, id)?;
                    self.reads.insert(id);
                    self.replacements
                        .insert(id, utils::expr!("{name}.as_ptr()"));
                }
            }
        }
        let array = tcx.hir_name(param);
        let a = tcx.hir_name(first);
        let b = tcx.hir_name(second);
        self.split_statements.insert(
            stmt.hir_id,
            Some(utils::stmt!("let mut {a} = {array}[{index}].to_vec();")),
        );
        self.split_statements.insert(
            find.hir_id,
            Some(utils::stmt!(
                "let ({a}, {b}) = if let Some({b}) = {a}.iter().position(|&c| c == {delim}) {{
                {a}[{b}] = 0;
                {a}.split_at({b} + 1)
            }} else {{ (&{a}[..], &[][..]) }};"
            )),
        );
        self.split_statements.insert(check.hir_id, None);
        Some(())
    }
}
