//! An optional argument can select a mutable global as a default. Copy
//! its value for a read-only call so no address outlives the static borrow.
use hir::{ExprKind as E, StmtKind as S};
use utils::hir::{local_id, unwrap_drop_temps};

use super::*;
use crate::rewriter::epoch_split::pure_arm;

impl<'tcx> TransformVisitor<'_, 'tcx> {
    pub(super) fn copy_record_default(
        &self,
        id: HirId,
        stmt: &'tcx hir::LetStmt<'tcx>,
        local: &mut Local,
    ) -> Option<()> {
        let E::If(test, yes, Some(no)) = stmt.init?.kind else { return None };
        let tcx = self.tcx;
        let test = unwrap_drop_temps(test);
        let (null, supplied, default) = match test.kind {
            E::Unary(UnOp::Not, inner) => (inner, yes, no),
            _ => (test, no, yes),
        };
        let E::MethodCall(m, ptr, [], _) = null.kind else { return None };
        let param = local_id(ptr)?;
        let E::AddrOf(_, _, global) = hir_unwrap_casts(pure_arm(default)?).kind else {
            return None;
        };
        let E::Path(hir::QPath::Resolved(_, path)) = global.kind else { return None };
        let Res::Def(DefKind::Static { .. }, did) = path.res else { return None };
        let types = tcx.typeck(id.owner);
        let record = types.expr_ty(global);
        if !did.is_local()
            || m.ident.as_str() != "is_null"
            || local_id(pure_arm(supplied)?)? != param
            || self.effective_ptr_kind(param)? != PtrKind::OptRef(false)
            || self.effective_ptr_kind(id)? != PtrKind::Raw(false)
            || types.node_type(param) != types.node_type(id)
            || !matches!(types.node_type(id).kind(), ty::RawPtr(elem, _) if *elem == record)
            || !tcx.type_is_copy_modulo_regions(ty::TypingEnv::fully_monomorphized(), record)
            || self.struct_loses_copy(hir_local_struct_did_from_ty(record)?)
        {
            return None;
        }

        // All references must be projections passed by value, or inline
        // arrays lent to the same call. Addresses must not escape the copy.
        let call = next_call(tcx, stmt)?;
        let E::Call(_, args) = call.kind else { return None };
        let sig = self.sig_decs.data.get(&hir_called_local_fn(tcx, call)?)?;
        let mut reads = 0;
        for (i, arg) in args.iter().enumerate() {
            let arg = hir_unwrap_casts(arg);
            if matches!(arg.kind, E::Lit(..) | E::Path(..)) && local_id(arg) != Some(id) {
                continue;
            }
            let field = if let E::MethodCall(method, array, [], _) = arg.kind
                && method.ident.as_str() == "as_ptr"
                && matches!(types.expr_ty(array).kind(), ty::Array(..))
                && sig.input_decs.get(i)? == &Some(PtrKind::Slice(false))
            {
                array
            } else {
                arg
            };
            if hir_top_level_field_projection_use(field)?.0 != id {
                return None;
            }
            reads += 1;
        }
        if reads == 0 || reads != path_uses(tcx, Res::Local(id)).len() {
            return None;
        }
        let source = tcx.hir_name(param);
        let fallback = hir_expr_verbatim_snippet(tcx, global)?;
        local.ty = None;
        local.pat = P(utils::pat!("ref {}", tcx.hir_name(id)));
        local.kind = LocalKind::Init(P(utils::expr!(
            "match {source} {{ Some(value) => *value, None => {fallback} }}"
        )));
        Some(())
    }
}

// Do not take the snapshot across a possible mutation. Saving errno
// between selecting the default and calling the consumer is harmless.
fn next_call<'tcx>(tcx: TyCtxt<'tcx>, local: &hir::LetStmt<'_>) -> Option<&'tcx hir::Expr<'tcx>> {
    let decl = tcx.parent_hir_id(local.hir_id);
    let hir::Node::Block(block) = tcx.parent_hir_node(decl) else { return None };
    let pos = block.stmts.iter().position(|s| s.hir_id == decl)?;
    for stmt in &block.stmts[pos + 1..] {
        let expr = match stmt.kind {
            S::Let(binding) => binding.init?,
            S::Expr(expr) | S::Semi(expr) => expr,
            _ => return None,
        };
        if let E::Unary(UnOp::Deref, call) = expr.kind
            && hir_call_matches_foreign_name(tcx, call, "__errno_location")
        {
            continue;
        }
        return Some(expr);
    }
    block.expr
}
