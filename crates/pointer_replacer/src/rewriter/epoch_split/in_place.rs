//! In-place updates with coincident input and output need one mutable
//! borrow. Reuse it only when every call takes the address of the very
//! same local and the two formals are only dereferenced. Unlike copying
//! the input, this also preserves reads following an earlier write.
use rustc_hir::{
    self as hir, ExprKind as E, HirId,
    def::{DefKind, Res},
};
use rustc_middle::ty::{self, TyCtxt};
use utils::ir::path_uses;

use super::{Config, PointerEpochSplitPlan, binding, callers, captured, parent};

fn address(e: &hir::Expr<'_>) -> Option<HirId> {
    let E::AddrOf(_, _, operand) = e.kind else { return None };
    binding(operand)
}

fn direct_uses(tcx: TyCtxt<'_>, id: HirId) -> Option<Vec<HirId>> {
    let uses = path_uses(tcx, Res::Local(id));
    (!uses.is_empty()
        && !captured(tcx, id)
        && uses.iter().all(|&path| {
            matches!(
                parent(tcx, path).map(|e| e.kind),
                Some(E::Unary(hir::UnOp::Deref, _))
            )
        }))
    .then_some(uses)
}

pub(super) fn collect(tcx: TyCtxt<'_>, config: &Config, plan: &mut PointerEpochSplitPlan) {
    'functions: for did in tcx.hir_body_owners() {
        if tcx.def_kind(did) != DefKind::Fn {
            continue;
        }
        let args = tcx.hir_body_owned_by(did).params;
        if args.len() < 2 {
            continue;
        }
        let typeck = tcx.typeck(did);
        for (i, input) in args.iter().enumerate() {
            let id = input.pat.hir_id;
            let ty::RawPtr(t, hir::Mutability::Not) = *typeck.node_type(id).kind() else {
                continue;
            };
            if !t.is_adt() || !matches!(input.pat.kind, hir::PatKind::Binding(_, _, _, None)) {
                continue;
            }
            let Some(uses) = direct_uses(tcx, id) else { continue };
            for (j, output) in args.iter().enumerate() {
                let dest = output.pat.hir_id;
                let hir::PatKind::Binding(_, _, name, None) = output.pat.kind else { continue };
                if !matches!(*typeck.node_type(dest).kind(), ty::RawPtr(u, hir::Mutability::Mut) if u == t)
                    || direct_uses(tcx, dest).is_none()
                {
                    continue;
                }
                let shadowed = typeck.node_types().items().any(|(local_id, _)| {
                    let hir::Node::Pat(p) = tcx.hir_node(HirId {owner: id.owner, local_id}) else {return false};
                    matches!(p.kind, hir::PatKind::Binding(_, b, n, _) if n.name == name.name && b != dest)
                });
                let Some(calls) = callers(tcx, did, config) else { continue 'functions };
                if shadowed
                    || !calls.iter().all(|call| {
                        let E::Call(_, a) = call.kind else { return false };
                        a.len() == args.len()
                            && address(&a[i]).is_some_and(|src| address(&a[j]) == Some(src))
                    })
                {
                    continue;
                }
                plan.path_renames
                    .extend(uses.into_iter().map(|id| (id, name.name)));
                plan.in_place_params.insert(did, i);
                plan.in_place_args
                    .extend(calls.into_iter().map(|call| (call.hir_id, i)));
                continue 'functions;
            }
        }
    }
}
