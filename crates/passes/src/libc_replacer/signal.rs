use rustc_hir::ExprKind as E;
use utils::ir::{AstToHir, path_uses};

use super::*;

// The C ABI permits non-function values like SIG_IGN. Keep the system
// representation when a program only compares and restores dispositions.
#[derive(Default)]
struct Dispositions {
    saved: FxHashSet<HirId>,
    unwrap: FxHashSet<HirId>,
    ignore: FxHashSet<HirId>,
}

fn transmute<'a>(tcx: TyCtxt<'a>, e: &'a hir::Expr<'a>) -> Option<&'a hir::Expr<'a>> {
    let E::Call(func, [value]) = e.kind else { return None };
    let TyKind::FnDef(def, _) = tcx.typeck(e.hir_id.owner).expr_ty(func).kind() else {
        return None;
    };
    tcx.is_intrinsic(*def, rustc_span::sym::transmute)
        .then_some(value)
}

fn ignore<'a>(tcx: TyCtxt<'a>, e: &'a hir::Expr<'a>) -> bool {
    let Some(value) = transmute(tcx, e) else { return false };
    errno::eval_to_int(transmute(tcx, value).unwrap_or(value), tcx) == Some(1)
}

fn analyze(tcx: TyCtxt<'_>, def: LocalDefId) -> Option<Dispositions> {
    let sig = tcx.fn_sig(def).instantiate_identity().skip_binder();
    let [_, handler] = sig.inputs() else { return None };
    if sig.output() != *handler
        || !matches!(handler.kind(), TyKind::Adt(adt, args) if utils::ir::is_option(adt.did(), tcx)
            && matches!(args.type_at(0).kind(), TyKind::FnPtr(..)))
    {
        return None;
    }
    let mut plan = Dispositions::default();
    let mut restores = FxHashSet::default();
    for id in path_uses(tcx, Res::Def(DefKind::Fn, def.to_def_id())) {
        let call = parent_expr(tcx, id)?;
        let E::Call(f, [_, arg]) = call.kind else { return None };
        if f.hir_id != id {
            return None;
        }
        if ignore(tcx, arg) {
            plan.ignore.insert(arg.hir_id);
        } else {
            let value = transmute(tcx, arg).unwrap_or(arg);
            local_id(value)?;
            restores.insert(value.hir_id);
            if value.hir_id != arg.hir_id {
                plan.unwrap.insert(arg.hir_id);
            }
        }
        let mut result = call.hir_id;
        if let Some(cast) = parent_expr(tcx, result)
            && transmute(tcx, cast).is_some()
        {
            result = cast.hir_id;
            plan.unwrap.insert(result);
        }
        match tcx.parent_hir_node(result) {
            hir::Node::Stmt(s) if matches!(s.kind, hir::StmtKind::Semi(_)) => {}
            hir::Node::LetStmt(decl) => {
                let hir::PatKind::Binding(_, binding, _, None) = decl.pat.kind else { return None };
                plan.saved.insert(binding);
            }
            _ => return None,
        }
    }
    for &binding in &plan.saved {
        for id in path_uses(tcx, Res::Local(binding)) {
            if restores.remove(&id) {
                continue;
            }
            let E::Binary(op, lhs, rhs) = parent_expr(tcx, id)?.kind else { return None };
            let other = if lhs.hir_id == id { rhs } else { lhs };
            if !matches!(op.node, BinOpKind::Eq | BinOpKind::Ne) || !ignore(tcx, other) {
                return None;
            }
            plan.ignore.insert(other.hir_id);
        }
    }
    (restores.is_empty() && !plan.ignore.is_empty()).then_some(plan)
}

struct Apply<'a> {
    map: &'a AstToHir,
    def: LocalDefId,
    plan: Dispositions,
}

impl MutVisitor for Apply<'_> {
    fn visit_foreign_item(&mut self, item: &mut ForeignItem) {
        if self.map.global_map.get(&item.id) == Some(&self.def)
            && let ForeignItemKind::Fn(f) = &mut item.kind
        {
            f.sig.decl.inputs[1].ty = P(utils::ty!("::nix::libc::sighandler_t"));
            f.sig.decl.output = FnRetTy::Ty(P(utils::ty!("::nix::libc::sighandler_t")));
        }
    }

    fn visit_local(&mut self, local: &mut Local) {
        if let Some(binding) = self.map.local_map.get(&local.pat.id)
            && self.plan.saved.contains(binding)
        {
            local.ty = Some(P(utils::ty!("::nix::libc::sighandler_t")));
        }
        mut_visit::walk_local(self, local);
    }

    fn visit_expr(&mut self, e: &mut Expr) {
        mut_visit::walk_expr(self, e);
        if let Some(id) = self.map.local_map.get(&e.id) {
            if self.plan.ignore.contains(id) {
                *e = expr!("::nix::libc::SIG_IGN");
            } else if self.plan.unwrap.contains(id)
                && let ExprKind::Call(_, args) = &mut e.kind
            {
                *e = *args.pop().unwrap();
            }
        }
    }
}

impl TransformVisitor<'_> {
    pub(super) fn signal_dispositions(&mut self, krate: &mut Crate) {
        for item in self.tcx.hir_crate_items(()).foreign_items() {
            let def = item.owner_id.def_id;
            if self.tcx.item_name(def.to_def_id()).as_str() == "signal"
                && self.tcx.def_kind(def) == DefKind::Fn
                && let Some(plan) = analyze(self.tcx, def)
            {
                self.nix_signal = true;
                Apply {
                    map: &self.ast_to_hir,
                    def,
                    plan,
                }
                .visit_crate(krate);
            }
        }
    }
}
