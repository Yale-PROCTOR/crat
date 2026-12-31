//! A private entry getter temporarily has the entire owner. Lend its caller
//! the selected record and a disjoint scratch array at each original return,
//! keeping checks, allocation and any other effects inside the one call.
use super::*;
use crate::rewriter::epoch_split::{existing_names, fresh_name};

pub(in super::super) struct SplitGetter {
    getter: LocalDefId,
    parameter: Symbol,
    lifetime: Symbol,
    field: Symbol,
    receiver: HirId,
    assignment: HirId,
    pub(super) name: Symbol,
}

impl<'tcx> TransformVisitor<'_, 'tcx> {
    #[allow(clippy::too_many_arguments)]
    pub(super) fn split_getter(
        &self,
        getter: LocalDefId,
        call: &hir::Expr<'tcx>,
        parameter: HirId,
        receiver: HirId,
        selected: [Symbol; 2],
        scratch: &hir::Expr<'tcx>,
        exposed: &FxHashSet<String>,
    ) -> Option<(HirId, SplitGetter)> {
        let tcx = self.tcx;
        let sig = self.sig_decs.data.get(&getter)?;
        let lifetime = sig.output_lifetime?;
        let (_, index) = param_index_for_binding(tcx, parameter)?;
        let E::Call(callee, args) = call.kind else { return None };
        let owner = utils::hir::local_id(args.get(index)?)?;
        let hir::Node::LetStmt(binding) = tcx.parent_hir_node(receiver) else { return None };
        if sig.signature_locked
            || sig.output_dec != Some(PtrKind::Ref(true))
            || sig.input_lifetimes[index] != Some(lifetime)
            || self.effective_ptr_kind(owner) != Some(PtrKind::Ref(true))
            || tcx.visibility(getter).is_public()
            || is_c_exposed_fn(tcx, getter, exposed)
            || binding.init?.hir_id != call.hir_id
            || path_uses(tcx, Res::Def(DefKind::Fn, getter.to_def_id())) != [callee.hir_id]
            || !mutable_array(tcx, scratch)
        {
            return None;
        }

        let E::MethodCall(_, array, _, _) = scratch.kind else { return None };
        let (base, name) = field(array)?;
        let E::Field(deref, _) = array.kind else { return None };
        let E::Unary(UnOp::Deref, holder) = deref.kind else { return None };
        let assignment = parent_expr(tcx, scratch.hir_id)?;
        if base != owner
            || selected.contains(&name)
            || !matches!(assignment.kind, E::Assign(_, rhs, _) if rhs.hir_id == scratch.hir_id)
            || path_uses(tcx, Res::Local(owner)) != [args[index].hir_id, holder.hir_id]
        {
            return None;
        }
        let mut names = existing_names(tcx, tcx.hir_body_owned_by(receiver.owner.def_id));
        Some((
            owner,
            SplitGetter {
                getter,
                receiver,
                parameter: tcx.hir_name(parameter),
                lifetime,
                field: name,
                assignment: assignment.hir_id,
                name: fresh_name("__crat_scratch", &mut names),
            },
        ))
    }

    pub(in super::super::super) fn finish_split_getters(&self, item: &mut Item) {
        if self.resized_arrays.split_getters.is_empty() {
            return;
        }
        let ItemKind::Fn(f) = &mut item.kind else { return };
        let Some(&did) = self.ast_to_hir.global_map.get(&item.id) else { return };
        let Some(body) = f.body.as_mut() else { return };
        for plan in &self.resized_arrays.split_getters {
            if did == plan.getter {
                let FnRetTy::Ty(ty) = &mut f.sig.decl.output else { unreachable!() };
                let lifetime = plan.lifetime;
                let scratch = P(utils::ty!("&'{lifetime} mut [i8]"));
                ty.kind = TyKind::Tup([ty.clone(), scratch].into());
                if let Some(last) = body.stmts.last_mut()
                    && let StmtKind::Expr(value) = &mut last.kind
                    && !matches!(value.kind, ExprKind::Ret(..))
                {
                    plan.pair(value);
                }
                Returns(plan).visit_block(body);
            } else if did == plan.receiver.owner.def_id {
                Caller {
                    plan,
                    map: &self.ast_to_hir,
                    tcx: self.tcx,
                }
                .visit_block(body);
            }
        }
    }
}

impl SplitGetter {
    fn pair(&self, value: &mut Expr) {
        let entry = P(utils::ast::take_expr(value));
        let scratch = P(utils::expr!("&mut {}.{}", self.parameter, self.field));
        value.kind = ExprKind::Tup([entry, scratch].into());
    }
}

struct Returns<'a>(&'a SplitGetter);
impl MutVisitor for Returns<'_> {
    fn visit_item(&mut self, _: &mut Item) {}

    fn visit_expr(&mut self, e: &mut Expr) {
        match &mut e.kind {
            ExprKind::Ret(Some(value)) => self.0.pair(value),
            ExprKind::Closure(_) => {}
            _ => mut_visit::walk_expr(self, e),
        }
    }
}

struct Caller<'a, 'tcx> {
    plan: &'a SplitGetter,
    map: &'a AstToHir,
    tcx: TyCtxt<'tcx>,
}

impl MutVisitor for Caller<'_, '_> {
    fn visit_local(&mut self, local: &mut Local) {
        if self
            .map
            .get_let_stmt(local.id, self.tcx)
            .is_some_and(|s| s.pat.hir_id == self.plan.receiver)
        {
            let scratch = P(utils::pat!("{}", self.plan.name));
            local.pat.kind = PatKind::Tuple([local.pat.clone(), scratch].into());
            local.ty = None;
            return;
        }
        mut_visit::walk_local(self, local);
    }

    fn visit_expr(&mut self, e: &mut Expr) {
        if let ExprKind::Assign(_, rhs, _) = &mut e.kind
            && self.map.local_map.get(&e.id) == Some(&self.plan.assignment)
        {
            **rhs = utils::expr!("&mut *{}", self.plan.name);
            return;
        }
        mut_visit::walk_expr(self, e);
    }
}
