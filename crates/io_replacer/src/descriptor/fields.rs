//! A direct descriptor field can own a file if the record is never copied
//! or passed as a whole. Reject indirect projections and aggregate escapes.
use rustc_hir::{ExprKind as E, intravisit};

use super::*;

pub(super) fn binding(tcx: TyCtxt<'_>, e: &hir::Expr<'_>) -> Option<HirId> {
    if let E::Path(hir::QPath::Resolved(_, path)) = e.kind
        && let Res::Def(DefKind::Static { .. }, id) = path.res
    {
        return Some(tcx.local_def_id_to_hir_id(id.as_local()?));
    }
    if let E::Field(base, _) = e.kind {
        let types = tcx.typeck(e.hir_id.owner);
        let TyKind::Adt(adt, _) = types.expr_ty_adjusted(base).peel_refs().kind() else {
            return None;
        };
        if !adt.is_struct() {
            return None;
        }
        let def = adt.non_enum_variant().fields[types.opt_field_index(e.hir_id)?]
            .did
            .as_local()?;
        return Some(tcx.local_def_id_to_hir_id(def));
    }
    local_id(e)
}

pub(super) fn place(tcx: TyCtxt<'_>, e: &hir::Expr<'_>, calls: &Calls<'_>) -> Option<String> {
    if let Some(id) = local_id(e) {
        return Some(tcx.hir_name(id).to_string());
    }
    Some(pprust::expr_to_string(calls.places.get(&e.hir_id)?))
}

struct Record<'tcx> {
    tcx: TyCtxt<'tcx>,
    field: &'tcx hir::FieldDef<'tcx>,
    init: Option<&'tcx hir::Expr<'tcx>>,
    uses: Vec<HirId>,
    escaped: bool,
}

impl<'tcx> intravisit::Visitor<'tcx> for Record<'tcx> {
    fn visit_expr(&mut self, e: &'tcx hir::Expr<'tcx>) {
        if self.escaped {
            return;
        }
        let tcx = self.tcx;
        if let TyKind::Adt(adt, _) = tcx.typeck(e.hir_id.owner).expr_ty(e).kind()
            && adt.did() == self.field.hir_id.owner.to_def_id()
        {
            match e.kind {
                E::Struct(_, fields, _) if self.init.is_none() => {
                    self.init = fields
                        .iter()
                        .find(|f| f.ident.name == self.field.ident.name)
                        .map(|f| f.expr);
                    self.escaped = self.init.is_none();
                }
                E::Path(_)
                    if matches!(
                        parent_expr(tcx, e.hir_id).map(|e| &e.kind),
                        Some(E::Field(..))
                    ) =>
                {
                    let field = parent_expr(tcx, e.hir_id).unwrap();
                    if binding(tcx, field) == Some(self.field.hir_id) {
                        self.uses.push(field.hir_id);
                    }
                }
                _ => self.escaped = true,
            }
        }
        intravisit::walk_expr(self, e)
    }
}

pub(super) fn record<'tcx>(
    tcx: TyCtxt<'tcx>,
    field: &'tcx hir::FieldDef<'tcx>,
) -> Option<(&'tcx hir::Expr<'tcx>, Vec<HirId>)> {
    let mut record = Record {
        tcx,
        field,
        init: None,
        uses: vec![],
        escaped: false,
    };
    for owner in tcx.hir_body_owners() {
        if !matches!(
            tcx.def_kind(owner),
            DefKind::Fn | DefKind::AssocFn | DefKind::Static { .. } | DefKind::Const
        ) {
            continue;
        }
        if tcx.def_kind(owner) == DefKind::AssocFn
            && tcx.is_automatically_derived(tcx.parent(owner.to_def_id()))
        {
            continue;
        }
        intravisit::Visitor::visit_body(&mut record, tcx.hir_body_owned_by(owner));
        if record.escaped {
            return None;
        }
    }
    Some((record.init?, record.uses))
}
