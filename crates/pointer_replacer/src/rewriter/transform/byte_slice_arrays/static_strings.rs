//! Borrow strings stored in globals and their records when every source is
//! a literal or null. A NUL-terminated empty string and a null pointer must
//! remain distinct, including when returning to the C ABI.
use hir::ExprKind as E;

use super::*;

#[derive(Default)]
struct Sources {
    initialized: bool,
    nullable: bool,
    arguments: Vec<HirId>,
}

impl Sources {
    fn store(&mut self, tcx: TyCtxt<'_>, value: &hir::Expr<'_>) -> bool {
        self.initialized = true;
        if hir_is_null_like_ptr_arg(tcx, value) {
            self.nullable = true;
            true
        } else {
            static_tables::literal(tcx, value).is_some()
        }
    }

    // Exclude address escapes, pointer identity tests and writes through
    // aliases. Direct stores are checked just like aggregate initializers.
    fn observe(&mut self, tcx: TyCtxt<'_>, id: HirId) -> bool {
        let Some(parent) = parent_expr(tcx, id) else { return false };
        match parent.kind {
            E::Assign(l, r, _) if l.hir_id == id => self.store(tcx, r),
            E::MethodCall(m, recv, [], _) if m.ident.as_str() == "is_null" && recv.hir_id == id => {
                true
            }
            E::Call(_, _)
                if is_string(
                    tcx,
                    tcx.typeck(id.owner)
                        .expr_ty_adjusted(tcx.hir_expect_expr(id)),
                ) =>
            {
                self.arguments.push(id);
                true
            }
            _ => element(tcx, id).is_some(),
        }
    }

    fn finish(self, arrays: &mut ByteSliceArrays) {
        if self.nullable {
            arrays.nullable_arguments.extend(self.arguments);
        }
    }
}

fn is_string<'tcx>(tcx: TyCtxt<'tcx>, ty: ty::Ty<'tcx>) -> bool {
    matches!(ty.kind(), ty::RawPtr(elem, Mutability::Not) if *elem == tcx.types.i8)
}

impl TransformVisitor<'_, '_> {
    pub(super) fn infer_static_strings(&mut self) {
        let tcx = self.tcx;
        let mut fields = Fields {
            tcx,
            candidates: FxHashMap::default(),
        };
        for did in tcx.hir_body_owners() {
            let kind @ DefKind::Static { .. } = tcx.def_kind(did) else { continue };
            let ty = tcx.type_of(did).instantiate_identity();
            if [rustc_span::sym::no_mangle, rustc_span::sym::export_name]
                .into_iter()
                .any(|a| tcx.get_attrs(did.to_def_id(), a).next().is_some())
            {
                continue;
            }
            if let Some(struct_did) = hir_local_struct_did_from_ty(ty) {
                let record = tcx.adt_def(struct_did).non_enum_variant();
                for (field_index, field) in record.fields.iter().enumerate() {
                    let slot = StructFieldSlot {
                        struct_did,
                        field_index,
                    };
                    if hir_field_is_raw_ptr(tcx, slot)
                        && is_string(tcx, tcx.type_of(field.did).instantiate_identity())
                        && matches!(
                            self.field_ptr_kind(slot),
                            None | Some(PtrKind::OptRef(false) | PtrKind::Slice(false))
                        )
                    {
                        fields.candidates.entry(slot).or_default();
                    }
                }
            } else if is_string(tcx, ty) {
                let mut sources = Sources::default();
                if sources.store(tcx, tcx.hir_body_owned_by(did).value) {
                    let paths = path_uses(tcx, Res::Def(kind, did.to_def_id()));
                    if !paths.is_empty() && paths.into_iter().all(|id| sources.observe(tcx, id)) {
                        self.byte_slice_arrays.statics.insert(did);
                        sources.finish(&mut self.byte_slice_arrays);
                    }
                }
            }
        }
        if !fields.candidates.is_empty() {
            for owner in tcx.hir_body_owners() {
                fields.visit_body(tcx.hir_body_owned_by(owner));
            }
            for (slot, sources) in fields.candidates {
                if sources.initialized {
                    self.byte_slice_arrays.static_fields.insert(slot);
                    if self.field_ptr_kind(slot) == Some(PtrKind::Slice(false)) {
                        sources.finish(&mut self.byte_slice_arrays);
                    } else {
                        self.byte_slice_arrays.static_fields.remove(&slot);
                    }
                }
            }
        }
    }

    pub(in crate::rewriter::transform) fn static_string(&self, res: Res) -> bool {
        matches!(res, Res::Def(DefKind::Static { .. }, did)
            if did.as_local().is_some_and(|d| self.byte_slice_arrays.statics.contains(&d)))
    }
}

struct Fields<'tcx> {
    tcx: TyCtxt<'tcx>,
    candidates: FxHashMap<StructFieldSlot, Sources>,
}

impl<'tcx> Visitor<'tcx> for Fields<'tcx> {
    fn visit_expr(&mut self, expr: &'tcx hir::Expr<'tcx>) {
        let tcx = self.tcx;
        if let E::Struct(_, fields, _) = expr.kind
            && let Some(struct_did) =
                hir_local_struct_did_from_ty(tcx.typeck(expr.hir_id.owner).expr_ty(expr))
        {
            for field in fields {
                let Some(field_index) = hir_field_index_by_name(tcx, struct_did, field.ident.name)
                else {
                    continue;
                };
                let slot = StructFieldSlot {
                    struct_did,
                    field_index,
                };
                if let Some(sources) = self.candidates.get_mut(&slot)
                    && !sources.store(tcx, field.expr)
                {
                    self.candidates.remove(&slot);
                }
            }
        } else if let Some(slot) = hir_struct_field_slot(tcx, expr)
            && let Some(sources) = self.candidates.get_mut(&slot)
            && !sources.observe(tcx, expr.hir_id)
        {
            self.candidates.remove(&slot);
        }
        intravisit::walk_expr(self, expr);
    }
}
