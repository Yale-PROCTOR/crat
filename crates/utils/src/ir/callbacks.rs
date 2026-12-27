//! Shared callback input checks for pointer and safety rewrites.
use rustc_abi::ExternAbi;
use rustc_hash::{FxHashMap, FxHashSet};
use rustc_hir::{
    self as hir, ExprKind as E, HirId,
    def::{DefKind, Res},
};
use rustc_middle::ty::{self, Ty, TyCtxt};
use rustc_span::{def_id::LocalDefId, sym};

use super::path_uses;

pub fn option_arg<'tcx>(tcx: TyCtxt<'tcx>, ty: Ty<'tcx>) -> Option<Ty<'tcx>> {
    let ty::Adt(def, args) = ty.kind() else { return None };
    tcx.is_lang_item(def.did(), hir::LangItem::Option)
        .then(|| args.type_at(0))
}

fn parent(tcx: TyCtxt<'_>, id: HirId) -> Option<&hir::Expr<'_>> {
    let hir::Node::Expr(p) = tcx.parent_hir_node(id) else { return None };
    Some(p)
}

// An instantiated alias may have the right concrete signature while its
// declaration also serves other type parameters or belongs to another crate.
fn editable_callback(tcx: TyCtxt<'_>, t: &hir::Ty<'_>) -> bool {
    if matches!(t.kind, hir::TyKind::BareFn(_)) {
        return true;
    }
    let hir::TyKind::Path(hir::QPath::Resolved(_, path)) = t.kind else { return false };
    let Res::Def(_, def) = path.res else { return false };
    if tcx.is_lang_item(def, hir::LangItem::Option) {
        return matches!(path.segments.last().unwrap().args().args,
            [hir::GenericArg::Type(arg)] if editable_callback(tcx, arg.as_unambig_ty()));
    }
    let Some(id) = def.as_local() else { return false };
    tcx.def_kind(id) == DefKind::TyAlias
        && tcx.generics_of(id).count() == 0
        && matches!(tcx.hir_expect_item(id).kind, hir::ItemKind::TyAlias(_, _, rhs) if editable_callback(tcx, rhs))
}

// Incoming arguments must be local functions (observed below) or direct
// forwards of another checked parameter. Never infer targets from an alias,
// field, or external function with a coincidentally identical signature.
fn source(tcx: TyCtxt<'_>, mut e: &hir::Expr<'_>) -> bool {
    if let E::Call(ctor, [arg]) = e.kind
        && let E::Path(hir::QPath::Resolved(_, path)) = ctor.kind
        && let Res::Def(DefKind::Ctor(..), id) = path.res
        && tcx.is_lang_item(tcx.parent(id), hir::LangItem::OptionSome)
    {
        e = arg;
    }
    if let E::Cast(inner, t) = e.kind {
        if !editable_callback(tcx, t) {
            return false;
        }
        e = inner;
    }
    let E::Path(hir::QPath::Resolved(_, path)) = e.kind else { return false };
    match path.res {
        Res::Def(DefKind::Fn, id) => id.is_local() && !tcx.is_foreign_item(id),
        Res::Local(id) if tcx.def_kind(id.owner) == DefKind::Fn => tcx
            .hir_body_owned_by(id.owner.def_id)
            .params
            .iter()
            .any(|p| p.pat.hir_id == id),
        _ => false,
    }
}

fn closed_parameter(tcx: TyCtxt<'_>, did: LocalDefId, index: usize) -> bool {
    if tcx.is_foreign_item(did)
        || tcx.visibility(did).is_public()
        || tcx.fn_sig(did).skip_binder().skip_binder().abi != ExternAbi::Rust
        || [sym::no_mangle, sym::export_name]
            .iter()
            .any(|&attr| tcx.get_attrs(did.to_def_id(), attr).next().is_some())
    {
        return false;
    }
    let hir::ItemKind::Fn { sig, .. } = tcx.hir_expect_item(did).kind else { return false };
    if !editable_callback(tcx, &sig.decl.inputs[index]) {
        return false;
    }
    let id = tcx.hir_body_owned_by(did).params[index].pat.hir_id;
    if tcx
        .typeck(did)
        .closure_min_captures
        .items()
        .any(|(_, c)| c.contains_key(&id))
    {
        return false;
    }
    // A callback may only be called or forwarded to another local
    // function whose corresponding parameter will be checked in turn.
    for path in path_uses(tcx, Res::Local(id)) {
        let Some(p) = parent(tcx, path) else { return false };
        match p.kind {
            E::Call(f, _) if f.hir_id == path => {}
            E::Call(f, _) => {
                let E::Path(hir::QPath::Resolved(_, dest)) = f.kind else { return false };
                let Res::Def(DefKind::Fn, d) = dest.res else { return false };
                if !d.is_local() || tcx.is_foreign_item(d) {
                    return false;
                }
            }
            E::MethodCall(m, r, ..)
                if r.hir_id == path && matches!(m.ident.as_str(), "unwrap" | "expect") =>
            {
                if !matches!(parent(tcx,p.hir_id).map(|c| c.kind), Some(E::Call(f,_)) if f.hir_id==p.hir_id)
                {
                    return false;
                }
            }
            _ => return false,
        }
    }
    let callers = path_uses(tcx, Res::Def(DefKind::Fn, did.to_def_id()));
    !callers.is_empty()
        && callers.into_iter().all(|id| {
            let Some(E::Call(f, args)) = parent(tcx, id).map(|p| p.kind) else { return false };
            f.hir_id == id && args.get(index).is_some_and(|e| source(tcx, e))
        })
}

// Group callback parameters by type. A signature shared with a field,
// global, return value or external boundary cannot be changed as a unit.
pub fn input_groups<'tcx>(tcx: TyCtxt<'tcx>) -> FxHashMap<ty::PolyFnSig<'tcx>, bool> {
    let mut groups = FxHashMap::default();
    let mut escaped = FxHashSet::default();
    let mut block = |t: Ty<'tcx>| {
        for arg in t
            .walk()
            .filter_map(|a| a.as_type())
            .filter(|t| t.is_fn_ptr())
        {
            escaped.insert(tcx.anonymize_bound_vars(arg.fn_sig(tcx)));
        }
    };
    for did in tcx.iter_local_def_id() {
        match tcx.def_kind(did) {
            DefKind::Field | DefKind::Static { .. } => {
                block(tcx.type_of(did).instantiate_identity())
            }
            DefKind::Fn | DefKind::AssocFn => {
                let sig = tcx.fn_sig(did).instantiate_identity().skip_binder();
                block(sig.output());
                for (index, &ty) in sig.inputs().iter().enumerate() {
                    let cb = option_arg(tcx, ty).unwrap_or(ty);
                    if tcx.def_kind(did) != DefKind::Fn || !cb.is_fn_ptr() {
                        block(ty);
                        continue;
                    }
                    let key = tcx.anonymize_bound_vars(cb.fn_sig(tcx));
                    if key.skip_binder().inputs().iter().any(|&t| {
                        match option_arg(tcx, t).unwrap_or(t).kind() {
                            ty::Ref(_, t, _) => {
                                t.is_adt()
                                    || matches!(t.kind(),
                                ty::Slice(element) if element.primitive_symbol().is_some())
                            }
                            ty::RawPtr(t, _) => t.is_adt(),
                            _ => false,
                        }
                    }) {
                        *groups.entry(key).or_insert(true) &= closed_parameter(tcx, did, index);
                    }
                }
            }
            _ => {}
        }
    }
    for (key, closed) in &mut groups {
        *closed &= !escaped.contains(key);
    }
    groups
}
