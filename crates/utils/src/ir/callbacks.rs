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

pub fn plain_record<'tcx>(tcx: TyCtxt<'tcx>, t: Ty<'tcx>) -> bool {
    let ty::Adt(def, args) = t.kind() else { return false };
    def.is_struct()
        && def.did().is_local()
        && args.is_empty()
        && def
            .non_enum_variant()
            .fields
            .iter()
            .all(|f| f.ty(tcx, args).primitive_symbol().is_some())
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

pub fn some_arg<'a>(tcx: TyCtxt<'_>, e: &'a hir::Expr<'a>) -> Option<&'a hir::Expr<'a>> {
    let E::Call(ctor, [arg]) = e.kind else { return None };
    let E::Path(hir::QPath::Resolved(_, path)) = ctor.kind else { return None };
    let Res::Def(DefKind::Ctor(..), id) = path.res else { return None };
    tcx.is_lang_item(tcx.parent(id), hir::LangItem::OptionSome)
        .then_some(arg)
}

// A parameter can forward another checked parameter or a local function.
// The safety pass also checks the initializer and all uses of static sources.
fn source(tcx: TyCtxt<'_>, e: &hir::Expr<'_>, allow_static: bool) -> bool {
    let mut e = some_arg(tcx, e).unwrap_or(e);
    if let E::Cast(inner, t) = e.kind {
        if !editable_callback(tcx, t) {
            return false;
        }
        e = inner;
    }
    let E::Path(hir::QPath::Resolved(_, path)) = e.kind else { return false };
    match path.res {
        Res::Def(DefKind::Fn, id) => id.is_local() && !tcx.is_foreign_item(id),
        Res::Def(DefKind::Static { .. }, id) => {
            allow_static && id.is_local() && !tcx.is_foreign_item(id)
        }
        Res::Local(id) if tcx.def_kind(id.owner) == DefKind::Fn => tcx
            .hir_body_owned_by(id.owner.def_id)
            .params
            .iter()
            .any(|p| p.pat.hir_id == id),
        _ => false,
    }
}

// Follow only calls or forwarding to another local callback parameter.
// C2Rust can rewrap an unwrapped pointer in Some before calling it.
fn closed_use(tcx: TyCtxt<'_>, mut id: HirId, safety: bool) -> bool {
    while let Some(p) = parent(tcx, id) {
        match p.kind {
            E::Call(f, _) if f.hir_id == id => return true,
            E::Call(..) if safety && some_arg(tcx, p).is_some() => {}
            E::Call(_, args) => {
                let Some(d) = crate::hir::called_function(p) else { return false };
                if !d.is_local() || tcx.is_foreign_item(d) {
                    return false;
                }
                if !safety {
                    return true;
                }
                let Some(i) = args.iter().position(|arg| arg.hir_id == id) else { return false };
                let sig = tcx.fn_sig(d).instantiate_identity().skip_binder();
                return sig
                    .inputs()
                    .get(i)
                    .is_some_and(|&t| option_arg(tcx, t).unwrap_or(t).is_fn_ptr());
            }
            E::MethodCall(m, r, ..)
                if r.hir_id == id && matches!(m.ident.as_str(), "unwrap" | "expect") =>
            {
                if !safety {
                    return matches!(parent(tcx,p.hir_id).map(|c| c.kind), Some(E::Call(f,_)) if f.hir_id==p.hir_id);
                }
                if option_arg(tcx, tcx.typeck(id.owner).expr_ty(r)).is_none() {
                    return false;
                }
            }
            _ => return false,
        }
        id = p.hir_id;
    }
    false
}

fn closed_static(tcx: TyCtxt<'_>, did: LocalDefId, executable: bool) -> bool {
    let hir::Node::Item(item) = tcx.hir_node_by_def_id(did) else { return false };
    let hir::ItemKind::Static(hir::Mutability::Not, _, ty, body) = item.kind else { return false };
    if (!executable && tcx.visibility(did).is_public())
        || tcx.codegen_fn_attrs(did).contains_extern_indicator()
        || tcx.has_attr(did, sym::used)
        || tcx.has_attr(did, sym::link_section)
        || !editable_callback(tcx, ty)
    {
        return false;
    }
    let init = tcx.hir_body(body).value;
    let target = Res::Def(tcx.def_kind(did), did.to_def_id());
    source(tcx, init.peel_blocks(), false)
        && path_uses(tcx, target)
            .into_iter()
            .all(|id| closed_use(tcx, id, true))
}

fn closed_parameter(tcx: TyCtxt<'_>, did: LocalDefId, index: usize, safety: bool) -> bool {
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
    if !path_uses(tcx, Res::Local(id))
        .into_iter()
        .all(|p| closed_use(tcx, p, safety))
    {
        return false;
    }
    let callers = path_uses(tcx, Res::Def(DefKind::Fn, did.to_def_id()));
    !callers.is_empty()
        && callers.into_iter().all(|id| {
            let Some(E::Call(f, args)) = parent(tcx, id).map(|p| p.kind) else { return false };
            f.hir_id == id && args.get(index).is_some_and(|e| source(tcx, e, safety))
        })
}

// Group callback parameters by type. A signature shared with a field,
// global, return value or external boundary cannot be changed as a unit.
pub fn input_groups<'tcx>(tcx: TyCtxt<'tcx>) -> FxHashMap<ty::PolyFnSig<'tcx>, bool> {
    collect_groups(tcx, None)
}

struct Safety<'a> {
    executable: bool,
    live: Option<&'a FxHashSet<LocalDefId>>,
}

pub fn safety_input_groups<'tcx>(
    tcx: TyCtxt<'tcx>,
    executable: bool,
    live: Option<&FxHashSet<LocalDefId>>,
) -> FxHashMap<ty::PolyFnSig<'tcx>, bool> {
    collect_groups(tcx, Some(Safety { executable, live }))
}

fn collect_groups<'tcx>(
    tcx: TyCtxt<'tcx>,
    safety: Option<Safety<'_>>,
) -> FxHashMap<ty::PolyFnSig<'tcx>, bool> {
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
            DefKind::Field => block(tcx.type_of(did).instantiate_identity()),
            DefKind::TyAlias
                if safety.as_ref().is_some_and(|s| !s.executable)
                    && tcx.visibility(did).is_public() =>
            {
                block(tcx.type_of(did).instantiate_identity())
            }
            DefKind::Static { .. } => {
                let ty = tcx.type_of(did).instantiate_identity();
                if let Some(scope) = &safety {
                    // A removed declaration cannot expose a callback. Every other
                    // static blocks the group unless its source and uses are closed.
                    if scope.live.is_some_and(|items| !items.contains(&did))
                        || option_arg(tcx, ty).unwrap_or(ty).is_fn_ptr()
                            && closed_static(tcx, did, scope.executable)
                    {
                        continue;
                    }
                }
                block(ty);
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
                    let sig = key.skip_binder();
                    let value_callback = safety.is_some()
                        && sig.safety.is_unsafe()
                        && (sig.output().is_unit()
                            || sig.inputs().iter().any(|&t| plain_record(tcx, t)));
                    if value_callback
                        || sig.inputs().iter().any(|&t| {
                            match option_arg(tcx, t).unwrap_or(t).kind() {
                                ty::Ref(_, t, _) => {
                                    t.is_adt()
                                        || matches!(t.kind(),
                                ty::Slice(element) if element.primitive_symbol().is_some())
                                }
                                ty::RawPtr(t, _) => t.is_adt(),
                                _ => false,
                            }
                        })
                    {
                        *groups.entry(key).or_insert(true) &=
                            closed_parameter(tcx, did, index, value_callback);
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

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn value_callbacks_do_not_expand_pointer_inference() {
        let code = r#"
struct Item { n: i32 }
type Hook = Option<unsafe extern "C" fn()>;
unsafe extern "C" fn done() {}
pub static HOOK: Hook = Some(done);
unsafe extern "C" fn valid(x: Item) -> bool { x.n != 0 }
unsafe fn apply(h: Hook, check: unsafe extern "C" fn(Item) -> bool) {
    if check(Item { n: 1 }) { Some(h.unwrap()).expect("hook")() }
}
unsafe fn run() { apply(HOOK, valid); }
"#;
        crate::compilation::run_compiler_on_str(code, |tcx| {
            crate::type_check(tcx);
            assert!(input_groups(tcx).is_empty());
            let executable = safety_input_groups(tcx, true, None);
            assert_eq!(executable.len(), 2);
            assert!(executable.values().all(|&closed| closed));
            let library = safety_input_groups(tcx, false, None);
            for (signature, closed) in library {
                assert_eq!(closed, !signature.skip_binder().output().is_unit());
            }
        })
        .unwrap();
    }
}
