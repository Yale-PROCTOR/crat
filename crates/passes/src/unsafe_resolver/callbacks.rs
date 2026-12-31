//! Resolve indirect calls in a closed group of callbacks. Use every
//! local target with the same signature as a possible callee.
use rustc_abi::ExternAbi;
use rustc_hash::{FxHashMap, FxHashSet};
use rustc_hir::{
    self as hir, Mutability,
    def::{DefKind, Res},
};
use rustc_middle::ty::{self, Ty, TyCtxt};
use rustc_span::{
    Span, Symbol,
    def_id::{DefId, LocalDefId},
};
use utils::ir::callbacks::{option_arg, plain_record, safety_input_groups, some_arg};

#[derive(Clone, PartialEq, Eq, Hash)]
pub(super) struct Signature(ExternAbi, Vec<Argument>);

#[derive(Clone, PartialEq, Eq, Hash)]
enum Argument {
    Scalar(Symbol),
    Unit,
    Record(DefId),
    Slice {
        element: Symbol,
        mutable: Mutability,
        optional: bool,
    },
    PointerSlot {
        element: Symbol,
        pointee: Mutability,
        mutable: Mutability,
        optional: bool,
    },
    OwnedBuffer {
        adt: DefId,
        element: Symbol,
        optional: bool,
    },
    Context {
        adt: DefId,
        mutable: Mutability,
        optional: bool,
    },
}

pub(super) fn signature(tcx: TyCtxt<'_>, ty: &hir::Ty<'_>) -> Option<Signature> {
    let hir::TyKind::BareFn(bare) = ty.kind else { return None };
    if tcx.def_kind(ty.hir_id.owner) == DefKind::TyAlias {
        let alias = tcx.type_of(ty.hir_id.owner).instantiate_identity();
        return pointer_signature(tcx, option_arg(tcx, alias).unwrap_or(alias));
    }
    if !bare.safety.is_unsafe() || bare.decl.c_variadic {
        return None;
    }
    // Use the same resolved types for callback parameters and casts as
    // for call sites, including aliases for the buffer or its element.
    let owner = ty.hir_id.owner.def_id;
    let parent = tcx.parent_hir_id(ty.hir_id);
    if let hir::Node::Item(item) = tcx.hir_node_by_def_id(owner)
        && let hir::ItemKind::Static(_, _, declared, _) = item.kind
        && (declared.hir_id == ty.hir_id || declared.hir_id == parent)
    {
        return static_signature(tcx, owner);
    }
    if let hir::Node::Item(item) = tcx.hir_node_by_def_id(owner)
        && let hir::ItemKind::Fn { sig, .. } = item.kind
        && let Some((i, formal)) = sig
            .decl
            .inputs
            .iter()
            .enumerate()
            .find(|(_, t)| t.hir_id == ty.hir_id || t.hir_id == parent)
    {
        let sig = tcx.fn_sig(owner).instantiate_identity().skip_binder();
        let arg = sig.inputs()[i];
        let inner = if formal.hir_id == parent {
            option_arg(tcx, arg)?
        } else {
            arg
        };
        return pointer_signature(tcx, inner);
    }
    if tcx.has_typeck_results(owner)
        && let Some(t) = tcx.typeck(owner).node_type_opt(ty.hir_id)
    {
        return pointer_signature(tcx, t);
    }
    let hir::FnRetTy::Return(output) = bare.decl.output else { return None };
    let types = bare
        .decl
        .inputs
        .iter()
        .chain([output])
        .map(|t| {
            let mut inner = t;
            if let hir::TyKind::Path(hir::QPath::Resolved(_, path)) = t.kind {
                match path.res {
                    Res::PrimTy(prim) => return Some(Argument::Scalar(prim.name())),
                    Res::Def(DefKind::TyAlias, id) => {
                        return tcx
                            .type_of(id)
                            .instantiate_identity()
                            .primitive_symbol()
                            .map(Argument::Scalar);
                    }
                    Res::Def(_, id) if tcx.is_lang_item(id, hir::LangItem::Option) => {
                        let [hir::GenericArg::Type(arg)] = path.segments.last()?.args?.args else {
                            return None;
                        };
                        inner = arg.as_unambig_ty();
                    }
                    _ => return None,
                }
            }
            let hir::TyKind::Ref(_, mt) = inner.kind else { return None };
            let hir::TyKind::Path(hir::QPath::Resolved(_, path)) = mt.ty.kind else { return None };
            let Res::Def(DefKind::Struct | DefKind::Enum, adt) = path.res else { return None };
            Some(Argument::Context {
                adt,
                mutable: mt.mutbl,
                optional: t.hir_id != inner.hir_id,
            })
        })
        .collect::<Option<_>>()?;
    Some(Signature(bare.abi, types))
}

pub(super) fn static_signature(tcx: TyCtxt<'_>, id: LocalDefId) -> Option<Signature> {
    if !matches!(
        tcx.def_kind(id),
        DefKind::Static {
            mutability: Mutability::Not,
            ..
        }
    ) {
        return None;
    }
    let declared = tcx.type_of(id).instantiate_identity();
    pointer_signature(tcx, option_arg(tcx, declared).unwrap_or(declared))
}

fn pointer_signature<'tcx>(tcx: TyCtxt<'tcx>, ty: Ty<'tcx>) -> Option<Signature> {
    let ty::FnPtr(_, header) = ty.kind() else { return None };
    if !header.safety.is_unsafe()
        || !matches!(header.abi, ExternAbi::Rust | ExternAbi::C { unwind: false })
        || header.c_variadic
    {
        return None;
    }
    signature_from_types(tcx, ty.fn_sig(tcx).skip_binder())
}

fn signature_from_types<'tcx>(tcx: TyCtxt<'tcx>, sig: ty::FnSig<'tcx>) -> Option<Signature> {
    let types = sig
        .inputs_and_output
        .iter()
        .enumerate()
        .map(|(i, t)| {
            if let Some(s) = t.primitive_symbol() {
                return Some(Argument::Scalar(s));
            }
            if i == sig.inputs().len() && t.is_unit() {
                return Some(Argument::Unit);
            }
            if i < sig.inputs().len() && plain_record(tcx, t) {
                return Some(Argument::Record(t.ty_adt_def()?.did()));
            }
            let inner = option_arg(tcx, t).unwrap_or(t);
            if i == sig.inputs().len()
                && let ty::Adt(def, args) = inner.kind()
            {
                let element = if tcx.is_diagnostic_item(rustc_span::sym::Vec, def.did()) {
                    args.type_at(0)
                } else if def.is_box()
                    && let ty::Slice(e) = *args.type_at(0).kind()
                {
                    e
                } else {
                    return None;
                };
                return Some(Argument::OwnedBuffer {
                    adt: def.did(),
                    element: element.primitive_symbol()?,
                    optional: inner != t,
                });
            }
            let ty::Ref(_, target, mutable) = inner.kind() else { return None };
            if i < sig.inputs().len()
                && let ty::Slice(element) = target.kind()
            {
                return Some(Argument::Slice {
                    element: element.primitive_symbol()?,
                    mutable: *mutable,
                    optional: inner != t,
                });
            }
            if i < sig.inputs().len()
                && let ty::RawPtr(element, pointee) = target.kind()
            {
                return Some(Argument::PointerSlot {
                    element: element.primitive_symbol()?,
                    pointee: *pointee,
                    mutable: *mutable,
                    optional: inner != t,
                });
            }
            let ty::Adt(def, _) = target.kind() else { return None };
            Some(Argument::Context {
                adt: def.did(),
                mutable: *mutable,
                optional: inner != t,
            })
        })
        .collect::<Option<_>>()?;
    let sig = Signature(sig.abi, types);
    (sig.0 != ExternAbi::Rust || sig.requires_closed_group()).then_some(sig)
}

impl Signature {
    fn requires_closed_group(&self) -> bool {
        self.1.iter().any(|arg| !matches!(arg, Argument::Scalar(_)))
    }
}

// These operations either move a callback already observed in the input
// or produce None. An arbitrary call returning Option<fn> can add a target.
fn known_option_operation<'tcx>(
    tcx: TyCtxt<'tcx>,
    types: &ty::TypeckResults<'tcx>,
    e: &hir::Expr<'tcx>,
    result: Ty<'tcx>,
) -> bool {
    match e.kind {
        hir::ExprKind::Call(func, []) if option_arg(tcx, result).is_some() => {
            let ty::FnDef(id, _) = types.expr_ty(func).kind() else { return false };
            tcx.trait_of_item(*id)
                .is_some_and(|tr| tcx.is_diagnostic_item(rustc_span::sym::Default, tr))
        }
        hir::ExprKind::Call(..) => some_arg(tcx, e).is_some(),
        hir::ExprKind::MethodCall(m, receiver, ..) => {
            matches!(m.ident.as_str(), "unwrap" | "expect")
                && option_arg(tcx, types.expr_ty(receiver)) == Some(result)
        }
        _ => false,
    }
}

#[derive(Default)]
pub(super) struct Callbacks {
    closed: FxHashSet<Signature>,
    boundary: FxHashSet<Signature>,
    targets: FxHashMap<Signature, FxHashSet<LocalDefId>>,
    unknown: FxHashSet<Signature>,
    calls: FxHashMap<Span, Signature>,
}

impl Callbacks {
    pub(super) fn resolve_inputs(
        &mut self,
        tcx: TyCtxt<'_>,
        executable: bool,
        live: Option<&FxHashSet<LocalDefId>>,
    ) {
        for (ty, closed) in safety_input_groups(tcx, executable, live) {
            if let Some(key) = signature_from_types(tcx, ty.skip_binder()) {
                if closed {
                    self.closed.insert(key);
                } else {
                    self.unknown.insert(key);
                }
            }
        }
    }

    // A callback crossing a function boundary directly or via Option
    // may have a source outside the group of local casts.
    pub(super) fn observe_signature(&mut self, tcx: TyCtxt<'_>, did: LocalDefId) {
        let signature = tcx.fn_sig(did).instantiate_identity().skip_binder();
        for ty in signature.inputs_and_output {
            for arg in ty.walk() {
                if let Some(t) = arg.as_type()
                    && let Some(sig) = pointer_signature(tcx, t)
                {
                    self.boundary.insert(sig);
                }
            }
        }
    }

    pub(super) fn observe<'tcx>(&mut self, tcx: TyCtxt<'tcx>, e: &'tcx hir::Expr<'tcx>) {
        let source = match e.kind {
            hir::ExprKind::Cast(inner, _) => inner,
            hir::ExprKind::Path(_) => e,
            hir::ExprKind::Call(..)
            | hir::ExprKind::MethodCall(..)
            | hir::ExprKind::Unary(hir::UnOp::Deref, _) => {
                let types = tcx.typeck(tcx.hir_enclosing_body_owner(e.hir_id));
                if let hir::ExprKind::Call(func, _) = e.kind
                    && let Some(sig) = types
                        .expr_ty_opt(func)
                        .and_then(|ty| pointer_signature(tcx, ty))
                {
                    self.calls.insert(e.span, sig);
                }
                if let Some(ty) = types.expr_ty_opt(e)
                    && let Some(sig) = pointer_signature(tcx, option_arg(tcx, ty).unwrap_or(ty))
                    && !known_option_operation(tcx, types, e, ty)
                {
                    self.unknown.insert(sig);
                }
                return;
            }
            _ => return,
        };
        let types = tcx.typeck(tcx.hir_enclosing_body_owner(e.hir_id));
        let Some(ty) = types.expr_ty_adjusted_opt(e) else { return };
        let Some(sig) = pointer_signature(tcx, ty) else { return };
        let Some(source_ty) = types.expr_ty_opt(source) else { return };
        if let ty::FnDef(id, _) = source_ty.kind() {
            if let Some(local) = id.as_local()
                && matches!(tcx.hir_node_by_def_id(local), hir::Node::Item(item)
                    if matches!(item.kind, hir::ItemKind::Fn { .. }))
            {
                self.targets.entry(sig).or_default().insert(local);
            } else {
                self.unknown.insert(sig);
            }
        } else if source.hir_id != e.hir_id {
            self.unknown.insert(sig);
        }
    }

    fn known(&self, sig: &Signature) -> bool {
        !self.unknown.contains(sig)
            && (self.closed.contains(sig)
                || (!sig.requires_closed_group() && !self.boundary.contains(sig)))
    }

    pub(super) fn targets(&self, span: Span) -> Option<&FxHashSet<LocalDefId>> {
        let sig = self.calls.get(&span)?;
        self.targets.get(sig).filter(|_| self.known(sig))
    }

    pub(super) fn safe_signatures(
        &self,
        unsafe_fns: &FxHashSet<LocalDefId>,
    ) -> FxHashSet<Signature> {
        self.targets
            .iter()
            .filter(|(sig, targets)| self.known(sig) && targets.is_disjoint(unsafe_fns))
            .map(|(sig, _)| sig.clone())
            .collect()
    }
}
