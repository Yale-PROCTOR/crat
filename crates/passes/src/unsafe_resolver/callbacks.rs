//! Resolve indirect calls in a closed group of scalar C callbacks. Use
//! every local target with the same signature as a possible callee.
use rustc_abi::ExternAbi;
use rustc_hash::{FxHashMap, FxHashSet};
use rustc_hir::{self as hir, def::Res};
use rustc_middle::ty::{self, Ty, TyCtxt};
use rustc_span::{Span, Symbol, def_id::LocalDefId};

pub(super) type Signature = Vec<Symbol>;

pub(super) fn signature(tcx: TyCtxt<'_>, ty: &hir::Ty<'_>) -> Option<Signature> {
    let hir::TyKind::BareFn(bare) = ty.kind else { return None };
    if !bare.safety.is_unsafe()
        || !matches!(bare.abi, ExternAbi::C { unwind: false })
        || bare.decl.c_variadic
    {
        return None;
    }
    let hir::FnRetTy::Return(output) = bare.decl.output else { return None };
    bare.decl
        .inputs
        .iter()
        .chain([output])
        .map(|t| {
            let hir::TyKind::Path(hir::QPath::Resolved(_, path)) = t.kind else { return None };
            match path.res {
                Res::PrimTy(prim) => Some(prim.name()),
                Res::Def(hir::def::DefKind::TyAlias, id) => {
                    tcx.type_of(id).instantiate_identity().primitive_symbol()
                }
                _ => None,
            }
        })
        .collect()
}

fn pointer_signature<'tcx>(tcx: TyCtxt<'tcx>, ty: Ty<'tcx>) -> Option<Signature> {
    let ty::FnPtr(_, header) = ty.kind() else { return None };
    if !header.safety.is_unsafe()
        || !matches!(header.abi, ExternAbi::C { unwind: false })
        || header.c_variadic
    {
        return None;
    }
    ty.fn_sig(tcx)
        .skip_binder()
        .inputs_and_output
        .iter()
        .map(|t| t.primitive_symbol())
        .collect()
}

#[derive(Default)]
pub(super) struct Callbacks {
    targets: FxHashMap<Signature, FxHashSet<LocalDefId>>,
    unknown: FxHashSet<Signature>,
    calls: FxHashMap<Span, Signature>,
}

impl Callbacks {
    // A callback crossing a function boundary directly or via Option
    // may have a source outside the group of local casts.
    pub(super) fn exclude_signature(&mut self, tcx: TyCtxt<'_>, did: LocalDefId) {
        for ty in tcx
            .fn_sig(did)
            .instantiate_identity()
            .skip_binder()
            .inputs_and_output
        {
            for arg in ty.walk() {
                if let Some(t) = arg.as_type()
                    && let Some(sig) = pointer_signature(tcx, t)
                {
                    self.unknown.insert(sig);
                }
            }
        }
    }

    pub(super) fn observe<'tcx>(&mut self, tcx: TyCtxt<'tcx>, e: &'tcx hir::Expr<'tcx>) {
        let source = match e.kind {
            hir::ExprKind::Cast(inner, _) => inner,
            hir::ExprKind::Path(_) => e,
            hir::ExprKind::Call(func, _) => {
                let types = tcx.typeck(tcx.hir_enclosing_body_owner(e.hir_id));
                if let Some(sig) = types
                    .expr_ty_opt(func)
                    .and_then(|ty| pointer_signature(tcx, ty))
                {
                    self.calls.insert(e.span, sig);
                }
                if let Some(sig) = types
                    .expr_ty_opt(e)
                    .and_then(|ty| pointer_signature(tcx, ty))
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

    pub(super) fn targets(&self, span: Span) -> Option<&FxHashSet<LocalDefId>> {
        let sig = self.calls.get(&span)?;
        if self.unknown.contains(sig) {
            return None;
        }
        self.targets.get(sig)
    }

    pub(super) fn safe_signatures(
        self,
        unsafe_fns: &FxHashSet<LocalDefId>,
    ) -> FxHashSet<Signature> {
        self.targets
            .into_iter()
            .filter_map(|(sig, targets)| {
                (!self.unknown.contains(&sig) && targets.is_disjoint(unsafe_fns)).then_some(sig)
            })
            .collect()
    }
}
