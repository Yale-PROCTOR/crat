//! Preserve the exact allocation extent and alignment. Follow each allocation
//! through its wrappers instead of replaying the size expression at a caller.
use hir::ExprKind as E;
use utils::hir::{foreign_c_symbol, forwarded_allocation, local_id};

use super::*;

#[derive(Default)]
pub(super) struct AlignedBuffers {
    pub(super) calls: FxHashSet<HirId>,
    pub(super) wrappers: FxHashSet<LocalDefId>,
    pub(super) locals: FxHashSet<HirId>,
    pub(super) releases: FxHashSet<LocalDefId>,
}

// Only elide a wrapper consisting of a single forwarding free.
fn just_free(tcx: TyCtxt<'_>, did: LocalDefId) -> bool {
    let body = tcx.hir_body_owned_by(did);
    let [ptr] = body.params else { return false };
    let E::Block(block, _) = body.value.kind else { return false };
    let Some(call) = last_fn_expr(tcx, did) else { return false };
    let E::Call(callee, [arg]) = call.kind else { return false };
    let ty::FnDef(def, _) = *tcx.typeck(did).expr_ty(callee).kind() else { return false };
    block.stmts.len() + usize::from(block.expr.is_some()) == 1
        && foreign_c_symbol(tcx, def).is_some_and(|s| s.as_str() == "free")
        && hir_unwrapped_local_id(arg) == Some(ptr.pat.hir_id)
}

impl<'tcx> TransformVisitor<'_, 'tcx> {
    pub(super) fn infer_aligned_buffers(&mut self, exposed: &FxHashSet<String>) {
        let tcx = self.tcx;
        if tcx.hir_root_module().item_ids.iter().any(|id| {
            tcx.opt_item_name(id.owner_id.to_def_id())
                .is_some_and(|n| n.as_str() == "__crat_aligned")
        }) {
            return;
        }
        for foreign in tcx.hir_crate_items(()).foreign_items() {
            let did = foreign.owner_id.to_def_id();
            if tcx.def_kind(did) != DefKind::Fn
                || foreign_c_symbol(tcx, did).is_none_or(|s| s.as_str() != "aligned_alloc")
                || tcx
                    .fn_sig(did)
                    .instantiate_identity()
                    .skip_binder()
                    .inputs()
                    != [tcx.types.usize, tcx.types.usize]
            {
                continue;
            }
            for path in path_uses(tcx, Res::Def(DefKind::Fn, did)) {
                let Some(call) = parent_expr(tcx, path) else { continue };
                if !matches!(call.kind, E::Call(func, [_, _]) if func.hir_id == path) {
                    continue;
                }
                let Some(plan) = self.aligned_owners(call, exposed) else { continue };
                // Only the owner type is special. Its Deref target is a slice,
                // so use ordinary boxed-slice lowering for all accesses.
                for &wrapper in &plan.wrappers {
                    self.sig_decs
                        .data
                        .get_mut(&wrapper)
                        .unwrap()
                        .set_output_dec(Some(PtrKind::OptBoxedSlice));
                    self.fresh_buffers.outputs.insert(wrapper);
                }
                for &id in &plan.locals {
                    self.set_ownership_binding(
                        id,
                        PtrKind::OptBoxedSlice,
                        DecisionReason::OwningArrayBoxedSlice,
                    );
                    self.raw_bridge_bindings.remove(&id);
                }
                self.aligned.calls.extend(plan.calls);
                self.aligned.wrappers.extend(plan.wrappers);
                self.aligned.locals.extend(plan.locals);
                self.free_like_wrappers.extend(&plan.releases);
                self.aligned.releases.extend(plan.releases);
            }
        }
    }

    // A generic wrapper must have the same return representation for every
    // caller. Reject the entire chain on mixed storage or an escaping use.
    fn aligned_owners(
        &self,
        root: &'tcx hir::Expr<'tcx>,
        exposed: &FxHashSet<String>,
    ) -> Option<AlignedBuffers> {
        let tcx = self.tcx;
        let mut plan = AlignedBuffers::default();
        let mut pending = vec![root];
        let mut consumers = FxHashSet::default();
        while let Some(call) = pending.pop() {
            if !plan.calls.insert(call.hir_id) {
                continue;
            }
            let owner = call.hir_id.owner.def_id;
            if tcx.def_kind(owner) != DefKind::Fn {
                return None;
            }
            if let Some((source, result)) = forwarded_allocation(tcx, owner)
                && source.hir_id == call.hir_id
            {
                let output = tcx
                    .fn_sig(owner)
                    .instantiate_identity()
                    .skip_binder()
                    .output();
                if self.sig_decs.data.get(&owner)?.signature_locked
                    || is_c_exposed_fn(tcx, owner, exposed)
                    || !(ty_is_raw_byte_pointer(output)
                        || matches!(output.kind(), ty::RawPtr(t, _) if matches!(t.kind(),ty::Param(_))))
                {
                    return None;
                }
                if call.hir_id != root.hir_id && tcx.typeck(owner).expr_ty(call) != output {
                    return None;
                }
                plan.wrappers.insert(owner);
                plan.locals.extend(result);
                for path in path_uses(tcx, Res::Def(DefKind::Fn, owner.to_def_id())) {
                    let parent = parent_expr(tcx, path)?;
                    if !matches!(parent.kind,E::Call(func, _) if func.hir_id == path) {
                        return None;
                    }
                    pending.push(parent);
                }
                continue;
            }
            let path = fresh_buffers::raw_argument(tcx, call.hir_id);
            let local = match tcx.parent_hir_node(path) {
                hir::Node::LetStmt(stmt) => stmt.pat.hir_id,
                hir::Node::Expr(hir::Expr {
                    kind: E::Assign(lhs, rhs, _),
                    ..
                }) if path == rhs.hir_id => local_id(lhs)?,
                _ => return None,
            };
            let ty = tcx.typeck(owner).node_type(local);
            if !ty_is_raw_byte_pointer(ty)
                || (call.hir_id != root.hir_id && tcx.typeck(owner).expr_ty(call) != ty)
            {
                return None;
            }
            consumers.insert(local);
        }
        if consumers.is_empty() {
            return None;
        }
        let source = |e: &hir::Expr<'_>| {
            hir_is_null_like_ptr_arg(tcx, e) || plan.calls.contains(&hir_unwrap_casts(e).hir_id)
        };
        for id in consumers {
            let hir::Node::LetStmt(stmt) = tcx.parent_hir_node(id) else { return None };
            if stmt.init.is_some_and(|expr| !source(expr)) || byte_slice_arrays::captured(tcx, id) {
                return None;
            }
            for path in path_uses(tcx, Res::Local(id)) {
                let parent = parent_expr(tcx, fresh_buffers::raw_argument(tcx, path))?;
                if let E::Assign(lhs, rhs, _) = parent.kind
                    && lhs.hir_id == path
                {
                    if !source(rhs) {
                        return None;
                    }
                } else if let Some(callee) = hir_called_local_fn(tcx, parent)
                    && just_free(tcx, callee)
                {
                    plan.releases.insert(callee);
                } else if !self.buffer_use(path, PtrKind::OptBoxedSlice) {
                    return None;
                }
            }
            plan.locals.insert(id);
        }
        Some(plan)
    }
}

pub(super) fn owner_ty(name: &str) -> Ty {
    utils::ty!("Option<crate::__crat_aligned::Buffer<{name}>>")
}

pub(super) fn output_ty(generics: &mut Generics, name: &str) -> Ty {
    for param in &mut generics.params {
        if param.ident.as_str() == name {
            param
                .bounds
                .extend(utils::ty_param!("T: ::core::default::Default").bounds);
        }
    }
    owner_ty(name)
}

pub(super) fn allocate(expr: &Expr, wrapper: bool) -> Expr {
    if wrapper {
        return expr.clone();
    }
    let ExprKind::Call(_, args) = &expr.kind else { unreachable!() };
    utils::expr!(
        "crate::__crat_aligned::allocate({}, {})",
        pprust::expr_to_string(&args[0]),
        pprust::expr_to_string(&args[1])
    )
}

pub(super) fn module() -> Item {
    utils::item!(
        "mod __crat_aligned {{ {} }}",
        include_str!("aligned/storage.rs")
    )
}

#[cfg(test)]
mod storage;

#[test]
fn aligned_byte_views_preserve_extent_and_report_layout_failures() {
    for align in [1, 2, 8, 4096, 65536] {
        for len in [0, 1, 17, 4095, 4097] {
            let mut bytes = storage::allocate::<i8>(align, len).unwrap();
            assert_eq!(bytes.len(), len);
            assert_eq!(bytes.as_ptr().align_offset(align), 0);
            bytes.fill(-1);
            assert!(bytes.iter().all(|&b| b == -1));
        }
    }
    for (align, len) in [(0, 8), (3, 8), (16, usize::MAX), (1, usize::MAX)] {
        assert!(storage::allocate::<u8>(align, len).is_none());
    }
}
