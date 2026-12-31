//! A pointer-to-pointer can borrow the caller's owner of an array. Follow
//! direct calls in both directions so all users agree about the inner type.
use super::*;

#[derive(Default)]
pub(super) struct OutputArrays {
    pub(super) parameters: FxHashMap<HirId, PtrKind>,
    pub(super) locals: FxHashSet<HirId>,
}

#[derive(Default)]
struct Component {
    slots: FxHashSet<HirId>,
    locals: FxHashSet<HirId>,
    assignments: Vec<HirId>,
    views: Vec<(HirId, bool)>,
    forwarded: Vec<HirId>,
    reborrows: Vec<(HirId, Symbol)>,
    reallocs: FxHashSet<HirId>,
    allocated: bool,
    nullable: bool,
}

impl OutputArrays {
    pub(super) fn deref(&self, expr: &hir::Expr<'_>) -> Option<PtrKind> {
        self.parameters
            .get(&hir_direct_raw_deref_local_id(expr)?)
            .copied()
    }
}

impl<'tcx> TransformVisitor<'_, 'tcx> {
    pub(super) fn infer_output_arrays(
        &mut self,
        program: &RustProgram<'tcx>,
        exposed: &FxHashSet<String>,
    ) {
        let tcx = self.tcx;
        for &did in &program.functions {
            for param in tcx.hir_body_owned_by(did).params {
                let hir::PatKind::Binding(_, id, _, _) = param.pat.kind else { continue };
                let ty::RawPtr(inner, Mutability::Mut) = *tcx.typeck(did).node_type(id).kind()
                else {
                    continue;
                };
                let raw_fields = inner
                    .builtin_deref(true)
                    .and_then(hir_local_struct_did_from_ty)
                    .is_some_and(|did| !self.struct_has_field_rewrite_candidate(did));
                if !resized_arrays::array_pointer(tcx, inner, raw_fields)
                    || self.output_arrays.parameters.contains_key(&id)
                {
                    continue;
                }
                let Some(group) = self.array_component(id, inner, exposed) else { continue };
                if !group.allocated || group.locals.is_empty() {
                    continue;
                }
                // Null used only as initial storage or after free is just an
                // empty box. Keep a distinct None when the program tests it.
                let kind = if group.nullable {
                    PtrKind::OptBoxedSlice
                } else {
                    PtrKind::BoxedSlice
                };
                self.output_arrays
                    .parameters
                    .extend(group.slots.into_iter().map(|id| (id, kind)));
                self.resized_arrays
                    .assignments
                    .extend(group.assignments.into_iter().map(|id| (id, kind)));
                self.resized_arrays.reborrows.extend(group.reborrows);
                self.fresh_buffers
                    .allocations
                    .extend(group.forwarded.into_iter().map(|id| (id, kind)));
                for local in group.locals {
                    self.output_arrays.locals.insert(local);
                    self.raw_bridge_bindings.remove(&local);
                    self.set_ownership_binding(local, kind, DecisionReason::OwningArrayBoxedSlice);
                }
                for (local, write) in group.views {
                    self.raw_bridge_bindings.remove(&local);
                    self.set_ownership_binding(
                        local,
                        PtrKind::Slice(write),
                        if write {
                            DecisionReason::ArrayBorrowPromotedMut
                        } else {
                            DecisionReason::ArrayBorrowPromotedShared
                        },
                    );
                }
            }
        }
    }

    fn array_component(
        &self,
        seed: HirId,
        inner: ty::Ty<'tcx>,
        exposed: &FxHashSet<String>,
    ) -> Option<Component> {
        let tcx = self.tcx;
        let mut group = Component::default();
        let mut pending = vec![seed];
        while let Some(id) = pending.pop() {
            let slot = if tcx.typeck(id.owner).node_type(id) == inner {
                if !group.locals.insert(id) {
                    continue;
                }
                let hir::Node::LetStmt(stmt) = tcx.parent_hir_node(id) else { return None };
                let init = stmt.init?;
                if !hir_is_null_like_ptr_arg(tcx, init) && !resized_arrays::allocation(tcx, init) {
                    return None;
                }
                false
            } else {
                if !group.slots.insert(id) {
                    continue;
                }
                let (did, index) = param_index_for_binding(tcx, id)?;
                if tcx.typeck(did).node_type(id) != tcx.typeck(seed.owner).node_type(seed)
                    || !self.effective_ptr_kind(id)?.is_mut()
                {
                    return None;
                }
                for args in self.slot_callers(id, index, exposed)? {
                    let arg = &args[index];
                    if let Some((local, true)) = hir_addr_local(arg) {
                        pending.push(local);
                    } else {
                        pending.push(hir_unwrapped_local_id(arg)?);
                    }
                }
                true
            };
            // HIR walks the RHS of an assignment first. Visit the LHS first
            // to recognize a self-realloc before checking the pointer argument.
            let uses = path_uses(tcx, Res::Local(id));
            for (pos, &path) in uses.iter().enumerate().rev() {
                let parent = parent_expr(tcx, path)?;
                let (mut value, address) = match parent.kind {
                    hir::ExprKind::Unary(UnOp::Deref, _) if slot => (parent.hir_id, false),
                    hir::ExprKind::AddrOf(_, Mutability::Mut, _) if !slot => (parent.hir_id, true),
                    _ => (path, slot),
                };
                // A local copy of *slot can borrow the buffer until the next
                // access to its owner, just like the result of a getter.
                if slot
                    && !address
                    && let Some((write, Some(local))) = self.view_use(value, Some(id))
                {
                    group.views.push((local, write));
                    continue;
                }
                let mut use_expr = parent_expr(tcx, value)?;
                while matches!(use_expr.kind, hir::ExprKind::Cast(..)) {
                    value = use_expr.hir_id;
                    use_expr = parent_expr(tcx, value)?;
                }
                match use_expr.kind {
                    hir::ExprKind::MethodCall(method, _, _, _)
                        if method.ident.as_str() == "is_null" =>
                    {
                        group.nullable |= !address;
                    }
                    hir::ExprKind::Call(_, args) => {
                        let i = args.iter().position(|a| a.hir_id == value)?;
                        if address {
                            let did = hir_called_local_fn(tcx, use_expr)?;
                            pending.push(callee_input_param_binding(tcx, did, i)?);
                        } else if let Some(did) = hir_called_local_fn(tcx, use_expr) {
                            if !is_borrow_like_decision(
                                self.sig_decs
                                    .data
                                    .get(&did)?
                                    .input_decs
                                    .get(i)
                                    .copied()
                                    .flatten()?,
                            ) {
                                return None;
                            }
                        } else if !(group.reallocs.contains(&use_expr.hir_id)
                            || hir_call_matches_foreign_name(tcx, use_expr, "free")
                            || hir_is_borrow_only_foreign_buffer_arg(tcx, use_expr, i)
                            || (i == 0
                                && (resized_arrays::slice_borrow(tcx, use_expr).is_some()
                                    || hir_call_name(use_expr).is_some_and(|name| {
                                        matches!(name.as_str(), "fread" | "fwrite")
                                    }))))
                        {
                            return None;
                        }
                    }
                    _ if address => return None,
                    hir::ExprKind::Assign(lhs, rhs, _) if lhs.hir_id == value => {
                        if let Some(call) = resized_arrays::reallocation(tcx, lhs, rhs) {
                            group.reallocs.insert(call);
                            group.allocated |= slot;
                        } else if resized_arrays::array_allocation(tcx, rhs, &mut group.forwarded) {
                            group.allocated |= slot;
                        } else if !hir_is_null_like_ptr_arg(tcx, rhs) {
                            if !slot {
                                pending.push(hir_unwrapped_local_id(rhs)?);
                                continue;
                            }
                            if uses.len() != 1 {
                                return None;
                            }
                            self.publish_array(use_expr, rhs, inner, &mut group)?;
                        }
                        group.assignments.push(use_expr.hir_id);
                    }
                    hir::ExprKind::Assign(lhs, _, _) if !slot => {
                        // A last use inside a loop may run again before the
                        // owner is initialized on the next iteration.
                        if tcx.hir_parent_iter(path).any(|(_,node)| {
                            matches!(node, hir::Node::Expr(e) if matches!(e.kind,hir::ExprKind::Loop(..)) && !e.span.contains(tcx.hir_span(id)))
                        }) { return None; }
                        // Moving a buffer is fine when any remaining uses are
                        // confined to the other arm (e.g. a conditional free).
                        if let Some(later) = uses.get(pos + 1..).filter(|u| !u.is_empty())
                            && !tcx.hir_parent_iter(path).any(|(_, node)| {
                                let hir::Node::Expr(e) = node else { return false };
                                let hir::ExprKind::If(_, yes, Some(no)) = e.kind else {
                                    return false;
                                };
                                yes.span.contains(use_expr.span)
                                    && later.iter().all(|&id| no.span.contains(tcx.hir_span(id)))
                            })
                        {
                            return None;
                        }
                        pending.push(hir_unwrapped_local_id(lhs)?)
                    }
                    hir::ExprKind::Unary(UnOp::Deref, _) => {}
                    hir::ExprKind::MethodCall(method, _, _, _)
                        if matches!(method.ident.as_str(), "offset" | "add")
                            && matches!(
                                parent_expr(tcx, use_expr.hir_id)?.kind,
                                hir::ExprKind::Unary(UnOp::Deref, _)
                            ) => {}
                    _ => return None,
                }
            }
        }
        Some(group)
    }

    // Move a fresh array into an output slot that is written exactly once.
    // Later element accesses can use a reborrow under the same local name.
    // Require the store and declaration to share a block so that the store
    // dominates those accesses and cannot repeat without a new allocation.
    fn publish_array(
        &self,
        assignment: &hir::Expr<'tcx>,
        rhs: &hir::Expr<'tcx>,
        inner: ty::Ty<'tcx>,
        group: &mut Component,
    ) -> Option<()> {
        let tcx = self.tcx;
        let source = utils::hir::local_id(rhs)?;
        let hir::Node::LetStmt(local) = tcx.parent_hir_node(source) else { return None };
        let hir::Node::Stmt(stmt) = tcx.parent_hir_node(assignment.hir_id) else { return None };
        let paths = path_uses(tcx, Res::Local(source));
        if tcx.typeck(source.owner).node_type(source) != inner
            || tcx.hir_parent_id_iter(local.hir_id).nth(1)
                != tcx.hir_parent_id_iter(stmt.hir_id).next()
            || byte_slice_arrays::captured(tcx, source)
            || !resized_arrays::array_allocation(tcx, local.init?, &mut group.forwarded)
            || paths
                .iter()
                .any(|&p| p != rhs.hir_id && self.view_use(p, None).is_none())
        {
            return None;
        }
        group.allocated = true;
        group.locals.insert(source);
        if paths.last() != Some(&rhs.hir_id) {
            group.reborrows.push((stmt.hir_id, tcx.hir_name(source)));
        }
        Some(())
    }

    pub(super) fn array_output_ty(
        &self,
        did: LocalDefId,
        index: usize,
        lifetime: Option<Symbol>,
    ) -> Option<Ty> {
        if self.output_arrays.parameters.is_empty() {
            return None;
        }
        let id = callee_input_param_binding(self.tcx, did, index)?;
        let kind = self.output_arrays.parameters.get(&id)?;
        let ty = self.tcx.typeck(did).node_type(id);
        let elem = self.ty_name(ty.builtin_deref(true)?.builtin_deref(true)?);
        let inner = if *kind == PtrKind::OptBox {
            format!("Option<Box<{elem}>>")
        } else if kind.is_optional() {
            format!("Option<Box<[{elem}]>>")
        } else {
            format!("Box<[{elem}]>")
        };
        let lifetime = lifetime.map(|lt| format!("'{lt} ")).unwrap_or_default();
        Some(if self.effective_ptr_kind(id)?.is_optional() {
            utils::ty!("Option<&{lifetime}mut {inner}>")
        } else {
            utils::ty!("&{lifetime}mut {inner}")
        })
    }
}
