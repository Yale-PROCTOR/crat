//! Recover a single array owner across `p = realloc(p, bytes)`.
//! An allocation can move from a constructor local into a field before growth.

use super::*;

#[derive(Clone, Copy, Eq, PartialEq, Hash)]
enum Place {
    Local(HirId),
    Field(StructFieldSlot),
}

fn place(tcx: TyCtxt<'_>, e: &hir::Expr<'_>) -> Option<Place> {
    if let Some(slot) = hir_struct_field_slot(tcx, e) {
        Some(Place::Field(slot))
    } else {
        hir_unwrapped_local_id(e).map(Place::Local)
    }
}

// Fields are promoted for the whole type, but realloc must also read and
// write the same instance. Restrict the base to side-effect-free projections.
fn same_place(lhs: &hir::Expr<'_>, rhs: &hir::Expr<'_>) -> bool {
    let rhs = hir_unwrap_casts(rhs);
    match (lhs.kind, rhs.kind) {
        (hir::ExprKind::Field(a, x), hir::ExprKind::Field(b, y)) => {
            x.name == y.name && same_place(a, b)
        }
        (hir::ExprKind::Unary(hir::UnOp::Deref, a), hir::ExprKind::Unary(hir::UnOp::Deref, b)) => {
            same_place(a, b)
        }
        _ => hir_unwrapped_local_id(lhs).is_some_and(|id| hir_unwrapped_local_id(rhs) == Some(id)),
    }
}

#[derive(Default)]
struct Array<'tcx> {
    initializers: Vec<&'tcx hir::Expr<'tcx>>,
    uses: Vec<HirId>,
    resizes: Vec<(HirId, HirId)>,
}

struct Collector<'tcx> {
    tcx: TyCtxt<'tcx>,
    arrays: FxHashMap<Place, Array<'tcx>>,
}

fn array_pointer(ty: ty::Ty<'_>) -> bool {
    matches!(ty.kind(), ty::RawPtr(elem, Mutability::Mut) if elem.is_integral() || elem.is_floating_point())
}

impl<'tcx> Visitor<'tcx> for Collector<'tcx> {
    fn visit_stmt(&mut self, stmt: &'tcx hir::Stmt<'tcx>) {
        if let hir::StmtKind::Let(local) = stmt.kind
            && let hir::PatKind::Binding(_, id, _, _) = local.pat.kind
            && let Some(init) = local.init
            && array_pointer(self.tcx.typeck(id.owner).node_type(id))
        {
            self.arrays
                .entry(Place::Local(id))
                .or_default()
                .initializers
                .push(init);
        }
        intravisit::walk_stmt(self, stmt);
    }

    fn visit_expr(&mut self, expr: &'tcx hir::Expr<'tcx>) {
        let tcx = self.tcx;
        match expr.kind {
            hir::ExprKind::Assign(lhs, rhs, _)
                if array_pointer(tcx.typeck(lhs.hir_id.owner).expr_ty(lhs)) =>
            {
                if let Some(target) = place(tcx, lhs) {
                    let array = self.arrays.entry(target).or_default();
                    let call = hir_unwrap_casts(rhs);
                    if let hir::ExprKind::Call(_, [ptr, bytes]) = call.kind
                        && hir_call_matches_foreign_name(tcx, call, "realloc")
                        && same_place(lhs, ptr)
                        && !hir_is_null_like_ptr_arg(tcx, bytes)
                    {
                        array.resizes.push((expr.hir_id, call.hir_id));
                    } else {
                        array.initializers.push(rhs);
                    }
                }
            }
            hir::ExprKind::Struct(_, fields, _) => {
                let typeck = tcx.typeck(expr.hir_id.owner);
                if let Some(struct_did) = hir_local_struct_did_from_ty(typeck.expr_ty(expr)) {
                    for field in fields {
                        if array_pointer(typeck.expr_ty_adjusted(field.expr))
                            && let Some(field_index) =
                                hir_field_index_by_name(tcx, struct_did, field.ident.name)
                        {
                            let slot = StructFieldSlot {
                                struct_did,
                                field_index,
                            };
                            self.arrays
                                .entry(Place::Field(slot))
                                .or_default()
                                .initializers
                                .push(field.expr);
                        }
                    }
                }
            }
            hir::ExprKind::Path(..) | hir::ExprKind::Field(..) => {
                if array_pointer(tcx.typeck(expr.hir_id.owner).expr_ty(expr))
                    && let Some(target) = place(tcx, expr)
                {
                    self.arrays
                        .entry(target)
                        .or_default()
                        .uses
                        .push(expr.hir_id);
                }
            }
            _ => {}
        }
        intravisit::walk_expr(self, expr);
    }
}

#[derive(Default)]
pub(super) struct ResizedArrays {
    pub(super) fields: FxHashMap<StructFieldSlot, PtrKind>,
    pub(super) assignments: FxHashMap<HirId, PtrKind>,
}

fn allocation(tcx: TyCtxt<'_>, rhs: &hir::Expr<'_>) -> bool {
    hir_is_supported_boxed_slice_allocator_root(tcx, rhs) && hir_called_local_fn(tcx, rhs).is_none()
}

impl<'tcx> TransformVisitor<'_, 'tcx> {
    pub(super) fn infer_resized_arrays(&mut self) {
        let tcx = self.tcx;
        let mut collector = Collector {
            tcx,
            arrays: FxHashMap::default(),
        };
        for_each_hir_fn_body(tcx, |body, _| collector.visit_body(body));
        'owner: for (&owner, array) in &collector.arrays {
            if array.resizes.is_empty() || array.initializers.is_empty() {
                continue;
            }
            match owner {
                Place::Local(id) if !matches!(tcx.parent_hir_node(id), hir::Node::LetStmt(_)) => {
                    continue;
                }
                Place::Field(slot)
                    if self.c_exposed_abi_fields.contains(&slot)
                        || self.c_exposed_thin_abi_fields.contains(&slot)
                        || self.c_exposed_cursor_abi_fields.contains(&slot)
                        || tcx.generics_of(slot.struct_did).count() != 0 =>
                {
                    continue;
                }
                _ => {}
            }
            let mut sources = Vec::new();
            let mut kind = PtrKind::BoxedSlice;
            for &init in &array.initializers {
                if allocation(tcx, init) {
                    continue;
                }
                if hir_is_null_like_ptr_arg(tcx, init) {
                    kind = PtrKind::OptBoxedSlice;
                    continue;
                }
                if matches!(owner, Place::Field(_))
                    && let Some(source) = hir_unwrapped_local_id(init)
                    && tcx.typeck(source.owner).node_type(source)
                        == tcx.typeck(init.hir_id.owner).expr_ty(init)
                    && let Some(local) = collector.arrays.get(&Place::Local(source))
                    && let [root] = local.initializers.as_slice()
                    && allocation(tcx, root)
                    && let Some((&handoff, earlier)) = local.uses.split_last()
                    && handoff == init.hir_id
                    && earlier.iter().all(|&id| self.array_use(id, None))
                {
                    sources.push(source);
                } else {
                    continue 'owner;
                }
            }
            let mut views = Vec::new();
            for &id in &array.uses {
                if self.array_use(id, Some(array)) || self.borrowed_array_element(id) {
                    continue;
                }
                let Place::Field(slot) = owner else { continue 'owner };
                let Some(view) = self
                    .array_view(slot, id)
                    .filter(|_| kind == PtrKind::BoxedSlice)
                else {
                    continue 'owner;
                };
                views.push(view);
            }
            for view in views {
                self.install_view(view);
            }
            for id in sources {
                self.raw_bridge_bindings.remove(&id);
                self.set_ownership_binding(
                    id,
                    PtrKind::BoxedSlice,
                    DecisionReason::OwningArrayBoxedSlice,
                );
            }
            match owner {
                Place::Local(id) => {
                    self.raw_bridge_bindings.remove(&id);
                    self.set_ownership_binding(id, kind, DecisionReason::OwningArrayBoxedSlice);
                }
                Place::Field(slot) => {
                    self.resized_arrays.fields.insert(slot, kind);
                }
            }
            for &(id, _) in &array.resizes {
                self.resized_arrays.assignments.insert(id, kind);
            }
        }
    }

    // An allocation passed into a field must have only borrows before
    // the handoff. The owner itself may also be reassigned, resized or freed.
    fn array_use(&self, mut id: HirId, owner: Option<&Array<'tcx>>) -> bool {
        let tcx = self.tcx;
        while let Some(expr) = parent_expr(tcx, id) {
            match expr.kind {
                hir::ExprKind::Cast(..) => id = expr.hir_id,
                hir::ExprKind::MethodCall(method, _, _, _)
                    if matches!(method.ident.as_str(), "offset" | "add") =>
                {
                    id = expr.hir_id
                }
                hir::ExprKind::Assign(lhs, _, _) if owner.is_some() => {
                    return lhs.hir_id == id
                        || hir_unwrapped_local_id(lhs)
                            .and_then(|binding| self.effective_ptr_kind(binding))
                            .is_some_and(is_borrow_like_decision);
                }
                hir::ExprKind::Call(_, args) => {
                    let Some(i) = args.iter().position(|arg| arg.hir_id == id) else {
                        return false;
                    };
                    if let Some(callee) = hir_called_local_fn(tcx, expr) {
                        return self
                            .sig_decs
                            .data
                            .get(&callee)
                            .and_then(|sig| sig.input_decs.get(i).copied().flatten())
                            .is_some_and(is_borrow_like_decision);
                    }
                    if hir_call_matches_foreign_name(tcx, expr, "realloc") {
                        return owner.is_some_and(|a| {
                            a.resizes.iter().any(|&(_, call)| call == expr.hir_id)
                        });
                    }
                    return (owner.is_some() && hir_call_matches_foreign_name(tcx, expr, "free"))
                        || hir_is_borrow_only_foreign_buffer_arg(tcx, expr, i)
                        || hir_call_name(expr).is_some_and(|name| {
                            matches!(name.as_str(), "memcmp" | "strlen" | "printf")
                        })
                        || slice_borrow(tcx, expr).is_some();
                }
                _ => return self.borrow_only_use(id),
            }
        }
        false
    }

    pub(super) fn resize_rhs(
        &self,
        assignment: &'tcx hir::Expr<'tcx>,
        lhs: &Expr,
        rhs: &Expr,
    ) -> Option<Expr> {
        let kind = self.resized_arrays.assignments.get(&assignment.hir_id)?;
        let hir::ExprKind::Assign(place, _, _) = assignment.kind else { return None };
        let ty::RawPtr(elem, _) = self.tcx.typeck(place.hir_id.owner).expr_ty(place).kind() else {
            return None;
        };
        let ExprKind::Call(_, args) = &unwrap_cast_and_paren(rhs).kind else { return None };
        let bytes = pprust::expr_to_string(&args[1]);
        let dst = pprust::expr_to_string(lhs);
        let len = format!(
            "({bytes}) / ::std::mem::size_of::<{}>()",
            self.ty_name(*elem)
        );
        let default = pprust::expr_to_string(&self.default_value_expr(*elem));
        let (take, result) = if kind.is_optional() {
            (
                format!("({dst}).take().unwrap_or_default()"),
                "Some(__crat_data.into_boxed_slice())",
            )
        } else {
            (
                format!("::std::mem::take(&mut {dst})"),
                "__crat_data.into_boxed_slice()",
            )
        };
        Some(utils::expr!(
            "{{ let __crat_count = {len}; let mut __crat_data = {take}.into_vec(); __crat_data.resize(__crat_count, {default}); {result} }}"
        ))
    }

    pub(super) fn frees_resized_field(&self, did: LocalDefId) -> bool {
        if self.resized_arrays.fields.is_empty() {
            return false;
        }
        let tcx = self.tcx;
        let Some(param) = callee_input_param_binding(tcx, did, 0) else { return false };
        let hir::ExprKind::Block(block, _) = tcx.hir_body_owned_by(did).value.kind else {
            return false;
        };
        block.stmts.iter().any(|stmt| {
            let hir::StmtKind::Semi(expr) = stmt.kind else { return false };
            let hir::ExprKind::Call(_, [arg]) = expr.kind else { return false };
            hir_call_matches_foreign_name(tcx, expr, "free")
                && hir_projection_root_local_id(arg) == Some(param)
                && hir_struct_field_slot(tcx, hir_unwrap_casts(arg))
                    .is_some_and(|slot| self.resized_arrays.fields.contains_key(&slot))
        })
    }

    pub(super) fn mutable_array_borrow(&self, field: &'tcx hir::Expr<'tcx>) -> bool {
        if self.resized_arrays.fields.is_empty()
            || !hir_struct_field_slot(self.tcx, field)
                .is_some_and(|slot| self.resized_arrays.fields.contains_key(&slot))
        {
            return false;
        }
        let mut arg = field;
        while let Some(parent) = parent_expr(self.tcx, arg.hir_id) {
            match parent.kind {
                hir::ExprKind::Cast(..) | hir::ExprKind::MethodCall(..) => arg = parent,
                hir::ExprKind::Call(..) => {
                    return matches!(
                        self.tcx
                            .typeck(arg.hir_id.owner)
                            .expr_ty_adjusted(arg)
                            .kind(),
                        ty::RawPtr(_, Mutability::Mut)
                    );
                }
                _ => return false,
            }
        }
        // A local element reference must also reborrow the enclosing
        // object mutably, e.g. through Option<&mut T>::as_deref_mut.
        let hir::Node::LetStmt(stmt) = self.tcx.parent_hir_node(arg.hir_id) else { return false };
        let hir::PatKind::Binding(_, id, _, _) = stmt.pat.kind else { return false };
        matches!(
            self.effective_ptr_kind(id),
            Some(PtrKind::Ref(true) | PtrKind::OptRef(true))
        )
    }

    pub(super) fn boxed_slice_view(
        &self,
        expr: &'tcx hir::Expr<'tcx>,
        args: &[P<Expr>],
    ) -> Option<Expr> {
        if self.resized_arrays.fields.is_empty() {
            return None;
        }
        let hir::ExprKind::Call(_, [ptr, _]) = expr.kind else { return None };
        let slot = hir_struct_field_slot(self.tcx, ptr)?;
        if self.resized_arrays.fields.get(&slot) != Some(&PtrKind::BoxedSlice) {
            return None;
        }
        let borrow = slice_borrow(self.tcx, expr)?;
        let base = pprust::expr_to_string(&args[0]);
        let len = pprust::expr_to_string(&args[1]);
        Some(utils::expr!("{borrow}({base})[..{len}]"))
    }
}

fn slice_borrow(tcx: TyCtxt<'_>, call: &hir::Expr<'_>) -> Option<&'static str> {
    let hir::ExprKind::Call(func, [_, _]) = call.kind else { return None };
    let typeck = tcx.typeck(func.hir_id.owner);
    let ty::FnDef(did, _) = typeck.expr_ty(func).kind() else { return None };
    if tcx.crate_name(did.krate).as_str() != "core" || !typeck.expr_ty(call).is_ref() {
        return None;
    }
    match tcx.item_name(*did).as_str() {
        "from_raw_parts" => Some("&"),
        "from_raw_parts_mut" => Some("&mut "),
        _ => None,
    }
}
