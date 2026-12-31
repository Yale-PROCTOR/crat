//! Recover a single array owner across fields, cleanup and `p = realloc(p, bytes)`.
//! An allocation can move from a constructor local into a field before growth.

use super::{super::growth, *};
mod argument;
mod borrowed_strings;
mod element_strings;
mod record_rows;
mod result_buffers;

#[derive(Clone, Copy, Eq, PartialEq, Hash)]
enum Place {
    Local(HirId),
    Field(StructFieldSlot),
}

// An empty boxed table can stand in for NULL only if the reallocator
// cannot distinguish the first growth by inspecting the pointer. Wrappers
// with a capacity out parameter can have a separate initialization policy.
fn grows_from_empty(tcx: TyCtxt<'_>, array: &Array<'_>) -> bool {
    !array.resizes.is_empty()
        && array.resizes.iter().all(|&(_, call)| {
            let hir::ExprKind::Call(_, [_, count, ..]) = tcx.hir_expect_expr(call).kind else {
                return false;
            };
            tcx.typeck(call.owner).expr_ty_adjusted(count).is_integral()
        })
}

fn row_element(ty: ty::Ty<'_>) -> Option<ty::Ty<'_>> {
    let ty::RawPtr(row, Mutability::Mut) = ty.kind() else { return None };
    let ty::RawPtr(elem, Mutability::Mut) = row.kind() else { return None };
    (elem.is_numeric() || hir_local_struct_did_from_ty(*elem).is_some()).then_some(*elem)
}

fn counted_callback_suffix(tcx: TyCtxt<'_>, id: HirId) -> bool {
    let Some(view) = parent_expr(tcx, id) else { return false };
    let Some(call) = parent_expr(tcx, view.hir_id) else { return false };
    let hir::ExprKind::Call(callee, args) = call.kind else { return false };
    tcx.typeck(id.owner).expr_ty(callee).is_fn_ptr()
        && args.windows(2).any(|pair| {
            pair[1].hir_id == view.hir_id && callbacks::paired_fields(tcx, &pair[0], view).is_some()
        })
}

// The holder of a duplicated string may only expose read access to its bytes.
fn storage_field<'tcx>(tcx: TyCtxt<'tcx>, ty: ty::Ty<'tcx>) -> bool {
    storage_pointer(tcx, ty)
        || row_element(ty).is_some_and(|item| item.is_adt())
        || matches!(ty.kind(), ty::RawPtr(t, Mutability::Not) if *t == tcx.types.i8)
}

fn place(tcx: TyCtxt<'_>, e: &hir::Expr<'_>) -> Option<Place> {
    let ty = tcx.typeck(e.hir_id.owner).expr_ty(e);
    if matches!(e.kind, hir::ExprKind::Field(..)) && storage_field(tcx, ty) {
        return hir_struct_field_slot(tcx, e).map(Place::Field);
    }
    if !storage_pointer(tcx, ty) {
        row_element(ty)?;
    }
    hir_unwrapped_local_id(e).map(Place::Local)
}

// Fields are promoted for the whole type, but realloc must also read and
// write the same instance. Restrict the base to side-effect-free projections.
pub(super) fn same_place(lhs: &hir::Expr<'_>, rhs: &hir::Expr<'_>) -> bool {
    let rhs = hir_unwrap_casts(rhs);
    match (lhs.kind, rhs.kind) {
        (hir::ExprKind::Field(a, x), hir::ExprKind::Field(b, y)) => {
            x.name == y.name && same_place(a, b)
        }
        (hir::ExprKind::Unary(hir::UnOp::Deref, a), hir::ExprKind::Unary(hir::UnOp::Deref, b)) => {
            same_place(a, b)
        }
        (hir::ExprKind::MethodCall(m, x, [i], _), hir::ExprKind::MethodCall(n, y, [j], _)) => {
            m.ident.name == n.ident.name
                && matches!(m.ident.as_str(), "offset" | "add")
                && same_place(x, y)
                && same_place(i, j)
        }
        _ => hir_unwrapped_local_id(lhs).is_some_and(|id| hir_unwrapped_local_id(rhs) == Some(id)),
    }
}

// While a saved borrow is live, uses of sibling fields are disjoint.
// A use of the array or of the entire owner needs a separate proof.
pub(super) fn uninterrupted_borrow(
    tcx: TyCtxt<'_>,
    array: &hir::Expr<'_>,
    end: rustc_span::BytePos,
    origins: &[HirId],
) -> bool {
    let Some(owner) = hir_projection_root_local_id(array) else { return false };
    let field = hir_top_level_field_projection_use(array);
    !byte_slice_arrays::captured(tcx, owner)
        && path_uses(tcx, Res::Local(owner)).into_iter().all(|id| {
            if !(array.span.hi()..end).contains(&tcx.hir_span(id).lo()) {
                return true;
            }
            let Some((_, name)) = field else { return false };
            let Some(mut access) = parent_expr(tcx, id) else { return false };
            if let hir::ExprKind::Unary(UnOp::Deref, _) = access.kind {
                let Some(next) = parent_expr(tcx, access.hir_id) else { return false };
                access = next;
            }
            origins.contains(&access.hir_id)
                || matches!(access.kind, hir::ExprKind::Field(_, ident) if name != ident.name)
        })
}

#[derive(Default)]
struct Array<'tcx> {
    initializers: Vec<&'tcx hir::Expr<'tcx>>,
    uses: Vec<HirId>,
    resizes: Vec<(HirId, HirId)>,
    releases: Vec<HirId>,
}

pub(super) struct Collector<'tcx> {
    tcx: TyCtxt<'tcx>,
    arrays: FxHashMap<Place, Array<'tcx>>,
    copies: FxHashMap<LocalDefId, Vec<HirId>>,
}

fn plain_numeric(mut ty: ty::Ty<'_>) -> bool {
    while let ty::Array(elem, _) = ty.kind() {
        ty = *elem;
    }
    ty.is_numeric() || ty.is_bool()
}

pub(super) fn array_pointer<'tcx>(tcx: TyCtxt<'tcx>, ty: ty::Ty<'tcx>, raw_fields: bool) -> bool {
    let ty::RawPtr(elem, Mutability::Mut) = *ty.kind() else { return false };
    if elem.is_numeric() {
        return true;
    }
    // Growth initializes new records and moves old ones without dropping any
    // fields. Limit it to concrete, copyable records of plain scalars.
    let ty::Adt(adt, args) = elem.kind() else { return false };
    adt.did().is_local()
        && adt.is_struct()
        && args.is_empty()
        && adt.repr().pack.is_none()
        && !adt.non_enum_variant().fields.is_empty()
        && adt.all_fields().all(|field| {
            let ty = field.ty(tcx, args);
            plain_numeric(ty) || (raw_fields && ty.is_raw_ptr())
        })
        && tcx.type_is_copy_modulo_regions(ty::TypingEnv::fully_monomorphized(), elem)
}

// A fresh slot has no active payload to preserve. An enum produced by
// tagged union recovery can use a scalar variant until the first store.
pub(super) fn scalar_variant<'tcx>(
    tcx: TyCtxt<'tcx>,
    adt: ty::AdtDef<'tcx>,
    args: ty::GenericArgsRef<'tcx>,
) -> Option<Symbol> {
    adt.variants().iter().find_map(|variant| {
        let [field] = variant.fields.raw.as_slice() else { return None };
        (variant.ctor.is_some() && field.ty(tcx, args).is_numeric()).then_some(variant.name)
    })
}

// A pool can also contain plain data records with nested records, numeric
// payloads or raw pointer fields. Borrowed references and owning fields
// cannot be duplicated this way.
fn storage_pointer<'tcx>(tcx: TyCtxt<'tcx>, ty: ty::Ty<'tcx>) -> bool {
    fn plain<'tcx>(tcx: TyCtxt<'tcx>, ty: ty::Ty<'tcx>) -> bool {
        if plain_numeric(ty) || ty.is_raw_ptr() {
            return true;
        }
        let ty::Adt(adt, args) = ty.kind() else { return false };
        adt.did().is_local()
            && args.is_empty()
            && (!adt.is_enum() || scalar_variant(tcx, *adt, args).is_some())
            && adt.repr().pack.is_none()
            && tcx.type_is_copy_modulo_regions(ty::TypingEnv::fully_monomorphized(), ty)
            && adt.all_fields().all(|f| plain(tcx, f.ty(tcx, args)))
    }
    let ty::RawPtr(elem, Mutability::Mut) = *ty.kind() else { return false };
    elem.is_numeric() || (hir_local_struct_did_from_ty(elem).is_some() && plain(tcx, elem))
}

impl<'tcx> Visitor<'tcx> for Collector<'tcx> {
    fn visit_stmt(&mut self, stmt: &'tcx hir::Stmt<'tcx>) {
        if let hir::StmtKind::Let(local) = stmt.kind
            && let hir::PatKind::Binding(_, id, _, _) = local.pat.kind
            && let Some(init) = local.init
            && let ty = self.tcx.typeck(id.owner).node_type(id)
            && (storage_pointer(self.tcx, ty) || row_element(ty).is_some())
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
            hir::ExprKind::Unary(hir::UnOp::Deref, ptr) => {
                if hir_expr_ty_is_raw_ptr(tcx, ptr)
                    && let Some(did) =
                        hir_local_struct_did_from_ty(tcx.typeck(expr.hir_id.owner).expr_ty(expr))
                    && !matches!(
                        parent_expr(tcx, expr.hir_id).map(|e| e.kind),
                        Some(hir::ExprKind::Field(..) | hir::ExprKind::AddrOf(..))
                    )
                    && !matches!(parent_expr(tcx, expr.hir_id).map(|e| e.kind),
                        Some(hir::ExprKind::Assign(lhs, _, _)) if lhs.hir_id == expr.hir_id)
                {
                    self.copies.entry(did).or_default().push(expr.hir_id);
                }
            }
            hir::ExprKind::Assign(lhs, rhs, _) => {
                if let Some(target) = place(tcx, lhs) {
                    let array = self.arrays.entry(target).or_default();
                    if let Some(call) = reallocation(tcx, lhs, rhs) {
                        array.resizes.push((expr.hir_id, call));
                    } else {
                        array.initializers.push(rhs);
                    }
                }
            }
            hir::ExprKind::Call(_, [arg]) if hir_call_matches_foreign_name(tcx, expr, "free") => {
                let field = hir_unwrap_casts(arg);
                if let Some(place) = place(tcx, field)
                    && let Some(receiver) = hir_projection_root_local_id(field).or_else(|| {
                        let hir::ExprKind::Field(row, _) = field.kind else { return None };
                        hir_projection_root_local_id(element_strings::element_array(row)?)
                    })
                {
                    self.arrays
                        .entry(place)
                        .or_default()
                        .releases
                        .push(receiver);
                }
            }
            hir::ExprKind::Struct(_, fields, _) => {
                let typeck = tcx.typeck(expr.hir_id.owner);
                if let Some(struct_did) = hir_local_struct_did_from_ty(typeck.expr_ty(expr)) {
                    for field in fields {
                        if storage_field(tcx, typeck.expr_ty_adjusted(field.expr))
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
                if let Some(target) = place(tcx, expr) {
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
    pub(super) prefixes: FxHashMap<HirId, Symbol>,
    pub(super) fields: FxHashMap<StructFieldSlot, PtrKind>,
    pub(super) shared_strings: FxHashMap<StructFieldSlot, StructFieldSlot>,
    pub(super) borrowed_addresses: FxHashSet<HirId>,
    duplicates: FxHashMap<HirId, element_strings::Duplicate>,
    copied_strings: FxHashSet<HirId>,
    pub(super) record_reads: FxHashMap<HirId, HirId>,
    delayed_views: FxHashSet<HirId>,
    result_statements: FxHashMap<HirId, result_buffers::ResultStatement>,
    split_getters: Vec<result_buffers::SplitGetter>,
    pub(super) refreshed_results: FxHashMap<HirId, Expr>,
    pub(super) record_moves: FxHashSet<HirId>,
    pub(super) copied_records: FxHashSet<LocalDefId>,
    pub(super) diverging: FxHashSet<LocalDefId>,
    pub(super) shared_owners: FxHashSet<StructFieldSlot>,
    pub(super) tables: FxHashMap<HirId, String>,
    pub(super) rows: FxHashMap<HirId, PtrKind>,
    slot_stores: FxHashSet<HirId>,
    compactions: FxHashSet<HirId>,
    pub(super) assignments: FxHashMap<HirId, PtrKind>,
    pub(super) layouts: FxHashMap<HirId, Vec<StructFieldSlot>>,
    pub(super) growth_helpers: RefCell<FxHashSet<LocalDefId>>,
    pub(super) temporary_growth: FxHashSet<HirId>,
    pub(super) reborrows: FxHashMap<HirId, Symbol>,
}

pub(super) fn allocation(tcx: TyCtxt<'_>, rhs: &hir::Expr<'_>) -> bool {
    hir_is_supported_boxed_slice_allocator_root(tcx, rhs) && hir_called_local_fn(tcx, rhs).is_none()
}

pub(super) fn first_growth(tcx: TyCtxt<'_>, call: &hir::Expr<'_>) -> Option<growth::Resize> {
    let hir::ExprKind::Call(_, [p, ..]) = call.kind else { return None };
    if !hir_is_null_like_ptr_arg(tcx, p) {
        return None;
    }
    growth::checked_growth(tcx, call)
}

pub(super) fn array_allocation(
    tcx: TyCtxt<'_>,
    rhs: &hir::Expr<'_>,
    forwarded: &mut Vec<HirId>,
) -> bool {
    let call = hir_unwrap_casts(rhs);
    if growth::checked_allocation(tcx, call).is_some() || first_growth(tcx, call).is_some() {
        forwarded.push(call.hir_id);
        return true;
    }
    allocation(tcx, rhs)
}

// C2Rust's append idiom casts the result of the entire conditional.
pub(super) fn reallocation(
    tcx: TyCtxt<'_>,
    lhs: &hir::Expr<'_>,
    rhs: &hir::Expr<'_>,
) -> Option<HirId> {
    let call = hir_unwrap_casts(rhs);
    let call = if let hir::ExprKind::If(_, yes, Some(no)) = call.kind {
        let hir::ExprKind::Block(yes, _) = yes.kind else { return None };
        let hir::ExprKind::Block(no, _) = no.kind else { return None };
        if !yes.stmts.is_empty() || !no.stmts.is_empty() {
            return None;
        }
        let (yes, no) = (yes.expr?, no.expr?);
        if allocation(tcx, yes) {
            hir_unwrap_casts(no)
        } else if allocation(tcx, no) {
            hir_unwrap_casts(yes)
        } else {
            return None;
        }
    } else {
        call
    };
    if let hir::ExprKind::Call(_, [ptr, ..]) = call.kind
        && same_place(lhs, ptr)
        && growth::checked_growth(tcx, call).is_some()
    {
        return Some(call.hir_id);
    }
    if let hir::ExprKind::Call(_, [ptr, _, size]) = call.kind
        && hir_call_matches_foreign_name(tcx, call, "reallocarray")
        && same_place(lhs, ptr)
    {
        let typeck = tcx.typeck(lhs.hir_id.owner);
        let ty::RawPtr(elem, _) = typeck.expr_ty(lhs).kind() else { return None };
        return growth::element_width(tcx, size, *elem).then_some(call.hir_id);
    }
    let hir::ExprKind::Call(_, [ptr, bytes]) = call.kind else { return None };
    (hir_call_matches_foreign_name(tcx, call, "realloc")
        && same_place(lhs, ptr)
        && !hir_is_null_like_ptr_arg(tcx, bytes))
    .then_some(call.hir_id)
}

impl<'tcx> TransformVisitor<'_, 'tcx> {
    pub(super) fn infer_resized_arrays(
        &mut self,
        program: &RustProgram<'tcx>,
        exposed: &FxHashSet<String>,
        raw_field_moves: &FxHashSet<StructFieldSlot>,
    ) -> Collector<'tcx> {
        let tcx = self.tcx;
        let mut collector = Collector {
            tcx,
            arrays: FxHashMap::default(),
            copies: FxHashMap::default(),
        };
        for_each_hir_fn_body(tcx, |body, _| collector.visit_body(body));
        self.infer_record_strings(&collector);
        for (&place, array) in &collector.arrays {
            if let Place::Local(id) = place
                && row_element(tcx.typeck(id.owner).node_type(id)).is_none()
                && let Some(PtrKind::Raw(write)) = self.effective_ptr_kind(id)
                && let Some((comparisons, pending)) = self.local_array_cursor(id, array, write)
            {
                if let Some(owner) = pending {
                    self.fresh_buffers.cursors.insert(owner, id);
                    continue;
                }
                self.resized_arrays.borrowed_addresses.extend(comparisons);
                self.set_ownership_binding(
                    id,
                    PtrKind::SliceCursor(write),
                    DecisionReason::ArrayNeedsCursor,
                );
            }
        }
        self.infer_record_rows(&collector);
        'owner: for (&owner, array) in &collector.arrays {
            let Some(init) = array.initializers.first() else { continue };
            // Const string fields are collected for the duplication check below.
            if matches!(
                tcx.typeck(init.hir_id.owner).expr_ty_adjusted(init).kind(),
                ty::RawPtr(_, Mutability::Not)
            ) {
                continue;
            }
            // A nullable placeholder alone is not an owner. A non-growing
            // field must have matching cleanup before it can own an array.
            let mut copies = &[][..];
            if array.resizes.is_empty() {
                if array
                    .initializers
                    .iter()
                    .all(|e| hir_is_null_like_ptr_arg(tcx, e))
                {
                    continue;
                }
                match owner {
                    Place::Field(slot)
                        if !array.releases.is_empty() && self.field_is_array_like(slot) => {}
                    Place::Local(id) if self.local_record_array(id, array) => {}
                    _ => continue,
                }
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
            if let Place::Local(id) = owner
                && let Some(elem) = row_element(tcx.typeck(id.owner).node_type(id))
            {
                if elem.is_numeric() {
                    self.infer_row_ownership(id, array, elem);
                }
                continue;
            }
            let mut sources = Vec::new();
            let mut kind = PtrKind::BoxedSlice;
            let mut growth = Vec::new();
            let mut reborrows = Vec::new();
            let mut forwarded = Vec::new();
            for &init in &array.initializers {
                if array_allocation(tcx, init, &mut forwarded) {
                    continue;
                }
                if hir_is_null_like_ptr_arg(tcx, init) {
                    kind = PtrKind::OptBoxedSlice;
                    continue;
                }
                if let Some(source) = hir_unwrapped_local_id(init)
                    && tcx.typeck(source.owner).node_type(source)
                        == tcx.typeck(init.hir_id.owner).expr_ty(init)
                    && let Some(local) = collector.arrays.get(&Place::Local(source))
                    && let Some(position) = local.uses.iter().position(|&id| id == init.hir_id)
                {
                    if let Place::Local(dst) = owner
                        && record_rows::replaces_array(tcx, dst, init).is_none()
                    {
                        continue 'owner;
                    }
                    let earlier = &local.uses[..position];
                    let later = &local.uses[position + 1..];
                    if let [root] = local.initializers.as_slice()
                        && array_allocation(tcx, root, &mut forwarded)
                        && later.is_empty()
                        && earlier.iter().all(|&id| self.array_use(id, None))
                    {
                        sources.push((source, PtrKind::BoxedSlice));
                    } else if matches!(owner, Place::Field(_))
                        && let Some(call) = self.growth_via_temporary(init, local, earlier)
                    {
                        if !later.is_empty() {
                            let Some(stmt) = self.field_reborrow(init, later) else {
                                continue 'owner;
                            };
                            reborrows.push((stmt, tcx.hir_name(source)));
                        }
                        kind = PtrKind::OptBoxedSlice;
                        sources.push((source, kind));
                        growth.push(call);
                    } else {
                        continue 'owner;
                    }
                } else {
                    continue 'owner;
                }
            }
            if let Place::Field(slot) = owner
                && self
                    .analysis
                    .struct_copy_result
                    .must_preserve_copy(slot.struct_did)
            {
                let derefs = collector
                    .copies
                    .get(&slot.struct_did)
                    .map(Vec::as_slice)
                    .unwrap_or_default();
                if derefs.is_empty() {
                    if (growth.is_empty() && array.resizes.is_empty())
                        || !self.moves_record_values(slot.struct_did, None)
                    {
                        continue;
                    }
                } else if !derefs
                    .iter()
                    .all(|&id| self.overwrites_layout_field(id, slot))
                {
                    continue;
                }
                copies = derefs;
            }
            // A record pointer table can own the allocation without owning
            // the entries. A checked writeback through a temporary establishes
            // that only the outer array is being resized.
            let raw_table = matches!(owner, Place::Field(_))
                && row_element(tcx.typeck(init.hir_id.owner).expr_ty_adjusted(init)).is_some();
            if raw_table && (growth.is_empty() || !array.resizes.is_empty()) {
                continue;
            }
            let mut views = Vec::new();
            let mut lookups = FxHashMap::default();
            let mut suffixes = Vec::new();
            let mut returns = Vec::new();
            for &id in &array.uses {
                if let Place::Field(slot) = owner
                    && let Some(param) = array_views::lookup_receiver(tcx, id)
                {
                    if let std::collections::hash_map::Entry::Vacant(entry) = lookups.entry(param) {
                        let Some(view) = self.shared_element_view(param, slot, exposed) else {
                            self.resized_arrays.copied_records.insert(slot.struct_did);
                            continue 'owner;
                        };
                        entry.insert(view);
                    }
                    continue;
                }
                if self.array_use(id, Some(array))
                    || (raw_table && counted_callback_suffix(tcx, id))
                    || self.borrowed_array_use(id)
                    || (!growth.is_empty()
                        && tcx
                            .hir_parent_iter(id)
                            .take(2)
                            .any(|(p, _)| growth.contains(&p)))
                {
                    continue;
                }
                let Place::Field(slot) = owner else { continue 'owner };
                if let Some(view) = self.cleanup_slice(id) {
                    suffixes.push((view, PtrKind::Slice(true)));
                    continue;
                }
                if self.shared_array_address(id).is_some() {
                    continue;
                }
                if let Some((cursor, limit)) = self.shared_array_walk(id) {
                    if let Some(limit) = limit {
                        suffixes.push((cursor, PtrKind::SliceCursor(false)));
                        suffixes.push((limit, PtrKind::Slice(false)));
                    } else {
                        suffixes.push((cursor, PtrKind::Slice(false)));
                    }
                    continue;
                }
                if let Some((binding, kind)) = self.array_suffix(id, &array.uses) {
                    suffixes.push((binding, kind));
                    continue;
                }
                if self.raw_read_cursor(id).is_some() {
                    self.resized_arrays.borrowed_addresses.insert(id);
                    continue;
                }
                if let Some(field) = sole_return_value(tcx, id.owner.def_id)
                    .and_then(|value| self.returned_array_field(value))
                    && field.hir_id == id
                    && let Some(receiver) = hir_projection_root_local_id(field)
                {
                    returns.push(receiver);
                    continue;
                }
                // A conditional getter projects the field from both branches.
                if views
                    .iter()
                    .any(|v: &array_views::View| v.method == id.owner.def_id)
                {
                    continue;
                }
                let Some(view) = self.array_view(slot, id, kind, exposed) else {
                    continue 'owner;
                };
                views.push(view);
            }
            for view in views {
                self.install_view(view);
            }
            for lookup in lookups.values() {
                self.install_returned_view(lookup, PtrKind::OptRef(false));
            }
            self.resized_arrays.temporary_growth.extend(growth);
            self.resized_arrays.reborrows.extend(reborrows);
            self.fresh_buffers
                .allocations
                .extend(forwarded.into_iter().map(|id| (id, PtrKind::BoxedSlice)));
            for (id, source_kind) in sources {
                self.raw_bridge_bindings.remove(&id);
                self.set_ownership_binding(id, source_kind, DecisionReason::OwningArrayBoxedSlice);
            }
            match owner {
                Place::Local(id) => {
                    self.raw_bridge_bindings.remove(&id);
                    self.set_ownership_binding(id, kind, DecisionReason::OwningArrayBoxedSlice);
                }
                Place::Field(slot) => {
                    self.resized_arrays.fields.insert(slot, kind);
                    for &id in copies {
                        self.resized_arrays
                            .layouts
                            .entry(id)
                            .or_default()
                            .push(slot);
                    }
                    for (id, kind) in suffixes {
                        self.set_ownership_binding(
                            id,
                            kind,
                            DecisionReason::ReturnBorrowLifetimePlan,
                        );
                    }
                    for id in returns {
                        self.borrow_array_receiver(id);
                    }
                    for &id in &array.releases {
                        self.mutable_cleanup_receiver(id);
                    }
                }
            }
            for &(id, _) in &array.resizes {
                self.resized_arrays.assignments.insert(id, kind);
            }
        }
        for (&place, array) in &collector.arrays {
            if let Place::Field(slot) = place {
                self.infer_shared_owner(slot, array, exposed, raw_field_moves.contains(&slot));
            }
        }

        for &did in &program.functions {
            if !is_c_exposed_fn(tcx, did, exposed) {
                self.infer_indexed_borrow(did);
            }
        }
        // A record of owned strings must itself have initialized storage.
        // Resolve allocations through output parameters before its fields.
        self.infer_output_arrays(program, exposed);
        for (&place, array) in &collector.arrays {
            if let Place::Field(slot) = place {
                self.infer_element_string(&collector, slot, array);
            }
        }
        collector
    }

    // A const pointer may select a field or scratch storage on different
    // branches. Keep the local raw if the scratch storage is still written,
    // but require a shared, nonescaping use before the owner can change.
    fn shared_array_address(&self, field: HirId) -> Option<()> {
        use hir::ExprKind as E;
        let tcx = self.tcx;
        let E::Assign(lhs, rhs, _) = parent_expr(tcx, field)?.kind else { return None };
        let E::Field(base, _) = rhs.kind else { return None };
        let E::Unary(UnOp::Deref, mut ptr) = base.kind else { return None };
        let alias = utils::hir::local_id(lhs)?;
        let typeck = tcx.typeck(field.owner);
        if self.effective_ptr_kind(alias)? != PtrKind::Raw(false)
            || !matches!(
                typeck.node_type(alias).kind(),
                ty::RawPtr(_, Mutability::Not)
            )
        {
            return None;
        }
        let end = self.buffer_loan_end(alias, false)?;
        // The owner can itself be a pointer read from a table of records.
        // Follow only projections, so a temporary owner cannot be dropped.
        let projection = |expr: &'tcx hir::Expr<'tcx>| match expr.kind {
            E::Field(base, _) | E::Unary(UnOp::Deref, base) => Some(base),
            E::MethodCall(m, recv, [_], _)
                if matches!(m.ident.as_str(), "add" | "offset")
                    && hir_expr_ty_is_raw_ptr(tcx, recv) =>
            {
                Some(recv)
            }
            _ => None,
        };
        while let Some(base) = projection(ptr) {
            ptr = base;
        }
        let root = utils::hir::local_id(ptr)?;
        if end <= rhs.span.hi()
            || byte_slice_arrays::captured(tcx, root)
            || self.effective_ptr_kind(root)?.is_owning_box_like()
        {
            return None;
        }
        for id in path_uses(tcx, Res::Local(root)) {
            if !(rhs.span.hi()..end).contains(&tcx.hir_span(id).lo()) {
                continue;
            }
            let mut access = tcx.hir_expect_expr(id);
            while let Some(parent) = parent_expr(tcx, access.hir_id)
                && projection(parent).is_some_and(|base| base.hir_id == access.hir_id)
            {
                access = parent;
            }
            if !(typeck.expr_ty(access).is_numeric()
                && matches!(self.expr_ctx(access), ExprCtx::Rvalue)
                || self.shared_call_arg(access.hir_id))
            {
                return None;
            }
        }
        Some(())
    }

    // A scan may use pointer-only APIs that take both the cursor and a
    // constant end pointer. Leave this cursor raw, but let its owner grow
    // elsewhere if the scan only reads through a shared receiver.
    fn raw_read_cursor(&self, field: HirId) -> Option<()> {
        use hir::ExprKind as E;
        let tcx = self.tcx;
        let hir::Node::LetStmt(stmt) = tcx.parent_hir_node(field) else { return None };
        let hir::PatKind::Binding(_, id, _, _) = stmt.pat.kind else { return None };
        let base = stmt.init?;
        let owner = hir_projection_root_local_id(base)?;
        if !matches!(
            self.effective_ptr_kind(owner),
            Some(PtrKind::Ref(false) | PtrKind::OptRef(false))
        ) || !matches!(self.effective_ptr_kind(id), Some(PtrKind::Raw(_)))
            || byte_slice_arrays::captured(tcx, id)
        {
            return None;
        }
        let typeck = tcx.typeck(id.owner);
        let mut measured = false;
        for path in path_uses(tcx, Res::Local(id)) {
            if let hir::Node::LetStmt(s) = tcx.parent_hir_node(path)
                && let hir::PatKind::Binding(_, end, _, _) = s.pat.kind
            {
                endpoints::distance_only(tcx, end, s.init?)?;
                continue;
            }
            let e = parent_expr(tcx, path)?;
            match e.kind {
                E::Binary(op, ..) if op.node.is_comparison() => {}
                E::Assign(lhs, _, _) if lhs.hir_id == path => {}
                E::MethodCall(m, _, [arg], _) if m.ident.as_str() == "offset_from" => {
                    measured |= same_place(base, arg);
                }
                E::MethodCall(m, _, [_], _) if matches!(m.ident.as_str(), "offset" | "add") => {
                    match tcx.parent_hir_node(e.hir_id) {
                        hir::Node::Expr(e) if matches!(e.kind, E::Assign(lhs,_,_) if hir_unwrapped_local_id(lhs)==Some(id)) =>
                            {}
                        hir::Node::LetStmt(s)
                            if matches!(
                                typeck.node_type(s.pat.hir_id).kind(),
                                ty::RawPtr(_, Mutability::Not)
                            ) => {}
                        _ => return None,
                    }
                }
                E::Call(_, args)
                    if args.iter().any(|arg| {
                        arg.hir_id == path
                            && matches!(
                                typeck.expr_ty_adjusted(arg).kind(),
                                ty::RawPtr(_, Mutability::Not)
                            )
                    }) => {}
                _ if self.shared_call_arg(path) => {}
                _ => return None,
            }
        }
        measured.then_some(())
    }

    // A read cursor can advance from an owned field and later measure its
    // progress against that same field. Keep both views of the allocation.
    fn shared_array_walk(&self, field: HirId) -> Option<(HirId, Option<HirId>)> {
        use hir::ExprKind as E;
        let tcx = self.tcx;
        let hir::Node::LetStmt(stmt) = tcx.parent_hir_node(field) else { return None };
        let hir::PatKind::Binding(_, id, _, _) = stmt.pat.kind else { return None };
        let base = stmt.init?;
        let typeck = tcx.typeck(id.owner);
        let ty::RawPtr(elem, mutability) = *typeck.node_type(id).kind() else { return None };
        if !elem.is_numeric()
            || !matches!(typeck.expr_ty(base).kind(), ty::RawPtr(t, _) if *t == elem)
        {
            return None;
        }
        let paths = path_uses(tcx, Res::Local(id));
        let limit = paths.iter().find_map(|&path| {
            let offset = parent_expr(tcx, path)?;
            let hir::Node::LetStmt(end) = tcx.parent_hir_node(offset.hir_id) else { return None };
            Some((path, self.measured_scan_limit(id, end)?))
        });
        if limit.is_none() && mutability.is_mut() {
            return None;
        }
        let mut origins = Vec::new();
        let mut end = base.span.hi();
        if let Some((_, limit)) = limit {
            for path in path_uses(tcx, Res::Local(limit)) {
                end = end.max(tcx.hir_span(path).hi());
            }
        }
        for path in paths {
            if let Some((start, _)) = limit {
                if path == start {
                    continue;
                }
                if let hir::Node::LetStmt(copy) = tcx.parent_hir_node(path) {
                    endpoints::distance_only(tcx, copy.pat.hir_id, copy.init?)?;
                    continue;
                }
            }
            let e = parent_expr(tcx, path)?;
            match e.kind {
                E::MethodCall(m, p, [arg], _)
                    if p.hir_id == path
                        && m.ident.as_str() == "offset_from"
                        && same_place(base, arg) =>
                {
                    origins.push(hir_unwrap_casts(arg).hir_id);
                }
                // A bounded scan may compare endpoints or advance via a
                // borrowed suffix returned from a shared input.
                E::Binary(op, ..) if limit.is_some() && op.node.is_comparison() => {}
                E::Assign(lhs, rhs, _)
                    if limit.is_some()
                        && lhs.hir_id == path
                        && matches!(rhs.kind, E::Call(_, args)
                        if args.iter().any(|arg| hir_unwrapped_local_id(arg) == Some(id))) => {}
                _ if limit.is_some() && self.shared_call_arg(path) => {}
                E::Unary(hir::UnOp::Deref, _) if matches!(self.expr_ctx(e), ExprCtx::Rvalue) => {}
                E::Assign(lhs, rhs, _)
                    if lhs.hir_id == path
                        && matches!(rhs.kind, E::MethodCall(_, p, [_], _) if hir_unwrapped_local_id(p) == Some(id)) =>
                    {}
                E::MethodCall(m, p, [arg], _) if p.hir_id == path => match m.ident.as_str() {
                    "add" | "offset" if !hir_expr_is_syntactically_negative(tcx, arg) => {
                        let use_expr = parent_expr(tcx, e.hir_id)?;
                        match use_expr.kind {
                            E::Assign(lhs, _, _) if hir_unwrapped_local_id(lhs) == Some(id) => {}
                            E::Unary(hir::UnOp::Deref, _)
                                if matches!(self.expr_ctx(use_expr), ExprCtx::Rvalue) => {}
                            _ => return None,
                        }
                    }
                    _ => return None,
                },
                _ => return None,
            }
            end = end.max(e.span.hi());
        }
        (!origins.is_empty()
            && !byte_slice_arrays::captured(tcx, id)
            && uninterrupted_borrow(tcx, base, end, &origins))
        .then_some((id, limit.map(|(_, id)| id)))
    }

    // A cursor returned by value may store the sole argument of its
    // constructor. When all reads take shared views of that owner, the
    // returned lifetime is unambiguous and other readers can coexist.
    fn infer_shared_owner(
        &mut self,
        slot: StructFieldSlot,
        array: &Array<'tcx>,
        exposed: &FxHashSet<String>,
        moved_from_raw: bool,
    ) -> Option<()> {
        let tcx = self.tcx;
        self.field_lifetime(slot)?;
        if array.uses.is_empty()
            || !array.releases.is_empty()
            || !array.resizes.is_empty()
            || self.c_exposed_abi_fields.contains(&slot)
            || self.c_exposed_thin_abi_fields.contains(&slot)
            || tcx.generics_of(slot.struct_did).count() != 0
        {
            return None;
        }
        let mut stores = array
            .initializers
            .iter()
            .filter(|e| !hir_is_null_like_ptr_arg(tcx, e));
        let Some(store) = stores.next() else {
            // A nullable field forwarded only to shared inputs needs no
            // mutable borrow, even when its declared pointer is mutable.
            if !moved_from_raw || array.initializers.is_empty() || self.field_is_array_like(slot) {
                return None;
            }
            for &id in &array.uses {
                let call = parent_expr(tcx, id)?;
                let hir::ExprKind::Call(_, args) = call.kind else { return None };
                let i = args.iter().position(|arg| arg.hir_id == id)?;
                let sig = self.sig_decs.data.get(&hir_called_local_fn(tcx, call)?)?;
                if sig.input_decs.get(i)? != &Some(PtrKind::OptRef(false)) {
                    return None;
                }
            }
            self.resized_arrays.shared_owners.insert(slot);
            return Some(());
        };
        let did = store.hir_id.owner.def_id;
        let sig = self.sig_decs.data.get(&did)?;
        let param = hir_unwrapped_local_id(store)?;
        if stores.next().is_some()
            || sig.signature_locked
            || sig.input_decs.len() != 1
            || is_c_exposed_fn(tcx, did, exposed)
            || callee_input_param_binding(tcx, did, 0)? != param
            || !self.points_to_array_owner(param)
            || path_uses(tcx, Res::Local(param)).len() != 1
        {
            return None;
        }
        let assign = parent_expr(tcx, store.hir_id)?;
        let hir::ExprKind::Assign(lhs, _, _) = assign.kind else { return None };
        let result = hir_unwrapped_local_id(sole_return_value(tcx, did)?)?;
        if hir_projection_root_local_id(lhs)? != result {
            return None;
        }
        for &usage in &array.uses {
            if usage == lhs.hir_id {
                continue;
            }
            let hir::Node::LetStmt(stmt) = tcx.parent_hir_node(usage) else { return None };
            let hir::PatKind::Binding(_, local, _, _) = stmt.pat.kind else { return None };
            if !matches!(
                self.effective_ptr_kind(local),
                Some(PtrKind::Ref(false) | PtrKind::OptRef(false))
            ) {
                return None;
            }
        }
        let kind = PtrKind::Ref(false);
        self.sig_decs
            .data
            .get_mut(&did)?
            .set_input_dec(0, Some(kind));
        self.set_ownership_binding(param, kind, DecisionReason::BorrowPromotedShared);
        self.resized_arrays.shared_owners.insert(slot);
        Some(())
    }

    // A temporary between realloc and the field write may be tested for
    // failure, or receive a separate allocation on a different branch.
    fn growth_via_temporary(
        &self,
        init: &hir::Expr<'tcx>,
        local: &Array<'tcx>,
        uses: &[HirId],
    ) -> Option<HirId> {
        let tcx = self.tcx;
        let hir::ExprKind::Assign(lhs, _, _) = parent_expr(tcx, init.hir_id)?.kind else {
            return None;
        };
        let mut growth = None;
        for &value in &local.initializers {
            if allocation(tcx, value) || hir_is_null_like_ptr_arg(tcx, value) {
                continue;
            }
            let call = reallocation(tcx, lhs, value)?;
            if growth.replace(call).is_some() || call != hir_unwrap_casts(value).hir_id {
                return None;
            }
        }
        for &path in uses {
            let expr = parent_expr(tcx, path)?;
            if !matches!(expr.kind, hir::ExprKind::Assign(target, _, _) if target.hir_id == path)
                && !matches!(expr.kind, hir::ExprKind::Binary(op, ..) if matches!(op.node, hir::BinOpKind::Eq | hir::BinOpKind::Ne))
                && !self.array_use(path, None)
            {
                return None;
            }
        }
        growth
    }

    // A loop may still initialize new records through the temporary after
    // it is installed. Reborrow the field for those element accesses.
    fn field_reborrow(&self, init: &hir::Expr<'tcx>, uses: &[HirId]) -> Option<HirId> {
        let tcx = self.tcx;
        let assign = parent_expr(tcx, init.hir_id)?;
        let hir::ExprKind::Assign(lhs, _, _) = assign.kind else { return None };
        let hir::Node::Stmt(stmt) = tcx.parent_hir_node(assign.hir_id) else { return None };
        let receiver = hir_projection_root_local_id(lhs)?;
        if self.effective_ptr_kind(receiver) != Some(PtrKind::Ref(true)) {
            return None;
        }
        for &path in uses {
            let offset = parent_expr(tcx, path)?;
            if !matches!(offset.kind, hir::ExprKind::MethodCall(m, base, [_], _) if base.hir_id == path && matches!(m.ident.as_str(), "offset" | "add"))
                || !matches!(
                    parent_expr(tcx, offset.hir_id)?.kind,
                    hir::ExprKind::Unary(hir::UnOp::Deref, _)
                )
            {
                return None;
            }
        }
        Some(stmt.hir_id)
    }

    // The table and each initialized row have independent owners. Empty
    // boxes stand for unused slots only if neither level escapes or tests
    // for null. Record the projections before changing any pointer kinds.
    fn infer_row_ownership(
        &mut self,
        table: HirId,
        array: &Array<'tcx>,
        elem: ty::Ty<'tcx>,
    ) -> Option<()> {
        use hir::ExprKind as E;
        let tcx = self.tcx;
        let [init] = array.initializers.as_slice() else { return None };
        if !hir_is_null_like_ptr_arg(tcx, init)
            || !grows_from_empty(tcx, array)
            || super::super::epoch_split::captured(tcx, table)
        {
            return None;
        }
        let mut rows = Vec::new();
        let mut allocations = Vec::new();
        let mut forwarded = Vec::new();
        let mut calls = FxHashSet::default();
        for &path in &array.uses {
            let mut use_expr = parent_expr(tcx, path)?;
            if let E::Cast(..) = use_expr.kind {
                use_expr = parent_expr(tcx, use_expr.hir_id)?;
            }
            if array
                .resizes
                .iter()
                .any(|&(assign, call)| [assign, call].contains(&use_expr.hir_id))
                || hir_call_matches_foreign_name(tcx, use_expr, "free")
            {
                continue;
            }
            let E::MethodCall(method, base, [_], _) = use_expr.kind else { return None };
            if base.hir_id != path || !matches!(method.ident.as_str(), "offset" | "add") {
                return None;
            }
            let row = parent_expr(tcx, use_expr.hir_id)?;
            let E::Unary(hir::UnOp::Deref, _) = row.kind else { return None };
            rows.push(row.hir_id);
            let usage = parent_expr(tcx, row.hir_id)?;
            if let E::Assign(lhs, rhs, _) = usage.kind
                && lhs.hir_id == row.hir_id
                && array_allocation(tcx, rhs, &mut forwarded)
            {
                allocations.push(usage.hir_id);
                continue;
            }
            if let E::Cast(..) = usage.kind
                && hir_call_matches_foreign_name(tcx, parent_expr(tcx, usage.hir_id)?, "free")
            {
                continue;
            }
            if matches!(usage.kind, E::MethodCall(m, ..) if m.ident.as_str() == "is_null")
                || !self.array_use(row.hir_id, None)
            {
                return None;
            }
            // Two arguments in the same call may select the same row.
            for (id, node) in tcx.hir_parent_iter(row.hir_id) {
                if let hir::Node::Expr(e) = node
                    && matches!(e.kind, E::Call(..) | E::MethodCall(..))
                    && !calls.insert(id)
                {
                    return None;
                }
            }
        }
        if allocations.is_empty() {
            return None;
        }
        self.raw_bridge_bindings.remove(&table);
        self.set_ownership_binding(
            table,
            PtrKind::BoxedSlice,
            DecisionReason::OwningArrayBoxedSlice,
        );
        self.resized_arrays
            .tables
            .insert(table, format!("Box<[{}]>", self.ty_name(elem)));
        self.resized_arrays
            .rows
            .extend(rows.into_iter().map(|id| (id, PtrKind::BoxedSlice)));
        self.fresh_buffers
            .allocations
            .extend(forwarded.into_iter().map(|id| (id, PtrKind::BoxedSlice)));
        for id in array.resizes.iter().map(|&(id, _)| id).chain(allocations) {
            self.resized_arrays
                .assignments
                .insert(id, PtrKind::BoxedSlice);
        }
        Some(())
    }

    // Taking the box mutates the record. Follow direct forwarding through
    // cleanup helpers, stopping at an already mutable or locked signature.
    pub(super) fn mutable_cleanup_receiver(&mut self, id: HirId) {
        self.require_mutable_receiver(id, DecisionReason::OwnedFieldFreeRequiresMutableInput);
    }

    pub(super) fn require_mutable_receiver(&mut self, id: HirId, reason: DecisionReason) {
        let tcx = self.tcx;
        if !force_signature_input_mut_for_binding(tcx, &mut self.sig_decs, id) {
            return;
        }
        let (did, idx) = param_index_for_binding(tcx, id).unwrap();
        let kind = self.sig_decs.data[&did].input_decs[idx].unwrap();
        self.set_ownership_binding(id, kind, reason);
        for path in path_uses(tcx, Res::Def(DefKind::Fn, did.to_def_id())) {
            if let Some(call) = parent_expr(tcx, path)
                && let hir::ExprKind::Call(callee, args) = call.kind
                && callee.hir_id == path
                && let Some(receiver) = args
                    .get(idx)
                    .and_then(|arg| hir_projection_root_local_id(arg))
            {
                self.require_mutable_receiver(receiver, reason);
            }
        }
    }

    // A fresh array holding argument strings can be dropped at the end of
    // the function even if C left cleanup to process exit. The same use checks
    // as for a field must establish that the allocation never escapes.
    fn local_record_array(&self, id: HirId, array: &Array<'tcx>) -> bool {
        let tcx = self.tcx;
        let ty = tcx.typeck(id.owner).node_type(id);
        let ty::RawPtr(element, _) = ty.kind() else { return false };
        // A leading null placeholder does not create a second owner.
        let init = match array.initializers.as_slice() {
            [init] => init,
            [empty, init] if hir_is_null_like_ptr_arg(tcx, empty) => init,
            [init, replacement] if utils::hir::local_id(replacement).is_some() => init,
            _ => return false,
        };
        let Some(record) = hir_local_struct_did_from_ty(*element) else { return false };
        if self.effective_ptr_kind(id) != Some(PtrKind::Raw(true)) {
            return false;
        }
        let plain = !array.releases.is_empty() && array_pointer(tcx, ty, false);
        // A checked allocation of one record can use the same fallible
        // reservation as an indexed array. Require direct accesses up to
        // the sole free so that only the record value can be copied out.
        if plain
            && array.initializers.len() == 1
            && array.releases.len() == 1
            && let Some((_, accesses)) = array.uses.split_last()
            && !accesses.is_empty()
            && accesses.iter().all(|&path| {
                parent_expr(tcx, path).and_then(hir_direct_raw_deref_local_id) == Some(id)
            })
            && let hir::ExprKind::Call(_, [width]) = init.kind
            && growth::element_width(tcx, width, *element)
            && growth::checked_allocation(tcx, init).is_some()
        {
            return true;
        }
        let strings = self
            .resized_arrays
            .fields
            .iter()
            .any(|(slot, kind)| slot.struct_did == record && *kind == PtrKind::Slice(false));
        (strings || plain)
            && array_allocation(tcx, init, &mut Vec::new())
            && array.uses.iter().any(|&id| {
                matches!(parent_expr(tcx, id).map(|e| e.kind),
                    Some(hir::ExprKind::MethodCall(m, _, [_], _)) if matches!(m.ident.as_str(), "offset" | "add"))
            })
    }

    // An allocation passed into a field must have only borrows before
    // the handoff. The owner itself may also be reassigned, resized or freed.
    fn array_use(&self, mut id: HirId, owner: Option<&Array<'tcx>>) -> bool {
        let tcx = self.tcx;
        if let Some(array) = owner {
            match tcx.parent_hir_node(id) {
                hir::Node::LetStmt(local) => {
                    let hir::PatKind::Binding(_, binding, _, _) = local.pat.kind else {
                        return false;
                    };
                    let access = tcx.hir_expect_expr(id);
                    let receiver = hir_projection_root_local_id(access)
                        .and_then(|receiver| self.effective_ptr_kind(receiver));
                    return match self.effective_ptr_kind(binding) {
                        Some(PtrKind::Slice(_))
                            if matches!(
                                receiver,
                                Some(PtrKind::Ref(true) | PtrKind::Raw(true))
                            ) && self.borrowed_field_argument(local, access, binding) =>
                        {
                            true
                        }
                        // A shared receiver cannot resize the field during a scan.
                        Some(PtrKind::Slice(false) | PtrKind::SliceCursor(false)) => {
                            array.resizes.is_empty()
                                || matches!(
                                    receiver,
                                    Some(PtrKind::Ref(false) | PtrKind::OptRef(false))
                                )
                        }
                        Some(PtrKind::Slice(true)) if array.resizes.is_empty() => {
                            matches!(access.kind, hir::ExprKind::Field(..))
                                && receiver == Some(PtrKind::Raw(true))
                        }
                        _ => false,
                    };
                }
                hir::Node::Expr(hir::Expr {
                    kind: hir::ExprKind::Binary(op, ..),
                    ..
                }) if array.resizes.is_empty()
                    && matches!(op.node, hir::BinOpKind::Eq | hir::BinOpKind::Ne) =>
                {
                    return true;
                }
                _ => {}
            }
        }
        loop {
            if let Some(cond) = fresh_buffers::conditional_parent(tcx, id) {
                id = cond;
                continue;
            }
            let Some(expr) = parent_expr(tcx, id) else { return false };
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
                    if owner.is_some_and(|a| a.resizes.iter().any(|&(_, call)| call == expr.hir_id))
                    {
                        return true;
                    }
                    if let Some(callee) = hir_called_local_fn(tcx, expr) {
                        return self
                            .sig_decs
                            .data
                            .get(&callee)
                            .and_then(|sig| sig.input_decs.get(i).copied().flatten())
                            .is_some_and(is_borrow_like_decision);
                    }
                    return (owner.is_some() && hir_call_matches_foreign_name(tcx, expr, "free"))
                        || (i == 0 && hir_call_matches_foreign_name(tcx, expr, "puts"))
                        || hir_is_borrow_only_foreign_buffer_arg(tcx, expr, i)
                        || (i >= 2 && hir_call_matches_foreign_name(tcx, expr, "fscanf"))
                        || hir_call_name(expr).is_some_and(|name| {
                            matches!(name.as_str(), "memcmp" | "strlen" | "printf")
                        })
                        || slice_borrow(tcx, expr).is_some();
                }
                _ => return self.borrow_only_use(id),
            }
        }
    }

    // Compare pointer identities through a shared borrow, even if the C
    // pointer itself was mutable. A missing allocation still compares as null.
    pub(super) fn array_address(
        &self,
        expr: &Expr,
        hir_expr: &hir::Expr<'tcx>,
        mutable: bool,
    ) -> Option<Expr> {
        let slot = hir_struct_field_slot(self.tcx, hir_expr)?;
        let kind = self.resized_arrays.fields.get(&slot)?;
        let base = pprust::expr_to_string(expr);
        let cast = if mutable { ".cast_mut()" } else { "" };
        Some(if kind.is_optional() {
            utils::expr!("({base}).as_deref().map_or(::std::ptr::null(), |v| v.as_ptr()){cast}")
        } else {
            utils::expr!("({base}).as_ptr(){cast}")
        })
    }

    pub(super) fn resize_rhs(
        &self,
        assignment: &'tcx hir::Expr<'tcx>,
        lhs: &Expr,
        rhs: &Expr,
    ) -> Option<Expr> {
        let kind = self.resized_arrays.assignments.get(&assignment.hir_id)?;
        let hir::ExprKind::Assign(place, original, _) = assignment.kind else { return None };
        if self.output_arrays.deref(place).is_some() && utils::hir::local_id(original).is_some() {
            return Some(rhs.clone());
        }
        let ty::RawPtr(elem, _) = self.tcx.typeck(place.hir_id.owner).expr_ty(place).kind() else {
            return None;
        };
        let rhs = unwrap_cast_and_paren(rhs);
        let original = hir_unwrap_casts(original);
        if let ExprKind::If(cond, yes, Some(no)) = &rhs.kind {
            let ExprKind::Block(no, _) = &no.kind else { return None };
            let hir::ExprKind::If(_, a, Some(b)) = original.kind else { return None };
            let branch = |block: &Block, value: &'tcx hir::Expr<'tcx>| {
                let StmtKind::Expr(expr) = &block.stmts.last()?.kind else { return None };
                let hir::ExprKind::Block(hir, _) = value.kind else { return None };
                self.array_storage(
                    *kind,
                    *elem,
                    lhs,
                    unwrap_cast_and_paren(expr),
                    hir_unwrap_casts(hir.expr?),
                )
                .map(|v| pprust::expr_to_string(&v))
            };
            return Some(utils::expr!(
                "if ({}) {{ {} }} else {{ {} }}",
                pprust::expr_to_string(cond),
                branch(yes, a)?,
                branch(no, b)?
            ));
        }
        self.array_storage(*kind, *elem, lhs, rhs, original)
    }

    // Keep the field intact on a failed reserve. On success the temporary
    // owns the allocation until the original assignment installs it again.
    pub(super) fn grow_temporary(&self, rhs: &Expr, original: &hir::Expr<'tcx>) -> Option<Expr> {
        if !self
            .resized_arrays
            .temporary_growth
            .contains(&hir_unwrap_casts(original).hir_id)
        {
            return None;
        }
        let ty::RawPtr(elem, _) = self
            .tcx
            .typeck(original.hir_id.owner)
            .expr_ty(original)
            .kind()
        else {
            return None;
        };
        let ExprKind::Call(_, args) = &unwrap_cast_and_paren(rhs).kind else { return None };
        let dst = pprust::expr_to_string(unwrap_cast_and_paren(&args[0]));
        if let Some(plan) = growth::checked_growth(self.tcx, hir_unwrap_casts(original)) {
            let value = pprust::expr_to_string(&self.storage_value_expr(*elem, true));
            self.resized_arrays
                .growth_helpers
                .borrow_mut()
                .insert(plan.did);
            let result = plan.render(
                self.tcx,
                unwrap_cast_and_paren(rhs),
                &format!("({dst}).take()"),
                &value,
            );
            return Some(utils::expr!("Some({})", pprust::expr_to_string(&result)));
        }
        let len = pprust::expr_to_string(&args[1]);
        let count = if args.len() == 3 {
            len
        } else {
            format!("({len}) / ::std::mem::size_of::<{}>()", self.ty_name(*elem))
        };
        let value = pprust::expr_to_string(&self.storage_value_expr(*elem, true));
        Some(utils::expr!(
            "{{
               let __crat_count = {count};
               let __crat_slot = &mut {dst};
               let __crat_old = __crat_slot.take();
               let __crat_some = __crat_old.is_some();
               let mut __crat_data = __crat_old.unwrap_or_default().into_vec();
               if __crat_data.try_reserve_exact(__crat_count.saturating_sub(__crat_data.len())).is_err() {{
                   if __crat_some {{ *__crat_slot = Some(__crat_data.into_boxed_slice()); }}
                   None
               }} else {{
                   __crat_data.resize_with(__crat_count, || {value});
                   Some(__crat_data.into_boxed_slice())
               }}
            }}"
        ))
    }

    fn array_storage(
        &self,
        kind: PtrKind,
        elem: ty::Ty<'tcx>,
        lhs: &Expr,
        rhs: &Expr,
        original: &'tcx hir::Expr<'tcx>,
    ) -> Option<Expr> {
        if let Some(plan) = growth::checked_growth(self.tcx, original) {
            let dst = pprust::expr_to_string(lhs);
            let previous = if kind.is_optional() {
                format!("({dst}).take()")
            } else {
                format!("Some(::std::mem::take(&mut {dst}))")
            };
            let value = match elem.kind() {
                ty::RawPtr(inner, _) if inner.is_adt() => "None".to_owned(),
                ty::RawPtr(..) => "Box::default()".to_owned(),
                _ => pprust::expr_to_string(&self.storage_value_expr(elem, true)),
            };
            self.resized_arrays
                .growth_helpers
                .borrow_mut()
                .insert(plan.did);
            let mut result = plan.render(self.tcx, rhs, &previous, &value);
            if kind.is_optional() {
                result = utils::expr!("Some({})", pprust::expr_to_string(&result));
            }
            return Some(result);
        }
        if self.null_argument(rhs) {
            return Some(if kind.is_optional() {
                utils::expr!("None")
            } else {
                utils::expr!("Box::default()")
            });
        }
        let mut allocation = utils::expr!("()");
        if self
            .try_materialize_box_allocator_root(
                &mut allocation,
                rhs,
                self.ast_to_hir.get_expr(rhs.id, self.tcx),
                kind,
                elem,
            )
            .is_some()
        {
            return Some(allocation);
        }
        let ExprKind::Call(_, args) = &rhs.kind else { return None };
        let dst = pprust::expr_to_string(lhs);
        let len = match &args[..] {
            [_, count, _] => pprust::expr_to_string(count),
            [_, bytes] => format!(
                "({}) / ::std::mem::size_of::<{}>()",
                pprust::expr_to_string(bytes),
                self.ty_name(elem)
            ),
            _ => return None,
        };
        let resize = if matches!(elem.kind(), ty::RawPtr(ty, _) if ty.is_adt()) {
            "resize_with(__crat_count, || None)".to_owned()
        } else if elem.is_raw_ptr() {
            "resize_with(__crat_count, Box::default)".to_owned()
        } else {
            let value = pprust::expr_to_string(&self.storage_value_expr(elem, true));
            if hir_local_struct_did_from_ty(elem).is_some_and(|did| self.struct_loses_copy(did)) {
                format!("resize_with(__crat_count, || {value})")
            } else {
                format!("resize(__crat_count, {value})")
            }
        };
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
            "{{ let __crat_count = {len}; let mut __crat_data = {take}.into_vec(); __crat_data.{resize}; {result} }}"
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

    // A mutable C string used for formatting is read-only. Taking a
    // mutable view would conflict with another argument from this record.
    pub(super) fn printed_string_field(
        &self,
        call: &'tcx hir::Expr<'tcx>,
        arg: &'tcx hir::Expr<'tcx>,
    ) -> bool {
        matches!(arg.kind, hir::ExprKind::Field(..))
            && matches!(self.tcx.typeck(arg.hir_id.owner).expr_ty(arg).kind(),
                ty::RawPtr(elem, _) if *elem == self.tcx.types.i8)
            && hir_struct_field_slot(self.tcx, arg)
                .is_some_and(|field| self.resized_arrays.fields.contains_key(&field))
            && hir_call_matches_foreign_name(self.tcx, call, "printf")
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
                hir::ExprKind::Unary(hir::UnOp::Deref, _) => match self.expr_ctx(parent) {
                    ExprCtx::Lvalue | ExprCtx::AddrTaken(true) => return true,
                    // C2Rust emits `&mut *p.offset(i) as *mut T` even for a
                    // read-only view. Follow it to the translated binding.
                    ExprCtx::ImmediatelyAddrTaken => {
                        let Some(addr) = parent_expr(self.tcx, parent.hir_id) else { return false };
                        arg = addr;
                    }
                    _ => return false,
                },
                hir::ExprKind::Call(..) => {
                    if self.printed_string_field(parent, arg) {
                        return false;
                    }
                    return matches!(
                        self.tcx
                            .typeck(arg.hir_id.owner)
                            .expr_ty_adjusted(arg)
                            .kind(),
                        ty::RawPtr(_, Mutability::Mut)
                    );
                }
                hir::ExprKind::Assign(lhs, rhs, _) if rhs.hir_id == arg.hir_id => {
                    return hir_unwrapped_local_id(lhs)
                        .and_then(|id| self.effective_ptr_kind(id))
                        .is_some_and(is_mutable_borrow_like_decision);
                }
                _ => return false,
            }
        }
        // A local element reference must also reborrow the enclosing
        // object mutably, e.g. through Option<&mut T>::as_deref_mut.
        let hir::Node::LetStmt(stmt) = self.tcx.parent_hir_node(arg.hir_id) else { return false };
        let hir::PatKind::Binding(_, id, _, _) = stmt.pat.kind else { return false };
        self.effective_ptr_kind(id)
            .is_some_and(is_mutable_borrow_like_decision)
    }

    // A local walking back and forth over an owned buffer can look like
    // a second owner. Borrow from its only source until the last cursor use.
    fn local_array_cursor(
        &self,
        id: HirId,
        array: &Array<'tcx>,
        write: bool,
    ) -> Option<(Vec<HirId>, Option<HirId>)> {
        let tcx = self.tcx;
        let hir::Node::LetStmt(local) = tcx.parent_hir_node(id) else { return None };
        if !array.resizes.is_empty() {
            return None;
        }
        let mut base = None;
        let mut backward = false;
        for &init in &array.initializers {
            if hir_is_null_like_ptr_arg(tcx, init) {
                continue;
            }
            if let hir::ExprKind::MethodCall(method, recv, [n], _) = init.kind
                && method.ident.as_str() == "offset"
                && hir_unwrapped_local_id(recv) == Some(id)
            {
                backward |= hir_expr_is_syntactically_negative(tcx, n);
                continue;
            }
            if base.replace(init).is_some() {
                return None;
            }
        }
        let base = base?;
        // A read-only reverse scan may start at an interior element and
        // compare its position to other offsets in the same fixed array.
        let offset_owner = |e: &hir::Expr<'_>| {
            let hir::ExprKind::MethodCall(step, ptr, [_], _) = e.kind else { return None };
            let hir::ExprKind::MethodCall(method, recv, [], _) = ptr.kind else { return None };
            (matches!(step.ident.as_str(), "offset" | "add")
                && method.ident.as_str() == "as_mut_ptr"
                && tcx.typeck(id.owner).expr_ty(recv).is_array())
            .then_some(hir_unwrapped_local_id(recv)?)
        };
        let mut pending = None;
        let owner = match base.kind {
            _ if !write => {
                let owner = offset_owner(base)?;
                if local.init?.hir_id != base.hir_id
                    || byte_slice_arrays::captured(tcx, id)
                    || byte_slice_arrays::captured(tcx, owner)
                {
                    return None;
                }
                owner
            }
            hir::ExprKind::Path(_) => {
                let owner = hir_unwrapped_local_id(base)?;
                if !matches!(
                    self.effective_ptr_kind(owner),
                    Some(PtrKind::BoxedSlice | PtrKind::OptBoxedSlice)
                ) {
                    // A fresh buffer returned after the walk still needs its
                    // callers checked before either binding can be promoted.
                    if local.init?.hir_id != base.hir_id
                        || byte_slice_arrays::captured(tcx, id)
                        || hir_unwrapped_local_id(sole_return_value(tcx, id.owner.def_id)?)?
                            != owner
                    {
                        return None;
                    }
                    pending = Some(owner);
                }
                owner
            }
            hir::ExprKind::MethodCall(method, recv, [], _)
                if method.ident.as_str() == "as_mut_ptr" =>
            {
                let ty::Adt(adt, _) = tcx.typeck(id.owner).expr_ty(recv).kind() else {
                    return None;
                };
                if !tcx.is_diagnostic_item(rustc_span::sym::Vec, adt.did()) {
                    return None;
                }
                hir_unwrapped_local_id(recv)?
            }
            _ => return None,
        };
        let direct_access = |e| match self.expr_ctx(e) {
            ExprCtx::Rvalue => true,
            ExprCtx::Lvalue => write,
            _ => false,
        };
        let mut comparisons = vec![];
        let mut end = base.span.hi();
        for &use_id in &array.uses {
            let expr = parent_expr(tcx, use_id)?;
            match expr.kind {
                hir::ExprKind::Assign(lhs, _, _) if lhs.hir_id == use_id => {}
                hir::ExprKind::Unary(hir::UnOp::Deref, _) if direct_access(expr) => {}
                hir::ExprKind::Binary(op, a, b) if !write && op.node.is_comparison() => {
                    let other = if a.hir_id == use_id { b } else { a };
                    if offset_owner(other)? != owner {
                        return None;
                    }
                    comparisons.push(expr.hir_id);
                }
                hir::ExprKind::MethodCall(..)
                    if array.initializers.iter().any(|e| e.hir_id == expr.hir_id) => {}
                hir::ExprKind::MethodCall(method, _, [n], _)
                    if method.ident.as_str() == "offset" =>
                {
                    let access = parent_expr(tcx, expr.hir_id)?;
                    if !matches!(access.kind, hir::ExprKind::Unary(hir::UnOp::Deref, _))
                        || (!write && !direct_access(access))
                    {
                        return None;
                    }
                    backward |= hir_expr_is_syntactically_negative(tcx, n);
                }
                hir::ExprKind::Cast(..) | hir::ExprKind::Call(..)
                    if write && self.array_use(use_id, None) => {}
                _ => return None,
            }
            end = end.max(expr.span.hi());
            // A use earlier in the loop is live again on the back edge.
            for (_, node) in tcx.hir_parent_iter(use_id) {
                if let hir::Node::Expr(loop_expr) = node
                    && matches!(loop_expr.kind, hir::ExprKind::Loop(..))
                {
                    if !write && loop_expr.span.contains(local.span) {
                        break;
                    }
                    end = end.max(loop_expr.span.hi());
                }
            }
        }
        if !backward {
            return None;
        }
        for use_id in path_uses(tcx, Res::Local(owner)) {
            let pos = tcx.hir_span(use_id).lo();
            if pos <= base.span.lo() || pos >= end {
                continue;
            }
            if write {
                return None;
            }
            let ptr = parent_expr(tcx, use_id)?;
            let hir::ExprKind::MethodCall(m, _, [], _) = ptr.kind else { return None };
            let usage = parent_expr(tcx, ptr.hir_id)?;
            match m.ident.as_str() {
                "as_mut_ptr" if comparisons.contains(&parent_expr(tcx, usage.hir_id)?.hir_id) => {}
                "as_ptr"
                    if ["strlen", "strcmp", "strncmp", "memcmp"]
                        .into_iter()
                        .any(|name| hir_call_matches_foreign_name(tcx, usage, name)) => {}
                _ => return None,
            }
        }
        Some((comparisons, pending))
    }

    pub(super) fn boxed_slice_view(
        &self,
        expr: &'tcx hir::Expr<'tcx>,
        args: &[P<Expr>],
    ) -> Option<Expr> {
        let hir::ExprKind::Call(_, [ptr, _]) = expr.kind else { return None };
        let borrow = slice_borrow(self.tcx, expr)?;
        let kind = if let Some(slot) = hir_struct_field_slot(self.tcx, ptr) {
            *self.resized_arrays.fields.get(&slot)?
        } else if matches!(ptr.kind, hir::ExprKind::Path(_)) {
            let kind = self.effective_ptr_kind(hir_unwrapped_local_id(ptr)?)?;
            match kind {
                PtrKind::BoxedSlice | PtrKind::OptBoxedSlice | PtrKind::Slice(true) => kind,
                PtrKind::Slice(false) if borrow == "&" => kind,
                _ => return None,
            }
        } else {
            self.output_arrays.deref(ptr)?
        };
        let base = if kind.is_optional() {
            pprust::expr_to_string(&self.opt_boxed_slice_view_expr(&args[0], borrow == "&mut "))
        } else {
            pprust::expr_to_string(&args[0])
        };
        let len = pprust::expr_to_string(&args[1]);
        Some(utils::expr!("{borrow}({base})[..{len}]"))
    }
}

pub(super) fn slice_borrow(tcx: TyCtxt<'_>, call: &hir::Expr<'_>) -> Option<&'static str> {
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
