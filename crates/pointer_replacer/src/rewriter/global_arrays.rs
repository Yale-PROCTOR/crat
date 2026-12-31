//! Recover a global heap owner after the local pointer rewrites have made
//! pointer arguments, record fields and cursors explicit. The resulting
//! `static mut` still has a const initializer. Borrow scopes and storage
//! class are decisions for the later static pass.
use rustc_ast::{
    self as ast, ExprKind as A, Mutability, UnOp,
    mut_visit::{self, MutVisitor},
    ptr::P,
};
use rustc_ast_pretty::pprust::expr_to_string as print;
use rustc_hash::{FxHashMap, FxHashSet};
use rustc_hir::{
    self as hir, Expr, ExprKind as E, HirId,
    def::{DefKind, Res},
    def_id::LocalDefId,
    intravisit,
};
use rustc_middle::{
    hir::nested_filter,
    ty::{self, TyCtxt},
};
use rustc_span::Symbol;
use utils::{
    ast::unwrap_cast_and_paren,
    expr,
    file::{
        fprintf::{Conversion, Width, try_parse_specs},
        scan::literal_format,
    },
    hir::{
        eval_to_int, foreign_name, is_lhs, is_null_pointer, local_id, local_values, parent_expr,
    },
    ir::path_uses,
};

use super::growth;

pub fn has_global_array_candidates(tcx: TyCtxt<'_>) -> bool {
    tcx.hir_body_owners().any(|id| {
        if !matches!(
            tcx.def_kind(id),
            DefKind::Static {
                mutability: Mutability::Mut,
                ..
            }
        ) {
            return false;
        }
        let ty = tcx.type_of(id).instantiate_identity();
        ty.is_raw_ptr()
            || matches!(ty.kind(), ty::Adt(def, args)
            if def.is_struct() && def.all_fields().any(|field| field.ty(tcx, args).is_raw_ptr()))
    })
}

struct Uses<'tcx> {
    tcx: TyCtxt<'tcx>,
    statics: FxHashMap<LocalDefId, Vec<HirId>>,
    records: FxHashMap<LocalDefId, FxHashSet<LocalDefId>>,
    constructors: FxHashSet<LocalDefId>,
    fields: FxHashMap<(LocalDefId, Symbol), Vec<HirId>>,
}

impl<'tcx> intravisit::Visitor<'tcx> for Uses<'tcx> {
    type NestedFilter = nested_filter::OnlyBodies;

    fn maybe_tcx(&mut self) -> Self::MaybeTyCtxt {
        self.tcx
    }

    fn visit_path(&mut self, path: &hir::Path<'tcx>, id: HirId) {
        if let Res::Def(DefKind::Struct, def) = path.res
            && let Some(record) = def.as_local()
        {
            self.records
                .entry(record)
                .or_default()
                .insert(id.owner.def_id);
        }
        intravisit::walk_path(self, path);
    }

    fn visit_expr(&mut self, e: &'tcx Expr<'tcx>) {
        if let Some(id) = global(e) {
            self.statics.entry(id).or_default().push(e.hir_id);
        }
        if let E::Field(obj, name) = e.kind
            && let ty::Adt(adt, _) = self
                .tcx
                .typeck(e.hir_id.owner)
                .expr_ty_adjusted(obj)
                .peel_refs()
                .kind()
            && let Some(id) = adt.did().as_local()
        {
            self.fields
                .entry((id, name.name))
                .or_default()
                .push(e.hir_id);
        }
        if let E::Struct(hir::QPath::Resolved(_, path), ..) = e.kind
            && let Res::Def(DefKind::Struct, id) = path.res
            && let Some(id) = id.as_local()
        {
            self.constructors.insert(id);
        }
        intravisit::walk_expr(self, e);
    }
}

fn global(e: &Expr<'_>) -> Option<LocalDefId> {
    let E::Path(hir::QPath::Resolved(_, path)) = e.kind else { return None };
    let Res::Def(
        DefKind::Static {
            mutability: Mutability::Mut,
            ..
        },
        def,
    ) = path.res
    else {
        return None;
    };
    def.as_local()
}

pub fn rewrite_global_arrays(tcx: TyCtxt<'_>) -> Option<(String, bool)> {
    let mut krate = utils::ast::expanded_ast(tcx);
    let mut uses = Uses {
        tcx,
        statics: Default::default(),
        records: Default::default(),
        constructors: Default::default(),
        fields: Default::default(),
    };
    tcx.hir_visit_all_item_likes_in_crate(&mut uses);
    let mut arrays = Arrays::default();
    for (&id, paths) in &uses.statics {
        if !tcx.codegen_fn_attrs(id).contains_extern_indicator() {
            arrays.collect(tcx, id, paths, &uses.records);
        }
    }
    arrays.collect_row_fields(tcx, &uses);
    if arrays.owners.is_empty() {
        return None;
    }
    let map = utils::ast::make_ast_to_hir(&mut krate, tcx);
    utils::ast::remove_unnecessary_items_from_ast(&mut krate);
    Rewrite {
        tcx,
        arrays: &mut arrays,
        map: &map,
    }
    .visit_crate(&mut krate);
    growth::emit_growth(tcx, &mut krate, &map, &arrays.growth);
    Some((
        rustc_ast_pretty::pprust::crate_to_string_for_macros(&krate),
        arrays.bytemuck,
    ))
}

struct Rewrite<'a, 'tcx> {
    tcx: TyCtxt<'tcx>,
    arrays: &'a mut Arrays,
    map: &'a utils::ir::AstToHir,
}

impl MutVisitor for Rewrite<'_, '_> {
    fn visit_local(&mut self, local: &mut ast::Local) {
        if let Some(&id) = self.map.local_map.get(&local.pat.id) {
            self.arrays.rewrite_local(id, local);
        }
        mut_visit::walk_local(self, local);
    }

    fn visit_item(&mut self, item: &mut ast::Item) {
        mut_visit::walk_item(self, item);
        if let Some(&id) = self.map.global_map.get(&item.id) {
            self.arrays.rewrite_item(id, item);
        }
    }

    fn visit_expr(&mut self, e: &mut ast::Expr) {
        let id = self.map.local_map.get(&e.id).copied();
        if let Some(id) = id {
            self.arrays.select_index(id, e);
        }
        mut_visit::walk_expr(self, e);
        if let Some(id) = id {
            self.arrays.rewrite(self.tcx, id, e);
        }
    }
}

#[derive(Default)]
struct Arrays {
    owners: FxHashMap<LocalDefId, Array>,
    operations: FxHashMap<HirId, (LocalDefId, Operation)>,

    growth: FxHashSet<LocalDefId>,
    bytemuck: bool,
}

struct Array {
    field: Option<(LocalDefId, Symbol)>,
    element: String,
    zero: String,
    bytes: bool,
    integral: bool,
    strings: bool,

    path: String,
}

#[derive(Clone, Copy, PartialEq)]
enum Operation {
    Allocate,
    CheckedAllocation(growth::Allocation),
    CheckedGrowth(growth::Resize),
    AssignBytes,
    StoreString(growth::Allocation),
    Resize,
    Release,
    IsEmpty,
    Empty,
    RawNull,
    ReadString,
    ReadStringSlot,
    Index { write: bool },
    LocalIndex,
    IndexLocal { delayed: bool },
    SaveIndex { last: HirId },
    SavedSlice { last: HirId },
    Slot { write: bool },
    Advance,
    Get,
    Zero,
    CopyBytes,
    Fill,
    Compare,

    RawRead,
    Slice,
    BoundedSlice,
    Prefix,
    Cursor,
    Distance,
    Address,
    StorePointer,
    StoreInTable,
}

// Keep the allocation's failure contract while giving the copied string a
// single owner. The library pass can now see strcpy borrowing a known slice.
pub(crate) fn copied_string(tcx: TyCtxt<'_>, call: &Expr<'_>) -> Option<growth::Allocation> {
    let call = uncast(call);
    let E::Call(_, [dst, _]) = call.kind else { return None };
    let ty::RawPtr(elem, Mutability::Mut) = *tcx.typeck(call.hir_id.owner).expr_ty(call).kind()
    else {
        return None;
    };
    if elem != tcx.types.i8 || foreign_name(tcx, call)?.as_str() != "strcpy" {
        return None;
    }
    growth::checked_allocation(tcx, uncast(dst))
}

pub(crate) fn render_copied_string(
    tcx: TyCtxt<'_>,
    plan: growth::Allocation,
    call: &ast::Expr,
) -> ast::Expr {
    let A::Call(f, args) = &unwrap_cast_and_paren(call).kind else { unreachable!() };
    let allocated = plan.render(tcx, unwrap_cast_and_paren(&args[0]), "0i8");
    expr!(
        "Some({{
        let mut __crat_bytes: Box<[i8]> = {};
        {}(__crat_bytes[..].as_mut_ptr(), {});
        __crat_bytes
    }})",
        print(&allocated),
        print(f),
        print(&args[1])
    )
}

fn uncast<'tcx>(mut expr: &'tcx Expr<'tcx>) -> &'tcx Expr<'tcx> {
    while let E::Cast(e, _) = expr.kind {
        expr = e;
    }
    expr
}

fn offset_base<'tcx>(e: &'tcx Expr<'tcx>) -> &'tcx Expr<'tcx> {
    if let E::MethodCall(method, base, [_], _) = e.kind
        && matches!(method.ident.as_str(), "offset" | "add")
    {
        base
    } else {
        e
    }
}

fn core_call(tcx: TyCtxt<'_>, e: &Expr<'_>, name: &str) -> bool {
    let E::Call(func, _) = e.kind else { return false };
    let ty::FnDef(id, _) = *tcx.typeck(func.hir_id.owner).expr_ty(func).kind() else {
        return false;
    };
    tcx.crate_name(id.krate).as_str() == "core" && tcx.item_name(id).as_str() == name
}

fn is_shared_cursor(tcx: TyCtxt<'_>, call: &Expr<'_>) -> bool {
    let typeck = tcx.typeck(call.hir_id.owner);
    let ty::Adt(adt, _) = typeck.expr_ty(call).kind() else { return false };
    let E::Call(func, [_, len]) = call.kind else { return false };
    let ty::FnDef(def, _) = typeck.expr_ty(func).kind() else { return false };
    adt.did().is_local()
        && tcx.def_path_str(adt.did()) == "slice_cursor::SliceCursor"
        && tcx.item_name(*def).as_str() == "from_raw_parts"
        && eval_to_int(len, tcx) == Some(2_000_000)
}

fn enclosing_casts<'tcx>(tcx: TyCtxt<'tcx>, mut e: &'tcx Expr<'tcx>) -> &'tcx Expr<'tcx> {
    while let Some(parent) = parent_expr(tcx, e.hir_id)
        && matches!(parent.kind, E::Cast(..))
    {
        e = parent;
    }
    e
}

fn address_of_place<'tcx>(tcx: TyCtxt<'tcx>, mut e: &'tcx Expr<'tcx>) -> Option<&'tcx Expr<'tcx>> {
    while let Some(parent) = parent_expr(tcx, e.hir_id) {
        match parent.kind {
            E::Field(..) => e = parent,
            E::AddrOf(..) => return Some(parent),
            _ => break,
        }
    }
    None
}

// Retain a selection as an index, provided all reads name the original
// allocation. A cursor can also move by updating this index in place.
fn saved_index<'tcx>(
    tcx: TyCtxt<'tcx>,
    pointer: &'tcx Expr<'tcx>,
    source: &'tcx Expr<'tcx>,
    operations: &mut FxHashMap<HirId, Operation>,
) -> Option<()> {
    let binding = match tcx.parent_hir_node(source.hir_id) {
        hir::Node::LetStmt(local) => {
            let hir::PatKind::Binding(_, id, _, None) = local.pat.kind else { return None };
            id
        }
        hir::Node::Expr(e) => {
            let E::Assign(lhs, rhs, _) = e.kind else { return None };
            if rhs.hir_id != source.hir_id {
                return None;
            }
            local_id(lhs)?
        }
        _ => return None,
    };
    let types = tcx.typeck(binding.owner);
    let ty::RawPtr(element, _) = types.expr_ty(pointer).kind() else { return None };
    let (ty::RawPtr(selected, _) | ty::Ref(_, selected, _)) = types.node_type(binding).kind()
    else {
        return None;
    };
    if selected != element {
        return None;
    }
    let mut paths = path_uses(tcx, Res::Local(binding));
    let mut advances = FxHashSet::default();
    paths.retain(|&path| {
        if let Some(parent) = parent_expr(tcx, path)
            && let E::Assign(lhs, rhs, _) = parent.kind
            && lhs.hir_id == path
            && let E::MethodCall(m, base, [_], _) = rhs.kind
            && matches!(m.ident.as_str(), "add" | "offset")
            && local_id(base) == Some(binding)
        {
            advances.insert(rhs.hir_id);
            return false;
        }
        true
    });
    let values = local_values(tcx, binding, &paths)?;
    let value = match values.as_slice() {
        [v] => v,
        [init, v] if init.reads.is_empty() && is_null_pointer(tcx, uncast(init.source)) => v,
        _ => return None,
    };
    if value.source.hir_id != source.hir_id || value.reads.is_empty() {
        return None;
    }
    let mut reads = Vec::new();
    for &path in &value.reads {
        let read = parent_expr(tcx, path)?;
        if advances.contains(&read.hir_id) {
            reads.push((read.hir_id, Operation::Advance));
            continue;
        }
        let write = is_lhs(read, tcx);
        if address_of_place(tcx, read).is_some()
            || (write
                && advances.is_empty()
                && !matches!(
                    parent_expr(tcx, read.hir_id).map(|e| e.kind),
                    Some(E::Field(..))
                ))
        {
            return None;
        }
        let access = match read.kind {
            E::Unary(UnOp::Deref, _) if types.expr_adjustments(read).is_empty() => read.hir_id,
            E::Field(..) if types.node_type(binding).is_ref() => path,
            _ => return None,
        };
        reads.push((access, Operation::Slot { write }));
    }
    let last = selection_end(tcx, source.hir_id, *value.reads.last()?)?;
    operations.insert(
        binding,
        Operation::IndexLocal {
            delayed: values.len() > 1,
        },
    );
    operations.insert(source.hir_id, Operation::SaveIndex { last });
    operations.extend(reads);
    Some(())
}

// Include any loop enclosing the last read, since it can run again.
fn selection_end(tcx: TyCtxt<'_>, source: HirId, read: HirId) -> Option<HirId> {
    let block = tcx
        .hir_parent_iter(source)
        .find_map(|(id, n)| matches!(n, hir::Node::Block(_)).then_some(id))?;
    tcx.hir_parent_id_iter(read)
        .take_while(|id| *id != block)
        .last()
}

// A saved index or view names the original allocation. Follow calls to helpers
// that can replace it as well as direct changes in the selecting function.
fn replaces_selection(tcx: TyCtxt<'_>, operations: &FxHashMap<HirId, Operation>) -> bool {
    let mut selections = Vec::new();
    let mut changes = Vec::new();
    for (&id, &op) in operations {
        match op {
            Operation::SaveIndex { last } | Operation::SavedSlice { last } => {
                selections.push((id.owner, tcx.hir_span(id).hi()..tcx.hir_span(last).hi()))
            }
            Operation::Empty if matches!(tcx.def_kind(id.owner.def_id), DefKind::Static { .. }) => {
            }
            Operation::Allocate
            | Operation::CheckedAllocation(_)
            | Operation::CheckedGrowth(_)
            | Operation::Empty
            | Operation::StoreString(_)
            | Operation::AssignBytes
            | Operation::Resize
            | Operation::Release => changes.push(id),
            _ => {}
        }
    }
    // A table may keep a previous allocation's address across replacement.
    // Transient arguments to copying functions do not store the address.
    if operations.values().any(|op| *op == Operation::StoreInTable)
        && changes
            .iter()
            .filter(|id| operations[*id] != Operation::Release)
            .count()
            > 1
    {
        return true;
    }
    if selections.is_empty() {
        return false;
    }
    let mut visited = FxHashSet::default();
    while let Some(id) = changes.pop() {
        if selections
            .iter()
            .any(|(owner, live)| *owner == id.owner && live.contains(&tcx.hir_span(id).lo()))
        {
            return true;
        }
        let def = id.owner.def_id;
        if visited.insert(def) {
            changes.extend(path_uses(tcx, Res::Def(tcx.def_kind(def), def.to_def_id())));
        }
    }
    false
}

fn stores_in_pointer_table(tcx: TyCtxt<'_>, lhs: &Expr<'_>) -> bool {
    let E::Unary(UnOp::Deref, pointer) = lhs.kind else { return false };
    let table = offset_base(pointer);
    table.hir_id != pointer.hir_id
        && tcx.typeck(lhs.hir_id.owner).expr_ty(lhs).is_raw_ptr()
        && utils::hir::local_id(table)
            .is_some_and(|id| matches!(tcx.parent_hir_node(id), hir::Node::LetStmt(_)))
}

// Native printf still consumes a string within the call. Check the actual
// slot, since width and precision arguments also occupy variadic slots.
fn printf_conversion<'tcx>(
    tcx: TyCtxt<'tcx>,
    call: &'tcx Expr<'tcx>,
    arg: HirId,
) -> Option<Conversion> {
    let E::Call(callee, [fmt, args @ ..]) = call.kind else { return None };
    let ty::FnDef(def, _) = *tcx.typeck(call.hir_id.owner).expr_ty(callee).kind() else {
        return None;
    };
    if foreign_name(tcx, call)?.as_str() != "printf"
        || tcx.codegen_fn_attrs(def).link_name.is_some()
    {
        return None;
    }
    let sig = tcx.fn_sig(def).instantiate_identity().skip_binder();
    if !sig.c_variadic || sig.inputs().len() != 1 {
        return None;
    }
    let bytes = literal_format(tcx, uncast(fmt))?;
    let specs = try_parse_specs(std::ffi::CStr::from_bytes_until_nul(bytes).ok()?.to_bytes())?;
    let mut args = args.iter();
    for spec in specs {
        if spec.conversion == Conversion::Percent {
            continue;
        }
        let skip = usize::from(spec.width == Some(Width::Asterisk))
            + usize::from(spec.precision == Some(Width::Asterisk));
        if args.nth(skip)?.hir_id == arg {
            return spec.length.is_none().then_some(spec.conversion);
        }
    }
    None
}

// An integer address can be turned back into an alias. Only keep the
// assignment when all other uses of that local compare or print its value.
fn displayed_address(tcx: TyCtxt<'_>, lhs: &Expr<'_>, pointer: &Expr<'_>) -> bool {
    let Some(id) = local_id(lhs) else { return false };
    let types = tcx.typeck(id.owner);
    if !types.node_type(id).is_integral()
        || types
            .closure_min_captures
            .items()
            .any(|(_, vars)| vars.contains_key(&id))
    {
        return false;
    }
    let E::MethodCall(_, _, [offset], _) = pointer.kind else { return false };
    path_uses(tcx, Res::Local(id)).into_iter().all(|path| {
        if path == lhs.hir_id || path == uncast(offset).hir_id {
            return true;
        }
        let value = enclosing_casts(tcx, tcx.hir_expect_expr(path));
        if !types.expr_ty(value).is_integral() {
            return false;
        }
        let Some(parent) = parent_expr(tcx, value.hir_id) else { return false };
        match parent.kind {
            E::Binary(op, a, b) => {
                op.node.is_comparison()
                    && types.expr_ty(a).is_integral()
                    && types.expr_ty(b).is_integral()
            }
            E::AddrOf(hir::BorrowKind::Ref, Mutability::Not, _) => {
                parent_expr(tcx, parent.hir_id).is_some_and(|e| core_call(tcx, e, "new_display"))
            }
            E::Call(..) => matches!(
                printf_conversion(tcx, parent, value.hir_id),
                Some(Conversion::Int | Conversion::Unsigned)
            ),
            _ => false,
        }
    })
}

fn initial_value(ty: ty::Ty<'_>) -> Option<String> {
    match ty.kind() {
        ty::Int(_) | ty::Uint(_) => Some("0".into()),
        ty::Bool => Some("false".into()),
        ty::Float(_) => Some("0.0".into()),
        ty::RawPtr(_, m) => Some(
            if m.is_mut() {
                "std::ptr::null_mut()"
            } else {
                "std::ptr::null()"
            }
            .into(),
        ),
        ty::Array(t, _) => Some(format!("::std::array::from_fn(|_| {})", initial_value(*t)?)),
        _ => None,
    }
}

// C2Rust often introduces a local around a designated initializer.
fn initializer_fields<'tcx>(init: &'tcx Expr<'tcx>) -> Option<&'tcx [hir::ExprField<'tcx>]> {
    let mut value = init;
    if let E::Block(block, _) = value.kind {
        let [stmt] = block.stmts else { return None };
        let hir::StmtKind::Let(local) = stmt.kind else { return None };
        if local_id(block.expr?)? != local.pat.hir_id {
            return None;
        }
        value = local.init?;
    }
    let E::Struct(_, fields, _) = value.kind else { return None };
    Some(fields)
}

// The expansion of a = b = NULL is two adjacent stores. Follow only
// uninterrupted assignments among sibling fields of this very record.
fn cleared_source(tcx: TyCtxt<'_>, global_id: LocalDefId, assign: &Expr<'_>) -> bool {
    let hir::Node::Stmt(stmt) = tcx.parent_hir_node(assign.hir_id) else { return false };
    let hir::Node::Block(block) = tcx.parent_hir_node(stmt.hir_id) else { return false };
    let field = |e: &Expr<'_>| match e.kind {
        E::Field(base, name) if global(base) == Some(global_id) => Some(name.name),
        _ => None,
    };
    let E::Assign(lhs, rhs, _) = assign.kind else { return false };
    if field(lhs).is_none() {
        return false;
    }
    let Some(mut expected) = field(rhs) else { return false };
    let Some(i) = block.stmts.iter().position(|s| s.hir_id == stmt.hir_id) else {
        return false;
    };
    for prev in block.stmts[..i].iter().rev() {
        let hir::StmtKind::Semi(e) = prev.kind else { return false };
        let E::Assign(dst, val, _) = e.kind else { return false };
        if field(dst) != Some(expected) {
            return false;
        }
        if is_null_pointer(tcx, uncast(val)) {
            return true;
        }
        let Some(next) = field(val) else { return false };
        expected = next;
    }
    false
}

fn stored_string(
    tcx: TyCtxt<'_>,
    src: &Expr<'_>,
    operations: &mut FxHashMap<HirId, Operation>,
) -> bool {
    let value = src.peel_blocks();
    if let E::If(_, yes, Some(no)) = value.kind {
        return stored_string(tcx, yes, operations) && stored_string(tcx, no, operations);
    }
    let Some(plan) = copied_string(tcx, value) else { return false };
    operations.insert(value.hir_id, Operation::StoreString(plan));
    true
}

// Generate one initializer for the record, using None for fields that
// have been converted to independently owned arrays.
fn record_zero<'tcx>(
    tcx: TyCtxt<'tcx>,
    elem: ty::Ty<'tcx>,
    arrays: &FxHashMap<LocalDefId, Array>,
) -> Option<String> {
    let ty::Adt(adt, args) = *elem.kind() else { return None };
    let fields = adt
        .all_fields()
        .map(|field| {
            let init = if arrays.contains_key(&field.did.expect_local()) {
                "None".to_owned()
            } else {
                initial_value(field.ty(tcx, args))?
            };
            Some(format!("{}: {init},", field.ident(tcx)))
        })
        .collect::<Option<String>>()?;
    Some(format!(
        "{} {{ {fields} }}",
        utils::ir::mir_ty_to_string(elem, tcx)
    ))
}

impl Array {
    fn new<'tcx>(
        tcx: TyCtxt<'tcx>,
        id: LocalDefId,
        field: Option<(LocalDefId, Symbol)>,
        pointer: ty::Ty<'tcx>,
    ) -> Option<Self> {
        let ty::RawPtr(elem, Mutability::Mut) = *pointer.kind() else { return None };
        let strings = matches!(elem.kind(),ty::RawPtr(t,Mutability::Mut) if *t==tcx.types.i8);
        let (element, zero) = if strings {
            ("Option<Box<[i8]>>".into(), "None".into())
        } else if elem.is_integral() {
            (elem.to_string(), "0".into())
        } else if let ty::Adt(adt, args) = *elem.kind()
            && adt.did().is_local()
            && adt.is_struct()
            && adt.non_enum_variant().ctor.is_none()
            && args.is_empty()
            && !adt.has_dtor(tcx)
            && adt.repr().pack.is_none()
            && adt
                .all_fields()
                .all(|f| f.vis.is_accessible_from(id.to_def_id(), tcx))
        {
            (
                utils::ir::mir_ty_to_string(elem, tcx),
                record_zero(tcx, elem, &FxHashMap::default())?,
            )
        } else {
            return None;
        };
        Some(Self {
            field,
            element,
            zero,
            bytes: elem == tcx.types.i8 || elem == tcx.types.u8,
            integral: elem.is_integral(),
            strings,
            path: if matches!(tcx.def_kind(tcx.local_parent(id)), DefKind::Fn) {
                tcx.item_name(id.to_def_id()).to_string()
            } else {
                format!("crate::{}", tcx.def_path_str(id.to_def_id()))
            },
        })
    }
}

impl Arrays {
    fn collect<'tcx>(
        &mut self,
        tcx: TyCtxt<'tcx>,
        id: LocalDefId,
        uses: &[HirId],
        record_users: &FxHashMap<LocalDefId, FxHashSet<LocalDefId>>,
    ) {
        let ty = tcx.type_of(id).instantiate_identity();
        let Some(body) = tcx.hir_maybe_body_owned_by(id) else { return };
        let init = body.value;
        let ty::Adt(adt, args) = *ty.kind() else {
            if is_null_pointer(tcx, uncast(init))
                && let Some(array) = Array::new(tcx, id, None, ty)
            {
                self.collect_owner(tcx, id, uses, id, array, None);
            }
            return;
        };
        // A private record used by one global can own several independent
        // arrays. Key each owner by the field, not the enclosing record.
        let Some(record) = adt.did().as_local() else { return };
        if !adt.is_struct()
            || !args.is_empty()
            || adt.has_dtor(tcx)
            || tcx.type_is_copy_modulo_regions(ty::TypingEnv::post_analysis(tcx, id), ty)
            || !record_users
                .get(&record)
                .is_some_and(|users| users.len() == 1 && users.contains(&id))
        {
            return;
        }
        let Some(fields) = initializer_fields(init) else { return };
        for field in adt.all_fields() {
            if let Some(value) = fields.iter().find(|f| f.ident.name == field.name)
                && is_null_pointer(tcx, uncast(value.expr))
                && let Some(array) =
                    Array::new(tcx, id, Some((record, field.name)), field.ty(tcx, args))
            {
                self.collect_owner(
                    tcx,
                    id,
                    uses,
                    field.did.expect_local(),
                    array,
                    Some(value.expr.hir_id),
                );
            }
        }
    }

    fn collect_owner(
        &mut self,
        tcx: TyCtxt<'_>,
        id: LocalDefId,
        uses: &[HirId],
        key: LocalDefId,
        array: Array,
        initializer: Option<HirId>,
    ) -> bool {
        let mut operations = FxHashMap::default();
        if let Some(init) = initializer {
            operations.insert(init, Operation::Empty);
        }
        for &path in uses {
            if tcx.hir_is_inside_const_context(path) {
                return false;
            }
            let base = if let Some((_, field)) = array.field {
                let Some(e) = parent_expr(tcx, path) else { return false };
                let E::Field(_, f) = e.kind else { return false };
                if field != f.name {
                    continue;
                }
                e
            } else {
                tcx.hir_expect_expr(path)
            };
            if !array.plan(tcx, id, base, &mut operations) {
                return false;
            }
        }
        self.accept(tcx, key, array, operations)
    }

    fn accept(
        &mut self,
        tcx: TyCtxt<'_>,
        key: LocalDefId,
        array: Array,
        operations: FxHashMap<HirId, Operation>,
    ) -> bool {
        if !operations.values().any(|op| {
            matches!(
                op,
                Operation::Index { .. }
                    | Operation::Slot { .. }
                    | Operation::Cursor
                    | Operation::StoreString(_)
            )
        }) || !operations.values().any(|op| {
            matches!(
                op,
                Operation::Allocate
                    | Operation::Resize
                    | Operation::CheckedAllocation(_)
                    | Operation::CheckedGrowth(_)
                    | Operation::StoreString(_)
            )
        }) || replaces_selection(tcx, &operations)
        {
            return false;
        }
        self.owners.insert(key, array);

        for (expr, op) in operations {
            if op == Operation::RawNull {
                self.operations.entry(expr).or_insert((key, op));
            } else {
                self.operations.insert(expr, (key, op));
            }
        }
        true
    }

    // An array of records can own another allocation in each row. Only
    // promote a field if every use selects a row of this same table. This
    // lets the normal array planner handle growth, cleanup and byte views.
    fn collect_row_fields<'tcx>(&mut self, tcx: TyCtxt<'tcx>, uses: &Uses<'tcx>) {
        for &id in uses.statics.keys() {
            if !self.owners.contains_key(&id) {
                continue;
            }
            let pointer = tcx.type_of(id).instantiate_identity();
            let ty::RawPtr(elem, _) = *pointer.kind() else { continue };
            let ty::Adt(adt, args) = *elem.kind() else { continue };
            let Some(record) = adt.did().as_local() else { continue };
            // Another owner of this type would require updating its row
            // initializer as well, even if it never projects this field.
            if uses.constructors.contains(&record)
                || self.owners.keys().any(|&other| {
                    other != id && tcx.type_of(other).instantiate_identity() == pointer
                })
                || tcx.type_is_copy_modulo_regions(ty::TypingEnv::post_analysis(tcx, id), elem)
            {
                continue;
            }
            for field in adt.all_fields() {
                let key = field.did.expect_local();
                let projection = (record, field.name);
                let Some(paths) = uses.fields.get(&projection) else { continue };
                let Some(array) = Array::new(tcx, id, Some(projection), field.ty(tcx, args)) else {
                    continue;
                };
                let mut ops = FxHashMap::default();
                let mut mutable = Vec::new();
                let supported = paths.iter().all(|&path| {
                    let base = tcx.hir_expect_expr(path);
                    let E::Field(row, _) = base.kind else { unreachable!() };
                    let Some((table, Operation::Index { .. } | Operation::Slot { .. })) =
                        self.operations.get(&row.hir_id)
                    else {
                        return false;
                    };
                    if *table != id || !array.plan(tcx, id, base, &mut ops) {
                        return false;
                    }
                    // Writing through a pointer field needs mutable access to
                    // the selected row even though the pointer itself stays put.
                    if std::iter::once(path)
                        .chain(tcx.hir_parent_id_iter(path))
                        .find_map(|h| ops.get(&h))
                        .is_some_and(Operation::writes)
                    {
                        mutable.push(row.hir_id);
                    }
                    true
                });
                if !supported
                    || ops.values().any(|op| {
                        matches!(
                            op,
                            Operation::SaveIndex { .. } | Operation::SavedSlice { .. }
                        )
                    })
                    || !self.accept(tcx, key, array, ops)
                {
                    continue;
                }
                for row in mutable {
                    match &mut self.operations.get_mut(&row).unwrap().1 {
                        Operation::Index { write } | Operation::Slot { write } => *write = true,
                        _ => unreachable!(),
                    }
                }
            }
            self.owners.get_mut(&id).unwrap().zero = record_zero(tcx, elem, &self.owners).unwrap();
        }
    }

    fn rewrite_item(&self, id: LocalDefId, item: &mut ast::Item) {
        match &mut item.kind {
            ast::ItemKind::Static(s) => {
                let Some(array) = self.owners.get(&id) else { return };
                s.ty = P(utils::ty!("Option<Box<[{}]>>", array.element));
                s.expr = Some(P(expr!("None")));
            }
            ast::ItemKind::Struct(_, _, ast::VariantData::Struct { fields, .. }) => {
                for array in self.owners.values() {
                    if let Some((record, name)) = array.field
                        && record == id
                    {
                        let f = fields
                            .iter_mut()
                            .find(|f| f.ident.unwrap().name == name)
                            .unwrap();
                        f.ty = P(utils::ty!("Option<Box<[{}]>>", array.element));
                    }
                }
            }
            _ => {}
        }
    }
}

impl Operation {
    fn writes(&self) -> bool {
        matches!(
            self,
            Self::Index { write: true }
                | Self::RawRead
                | Self::StorePointer
                | Self::StoreInTable
                | Self::CopyBytes
                | Self::Zero
                | Self::Fill
                | Self::Release
        )
    }
}

fn string_read(tcx: TyCtxt<'_>, call: &Expr<'_>, value: HirId) -> bool {
    let E::Call(_, args) = call.kind else { return false };
    match (foreign_name(tcx, call).as_ref().map(Symbol::as_str), args) {
        (Some("strlen"), [p])
        | (Some("strcpy"), [_, p])
        | (Some("strncpy"), [_, p, _])
        | (Some("fputs"), [p, _]) => p.hir_id == value,
        (Some("strcmp"), [a, b]) => a.hir_id == value || b.hir_id == value,
        _ => false,
    }
}

impl Array {
    // Only change the storage when every pointer use is accounted for. A
    // local slice or cursor needs a borrow that outlives its initializer.
    fn plan<'tcx>(
        &self,
        tcx: TyCtxt<'tcx>,
        id: LocalDefId,
        base: &'tcx Expr<'tcx>,
        operations: &mut FxHashMap<HirId, Operation>,
    ) -> bool {
        use Operation::*;
        let root = utils::hir::lhs_base(base).hir_id;
        let owner = root.owner.def_id;
        let types = tcx.typeck(owner);
        let same_array = |arg| {
            let mut arg = uncast(arg);
            if let E::AddrOf(_, _, place) = arg.kind
                && let E::Unary(UnOp::Deref, pointer) = place.kind
            {
                arg = pointer;
            }
            let arg = offset_base(arg);
            // A reallocation through a saved row selector must use that
            // same local on both sides.
            if let (E::Field(a, x), E::Field(b, y)) = (arg.kind, base.kind)
                && let (E::Unary(UnOp::Deref, a), E::Unary(UnOp::Deref, b)) = (a.kind, b.kind)
            {
                return x.name == y.name && local_id(a).is_some_and(|p| local_id(b) == Some(p));
            }
            global(utils::hir::lhs_base(arg)) == Some(id)
                && match (self.field, arg.kind) {
                    (Some((_, f)), E::Field(_, name)) => f == name.name,
                    (None, E::Path(_)) => true,
                    _ => false,
                }
        };
        let mut e = base;
        if let Some(parent) = parent_expr(tcx, e.hir_id)
            && offset_base(parent).hir_id == e.hir_id
        {
            e = parent;
        }
        // C2Rust spells &a[i] as a reborrow of the offset pointer. Follow
        // it only when it goes back to a raw pointer, leaving references
        // to the existing borrow and escape checks.
        if let Some(place) = parent_expr(tcx, e.hir_id)
            && matches!(place.kind, E::Unary(UnOp::Deref, _))
            && let Some(addr) = parent_expr(tcx, place.hir_id)
            && matches!(addr.kind, E::AddrOf(..))
            && types.expr_ty(enclosing_casts(tcx, addr)).is_raw_ptr()
        {
            e = addr;
        }
        let e = enclosing_casts(tcx, e);
        // Dropping a cast between pointer types is only harmless when the
        // slice elements still have the same type and offset units.
        let same_element = matches!(
            (types.expr_ty(base).kind(), types.expr_ty(e).kind()),
            (ty::RawPtr(a, _), ty::RawPtr(b, _)) if a == b
        );
        if self.strings
            && e.hir_id != base.hir_id
            && !matches!(
                parent_expr(tcx, e.hir_id).map(|p| p.kind),
                Some(E::Unary(UnOp::Deref, _)) | Some(E::Call(..))
            )
        {
            return false;
        }
        if !self.strings && same_element && saved_index(tcx, base, e, operations).is_some() {
            return true;
        }
        if let hir::Node::LetStmt(local) = tcx.parent_hir_node(e.hir_id)
            && !self.strings
            && same_element
            && local.ty.is_none()
            && let hir::PatKind::Binding(_, binding, _, _) = local.pat.kind
        {
            let paths = path_uses(tcx, Res::Local(binding));
            let Some(last) = paths.last().and_then(|&p| selection_end(tcx, e.hir_id, p)) else {
                return false;
            };
            for path in paths {
                let Some(parent) = parent_expr(tcx, path) else { return false };
                if offset_base(parent).hir_id == path
                    && let E::MethodCall(_, _, [offset], _) = parent.kind
                    && !matches!(uncast(offset).kind, E::Unary(UnOp::Neg, _))
                    && eval_to_int(offset, tcx).is_none_or(|n| n >= 0)
                    && let Some(index) = parent_expr(tcx, parent.hir_id)
                    && matches!(index.kind, E::Unary(UnOp::Deref, _))
                    && !is_lhs(index, tcx)
                {
                    operations.insert(index.hir_id, LocalIndex);
                } else if core_call(tcx, parent, "from_raw_parts") {
                    operations.insert(parent.hir_id, Prefix);
                } else {
                    return false;
                }
            }
            operations.insert(e.hir_id, SavedSlice { last });
            return true;
        }
        let Some(parent) = parent_expr(tcx, e.hir_id) else { return false };
        let mut target = parent.hir_id;
        let operation = match parent.kind {
            E::Unary(UnOp::Deref, _) if !matches!(e.kind, E::Cast(..)) => {
                if self.strings {
                    let Some(usage) = parent_expr(tcx, parent.hir_id) else { return false };
                    match usage.kind {
                        E::Assign(lhs, rhs, _) if lhs.hir_id == parent.hir_id => {
                            let Some(plan) = copied_string(tcx, rhs) else { return false };
                            operations.insert(rhs.hir_id, StoreString(plan));
                        }
                        E::MethodCall(m, _, [], _) if m.ident.as_str() == "is_null" => {
                            operations.insert(usage.hir_id, IsEmpty);
                        }
                        E::Call(..) if string_read(tcx, usage, parent.hir_id) => {
                            operations.insert(parent.hir_id, ReadStringSlot);
                            return true;
                        }
                        E::Call(_, [ptr, _])
                            if parent.hir_id == ptr.hir_id && is_shared_cursor(tcx, usage) =>
                        {
                            operations.insert(usage.hir_id, Cursor);
                        }
                        E::Call(_, [ptr, n])
                            if parent.hir_id == ptr.hir_id
                                && core_call(tcx, usage, "from_raw_parts")
                                && eval_to_int(n, tcx) == Some(2_000_000) =>
                        {
                            operations.insert(usage.hir_id, Slice);
                        }
                        _ => return false,
                    }
                }
                if let Some(addr) = address_of_place(tcx, parent) {
                    let E::AddrOf(kind, mutability, place) = addr.kind else { unreachable!() };
                    if place.hir_id == parent.hir_id
                        && saved_index(tcx, base, enclosing_casts(tcx, addr), operations).is_some()
                    {
                        return true;
                    }
                    if kind != hir::BorrowKind::Ref
                        || mutability.is_mut()
                        || !tcx.typeck(owner).expr_ty_adjusted(addr).is_ref()
                        || !matches!(
                            parent_expr(tcx, addr.hir_id).map(|p| p.kind),
                            Some(E::Call(..))
                        )
                    {
                        return false;
                    }
                }
                Index {
                    write: is_lhs(parent, tcx),
                }
            }
            E::MethodCall(method, recv, args, _) => match (method.ident.as_str(), args) {
                ("is_null", []) if e.hir_id == base.hir_id => IsEmpty,
                ("as_ref", []) if same_element && !self.strings => Get,
                ("offset_from", [_])
                    if recv.hir_id != e.hir_id
                        && same_element
                        && self.bytes
                        && tcx.typeck(owner).expr_ty(recv).is_raw_ptr() =>
                {
                    Distance
                }
                _ => return false,
            },
            E::Assign(lhs, rhs, _)
                if lhs.hir_id == base.hir_id
                    && self.bytes
                    && matches!(uncast(rhs).kind, E::Lit(lit)
                        if matches!(&lit.node, ast::LitKind::ByteStr(bytes, _) if !bytes.is_empty())) =>
            {
                AssignBytes
            }
            E::Assign(lhs, rhs, _) if lhs.hir_id == base.hir_id => {
                if self.field.is_some() && self.element == "i8" {
                    if is_null_pointer(tcx, uncast(rhs)) || cleared_source(tcx, id, parent) {
                        operations.insert(rhs.hir_id, Empty);
                        return true;
                    }
                    if stored_string(tcx, rhs, operations) {
                        return true;
                    }
                }
                let call = uncast(rhs);
                let E::Call(_, args) = call.kind else { return false };
                match (foreign_name(tcx, call).as_ref().map(Symbol::as_str), args) {
                    (Some("malloc"), [_]) => Allocate,
                    (None, _) => {
                        if let Some(plan) = growth::checked_allocation(tcx, call) {
                            CheckedAllocation(plan)
                        } else if let [p, ..] = args
                            && same_array(p)
                            && matches!(uncast(p).kind, E::Path(_) | E::Field(..))
                            && let Some(plan) = growth::checked_growth(tcx, call)
                        {
                            CheckedGrowth(plan)
                        } else {
                            return false;
                        }
                    }
                    (Some("realloc"), [p, _])
                        if same_array(p) && matches!(uncast(p).kind, E::Path(_) | E::Field(..)) =>
                    {
                        Resize
                    }
                    _ => return false,
                }
            }
            E::Assign(_, rhs, _)
                if rhs.hir_id == base.hir_id && cleared_source(tcx, id, parent) =>
            {
                // The receiving field may be kept raw for independent reasons.
                operations.insert(rhs.hir_id, RawNull);
                return true;
            }
            E::Assign(lhs, rhs, _)
                if rhs.hir_id == e.hir_id
                    && types.expr_ty(e).is_integral()
                    && displayed_address(tcx, lhs, uncast(e)) =>
            {
                target = uncast(e).hir_id;
                Address
            }
            // A local table of raw pointers can keep using the allocation
            // address. The boxed slice stays owned by the thread local.
            E::Assign(lhs, _, _)
                if self.field.is_none()
                    && self.bytes
                    && e.hir_id == base.hir_id
                    && stores_in_pointer_table(tcx, lhs) =>
            {
                target = base.hir_id;
                StoreInTable
            }
            E::Call(_, args) => {
                let discarded = matches!(tcx.parent_hir_node(parent.hir_id), hir::Node::Stmt(_));
                let byte_destination =
                    discarded && self.bytes && args.first().is_some_and(|d| d.hir_id == e.hir_id);
                match (foreign_name(tcx, parent).as_ref().map(Symbol::as_str), args) {
                    _ if self.element == "i8" && string_read(tcx, parent, base.hir_id) => {
                        target = base.hir_id;
                        ReadString
                    }
                    (Some("free"), [_]) if uncast(e).hir_id == base.hir_id => Release,
                    (symbol, [p, ..])
                        if p.hir_id == e.hir_id
                            && (symbol == Some("realloc")
                                || growth::checked_growth(tcx, parent).is_some()) =>
                    {
                        let rhs = enclosing_casts(tcx, parent);
                        return matches!(
                            parent_expr(tcx, rhs.hir_id).map(|e| e.kind),
                            Some(E::Assign(lhs, _, _)) if same_array(lhs)
                        );
                    }
                    (Some("memset"), [dst, byte, _])
                        if dst.hir_id == e.hir_id
                            && self.integral
                            && eval_to_int(byte, tcx) == Some(0)
                            && discarded =>
                    {
                        Zero
                    }
                    (Some("memset"), [_, _, _]) if byte_destination => Fill,
                    (Some("memcpy"), [dst, src, _]) if byte_destination => {
                        let src = uncast(src);
                        if let E::MethodCall(method, array, [], _) = src.kind
                            && method.ident.as_str() == "as_ptr"
                            && let ty::Array(elem, _) | ty::Slice(elem) =
                                types.expr_ty(array).peel_refs().kind()
                            && let ty::RawPtr(dest, _) = types.expr_ty(base).kind()
                            && elem == dest
                            && let Some(def) = types.type_dependent_def_id(src.hir_id)
                            && tcx.crate_name(def.krate).as_str() == "core"
                        {
                            CopyBytes
                        } else if matches!(src.kind, E::Lit(lit) if matches!(lit.node, ast::LitKind::ByteStr(..)))
                        {
                            CopyBytes
                        } else if !same_array(src)
                            && types.expr_ty(src).is_raw_ptr()
                            && matches!(
                                types.expr_ty(uncast(dst)).kind(),
                                ty::RawPtr(_, Mutability::Mut)
                            )
                            && !matches!(src.kind, E::MethodCall(..))
                        {
                            target = uncast(dst).hir_id;
                            StorePointer
                        } else {
                            return false;
                        }
                    }
                    (Some("memcmp"), [a, b, _]) if self.bytes && same_array(a) && same_array(b) => {
                        Compare
                    }
                    (Some("memcmp"), [src, _, _]) | (Some("memcmp" | "memcpy"), [_, src, _])
                        if src.hir_id == e.hir_id
                            && self.bytes
                            && matches!(
                                types.expr_ty_adjusted(src).kind(),
                                ty::RawPtr(_, Mutability::Not)
                            ) =>
                    {
                        target = uncast(e).hir_id;
                        Address
                    }
                    (Some("read"), [_, dst, _]) if dst.hir_id == e.hir_id && self.bytes => {
                        if !tcx.typeck(owner).expr_ty(parent).is_signed() {
                            return false;
                        }
                        RawRead
                    }
                    (Some("strcpy" | "strcat"), [_, _]) | (Some("strncpy"), [_, _, _])
                        if byte_destination =>
                    {
                        target = uncast(e).hir_id;
                        StorePointer
                    }
                    (Some("strrchr" | "strchr"), [src, _])
                        if src.hir_id == e.hir_id
                            && self.bytes
                            && matches!(parent_expr(tcx, parent.hir_id).map(|e| e.kind),
                            Some(E::MethodCall(m, _, [arg], _))
                            if m.ident.as_str() == "offset_from" && same_array(arg)) =>
                    {
                        target = uncast(e).hir_id;
                        Address
                    }
                    (Some("printf"), _)
                        if self.bytes
                            && same_element
                            && printf_conversion(tcx, parent, e.hir_id)
                                == Some(Conversion::Str) =>
                    {
                        target = e.hir_id;
                        Address
                    }
                    (None, [p, n]) if p.hir_id == e.hir_id && same_element && !self.strings => {
                        if core_call(tcx, parent, "from_raw_parts") {
                            operations.insert(
                                target,
                                if eval_to_int(n, tcx) == Some(2_000_000) {
                                    Slice
                                } else {
                                    BoundedSlice
                                },
                            );
                            return true;
                        }
                        if !is_shared_cursor(tcx, parent) {
                            return false;
                        }
                        Cursor
                    }
                    _ => return false,
                }
            }
            _ => return false,
        };
        operations.insert(target, operation);
        true
    }
}

fn array_pointer(expr: &ast::Expr) -> &ast::Expr {
    let e = unwrap_cast_and_paren(expr);
    if let A::AddrOf(_, _, place) = &e.kind
        && let A::Unary(UnOp::Deref, pointer) = &unwrap_cast_and_paren(place).kind
    {
        unwrap_cast_and_paren(pointer)
    } else {
        e
    }
}

fn array_index(expr: &ast::Expr) -> (String, String) {
    let e = array_pointer(expr);
    if let A::MethodCall(call) = &e.kind
        && matches!(call.seg.ident.as_str(), "offset" | "add")
    {
        (
            format!("({})", print(&call.receiver)),
            format!("({}) as usize", print(&call.args[0])),
        )
    } else {
        (format!("({})", print(e)), "0".into())
    }
}

fn suffix(expr: &ast::Expr, write: bool) -> String {
    let (array, index) = array_index(expr);
    let access = if write { "as_mut" } else { "as_ref" };
    format!("{array}.{access}().unwrap()[{index}..]")
}

impl Arrays {
    fn rewrite_local(&mut self, id: HirId, local: &mut ast::Local) {
        if let Some((_, Operation::IndexLocal { delayed })) = self.operations.remove(&id) {
            local.ty = Some(P(utils::ty!("usize")));
            if delayed {
                local.kind = ast::LocalKind::Init(P(expr!("0")));
            }
        }
    }

    // Keep the original index AST so any nested static reads are still visited.
    fn select_index(&mut self, id: HirId, e: &mut ast::Expr) {
        if !matches!(
            self.operations.get(&id),
            Some((_, Operation::SaveIndex { .. }))
        ) {
            return;
        }
        self.operations.remove(&id);
        let pointer = array_pointer(e);
        e.kind = if let A::MethodCall(call) = &pointer.kind {
            A::Cast(call.args[0].clone(), P(utils::ty!("usize")))
        } else {
            expr!("0usize").kind
        };
    }

    fn rewrite(&mut self, tcx: TyCtxt<'_>, id: HirId, e: &mut ast::Expr) {
        use Operation::*;
        let Some((owner, op)) = self.operations.remove(&id) else { return };
        let array = &self.owners[&owner];
        let zero = &array.zero;
        *e = match (&e.kind, op) {
            (A::MethodCall(m), Advance) => {
                let receiver = print(&m.receiver);
                let amount = print(&m.args[0]);
                expr!("({receiver}).wrapping_add_signed(({amount}) as isize)")
            }
            (_, Slot { write }) => {
                let field = array
                    .field
                    .map(|(_, f)| format!(".{f}"))
                    .unwrap_or_default();
                let index = if let A::Unary(UnOp::Deref, p) = &e.kind {
                    print(p)
                } else {
                    print(e)
                };
                let access = if write { "as_mut" } else { "as_ref" };
                expr!("{}{field}.{access}().unwrap()[{index}]", array.path)
            }
            (A::Call(_, args), Slice) => expr!("&{}", suffix(&args[0], false)),
            (A::Call(_, args), BoundedSlice) => {
                expr!("&{}[..{}]", suffix(&args[0], false), print(&args[1]))
            }

            (_, Empty) => expr!("None"),
            (_, RawNull) => expr!("std::ptr::null_mut()"),
            (_, ReadString) => expr!("({}).as_deref().unwrap().as_ptr()", print(e)),
            (_, StoreString(plan)) => {
                self.growth.insert(plan.did);
                render_copied_string(tcx, plan, e)
            }
            (A::Assign(lhs, rhs, _), AssignBytes) => {
                self.bytemuck = true;
                expr!(
                    "{} = Some(Box::from(bytemuck::cast_slice::<_, {}>({})))",
                    print(lhs),
                    array.element,
                    print(unwrap_cast_and_paren(rhs))
                )
            }
            (A::Assign(lhs, rhs, _), CheckedAllocation(plan)) => {
                self.growth.insert(plan.did);
                let allocated = plan.render(tcx, unwrap_cast_and_paren(rhs), zero);
                expr!("{} = Some({})", print(lhs), print(&allocated))
            }
            (A::Assign(lhs, rhs, _), CheckedGrowth(plan)) => {
                self.growth.insert(plan.did);
                let place = print(lhs);
                let grown = plan.render(
                    tcx,
                    unwrap_cast_and_paren(rhs),
                    &format!("{place}.take()"),
                    zero,
                );
                expr!("{place} = Some({})", print(&grown))
            }
            (A::Assign(lhs, rhs, _), Allocate | Resize) => {
                let A::Call(_, args) = &unwrap_cast_and_paren(rhs).kind else { unreachable!() };
                let mut size = format!("({}) as usize", print(args.last().unwrap()));
                if !array.bytes {
                    let original = if array.strings {
                        "*mut i8"
                    } else {
                        &array.element
                    };
                    size = format!("({size}) / ::core::mem::size_of::<{original}>()");
                }
                let place = print(lhs);
                let prior = if op == Allocate {
                    "::std::vec::Vec::new()".to_string()
                } else {
                    format!("{place}.take().unwrap_or_default().into_vec()")
                };
                expr!(
                    "{place} = {{
                        let __count = {size};
                        let mut __values = {prior};
                        if __values.try_reserve_exact(__count.saturating_sub(__values.len())).is_err() {{
                            None
                        }} else {{
                            __values.resize_with(__count, || {zero});
                            Some(__values.into_boxed_slice())
                        }}
                    }}"
                )
            }
            (A::Call(_, args), Release) => {
                expr!("{} = None", print(unwrap_cast_and_paren(&args[0])))
            }
            (A::MethodCall(call), IsEmpty) => expr!("({}).is_none()", print(&call.receiver)),
            (A::Unary(UnOp::Deref, pointer), Index { write }) => {
                let (array, index) = array_index(pointer);
                let access = if write { "as_mut" } else { "as_ref" };
                expr!("{array}.{access}().unwrap()[{index}]")
            }
            (A::Unary(UnOp::Deref, pointer), ReadStringSlot) => {
                let (array, index) = array_index(pointer);
                expr!("{array}.as_ref().unwrap()[{index}].as_deref().unwrap().as_ptr()")
            }
            (A::Unary(UnOp::Deref, pointer), LocalIndex) => {
                let (array, index) = array_index(pointer);
                expr!("{array}[{index}]")
            }
            (A::MethodCall(call), Get) => {
                let (array, index) = array_index(&call.receiver);
                expr!("{array}.as_deref().unwrap_or(&[]).get({index})")
            }
            (A::Call(_, args), Zero) => {
                let s = suffix(&args[0], true);
                let n = format!("({}) as usize", print(&args[2]));
                self.bytemuck = true;
                expr!("bytemuck::cast_slice_mut::<_, u8>(&mut {s})[..{n}].fill(0)")
            }
            (A::Call(_, args), Fill) => {
                let s = suffix(&args[0], true);
                let byte = &array.element;
                expr!(
                    "{s}[..({}) as usize].fill(({}) as {byte})",
                    print(&args[2]),
                    print(&args[1])
                )
            }
            (A::Call(_, args), CopyBytes) => {
                let src = unwrap_cast_and_paren(&args[1]);
                let src = if let A::MethodCall(call) = &src.kind {
                    print(&call.receiver)
                } else {
                    self.bytemuck = true;
                    format!(
                        "bytemuck::cast_slice::<_, {}>({})",
                        array.element,
                        print(src)
                    )
                };
                let dst = suffix(&args[0], true);
                let n = print(&args[2]);
                expr!(
                    "{{
                    let __n = ({n}) as usize;
                    {dst}[..__n].copy_from_slice(&({src})[..__n])
                }}"
                )
            }
            (A::Call(_, args), Compare) => {
                self.bytemuck = true;
                let a = suffix(&args[0], false);
                let b = suffix(&args[1], false);
                let n = format!("({}) as usize", print(&args[2]));
                expr!("{{
                    let __n = {n};
                    bytemuck::cast_slice::<_, u8>(&{a})[..__n].cmp(&bytemuck::cast_slice::<_, u8>(&{b})[..__n]) as i32
                }}")
            }
            (A::Call(func, args), RawRead) => {
                expr!(
                    "{}({}, {}.as_mut_ptr() as *mut _, {})",
                    print(func),
                    print(&args[0]),
                    suffix(&args[1], true),
                    print(&args[2])
                )
            }
            (_, Slice | SavedSlice { .. }) => expr!("&{}", suffix(e, false)),
            (A::Call(_, args), Prefix) => expr!("&({})[..{}]", print(&args[0]), print(&args[1])),
            (A::Call(_, args), Cursor) => expr!(
                "crate::slice_cursor::SliceCursor::new(&{})",
                suffix(&args[0], false)
            ),
            (A::MethodCall(call), Distance) => expr!(
                "({}).addr().wrapping_sub({}.as_ptr().addr()) as isize",
                print(&call.receiver),
                suffix(&call.args[0], false)
            ),
            (_, Address) => expr!("{}.as_ptr()", suffix(e, false)),
            (_, StorePointer | StoreInTable) => expr!("{}.as_mut_ptr()", suffix(e, true)),
            _ => unreachable!(),
        };
    }
}

#[cfg(test)]
mod tests {
    fn run_test(code: &str, includes: &[&str], excludes: &[&str]) {
        let s = utils::compilation::run_compiler_on_str(code, super::rewrite_global_arrays)
            .unwrap()
            .map_or_else(|| code.to_owned(), |(source, _)| source);
        utils::compilation::run_compiler_on_str(&s, utils::type_check).expect(&s);
        for include in includes {
            assert!(s.contains(include), "Expected to find `{include}` in:\n{s}");
        }
        for exclude in excludes {
            assert!(
                !s.contains(exclude),
                "Expected not to find `{exclude}` in:\n{s}"
            );
        }
    }

    #[test]
    fn owns_indexed_heap_storage_and_borrows_read_only_suffixes() {
        run_test(
            r#"
extern "C" {
    fn malloc(size: usize) -> *mut u8;
    fn free(ptr: *mut u8);
    fn memcmp(l: *const u8, r: *const u8, size: usize) -> i32;
}
static mut BYTES: *mut u8 = std::ptr::null_mut();
unsafe fn update(i: usize) -> i32 {
    BYTES = malloc(32);
    if BYTES.is_null() { return -1; }
    *BYTES.add(i) = *BYTES.offset(0);
    let ordering = memcmp(BYTES.add(i), BYTES, 1);
    free(BYTES);
    ordering
}
unsafe fn scan(at: usize, n: usize) -> u8 {
    let ptr = BYTES.add(at);
    let bytes = std::slice::from_raw_parts(ptr, n);
    *ptr.add(n - 1) ^ bytes[0]
}
"#,
            &[
                "static mut BYTES: Option<Box<[u8]>> = None",
                "as_mut().unwrap()",
                ".is_none()",
                "cast_slice",
                "as_ref().unwrap()",
            ],
            &[
                "BYTES.add(",
                "BYTES.offset(",
                "from_raw_parts(",
                "free(BYTES",
            ],
        );
    }

    #[test]
    fn reborrowed_offsets_use_the_same_byte_ranges() {
        run_test(
            r#"
use core::ffi::c_void;
extern "C" {
    fn malloc(size: usize) -> *mut i8;
    fn read(fd: i32, dst: *mut c_void, n: usize) -> isize;
    fn memcmp(l: *const c_void, r: *const c_void, n: usize) -> i32;
}
static mut BYTES: *mut i8 = std::ptr::null_mut();
unsafe fn update(i: isize) -> i32 {
    BYTES = malloc(32);
    *BYTES = 1;
    read(0, &mut *BYTES.offset(i) as *mut i8 as *mut _, 3);
    memcmp(&mut *BYTES.offset(i) as *mut i8 as *const _,
           &mut *BYTES.add(4) as *mut i8 as *const _, 3)
}
unsafe fn scan(at: usize, n: usize) -> i8 {
    let p = (&mut *BYTES.add(at) as *mut i8) as *const i8;
    let bytes = std::slice::from_raw_parts(p, n);
    *p.add(n - 1) ^ bytes[0]
}
"#,
            &[
                "Box<[i8]>",
                ".as_mut_ptr()",
                ".cmp(",
                "(at) as usize..",
                "bytes[0]",
            ],
            &[
                "BYTES.add(",
                "BYTES.offset(",
                "from_raw_parts(",
                "&mut *BYTES",
            ],
        );
    }

    #[test]
    fn copy_fixed_bytes_into_an_owned_buffer() {
        let code = r#"
use core::ffi::c_void;
extern "C" {
    fn malloc(size: usize) -> *mut i8;
    fn memcpy(dst: *mut c_void, src: *const c_void, n: usize) -> *mut c_void;
}
static mut BUFFER: *mut i8 = std::ptr::null_mut();
unsafe fn update(i: usize) -> i8 {
    static mut PREFIX: [i8; 4] = [0; 4];
    BUFFER = malloc(32);
    memcpy(BUFFER.add(i) as *mut _, PREFIX.as_ptr() as *const _, core::mem::size_of::<[i8; 4]>());
    *BUFFER.add(i)
}
"#;
        run_test(
            code,
            &["Box<[i8]>", "static mut PREFIX:", "copy_from_slice("],
            &["BUFFER.add(", "PREFIX.as_ptr()"],
        );
        for excluded in [
            code.replace("memcpy(BUFFER", "let p = memcpy(BUFFER"),
            code.replace("PREFIX: [i8;", "PREFIX: [i16;"),
        ] {
            run_test(&excluded, &["malloc(32)"], &["Box<[i8]>"]);
        }
    }

    #[test]
    fn read_only_byte_arguments_survive_a_switch_from_literal_to_heap() {
        let code = r#"
use core::ffi::c_void;
extern "C" {
    fn malloc(size: usize) -> *mut i8;
    fn memcpy(dst: *mut c_void, src: *const c_void, n: usize) -> *mut c_void;
    fn memcmp(a: *const c_void, b: *const c_void, n: usize) -> i32;
}
static mut INPUT: *mut i8 = std::ptr::null_mut();
unsafe fn update(dst: *mut c_void) -> i32 {
    INPUT = b"abc\0" as *const u8 as *mut i8;
    memcpy(dst, INPUT.add(1) as *const _, 2);
    INPUT = malloc(32);
    *INPUT = 1;
    memcmp(INPUT as *const _, dst, 1);
    memcmp(dst, INPUT as *const _, 1)
}
"#;
        run_test(
            code,
            &[
                "Box<[i8]>",
                "Box::from(bytemuck::cast_slice",
                ".as_ptr() as *const _",
            ],
            &["INPUT.add(", "malloc(32)"],
        );
        let escaped = code.replace(
            "memcpy(dst,",
            "let p = dst as *mut *mut i8; *p.add(0) = INPUT; memcpy(dst,",
        );
        for src in [
            &escaped,
            &escaped.replace(r#"b"abc\0" as *const u8 as *mut i8"#, "malloc(4)"),
        ] {
            run_test(src, &["malloc(32)"], &["Box<[i8]>"]);
        }
    }

    #[test]
    fn native_printf_borrows_an_offset_for_string_slots_only() {
        let code = r#"
extern "C" {
    fn malloc(n: usize) -> *mut i8;
    fn printf(fmt: *const i8, ...) -> i32;
}
static mut TEXT: *mut i8 = std::ptr::null_mut();
unsafe fn print(i: usize) {
    TEXT = malloc(20);
    *TEXT = 0;
    printf(b"%d %% %*.*s\0" as *const u8 as *const i8, 1, 2, 3, &mut *TEXT.add(i) as *mut i8);
}
"#;
        run_test(
            code,
            &[
                "Box<[i8]>",
                "TEXT).as_ref().unwrap()",
                "(i) as usize..].as_ptr()",
            ],
            &["TEXT.add(", "printf(TEXT"],
        );
        for excluded in [
            code.replace("%*.*s", "%*.*n"),
            code.replace("%*.*s", "%*.*ls"),
            code.replace("fn printf", "#[link_name = \"other\"] fn printf"),
        ] {
            run_test(&excluded, &["malloc(20)"], &["Box<[i8]>"]);
        }
    }

    #[test]
    fn an_address_printed_as_an_integer_does_not_escape() {
        let code = r#"
extern "C" {
    fn malloc(size: usize) -> *mut i64;
    fn printf(fmt: *const i8, ...) -> i32;
}
static mut WORDS: *mut i64 = std::ptr::null_mut();
unsafe fn init() {
    WORDS = malloc(32);
    *WORDS = 1;
}
unsafe fn show(mut i: i64) {
    if i != 0 {
        i = WORDS.offset(i as isize) as usize as i64;
    }
    let _ = std::fmt::format(format_args!("{}", i as i32));
    printf(b"%d\0" as *const u8 as *const i8, i as i32);
}
"#;
        run_test(
            code,
            &["Box<[i64]>", "(i as isize) as usize..].as_ptr() as"],
            &["WORDS.offset("],
        );
        for alias in ["let _ = *(i as *const i64);", "let _ = || i as *const i64;"] {
            run_test(
                &code.replace("let _ =", &format!("{alias} let _ =")),
                &["malloc(32)"],
                &["Box<[i64]>"],
            );
        }
    }

    #[test]
    fn keep_aliases_that_reinterpret_the_array_or_move_before_their_start() {
        for usage in [
            "let p = WORDS as *const u8; *p.add(1)",
            "let p = WORDS.add(1); *p.offset(-1) as u8",
        ] {
            run_test(
                &format!(
                    r#"
extern "C" {{ fn malloc(size: usize) -> *mut u32; }}
static mut WORDS: *mut u32 = std::ptr::null_mut();
unsafe fn load() -> u8 {{
    WORDS = malloc(16);
    {usage}
}}
"#
                ),
                &["malloc(16)"],
                &["Box<[u32]>"],
            );
        }
    }

    #[test]
    fn stored_cursor_borrows_the_global_until_the_scan_finishes() {
        run_test(
            r#"
mod slice_cursor {
    pub struct SliceCursor<'a, T>(pub &'a [T]);
    impl<'a, T> SliceCursor<'a, T> {
        pub fn new(s: &'a [T]) -> Self { Self(s) }
        pub unsafe fn from_raw_parts(p: *const T, n: usize) -> Self { Self(std::slice::from_raw_parts(p, n)) }
    }
}
extern "C" { fn malloc(n: usize) -> *mut i8; }
static mut DATA: *mut i8 = std::ptr::null_mut();
unsafe fn init() { DATA = malloc(16); }
unsafe fn scan(i: usize) -> i8 {
    let mut pos = slice_cursor::SliceCursor::from_raw_parts(DATA, 2_000_000);
    let first = pos.0[0];
    pos = slice_cursor::SliceCursor::from_raw_parts(DATA.add(i), 2_000_000);
    pos.0[0] ^ first
}
"#,
            &[
                "DATA).as_ref().unwrap()",
                "SliceCursor::new(",
                "let first = pos.0[0]",
            ],
            &["from_raw_parts(DATA", "pos = DATA"],
        );
    }

    #[test]
    fn global_byte_reads_preserve_descriptors_for_io() {
        run_test(
            r#"
extern "C" {
    fn malloc(n: usize) -> *mut i8;
    fn read(fd: i32, dst: *mut i8, n: usize) -> isize;
}
static mut BUFFER: *mut i8 = std::ptr::null_mut();
unsafe fn read_file(file: &std::fs::File, fd: i32) -> isize {
    BUFFER = malloc(512);
    *BUFFER = 0;
    read(fd, BUFFER, 1);
    read(std::os::fd::AsRawFd::as_raw_fd(file), BUFFER.offset(1), 511)
}
"#,
            &[".as_mut_ptr()", "read(fd,", "as_raw_fd(file)"],
            &["BUFFER.offset("],
        );
    }

    #[test]
    fn resizes_a_single_global_record_field() {
        run_test(
            r#"
struct Entry { offset: usize }
impl Copy for Entry {}
impl Clone for Entry { fn clone(&self) -> Entry { *self } }
struct Table { rows: *mut Entry, len: usize }
static mut TABLE: Table = (Table { rows: 0 as *mut Entry, len: 0 });
extern "C" {
    fn malloc(n: usize) -> *mut Entry;
    fn realloc(p: *mut Entry, n: usize) -> *mut Entry;
}
unsafe fn append() {
    TABLE.rows = malloc(64);
    (*TABLE.rows.add(TABLE.len)).offset = 5;
    TABLE.rows = realloc(TABLE.rows, 128);
}
"#,
            &[
                "rows: Option<Box<[crate::Entry]>>",
                "TABLE.rows.take()",
                ".resize_with(",
                ".into_boxed_slice()",
            ],
            &[".rows.add(", "realloc(TABLE.rows"],
        );
    }

    #[test]
    fn keeps_selected_element_indices_across_calls() {
        run_test(
            r#"
struct Entry { start: usize, end: usize }
impl Copy for Entry {}
impl Clone for Entry { fn clone(&self) -> Entry { *self } }
struct Table { rows: *mut Entry, len: usize }
static mut TABLE: Table = Table { rows: std::ptr::null_mut(), len: 0 };
extern "C" { fn malloc(n: usize) -> *mut Entry; }
unsafe fn setup() -> isize {
    TABLE.rows = malloc(64);
    (*TABLE.rows).start = 1;
    0
}
fn read(e: &Entry) -> usize { e.start }
unsafe fn scan() -> usize {
    let mut p: *const Entry = std::ptr::null();
    let i = setup();
    p = &mut *TABLE.rows.offset(i) as *mut Entry;
    let first = &*TABLE.rows.add(TABLE.len);
    let direct = read(&*TABLE.rows.add(0));
    (*p).end - (*p).start + first.start + direct
}
unsafe fn last() -> usize {
    let mut p: *const Entry = std::ptr::null();
    p = TABLE.rows.add(TABLE.len);
    (*p).start
}
"#,
            &[
                "rows: Option<Box<[crate::Entry]>>",
                "let mut p: usize = 0;",
                "p = i as usize;",
                "TABLE.rows.as_ref().unwrap()[p]",
                "TABLE.rows.as_ref().unwrap()[first]",
                "read(&",
            ],
            &[".rows.add(", ".rows.offset(", "*p", "as *mut Entry"],
        );
    }

    #[test]
    fn saved_element_does_not_follow_a_replaced_allocation() {
        let code = r#"
extern "C" { fn malloc(n: usize) -> *mut i32; }
static mut DATA: *mut i32 = std::ptr::null_mut();
unsafe fn reset() { DATA = malloc(16); }
unsafe fn read() -> i32 {
    DATA = malloc(16);
    *DATA = 1;
    let p = DATA.add(0);
    *DATA = 2;
    *p
}
"#;
        run_test(
            code,
            &["Box<[i32]>", "DATA.as_ref().unwrap()[p]"],
            &["DATA.add(0)"],
        );
        for replace in ["DATA = malloc(16);", "reset();"] {
            let src = code.replace("*DATA = 2;", &format!("{replace} *DATA = 2;"));
            for src in [
                &src,
                &src.replace("let p = DATA.add(0);", "let p = DATA;")
                    .replace("*p\n", "*p.add(0)\n"),
            ] {
                run_test(src, &["malloc(16)", "*p"], &["Box<[i32]>"]);
            }
        }
    }

    #[test]
    fn escaped_or_modified_element_pointers_keep_raw_storage() {
        for usage in [
            "let p = &mut *DATA.add(i) as *mut i32; *p = 2;",
            "let p = &*DATA.add(i); retain(p);",
            "let p = &*DATA.add(i) as *const i32 as *const u8; let _ = *p;",
            "let p = DATA.add(i); let _ = &raw const *p;",
        ] {
            run_test(
                &format!(
                    r#"
extern "C" {{ fn malloc(n: usize) -> *mut i32; fn retain(p: *const i32); }}
static mut DATA: *mut i32 = std::ptr::null_mut();
unsafe fn load(i: usize) {{
    DATA = malloc(64);
    *DATA = 1;
    {usage}
}}
"#
                ),
                &["malloc(64)"],
                &["Box<[i32]>"],
            );
        }
    }

    #[test]
    fn leaves_escaped_pointers_and_shared_record_types_unchanged() {
        run_test(
            r#"
extern "C" { fn malloc(n: usize) -> *mut i16; fn retain(p: *mut i16); }
static mut BYTES: *mut i16 = 0 as *mut i16;
struct Table { rows: *mut i16 }
static mut TABLE: Table = Table { rows: 0 as *mut i16 };
unsafe fn fill() {
    BYTES = malloc(8);
    *BYTES.offset(1) = 3;
    retain(BYTES);
    TABLE.rows = malloc(32);
    *TABLE.rows.add(0) = 0;
}
fn unrelated() -> Table { Table { rows: std::ptr::null_mut() } }
"#,
            &["BYTES.offset(1)", "rows: *mut i16"],
            &["Box<["],
        );
    }

    #[test]
    fn local_static_cursor_keeps_an_index_while_scanning_backwards() {
        run_test(
            r#"
extern "C" { fn malloc(n: usize) -> *mut usize; }
unsafe fn advance(n: usize) -> usize {
    static mut CODES: *mut usize = std::ptr::null_mut();
    if CODES.is_null() { CODES = malloc(n * std::mem::size_of::<usize>()); }
    let mut end = CODES.offset(n as isize);
    while n != 0 {
        end = end.offset(-1);
        *end += 1;
        if *end == 1 { return *end; }
    }
    0
}
"#,
            &[
                "CODES: Option<Box<[usize]>>",
                "let mut end: usize",
                "wrapping_add_signed",
                "CODES.as_mut().unwrap()[end]",
                "CODES.as_ref().unwrap()[end]",
            ],
            &["end.offset", "*end"],
        );
    }

    #[test]
    fn selected_record_fields_use_the_same_owned_rows_after_a_write() {
        run_test(
            r#"
struct Row { names: [u8; 8], other: *mut u8 }
extern "C" { fn malloc(n: usize) -> *mut Row; }
static mut ROWS: *mut Row = std::ptr::null_mut();
unsafe fn insert(i: usize) -> u8 {
    ROWS = malloc((i + 1) * std::mem::size_of::<Row>());
    let row = ROWS.add(i);
    (*row).names[1] = 42;
    (*row).names[1]
}
"#,
            &[
                "ROWS: Option<Box<[crate::Row]>>",
                "array::from_fn",
                "ROWS.as_mut().unwrap()[row]",
                "ROWS.as_ref().unwrap()[row]",
            ],
            &["ROWS.add(", "(*row)"],
        );
    }

    #[test]
    fn owns_copied_strings_inside_a_growing_pointer_table() {
        run_test(
            r#"
extern "C" {
    fn malloc(n: usize) -> *mut i8;
    fn realloc(p: *mut *mut i8, n: usize) -> *mut *mut i8;
    fn strcpy(d: *mut i8, s: *const i8) -> *mut i8;
}
fn allocation_failed() -> ! { std::process::abort() }
unsafe fn checked(n: usize) -> *mut i8 {
    let p = malloc(n);
    if p.is_null() { allocation_failed(); }
    return p;
}
static mut ROWS: *mut *mut i8 = std::ptr::null_mut();
unsafe fn append(i: usize, bytes: *const i8, n: usize) -> i8 {
    ROWS = realloc(ROWS, (i + 1) * std::mem::size_of::<*mut i8>());
    *ROWS.add(i) = strcpy(checked(n), bytes);
    if (*ROWS.add(i)).is_null() { return 0; }
    std::slice::from_raw_parts(*ROWS.add(i), 2_000_000)[0]
}
"#,
            &[
                "Option<Box<[Option<Box<[i8]>>]>>",
                "ROWS.take()",
                "let mut __crat_bytes: Box<[i8]>",
                "allocation_failed();",
            ],
            &["ROWS.add(", "from_raw_parts("],
        );
    }

    #[test]
    fn keeps_the_abi_of_a_published_static() {
        run_test(
            r#"
extern "C" { fn malloc(n: usize) -> *mut u8; }
#[no_mangle] pub static mut BUFFER: *mut u8 = std::ptr::null_mut();
unsafe fn init() { BUFFER = malloc(10); *BUFFER = 1; }
"#,
            &["BUFFER: *mut u8", "malloc(10)"],
            &["Box<["],
        );
    }
    #[test]
    fn rows_can_own_independent_fields_but_must_account_for_every_use() {
        let source = r#"
struct Row { name: *mut i8, lines: *mut *mut i8 }
extern "C" {
    fn malloc(n: usize) -> *mut core::ffi::c_void;
    fn realloc(p: *mut *mut i8, n: usize) -> *mut *mut i8;
    fn strcpy(d: *mut i8, s: *const i8) -> *mut i8;
    fn strlen(s: *const i8) -> usize;
}
fn fail() -> ! { std::process::abort() }
unsafe fn checked(n: usize) -> *mut i8 {
    let p = malloc(n) as *mut i8;
    if p.is_null() { fail(); }
    return p;
}
static mut TABLE: *mut Row = std::ptr::null_mut();
unsafe fn store(i: usize, data: *const i8, n: usize) -> usize {
    TABLE = malloc((i+1)*std::mem::size_of::<Row>()) as *mut Row;
    let row = TABLE.add(i);
    (*row).name = malloc(1) as *mut i8;
    *(*row).name = 0;
    (*row).lines = malloc(std::mem::size_of::<*mut i8>()) as *mut *mut i8;
    (*row).lines = realloc((*row).lines, std::mem::size_of::<*mut i8>());
    *(*row).lines = strcpy(checked(n), data);
    strlen(*(*TABLE.add(i)).lines)
}
"#;
        run_test(
            source,
            &[
                "name: Option<Box<[i8]>>",
                "lines: Option<Box<[Option<Box<[i8]>>]>>",
                "TABLE.as_mut().unwrap()[row]",
                "name: None",
                "lines: None",
            ],
            &["*(*row)", "TABLE.add("],
        );
        let escaping = format!("{source}\nfn export(r: &Row) -> *mut i8 {{r.name}}");
        run_test(
            &escaping,
            &["name: *mut i8", "lines: Option<Box<[Option<Box<[i8]>>]>>"],
            &["name: Option"],
        );
    }

    #[test]
    fn independent_string_owners_in_a_record_follow_chained_resets() {
        let code = r#"
extern "C" {
    fn malloc(n: usize) -> *mut i8;
    fn free(p: *mut i8);
    fn strlen(s: *const i8) -> usize;
    fn strcpy(d: *mut i8, s: *const i8) -> *mut i8;
    fn retain(p: *mut i8);
}
fn failed() -> ! { std::process::abort() }
unsafe fn checked(n: usize) -> *mut i8 {
    let p = malloc(n);
    if p.is_null() { failed(); }
    return p;
}
struct Info { name: *mut i8, dir: *mut i8, tag: u8 }
const EMPTY: *mut i8 = 0 as *mut i8;
static mut INFO: Info = {
    let init = Info { name: EMPTY, dir: EMPTY, tag: 0 };
    init
};
unsafe fn fill(p: *const i8, q: *const i8, n: usize, b: bool) -> usize {
    INFO.name = strcpy(checked(n), p);
    INFO.dir = if b { strcpy(checked(n), p) } else { strcpy(checked(n), q) };
    strlen(INFO.dir)
}
unsafe fn copy_dir(dst: *mut i8) {
    strcpy(dst, INFO.dir);
}
unsafe fn clear() {
    free(INFO.name);
    free(INFO.dir);
    INFO.dir = EMPTY;
    INFO.name = INFO.dir;
}
"#;
        run_test(
            code,
            &[
                "name: Option<Box<[i8]>>",
                "dir: Option<Box<[i8]>>",
                "INFO.name = None",
                "INFO.dir = None",
                "as_deref()",
            ],
            &["free(INFO", "INFO.name = INFO.dir"],
        );
        let escaped = code.replace("free(INFO.name);", "retain(INFO.name);");
        run_test(
            &escaped,
            &[
                "name: *mut i8",
                "dir: Option<Box<[i8]>>",
                "INFO.name = std::ptr::null_mut()",
            ],
            &["INFO.name = INFO.dir"],
        );
    }
}
