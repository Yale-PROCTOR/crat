use rustc_ast::{self as ast, ExprKind as A, Mutability, UnOp, ptr::P};
use rustc_ast_pretty::pprust::expr_to_string as print;
use rustc_hash::{FxHashMap, FxHashSet};
use rustc_hir::{
    self as hir, Expr, ExprKind as E, HirId,
    def::{DefKind, Res},
    def_id::LocalDefId,
};
use rustc_middle::ty::{self, TyCtxt};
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

use super::get_static_from_hir_expr;

#[derive(Default)]
pub(super) struct Arrays {
    owners: FxHashMap<LocalDefId, Array>,
    operations: FxHashMap<HirId, (LocalDefId, Operation)>,
    pub(super) writes: FxHashSet<HirId>,
    pub(super) bytemuck: bool,
}

struct Array {
    field: Option<(LocalDefId, Symbol)>,
    element: String,
    zero: String,
    bytes: bool,
    integral: bool,
    scopes: FxHashSet<LocalDefId>,
    binding: String,
    path: String,
}

#[derive(Clone, Copy, PartialEq)]
enum Operation {
    Allocate,
    AssignBytes,
    Resize,
    Release,
    IsEmpty,
    Index,
    IndexLocal { delayed: bool },
    SaveIndex { last: HirId },
    ReadIndex,
    Get,
    Zero,
    CopyBytes,
    Compare,
    ReadStdin(Symbol),
    ReadFile(Symbol),
    RawRead,
    Slice,
    Prefix,
    Cursor,
    Distance,
    Address,
    StorePointer,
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

fn read_operation(tcx: TyCtxt<'_>, parent: &Expr<'_>, fd: &Expr<'_>) -> Operation {
    let types = tcx.typeck(parent.hir_id.owner);
    let result = Symbol::intern(&types.expr_ty(parent).to_string());
    if eval_to_int(fd, tcx) == Some(0) {
        Operation::ReadStdin(result)
    } else if let E::Call(method, [file]) = uncast(fd).kind
        && let ty::FnDef(def, _) = *types.expr_ty(method).kind()
        && tcx.crate_name(def.krate).as_str() == "std"
        && tcx.item_name(def).as_str() == "as_raw_fd"
        && let ty::Ref(_, inner, _) = types.expr_ty(file).kind()
        && let ty::Adt(adt, _) = inner.kind()
        && tcx.def_path_str(adt.did()) == "std::fs::File"
    {
        Operation::ReadFile(result)
    } else {
        Operation::RawRead
    }
}

// A cursor passed straight to another function can use a statement borrow.
// Storing it in a local needs the buffer for the containing function.
fn stored_cursor(tcx: TyCtxt<'_>, parent: &Expr<'_>) -> Option<bool> {
    let owner = parent.hir_id.owner;
    let ty::Adt(adt, _) = tcx.typeck(owner).expr_ty(parent).kind() else {
        return None;
    };
    let E::Call(func, [_, len]) = parent.kind else { return None };
    let ty::FnDef(def, _) = tcx.typeck(owner).expr_ty(func).kind() else {
        return None;
    };
    if !adt.did().is_local()
        || tcx.def_path_str(adt.did()) != "slice_cursor::SliceCursor"
        || tcx.item_name(*def).as_str() != "from_raw_parts"
        // Only replace the pointer pass's provisional bound.
        || eval_to_int(len, tcx) != Some(2_000_000)
    {
        return None;
    }
    for (_, node) in tcx.hir_parent_iter(parent.hir_id) {
        match node {
            hir::Node::Block(_) => continue,
            hir::Node::Expr(e) => match e.kind {
                E::Call(..) => return Some(false),
                E::Block(..) | E::If(..) | E::DropTemps(_) => continue,
                E::Assign(lhs, ..) if utils::hir::local_id(lhs).is_some() => {}
                _ => return None,
            },
            hir::Node::LetStmt(_) => {}
            _ => return None,
        }
        return Some(true);
    }
    None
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

// A local that only reads the pointed-to element can keep its index. Borrow
// at each read, so a call before the selection can still resize the array.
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
    let paths = path_uses(tcx, Res::Local(binding));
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
        if is_lhs(read, tcx) || address_of_place(tcx, read).is_some() {
            return None;
        }
        reads.push(match read.kind {
            E::Unary(UnOp::Deref, _) if types.expr_adjustments(read).is_empty() => read.hir_id,
            E::Field(..) if types.node_type(binding).is_ref() => path,
            _ => return None,
        });
    }
    // Include any loop enclosing the last read, since it can run again.
    let block = tcx
        .hir_parent_iter(source.hir_id)
        .find_map(|(id, n)| matches!(n, hir::Node::Block(_)).then_some(id))?;
    let last = tcx
        .hir_parent_id_iter(*value.reads.last()?)
        .take_while(|id| *id != block)
        .last()?;
    operations.insert(
        binding,
        Operation::IndexLocal {
            delayed: values.len() > 1,
        },
    );
    operations.insert(source.hir_id, Operation::SaveIndex { last });
    operations.extend(reads.into_iter().map(|id| (id, Operation::ReadIndex)));
    Some(())
}

// A saved index names the original allocation. Follow calls to helpers
// that can replace it as well as direct changes in the selecting function.
fn replaces_selection(tcx: TyCtxt<'_>, operations: &FxHashMap<HirId, Operation>) -> bool {
    let mut selections = Vec::new();
    let mut changes = Vec::new();
    for (&id, &op) in operations {
        match op {
            Operation::SaveIndex { last } => {
                selections.push((id.owner, tcx.hir_span(id).hi()..tcx.hir_span(last).hi()))
            }
            Operation::Allocate
            | Operation::AssignBytes
            | Operation::Resize
            | Operation::Release => changes.push(id),
            _ => {}
        }
    }
    // A pointer table could keep a literal's address after the owned copy
    // has been replaced and dropped.
    if operations.values().any(|op| *op == Operation::AssignBytes)
        && operations.values().any(|op| *op == Operation::StorePointer)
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

impl Array {
    fn new(tcx: TyCtxt<'_>, id: LocalDefId) -> Option<Self> {
        let ty = tcx.type_of(id).instantiate_identity();
        let init = tcx.hir_body_owned_by(id).value;
        let (field, pointer, value) = if let ty::Adt(adt, args) = *ty.kind() {
            let record = adt.did().as_local()?;
            let E::Struct(_, fields, _) = init.kind else { return None };
            if !adt.is_struct()
                || !args.is_empty()
                || adt.has_dtor(tcx)
                || tcx.type_is_copy_modulo_regions(ty::TypingEnv::post_analysis(tcx, id), ty)
            {
                return None;
            }
            let mut pointers = adt.all_fields().filter(|f| f.ty(tcx, args).is_raw_ptr());
            let field = pointers.next()?;
            if pointers.next().is_some() {
                return None;
            }
            let value = fields.iter().find(|f| f.ident.name == field.name)?.expr;
            (Some((record, field.name)), field.ty(tcx, args), value)
        } else {
            (None, ty, init)
        };
        let ty::RawPtr(elem, Mutability::Mut) = *pointer.kind() else { return None };
        if !is_null_pointer(tcx, uncast(value)) {
            return None;
        }
        let (element, zero) = if elem.is_integral() {
            (elem.to_string(), "0".into())
        } else if let ty::Adt(adt, args) = *elem.kind()
            && adt.did().is_local()
            && adt.is_struct()
            && adt.non_enum_variant().ctor.is_none()
            && args.is_empty()
            && tcx.type_is_copy_modulo_regions(ty::TypingEnv::post_analysis(tcx, id), elem)
            && adt.all_fields().all(|f| {
                f.ty(tcx, args).is_integral() && f.vis.is_accessible_from(id.to_def_id(), tcx)
            })
        {
            let fields = adt
                .all_fields()
                .map(|f| format!("{}: 0,", f.ident(tcx)))
                .collect::<String>();
            let element = utils::ir::mir_ty_to_string(elem, tcx);
            let zero = format!("{element} {{ {fields} }}");
            (element, zero)
        } else {
            return None;
        };
        Some(Self {
            field,
            element,
            zero,
            bytes: elem == tcx.types.i8 || elem == tcx.types.u8,
            integral: elem.is_integral(),
            scopes: FxHashSet::default(),
            binding: format!("{}_ref", tcx.item_name(id.to_def_id())),
            path: format!("crate::{}", tcx.def_path_str(id.to_def_id())),
        })
    }
}

impl Arrays {
    pub(super) fn owns(&self, id: LocalDefId) -> bool {
        self.owners.contains_key(&id)
    }

    pub(super) fn binding(&self, id: LocalDefId, path: HirId) -> Option<&str> {
        let array = self.owners.get(&id)?;
        array
            .scopes
            .contains(&path.owner.def_id)
            .then_some(&array.binding)
    }

    pub(super) fn collect<'tcx>(
        &mut self,
        tcx: TyCtxt<'tcx>,
        id: LocalDefId,
        uses: &[(&'tcx Expr<'tcx>, bool)],
        record_users: &FxHashMap<LocalDefId, FxHashSet<LocalDefId>>,
    ) -> bool {
        let allocated = uses.iter().any(|(expr, _)| {
            let E::Assign(_, rhs, _) = expr.kind else { return false };
            foreign_name(tcx, uncast(rhs)).is_some_and(|name| name.as_str() == "malloc")
        });
        if !allocated || !matches!(tcx.def_kind(tcx.local_parent(id)), DefKind::Mod) {
            return false;
        }
        let Some(mut array) = Array::new(tcx, id) else { return false };
        // Changing a field type is local only if no other value or signature
        // uses the enclosing record.
        if let Some((record, _)) = array.field
            && !record_users
                .get(&record)
                .is_some_and(|users| users.len() == 1 && users.contains(&id))
        {
            return false;
        }
        let mut operations = FxHashMap::default();
        let mut writes = FxHashSet::default();
        for path in path_uses(tcx, Res::Def(tcx.def_kind(id), id.to_def_id())) {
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
            if !array.plan(tcx, id, base, &mut operations, &mut writes) {
                return false;
            }
        }
        if !operations.values().any(|op| {
            matches!(
                op,
                Operation::Index | Operation::ReadIndex | Operation::Cursor
            )
        }) || !operations.values().any(|op| *op == Operation::Allocate)
            || replaces_selection(tcx, &operations)
            || array.scopes.iter().any(|owner| {
                !matches!(tcx.def_kind(*owner), DefKind::Fn)
                    || super::ty_contains_ref_or_raw_ptr(
                        tcx.fn_sig(*owner)
                            .instantiate_identity()
                            .skip_binder()
                            .output(),
                    )
            })
            || uses
                .iter()
                .any(|(expr, mutated)| *mutated && array.scopes.contains(&expr.hir_id.owner.def_id))
            || writes
                .iter()
                .any(|e| array.scopes.contains(&e.owner.def_id))
        {
            return false;
        }
        self.owners.insert(id, array);
        self.writes.extend(writes);
        self.operations
            .extend(operations.into_iter().map(|(expr, op)| (expr, (id, op))));
        true
    }

    pub(super) fn rewrite_item(&self, id: LocalDefId, item: &mut ast::Item) {
        match &mut item.kind {
            ast::ItemKind::Static(s) => {
                let Some(array) = self.owners.get(&id) else { return };
                let empty = P(expr!("::std::boxed::Box::default()"));
                if let Some((_, name)) = array.field {
                    let A::Struct(init) =
                        &mut utils::ast::unwrap_paren_mut(s.expr.as_mut().unwrap()).kind
                    else {
                        unreachable!()
                    };
                    init.fields
                        .iter_mut()
                        .find(|f| f.ident.name == name)
                        .unwrap()
                        .expr = empty;
                } else {
                    s.ty = P(utils::ty!("Box<[{}]>", array.element));
                    s.expr = Some(empty);
                }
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
                        f.ty = P(utils::ty!("Box<[{}]>", array.element));
                    }
                }
            }
            ast::ItemKind::Fn(f) => {
                let Some(body) = &mut f.body else { return };
                for array in self.owners.values().filter(|a| a.scopes.contains(&id)) {
                    let mut wrapper = expr!("{}.with_borrow(|{}| {{}})", array.path, array.binding);
                    let A::MethodCall(call) = &mut wrapper.kind else { unreachable!() };
                    let A::Closure(closure) = &mut call.args[0].kind else { unreachable!() };
                    closure.body.kind = A::Block(body.clone(), None);
                    body.stmts.clear();
                    body.stmts.push(ast::Stmt {
                        id: ast::DUMMY_NODE_ID,
                        kind: ast::StmtKind::Expr(P(wrapper)),
                        span: body.span,
                    });
                }
            }
            _ => {}
        }
    }
}

impl Array {
    // Only change the storage when every pointer use is accounted for. A
    // local slice or cursor needs a borrow that outlives its initializer.
    fn plan<'tcx>(
        &mut self,
        tcx: TyCtxt<'tcx>,
        id: LocalDefId,
        base: &'tcx Expr<'tcx>,
        operations: &mut FxHashMap<HirId, Operation>,
        writes: &mut FxHashSet<HirId>,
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
            get_static_from_hir_expr(utils::hir::lhs_base(arg)) == Some(id)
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
        if same_element && saved_index(tcx, base, e, operations).is_some() {
            return true;
        }
        if let hir::Node::LetStmt(local) = tcx.parent_hir_node(e.hir_id)
            && same_element
            && local.ty.is_none()
            && let hir::PatKind::Binding(_, binding, _, _) = local.pat.kind
        {
            for path in path_uses(tcx, Res::Local(binding)) {
                let Some(parent) = parent_expr(tcx, path) else { return false };
                if offset_base(parent).hir_id == path
                    && let E::MethodCall(_, _, [offset], _) = parent.kind
                    && !matches!(uncast(offset).kind, E::Unary(UnOp::Neg, _))
                    && eval_to_int(offset, tcx).is_none_or(|n| n >= 0)
                    && let Some(index) = parent_expr(tcx, parent.hir_id)
                    && matches!(index.kind, E::Unary(UnOp::Deref, _))
                    && !is_lhs(index, tcx)
                {
                    operations.insert(index.hir_id, Index);
                } else if core_call(tcx, parent, "from_raw_parts") {
                    operations.insert(parent.hir_id, Prefix);
                } else {
                    return false;
                }
            }
            operations.insert(e.hir_id, Slice);
            self.scopes.insert(owner);
            return true;
        }
        let Some(parent) = parent_expr(tcx, e.hir_id) else { return false };
        let mut target = parent.hir_id;
        let operation = match parent.kind {
            E::Unary(UnOp::Deref, _) if !matches!(e.kind, E::Cast(..)) => {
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
                        || super::return_escape::borrow_stored_outside_statement(addr, tcx)
                    {
                        return false;
                    }
                }
                if is_lhs(parent, tcx) {
                    writes.insert(root);
                }
                Index
            }
            E::MethodCall(method, recv, args, _) => match (method.ident.as_str(), args) {
                ("is_null", []) if e.hir_id == base.hir_id => IsEmpty,
                ("as_ref", [])
                    if same_element
                        && !super::return_escape::borrow_stored_outside_statement(parent, tcx) =>
                {
                    Get
                }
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
                writes.insert(root);
                AssignBytes
            }
            E::Assign(lhs, rhs, _) if lhs.hir_id == base.hir_id => {
                let call = uncast(rhs);
                let E::Call(_, args) = call.kind else { return false };
                writes.insert(root);
                match (foreign_name(tcx, call).as_ref().map(Symbol::as_str), args) {
                    (Some("malloc"), [_]) => Allocate,
                    (Some("realloc"), [p, _])
                        if same_array(p) && matches!(uncast(p).kind, E::Path(_) | E::Field(..)) =>
                    {
                        Resize
                    }
                    _ => return false,
                }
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
                writes.insert(root);
                target = base.hir_id;
                StorePointer
            }
            E::Call(_, args) => {
                match (foreign_name(tcx, parent).as_ref().map(Symbol::as_str), args) {
                    (Some("free"), [_]) if uncast(e).hir_id == base.hir_id => {
                        writes.insert(root);
                        Release
                    }
                    (Some("realloc"), [p, _]) if p.hir_id == e.hir_id => {
                        let rhs = enclosing_casts(tcx, parent);
                        return matches!(parent_expr(tcx, rhs.hir_id).map(|e| e.kind), Some(E::Assign(lhs, _, _)) if same_array(lhs));
                    }
                    (Some("memset"), [dst, byte, _])
                        if dst.hir_id == e.hir_id
                            && self.integral
                            && eval_to_int(byte, tcx) == Some(0)
                            && matches!(tcx.parent_hir_node(parent.hir_id), hir::Node::Stmt(_)) =>
                    {
                        writes.insert(root);
                        Zero
                    }
                    (Some("memcpy"), [dst, src, _])
                        if dst.hir_id == e.hir_id
                            && self.bytes
                            && matches!(tcx.parent_hir_node(parent.hir_id), hir::Node::Stmt(_)) =>
                    {
                        let src = uncast(src);
                        if let E::MethodCall(method, array, [], _) = src.kind
                            && method.ident.as_str() == "as_ptr"
                            && let ty::Array(elem, _) = types.expr_ty(array).kind()
                            && let ty::RawPtr(dest, _) = types.expr_ty(base).kind()
                            && elem == dest
                            && let Some(def) = types.type_dependent_def_id(src.hir_id)
                            && tcx.crate_name(def.krate).as_str() == "core"
                        {
                            writes.insert(root);
                            CopyBytes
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
                    (Some("read"), [fd, dst, _]) if dst.hir_id == e.hir_id && self.bytes => {
                        writes.insert(root);
                        if !tcx.typeck(owner).expr_ty(parent).is_signed() {
                            return false;
                        }
                        read_operation(tcx, parent, fd)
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
                    (None, [p, _]) if p.hir_id == e.hir_id && same_element => {
                        let Some(stored) = stored_cursor(tcx, parent) else { return false };
                        if stored {
                            self.scopes.insert(owner);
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

fn suffix(expr: &ast::Expr) -> String {
    let (array, index) = array_index(expr);
    format!("{array}[{index}..]")
}

impl Arrays {
    pub(super) fn rewrite_local(&mut self, id: HirId, local: &mut ast::Local) {
        if let Some((_, Operation::IndexLocal { delayed })) = self.operations.remove(&id) {
            local.ty = Some(P(utils::ty!("usize")));
            if delayed {
                local.kind = ast::LocalKind::Init(P(expr!("0")));
            }
        }
    }

    // Keep the original index AST so any nested static reads are still visited.
    pub(super) fn select_index(&mut self, id: HirId, e: &mut ast::Expr) {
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

    pub(super) fn index_base(&mut self, id: HirId) -> Option<(LocalDefId, String, String)> {
        let &(owner, Operation::ReadIndex) = self.operations.get(&id)? else { return None };
        self.operations.remove(&id);
        let array = &self.owners[&owner];
        let field = array
            .field
            .map(|(_, f)| format!(".{f}"))
            .unwrap_or_default();
        Some((owner, array.path.clone(), field))
    }

    pub(super) fn rewrite(&mut self, id: HirId, e: &mut ast::Expr) {
        use Operation::*;
        let Some((owner, op)) = self.operations.remove(&id) else { return };
        let array = &self.owners[&owner];
        let zero = &array.zero;
        *e = match (&e.kind, op) {
            (A::Assign(lhs, rhs, _), AssignBytes) => {
                self.bytemuck = true;
                expr!(
                    "{} = Box::from(bytemuck::cast_slice::<_, {}>({}))",
                    print(lhs),
                    array.element,
                    print(unwrap_cast_and_paren(rhs))
                )
            }
            (A::Assign(lhs, rhs, _), Allocate | Resize) => {
                let A::Call(_, args) = &unwrap_cast_and_paren(rhs).kind else { unreachable!() };
                let mut size = format!("({}) as usize", print(args.last().unwrap()));
                if !array.bytes {
                    size = format!("({size}) / ::core::mem::size_of::<{}>()", array.element);
                }
                let place = print(lhs);
                if op == Allocate {
                    expr!("{place} = ::std::iter::repeat_n({zero}, {size}).collect::<Box<[_]>>()")
                } else {
                    expr!(
                        "{place} = {{
                        let mut __values = std::mem::take(&mut {place}).into_vec();
                        __values.resize({size}, {zero});
                        __values.into_boxed_slice()
                    }}"
                    )
                }
            }
            (A::Call(_, args), Release) => expr!(
                "{} = Box::default()",
                print(unwrap_cast_and_paren(&args[0]))
            ),
            (A::MethodCall(call), IsEmpty) => expr!("({}).is_empty()", print(&call.receiver)),
            (A::Unary(UnOp::Deref, pointer), Index) => {
                let (array, index) = array_index(pointer);
                expr!("{array}[{index}]")
            }
            (A::MethodCall(call), Get) => {
                let (array, index) = array_index(&call.receiver);
                expr!("{array}.get({index})")
            }
            (A::Call(_, args), Zero) => {
                let s = suffix(&args[0]);
                let n = format!("({}) as usize", print(&args[2]));
                self.bytemuck = true;
                expr!("bytemuck::cast_slice_mut::<_, u8>(&mut {s})[..{n}].fill(0)")
            }
            (A::Call(_, args), CopyBytes) => {
                let A::MethodCall(call) = &unwrap_cast_and_paren(&args[1]).kind else {
                    unreachable!()
                };
                let dst = suffix(&args[0]);
                let src = print(&call.receiver);
                let n = print(&args[2]);
                expr!(
                    "{{
                    let (__dst, __src, __n) = (&mut {dst}, &({src}), ({n}) as usize);
                    __dst[..__n].copy_from_slice(&__src[..__n])
                }}"
                )
            }
            (A::Call(_, args), Compare) => {
                self.bytemuck = true;
                let a = suffix(&args[0]);
                let b = suffix(&args[1]);
                let n = format!("({}) as usize", print(&args[2]));
                expr!("{{
                    let __n = {n};
                    bytemuck::cast_slice::<_, u8>(&{a})[..__n].cmp(&bytemuck::cast_slice::<_, u8>(&{b})[..__n]) as i32
                }}")
            }
            (A::Call(_, args), ReadStdin(result) | ReadFile(result)) => {
                self.bytemuck = true;
                let reader = if let ReadFile(_) = op {
                    let A::Call(_, file) = &unwrap_cast_and_paren(&args[0]).kind else {
                        unreachable!()
                    };
                    print(&file[0])
                } else {
                    "::std::io::stdin()".into()
                };
                let s = suffix(&args[1]);
                let n = format!("({}) as usize", print(&args[2]));
                expr!(
                    "{{
                        let mut __reader = {reader};
                        ::std::io::Read::read(&mut __reader, bytemuck::cast_slice_mut(&mut {s}[..{n}])).map_or(-1{result}, |n| n as {result})
                    }}"
                )
            }
            (A::Call(func, args), RawRead) => {
                expr!(
                    "{}({}, {}.as_mut_ptr().cast(), {})",
                    print(func),
                    print(&args[0]),
                    suffix(&args[1]),
                    print(&args[2])
                )
            }
            (_, Slice) => expr!("&{}", suffix(e)),
            (A::Call(_, args), Prefix) => expr!("&({})[..{}]", print(&args[0]), print(&args[1])),
            (A::Call(_, args), Cursor) => expr!(
                "crate::slice_cursor::SliceCursor::new(&{})",
                suffix(&args[0])
            ),
            (A::MethodCall(call), Distance) => expr!(
                "({}).addr().wrapping_sub({}.as_ptr().addr()) as isize",
                print(&call.receiver),
                suffix(&call.args[0])
            ),
            (_, Address) => expr!("{}.as_ptr()", suffix(e)),
            (_, StorePointer) => expr!("({}).as_mut_ptr()", print(e)),
            _ => unreachable!(),
        };
    }
}
