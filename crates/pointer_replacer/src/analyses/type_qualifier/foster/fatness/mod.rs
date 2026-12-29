use std::ops::Range;

use rustc_abi::Size;
use rustc_const_eval::interpret::{AllocRange, GlobalAlloc, Scalar};
use rustc_hash::FxHashMap;
use rustc_middle::{
    mir::{
        Const, ConstValue, HasLocalDecls, Local, Location, Operand, Place, ProjectionElem, Rvalue,
        Terminator, visit::Visitor,
    },
    ty::{Ty, TyCtxt},
};
use rustc_span::source_map::Spanned;
use rustc_type_ir::{TyKind, UintTy};

use crate::{
    analyses::{
        lattice::{HasBottom, HasTop, Lattice},
        mir::{self, CallKind, TerminatorExt},
        type_qualifier::foster::{
            BooleanLattice, InferCtxt, StructFields, TypeQualifiers, Var,
            constraint_system::{BooleanSystem, ConstraintSystem},
            fatness::{libc::libc_call, library::library_call},
        },
    },
    utils::rustc::RustProgram,
};

mod libc;
mod library;

// A pointer to an array needs the full extent of its scalar source,
// even if the caller never offsets the source pointer.
pub(crate) fn array_dimensions<'tcx>(
    tcx: TyCtxt<'tcx>,
    element: Ty<'tcx>,
    mut array: Ty<'tcx>,
) -> Option<Vec<u64>> {
    if !element.is_numeric() || !array.is_array() {
        return None;
    }
    let mut dimensions = Vec::new();
    while let TyKind::Array(inner, len) = array.kind() {
        let len = len.try_to_target_usize(tcx)?;
        if len == 0 {
            return None;
        }
        dimensions.push(len);
        array = *inner;
    }
    (element == array).then_some(dimensions)
}

// Only interpret a local variadic tail when the final fixed argument
// is actually forwarded as the format of a C printing function.
fn forwards_format(tcx: TyCtxt<'_>, callee: rustc_span::def_id::LocalDefId, index: usize) -> bool {
    use rustc_hir::{self as hir, def::Res};
    let pat = tcx.hir_body_owned_by(callee).params[index].pat;
    let hir::PatKind::Binding(_, id, ..) = pat.kind else { return false };
    utils::ir::path_uses(tcx, Res::Local(id))
        .into_iter()
        .any(|path| {
            let hir::Node::Expr(call) = tcx.parent_hir_node(path) else { return false };
            let hir::ExprKind::Call(f, args) = call.kind else { return false };
            let TyKind::FnDef(def, _) = tcx.typeck(callee).expr_ty(f).kind() else { return false };
            let Some(symbol) = mir::foreign_c_symbol(tcx, *def) else { return false };
            let format = match symbol.as_str() {
                "vprintf" => args.first(),
                "vfprintf" => args.get(1),
                "vsnprintf" => args.get(2),
                _ => None,
            };
            format.is_some_and(|arg| arg.hir_id == path)
        })
}

// In a direct spawn with a local child environment, preserve both the
// executable string and the table through its final null pointer.
fn private_spawn_path(
    tcx: TyCtxt<'_>,
    owner: rustc_span::def_id::LocalDefId,
    span: rustc_span::Span,
) -> bool {
    use rustc_hir::{ExprKind, def::Res};
    tcx.hir_body_owned_by(owner).params.iter().any(|param| {
        utils::ir::path_uses(tcx, Res::Local(param.pat.hir_id))
            .into_iter()
            .any(|id| {
                let Some(call) = utils::hir::parent_expr(tcx, id) else { return false };
                let ExprKind::Call(_, [_, path, _, _, _, env]) = call.kind else { return false };
                // C2Rust represents a local variable-length table as a Vec.
                // Inherited environments follow the command-vector rewrite.
                let table = match env.kind {
                    ExprKind::MethodCall(m, receiver, [], _)
                        if matches!(m.ident.as_str(), "as_ptr" | "as_mut_ptr") =>
                    {
                        receiver
                    }
                    _ => env,
                };
                path.hir_id == id && path.span == span && utils::hir::local_id(table).is_some()
            })
    })
}

pub fn fatness_analysis(rust_program: &RustProgram) -> FatnessResult {
    let mut result = FatnessResult::new_empty(rust_program);
    let mut database = BooleanSystem::new(&result.model);
    let tcx = rust_program.tcx;
    let formats = utils::file::fprintf::forwarded_formats(tcx, &utils::hir::Uses::collect(tcx));
    for r#fn in &rust_program.functions {
        let body = &*rust_program
            .tcx
            .mir_drops_elaborated_and_const_checked(r#fn)
            .borrow();
        let locals = {
            let idx = result.fn_locals.0.did_idx[r#fn];
            &result.fn_locals.0.contents[idx]
        };
        let ctxt = InferCtxt {
            local_decls: body,
            locals,
            fn_locals: &result.fn_locals,
            struct_fields: &result.struct_fields,
            tcx: rust_program.tcx,
        };

        let mut analysis = FatnessAnalysis {
            ctxt,
            owner: *r#fn,
            database: &mut database,
            string_literals: body
                .args_iter()
                .zip(tcx.hir_body_owned_by(*r#fn).params)
                .filter_map(|(local, param)| match *formats.get(&param.pat.hir_id)? {
                    utils::file::fprintf::ForwardedFormat::SameSpecs(bytes) => Some((local, bytes)),
                    utils::file::fprintf::ForwardedFormat::Integers => None,
                })
                .collect(),
        };

        analysis.visit_body(body);
    }
    database.greatest_model(&mut result.model);
    result
}
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
/// [`Fatness::Arr`] ⊑ [`Fatness::Ptr`]
pub enum Fatness {
    Arr,
    Ptr,
}

impl Fatness {
    #[inline]
    pub fn is_arr(&self) -> bool {
        *self == Fatness::Arr
    }

    #[inline]
    pub fn is_ptr(&self) -> bool {
        *self == Fatness::Ptr
    }
}

impl std::fmt::Display for Fatness {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Fatness::Arr => write!(f, "&[]"),
            Fatness::Ptr => write!(f, "&"),
        }
    }
}

pub type FatnessResult = TypeQualifiers<Fatness>;

impl From<Fatness> for bool {
    fn from(fatness: Fatness) -> Self {
        fatness == Fatness::Ptr
    }
}

impl From<bool> for Fatness {
    fn from(b: bool) -> Self {
        if b { Fatness::Ptr } else { Fatness::Arr }
    }
}

impl HasBottom for Fatness {
    const BOTTOM: Self = Self::Arr;
}

impl HasTop for Fatness {
    const TOP: Self = Self::Ptr;
}

impl Lattice for Fatness {
    fn join(&mut self, other: &Self) -> bool {
        if let (Self::Arr, Self::Ptr) = (*self, *other) {
            *self = Self::Ptr;
            return true;
        }
        false
    }

    fn meet(&mut self, other: &Self) -> bool {
        if let (Self::Ptr, Self::Arr) = (*self, *other) {
            *self = Self::Arr;
            return true;
        }
        true
    }
}

impl BooleanLattice for Fatness {}

pub struct FatnessAnalysis<'infer, 'tcx, D> {
    ctxt: InferCtxt<'infer, 'tcx, D>,
    owner: rustc_span::def_id::LocalDefId,
    database: &'infer mut BooleanSystem<Fatness>,
    string_literals: FxHashMap<Local, &'tcx [u8]>,
}

impl<'infer, 'tcx, D: HasLocalDecls<'tcx>> Visitor<'tcx> for FatnessAnalysis<'infer, 'tcx, D> {
    fn visit_assign(&mut self, place: &Place<'tcx>, rvalue: &Rvalue<'tcx>, _location: Location) {
        let lhs = place;
        let rhs = rvalue;

        let local_decls = self.ctxt.local_decls;
        let locals = self.ctxt.locals;
        let struct_fields = self.ctxt.struct_fields;

        let database = &mut *self.database;

        match rhs {
            Rvalue::Use(Operand::Copy(rhs) | Operand::Move(rhs)) | Rvalue::CopyForDeref(rhs) => {
                if let Some(lit) = self.string_literals.get(&rhs.local) {
                    self.string_literals.insert(lhs.local, lit);
                }

                let lhs = place_vars(lhs, local_decls, locals, struct_fields);
                let rhs = place_vars(rhs, local_decls, locals, struct_fields);

                if lhs.end.index() - lhs.start.index() != rhs.end.index() - rhs.start.index() {
                    // An untracked projection (e.g. a union field) gives no
                    // evidence about extent. Forcing a scalar here conflicts
                    // with array uses of the destination and joins the two
                    // lattice bounds, making every pointer an array.
                    return;
                }

                let mut lhs_rhs = lhs.zip(rhs);
                if let Some((lhs, rhs)) = lhs_rhs.next() {
                    database.guard(lhs, rhs);

                    // let lhs_ownership = self.solidified.place_result(self.body, place);
                    // if matches!(lhs_ownership.first().copied(), Some(ownership) if ownership.is_owning())
                    // {
                    //     database.guard(rhs, lhs);
                    // }
                }
                for (lhs, rhs) in lhs_rhs {
                    database.guard(lhs, rhs);
                    database.guard(rhs, lhs)
                }
            }
            Rvalue::Cast(_, Operand::Copy(rhs) | Operand::Move(rhs), to) => {
                let from = rhs.ty(local_decls, self.ctxt.tcx).ty;
                let preserves_carrier = struct_fields.carriers.preserves_cast(from, *to);
                if let Some(lit) = self.string_literals.get(&rhs.local) {
                    self.string_literals.insert(lhs.local, lit);
                }

                // Ordinary casts constrain only the head pointer; carrier casts
                // also preserve the pointee's qualifier slots.
                let lhs = place_vars(lhs, local_decls, locals, struct_fields);
                let rhs = place_vars(rhs, local_decls, locals, struct_fields);

                let mut lhs_rhs = lhs.zip(rhs);
                if let Some((lhs, rhs)) = lhs_rhs.next() {
                    database.guard(lhs, rhs);
                    if let (TyKind::RawPtr(element, _), TyKind::RawPtr(array, _)) =
                        (from.kind(), to.kind())
                        && array_dimensions(self.ctxt.tcx, *element, *array).is_some()
                    {
                        database.bottom(rhs);
                    }

                    // let lhs_ownership = self.solidified.place_result(self.body, place);
                    // if matches!(lhs_ownership.first().copied(), Some(ownership) if ownership.is_owning())
                    // {
                    //     database.guard(rhs, lhs);
                    // }
                }
                if preserves_carrier {
                    for (lhs, rhs) in lhs_rhs {
                        database.guard(lhs, rhs);
                        database.guard(rhs, lhs);
                    }
                }
            }
            Rvalue::Ref(_, _, rhs) | Rvalue::RawPtr(_, rhs) => {
                if let Some(lit) = self.string_literals.get(&rhs.local) {
                    self.string_literals.insert(lhs.local, lit);
                }

                let lhs = place_vars(lhs, local_decls, locals, struct_fields);
                let rhs = place_vars(rhs, local_decls, locals, struct_fields);
                for (lhs, rhs) in lhs.skip(1).zip(rhs) {
                    database.guard(lhs, rhs);
                    database.guard(rhs, lhs);
                }
            }
            Rvalue::Use(Operand::Constant(c)) => {
                // from `rustc_middle/src/ty/print/pretty.rs`
                if let Const::Val(ConstValue::Scalar(Scalar::Ptr(ptr, _)), ty) = c.const_
                    && let TyKind::Ref(_, ty, _) = ty.kind()
                    && let TyKind::Array(ty, ct_len) = ty.kind()
                    && matches!(ty.kind(), TyKind::Uint(UintTy::U8))
                    && let Some(len) = ct_len.try_to_target_usize(self.ctxt.tcx)
                    && let (prov, offset) = ptr.into_parts()
                    && let Some(alloc) = self.ctxt.tcx.try_get_global_alloc(prov.alloc_id())
                    && let GlobalAlloc::Memory(alloc) = alloc
                    && let range = (AllocRange {
                        start: offset,
                        size: Size::from_bytes(len),
                    })
                    && let Ok(byte_str) = alloc
                        .inner()
                        .get_bytes_strip_provenance(&self.ctxt.tcx, range)
                {
                    self.string_literals.insert(lhs.local, byte_str);
                }
            }
            _ => {
                // no need. [`place_vars`] is a pure function
                // let _ = place_vars(lhs, local_decls, locals, struct_fields);
            }
        }
    }

    fn visit_terminator(&mut self, terminator: &Terminator<'tcx>, _location: Location) {
        let InferCtxt {
            local_decls,
            locals,
            fn_locals,
            struct_fields,
            tcx,
        } = self.ctxt;
        let database = &mut *self.database;

        if let Some(mir::MirFunctionCall {
            func,
            args,
            ref destination,
        }) = terminator.as_call(tcx)
        {
            match func {
                CallKind::FreeStanding(callee) => {
                    let sig = tcx.fn_sig(callee).skip_binder();
                    let fixed = sig.inputs().skip_binder().len();
                    if sig.c_variadic()
                        && fixed > 0
                        && args.len() > fixed
                        && forwards_format(tcx, callee, fixed - 1)
                    {
                        libc::call_printf(
                            &args[fixed - 1..],
                            local_decls,
                            locals,
                            struct_fields,
                            &self.string_literals,
                            database,
                        );
                    }
                    let mut callee_vars = fn_locals.0.contents_iter(callee).take(fixed + 1);

                    let dest = place_vars(destination, local_decls, locals, struct_fields);
                    let ret = callee_vars.next().unwrap();

                    let matches = dest.clone().count() == ret.clone().count()
                        && args
                            .iter()
                            .zip(fn_locals.0.contents_iter(callee).skip(1).take(fixed))
                            .all(|(argument, parameter)| {
                                struct_fields.count_ptr(argument.node.ty(local_decls, tcx))
                                    == parameter.count()
                            });
                    if !matches {
                        conservative_call(
                            destination,
                            args,
                            local_decls,
                            locals,
                            struct_fields,
                            database,
                        );
                        return;
                    }

                    let mut dest_ret = dest.zip(ret);

                    if let Some((dest, ret)) = dest_ret.next() {
                        database.guard(dest, ret)
                    }
                    for (dest, ret) in dest_ret {
                        database.guard(ret, dest);
                        database.guard(dest, ret);
                    }

                    for (arg, param_vars) in args.iter().zip(callee_vars) {
                        let Some(arg) = arg.node.place() else {
                            continue;
                        };
                        let arg_vars = place_vars(&arg, local_decls, locals, struct_fields);

                        let mut param_arg = param_vars.zip(arg_vars);
                        if let Some((param, arg)) = param_arg.next() {
                            database.guard(param, arg);
                        }
                        for (param, arg) in param_arg {
                            database.guard(arg, param);
                            database.guard(param, arg);
                        }
                    }
                }
                CallKind::LibC(ident) if ident.as_str() == "posix_spawn" => {
                    if let [_, path, _, _, _, env] = args
                        && private_spawn_path(tcx, self.owner, path.span)
                    {
                        for arg in [path, env] {
                            if let Some(value) = arg.node.place()
                                && let Some(var) =
                                    place_vars(&value, local_decls, locals, struct_fields).next()
                            {
                                database.bottom(var);
                            }
                        }
                    }
                }
                CallKind::LibC(ident) => {
                    // Translated formats retain the source argument types, even
                    // if a translation reorders them. Infer extents from the
                    // message id and leave the actual lookup in the program.
                    let message = match (ident.as_str(), args) {
                        ("gettext", [msg])
                        | ("dgettext", [_, msg])
                        | ("dcgettext", [_, msg, _]) => Some(msg),
                        _ => None,
                    };
                    if let Some(msg) = message.and_then(|m| m.node.place())
                        && let Some(&format) = self.string_literals.get(&msg.local)
                        && let Some(result) = destination.as_local()
                    {
                        self.string_literals.insert(result, format);
                    }
                    libc_call(
                        destination,
                        args,
                        ident,
                        local_decls,
                        locals,
                        struct_fields,
                        &self.string_literals,
                        database,
                    );
                }
                CallKind::RustLib(callee) => {
                    library_call(
                        destination,
                        args,
                        callee,
                        local_decls,
                        locals,
                        struct_fields,
                        database,
                        tcx,
                    );
                }
                CallKind::Impl(_) | CallKind::Closure | CallKind::Dynamic => conservative_call(
                    destination,
                    args,
                    local_decls,
                    locals,
                    struct_fields,
                    database,
                ),
            }
        }
    }
}

fn place_vars<'tcx>(
    place: &Place<'tcx>,
    local_decls: &impl HasLocalDecls<'tcx>,
    locals: &[Var],
    struct_fields: &StructFields,
) -> Range<Var> {
    let mut place_vars = Range {
        start: locals[place.local.index()],
        end: locals[place.local.index() + 1],
    };
    let mut base_ty = local_decls.local_decls()[place.local].ty;

    for projection_elem in place.projection {
        match projection_elem {
            ProjectionElem::Deref => {
                if place_vars.is_empty() {
                    return place_vars;
                }
                place_vars.start += 1;
                base_ty = base_ty.builtin_deref(true).unwrap();
            }
            ProjectionElem::Field(field, ty) => {
                if struct_fields.carriers.is_carrier(base_ty) {
                    if field.index() != 0 {
                        return place_vars.end..place_vars.end;
                    }
                    base_ty = ty;
                    continue;
                }
                match base_ty.kind() {
                    TyKind::Adt(adt_def, _) => {
                        assert!(place_vars.is_empty());
                        let Some(field_vars) = struct_fields.field(adt_def.did(), field.index())
                        else {
                            return place_vars;
                        };
                        place_vars = field_vars;
                        base_ty = ty;
                    }
                    TyKind::Tuple(tys) => {
                        let offset: usize = tys
                            .iter()
                            .take(field.index())
                            .map(|t| struct_fields.count_ptr(t))
                            .sum();
                        let field_count = struct_fields.count_ptr(ty);
                        if offset + field_count > place_vars.clone().count() {
                            return place_vars.end..place_vars.end;
                        }
                        place_vars = Range {
                            start: place_vars.start + offset,
                            end: place_vars.start + offset + field_count,
                        };
                        base_ty = ty;
                    }
                    _ => unreachable!(),
                }
            }
            ProjectionElem::Index(_) | ProjectionElem::ConstantIndex { .. } => {
                base_ty = base_ty.builtin_index().unwrap();
            }
            ProjectionElem::Subslice { .. } => {}
            ProjectionElem::OpaqueCast(ty)
            | ProjectionElem::Subtype(ty)
            | ProjectionElem::UnwrapUnsafeBinder(ty) => {
                base_ty = ty;
            }
            ProjectionElem::Downcast(..) => {
                // happens when asserting nonnullness of fn ptrs
                assert!(place_vars.is_empty());
                return place_vars;
            }
        }
    }

    place_vars
}

pub(crate) fn conservative_call<'tcx>(
    destination: &Place<'tcx>,
    args: &[Spanned<Operand<'tcx>>],
    local_decls: &impl HasLocalDecls<'tcx>,
    locals: &[Var],
    struct_fields: &StructFields,
    database: &mut BooleanSystem<Fatness>,
) {
    let dest_var = place_vars(destination, local_decls, locals, struct_fields);

    for var in dest_var {
        database.bottom(var);
    }

    for arg in args {
        let Some(arg) = arg.node.place() else {
            continue;
        };
        let arg_vars = place_vars(&arg, local_decls, locals, struct_fields);
        for var in arg_vars {
            database.bottom(var);
        }
    }
}
