//! Recognize private file-control dispatchers at a known command. Follow
//! only that one path, including jumps through C2Rust switch temporaries.
use rustc_abi::FieldIdx;
use rustc_hir::ExprKind as E;
use rustc_middle::{mir, ty};
use rustc_span::{Symbol, def_id::DefId};
use utils::hir::{called_function, eval_to_int, foreign_c_symbol};

use super::*;

// Linux fcntl.h.
const F_DUPFD: i32 = 0;
const F_GETFD: i32 = 1;
const F_SETFD: i32 = 2;
const F_GETFL: i32 = 3;
const F_SETFL: i32 = 4;
const F_DUPFD_CLOEXEC: i32 = 1030;

#[derive(Clone, Copy, PartialEq, Eq)]
enum Value {
    Unknown,
    Bits(u128),
    Descriptor,
    Argument,
    Record(FieldIdx),
    Varargs,
    Returned,
}

// The field used by the dispatcher must be the very field used to
// construct the typed request, even when other arguments are ignored.
fn integer_field(tcx: TyCtxt<'_>, arg: &hir::Expr<'_>) -> Option<(FieldIdx, Symbol)> {
    let ty = tcx.typeck(arg.hir_id.owner).expr_ty(arg);
    let TyKind::Adt(adt, params) = *ty.kind() else { return None };
    if !adt.is_struct() || adt.has_dtor(tcx) {
        return None;
    }
    let mut fields = adt
        .non_enum_variant()
        .fields
        .iter_enumerated()
        .filter(|(_, f)| f.ty(tcx, params) == tcx.types.i32);
    let (index, field) = fields.next()?;
    fields.next().is_none().then_some((index, field.name))
}

fn forwards<'tcx>(
    tcx: TyCtxt<'tcx>,
    callee: DefId,
    args: &[Value],
    command: i32,
    depth: u8,
) -> Option<()> {
    use Value::*;
    use mir::{BinOp, Operand, ProjectionElem, Rvalue, StatementKind as S, TerminatorKind as T};
    if let Some(symbol) = foreign_c_symbol(tcx, callee) {
        let [Descriptor, Bits(op), rest @ ..] = args else { return None };
        return (symbol.as_str() == "fcntl"
            && *op == command as u128
            && (matches!(command, F_GETFD | F_GETFL) || rest == [Argument]))
        .then_some(());
    }
    let id = callee.as_local()?;
    if depth == 0
        || tcx.def_kind(id) != DefKind::Fn
        || tcx.is_foreign_item(callee)
        || tcx.visibility(id).is_public()
        || tcx.codegen_fn_attrs(id).contains_extern_indicator()
    {
        return None;
    }
    let body = tcx.optimized_mir(id);
    if body.return_ty() != tcx.types.i32 {
        return None;
    }
    let mut values = vec![Unknown; body.local_decls.len()];
    let mut vararg = None;
    if tcx.fn_sig(id).skip_binder().skip_binder().c_variadic {
        // The only variadic case we need is an optional int after (fd, cmd).
        if body.arg_count != 3 || !matches!(args, [_, _] | [_, _, Argument]) {
            return None;
        }
        values[1..3].copy_from_slice(&args[..2]);
        values[3] = Varargs;
        vararg = args.get(2).copied();
    } else if body.arg_count == args.len() {
        values[1..=args.len()].copy_from_slice(args);
    } else {
        return None;
    }
    let read = |values: &[Value], op: &mir::Operand<'tcx>| match op {
        Operand::Constant(c) if c.ty().is_integral() || c.ty().is_bool() => c
            .const_
            .try_eval_bits(tcx, ty::TypingEnv::post_analysis(tcx, id))
            .map(Bits),
        Operand::Constant(_) => None,
        Operand::Move(place) | Operand::Copy(place) => {
            match (values[place.local.as_usize()], place.projection.as_slice()) {
                (v, []) => Some(v),
                (Record(field), [ProjectionElem::Field(i, _)]) if *i == field => Some(Argument),
                _ => None,
            }
        }
    };
    let mut called = false;
    let mut block = mir::START_BLOCK;
    // Reject loops, unknown conditions, indirect effects, and any changes
    // to the operation or its result.
    for _ in 0..body.basic_blocks.len() {
        let data = &body.basic_blocks[block];
        for stmt in &data.statements {
            let (dst, source) = match &stmt.kind {
                S::Assign(box pair) => (&pair.0, &pair.1),
                S::StorageDead(_) | S::StorageLive(_) | S::Nop => continue,
                _ => return None,
            };
            let v = match source {
                Rvalue::Use(op) => read(&values, op)?,
                Rvalue::Ref(_, _, p) if values[p.as_local()?.as_usize()] == Varargs => Varargs,
                Rvalue::BinaryOp(op @ (BinOp::Eq | BinOp::Ne), box (a, b)) => {
                    let (Bits(a), Bits(b)) = (read(&values, a)?, read(&values, b)?) else {
                        return None;
                    };
                    Bits(((a == b) == (*op == BinOp::Eq)) as u128)
                }
                _ => return None,
            };
            values[dst.as_local()?.as_usize()] = v;
        }
        block = match &data.terminator().kind {
            T::Goto { target } => *target,
            T::SwitchInt { discr, targets } => {
                let Bits(v) = read(&values, discr)? else { return None };
                targets.target_for_value(v)
            }
            T::Call {
                func,
                args,
                destination,
                target: Some(target),
                ..
            } if !called => {
                let (next, _) = func.const_fn_def()?;
                let args = args
                    .iter()
                    .map(|a| read(&values, &a.node))
                    .collect::<Option<Vec<_>>>()?;
                let dest = destination.as_local()?;
                values[dest.as_usize()] =
                    if args == [Varargs] && tcx.crate_name(next.krate).as_str() == "core" {
                        match tcx.item_name(next).as_str() {
                            "clone" => Varargs,
                            "arg" if body.local_decls[dest].ty == tcx.types.i32 => vararg.take()?,
                            _ => return None,
                        }
                    } else {
                        forwards(tcx, next, &args, command, depth - 1)?;
                        called = true;
                        Returned
                    };
                *target
            }
            T::Drop { place, target, .. } if values[place.as_local()?.as_usize()] == Varargs => {
                *target
            }
            T::Return => return (values[0] == Returned).then_some(()),
            _ => return None,
        };
    }
    None
}

fn initializer<'a>(arg: &'a hir::Expr<'a>) -> Option<&'a hir::Expr<'a>> {
    if let E::Block(block, _) = arg.kind {
        let [stmt] = block.stmts else { return None };
        let hir::StmtKind::Let(binding) = stmt.kind else { return None };
        if local_id(block.expr?)? != binding.pat.hir_id {
            return None;
        }
        return binding.init;
    }
    Some(arg)
}

// Extra arguments in non-variadic adapters may have been constructed
// explicitly. Never erase observable evaluation from the call site.
fn inert(e: &hir::Expr<'_>) -> bool {
    match e.kind {
        E::Lit(_) | E::Path(_) => true,
        E::Cast(inner, _) => inert(inner),
        E::Struct(_, fields, hir::StructTailExpr::None) => fields.iter().all(|f| inert(f.expr)),
        E::Block(..) => initializer(e).is_some_and(inert),
        _ => false,
    }
}

pub(super) fn fcntl(tcx: TyCtxt<'_>, call: &hir::Expr<'_>) -> bool {
    let E::Call(_, [fd, op, rest @ ..]) = call.kind else { return false };
    let Some(command @ (F_DUPFD..=F_SETFL | F_DUPFD_CLOEXEC)) = eval_to_int(op, tcx) else {
        return false;
    };
    let Some(callee) = called_function(call) else { return false };
    if !callee.is_local() || tcx.is_foreign_item(callee) || rest.len() > 2 {
        return false;
    }
    let types = tcx.typeck(call.hir_id.owner);
    if [fd, op, call]
        .iter()
        .any(|e| types.expr_ty(e) != tcx.types.i32)
    {
        return false;
    }
    let mut args = vec![Value::Descriptor, Value::Bits(command as u128)];
    for (index, arg) in rest.iter().enumerate() {
        args.push(if index == 0 && !matches!(command, F_GETFL | F_GETFD) {
            if types.expr_ty(arg) == tcx.types.i32 {
                Value::Argument
            } else if let Some((index, _)) = integer_field(tcx, arg) {
                Value::Record(index)
            } else {
                return false;
            }
        } else if inert(arg) {
            Value::Unknown
        } else {
            return false;
        });
    }
    forwards(tcx, callee, &args, command, 4).is_some()
}

// A descriptor-producing open helper may use the ordinary F_DUPFD
// operation to reserve the standard numbers before returning ownership.
pub(super) fn duplication_floor(tcx: TyCtxt<'_>, call: &hir::Expr<'_>) -> Option<i32> {
    let E::Call(_, [_, cmd, arg, tail @ ..]) = call.kind else { return None };
    if eval_to_int(cmd, tcx)? != F_DUPFD
        || !tail.iter().all(inert)
        || !(foreign_c_symbol(tcx, called_function(call)?).is_some_and(|s| s.as_str() == "fcntl")
            || fcntl(tcx, call))
    {
        return None;
    }
    let mut target = initializer(arg)?;
    if let E::Struct(_, fields, hir::StructTailExpr::None) = target.kind {
        let (_, name) = integer_field(tcx, target)?;
        let mut floor = None;
        for f in fields {
            if f.ident.name == name {
                floor = Some(f.expr);
            } else if !inert(f.expr) {
                return None;
            }
        }
        target = floor?;
    }
    if let E::Binary(op, left, right) = target.kind
        && op.node == hir::BinOpKind::Add
    {
        eval_to_int(left, tcx)?.checked_add(eval_to_int(right, tcx)?)
    } else {
        eval_to_int(target, tcx)
    }
}

pub(super) fn request(
    tcx: TyCtxt<'_>,
    map: &utils::ir::AstToHir,
    command: i32,
    args: &[P<Expr>],
) -> Option<String> {
    let is_query = matches!(command, F_GETFD | F_GETFL);
    let ignored = if is_query { args } else { args.get(1..)? };
    if !ignored
        .iter()
        .all(|a| map.get_expr(unwrap_paren(a).id, tcx).is_some_and(inert))
    {
        return None;
    }
    if is_query {
        let query = if command == F_GETFD {
            "F_GETFD"
        } else {
            "F_GETFL"
        };
        return Some(query.to_owned());
    }
    let arg = args.first()?;
    let mut text = pprust::expr_to_string(arg);
    let value = map.get_expr(unwrap_paren(arg).id, tcx)?;
    if let Some((_, field)) = integer_field(tcx, value) {
        text = format!("({text}).{field}");
    } else if !tcx.typeck(value.hir_id.owner).expr_ty(value).is_integral() {
        return None;
    }
    Some(match command {
        F_DUPFD => format!("F_DUPFD(({text}) as i32)"),
        F_DUPFD_CLOEXEC => format!("F_DUPFD_CLOEXEC(({text}) as i32)"),
        F_SETFD => format!("F_SETFD(::nix::fcntl::FdFlag::from_bits_retain(({text}) as i32))"),
        F_SETFL => format!("F_SETFL(::nix::fcntl::OFlag::from_bits_retain(({text}) as i32))"),
        _ => return None,
    })
}

#[cfg(test)]
mod tests {
    use super::super::tests::run_test;

    const DISPATCH: &str = r#"
extern "C" {
    fn fcntl(fd: i32, command: i32, ...) -> i32;
    fn other() -> i32;
}
unsafe fn dispatch(fd: i32, op: i32, number: i32, unused: *mut u8) -> i32 {
    let mut result = -1;
    match op {
        0 => { result = fcntl(fd, 0, number); }
        _ => {
            let mut block: u64;
            match op {
                3 => { block = 0x8000000000000001; }
                2 | 4 => { block = 1; }
                _ => { result = fcntl(fd, op, unused); block = 0; }
            }
            match block {
                0x8000000000000001 => { block = 2; }
                _ => {}
            }
            match block {
                2 => { result = fcntl(fd, op, 0); }
                1 => { result = fcntl(fd, op, number); }
                _ => {}
            }
        }
    }
    result
}
unsafe fn use_flags(flags: i32) {
    dispatch(1, 3, 0, 0 as *mut u8);
    dispatch(1, 4, flags, 0 as *mut u8);
    dispatch(1, 2, flags, 0 as *mut u8);
}
"#;

    #[test]
    fn switches_follow_the_requested_command_only() {
        let result = run_test(
            DISPATCH,
            &[
                "FcntlArg::F_GETFL",
                "FcntlArg::F_SETFL",
                "FcntlArg::F_SETFD",
                "FdFlag::from_bits_retain",
            ],
            &["dispatch(1,"],
        );
        assert!(result.dependencies.nix_fs);
        for other in [
            DISPATCH.replace("block = 2;", "block = 0;"),
            DISPATCH.replace("fcntl(fd, op, 0)", "fcntl(fd, 1, 0)"),
            DISPATCH.replace("fcntl(fd, op, 0)", "fcntl(2, op, 0)"),
            DISPATCH.replace("= fcntl(fd, op, 0)", "= { other(); fcntl(fd, op, 0) }"),
            DISPATCH.replace("= fcntl(fd, op, 0)", "= fcntl(fd, op, 0) + 1"),
            DISPATCH.replace("dispatch(1, 3, 0", "dispatch(1, 3, other()"),
            DISPATCH.replace(
                "2 => { result = fcntl(fd, op, 0);",
                "2 => { if number == 0 { return -1; } result = fcntl(fd, op, 0);",
            ),
        ] {
            run_test(&other, &["dispatch(1, 3,"], &["FcntlArg::F_GETFL"]);
        }
    }

    #[test]
    fn duplicates_and_integer_records_preserve_the_forwarded_value() {
        let source = r#"
extern "C" { fn fcntl(fd: i32, command: i32, ...) -> i32; fn other(fd: i32) -> i32; }
struct Argument { value: i32, ptr: *mut u8 }
unsafe fn forward(fd: i32, cmd: i32, value: i32) -> i32 {
    fcntl(fd, cmd, value)
}
unsafe fn choose(fd: i32, cmd: i32, arg: Argument) -> i32 {
    if cmd == 0 { return forward(fd, 0, arg.value); }
    other(fd)
}
unsafe fn run(fd: i32) {
    choose(1, 0, { let init = Argument { value: 2 + 1, ptr: 0 as *mut u8 }; init });
    fcntl(2, 1030, fd);
    fcntl(2, 1);
}
"#;
        let valid = run_test(
            source,
            &[
                "FcntlArg::F_DUPFD(",
                "FcntlArg::F_DUPFD_CLOEXEC",
                "FcntlArg::F_GETFD",
            ],
            &["choose(1, 0,"],
        );
        let changed = run_test(
            &source.replace("forward(fd, 0, arg.value)", "forward(fd, 0, 0)"),
            &[],
            &[],
        );
        assert_eq!(valid.code.matches("choose(").count(), 1, "{}", valid.code);
        assert_eq!(changed.code.matches("choose(").count(), 2);
    }

    #[test]
    fn variadic_dispatch_forwards_at_most_one_integer() {
        let source = r#"
#![feature(c_variadic)]
extern "C" { fn fcntl(fd: i32, command: i32, ...) -> i32; }
unsafe extern "C" fn dispatch(fd: i32, cmd: i32, mut args: ...) -> i32 {
    let mut cursor: core::ffi::VaListImpl;
    let mut result = -1;
    cursor = args.clone();
    match cmd {
        3 => result = fcntl(fd, cmd),
        _ => { let n = cursor.arg::<i32>(); result = fcntl(fd, cmd, n); }
    }
    result
}
unsafe fn run() {
    dispatch(1, 3);
    dispatch(2, 0, 3);
}
"#;
        run_test(
            source,
            &["FcntlArg::F_DUPFD", "FcntlArg::F_GETFL"],
            &["dispatch(1", "dispatch(2"],
        );
        for other in [
            source.replace("let n =", "cursor.arg::<i32>(); let n ="),
            source.replace("arg::<i32>", "arg::<i64>"),
        ] {
            run_test(&other, &["dispatch(2"], &["FcntlArg::F_DUPFD"]);
        }
    }
}
