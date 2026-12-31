//! Recover concrete streams passed to checked close or kept in output records.
use rustc_hash::FxHashMap;
use rustc_hir::{Expr, ExprKind as E};
use rustc_middle::ty::TyCtxt;
use utils::{
    file::api_list::Permission,
    hir::{foreign_name, is_null_pointer, local_id},
};

use super::{
    hir_ctx::{HirCtx, HirLoc},
    stream_ty::{Pot, StreamType},
    visitor::Parameter,
};

// A consuming parameter inferred from fclose alone has no Write bound.
// Use the caller's concrete stream when all non-null arguments agree so
// that a checked close can flush the writer and still check close itself.
pub(super) fn specialize_close<'a>(
    tcx: TyCtxt<'_>,
    ctx: &HirCtx,
    params: &FxHashMap<Parameter, HirLoc>,
    pots: &mut FxHashMap<HirLoc, Pot<'a>>,
) {
    let mut changes = vec![];
    for (param, &loc) in params {
        let Some(pot) = pots.get(&loc) else { continue };
        if !pot.permissions.contains(Permission::Close)
            || pot.permissions.count() != 1
            || !matches!(pot.ty, StreamType::Option(StreamType::Impl(_)))
            || tcx.visibility(param.func).is_public()
        {
            continue;
        }
        let mut ty = None;
        let agrees = ctx.callee_span_to_hir_id.values().all(|&id| {
            let call = tcx.hir_expect_expr(id);
            if ctx.call_span_to_callee_id.get(&call.span) != Some(&param.func) {
                return true;
            }
            let E::Call(_, args) = call.kind else { return false };
            let Some(arg) = args.get(param.index) else { return false };
            if is_null_pointer(tcx, arg) {
                return true;
            }
            let Some(arg) = ctx
                .bound_span_to_loc
                .get(&arg.span)
                .and_then(|l| pots.get(l))
            else {
                return false;
            };
            matches!(
                arg.ty,
                StreamType::Option(
                    StreamType::File
                        | StreamType::RegisteredWriter
                        | StreamType::BufWriter(StreamType::File)
                        | StreamType::BufReader(StreamType::File)
                )
            ) && ty.replace(arg.ty).is_none_or(|old| old == arg.ty)
        });
        if agrees && let Some(ty) = ty {
            changes.push((loc, ty));
        }
    }
    for (loc, ty) in changes {
        pots.get_mut(&loc).unwrap().ty = ty;
    }
}

// A process exit can bypass the remaining writers in a record array when
// closing one fails. Register the buffered output so it is still reachable
// from the exit hook. Other streams keep their ordinary file representation.
pub(super) fn register_writers(
    tcx: TyCtxt<'_>,
    ctx: &HirCtx,
    pots: &mut FxHashMap<HirLoc, Pot<'_>>,
) -> bool {
    fn writer(pot: &Pot<'_>) -> bool {
        matches!(
            pot.ty,
            StreamType::Option(StreamType::BufWriter(StreamType::File))
        ) && pot
            .permissions
            .iter()
            .all(|p| matches!(p, Permission::Write | Permission::Close))
    }
    let mut register = vec![];
    for (&field, pot) in pots.iter() {
        if !matches!(field, HirLoc::Field(..)) || !writer(pot) {
            continue;
        }
        let Some(rhs) = only_source(tcx, ctx, field) else { continue };
        let local = local_id(rhs).map(HirLoc::Local);
        let call = if let Some(loc) = local {
            if !pots.get(&loc).is_some_and(writer) {
                continue;
            }
            let Some(source) = only_source(tcx, ctx, loc) else { continue };
            source
        } else {
            rhs
        };
        if foreign_name(tcx, call).is_some_and(|s| s.as_str() == "fdopen") {
            register.push(field);
            register.extend(local);
        }
    }
    for loc in &register {
        pots.get_mut(loc).unwrap().ty = &StreamType::Option(&StreamType::RegisteredWriter);
    }
    !register.is_empty()
}

fn only_source<'tcx>(tcx: TyCtxt<'tcx>, ctx: &HirCtx, loc: HirLoc) -> Option<&'tcx Expr<'tcx>> {
    let mut sources = ctx
        .rhs_of_lhs(loc)
        .map(|&(_, id)| tcx.hir_expect_expr(id))
        .filter(|rhs| !is_null_pointer(tcx, rhs));
    let source = sources.next()?;
    sources.next().is_none().then_some(source)
}

#[cfg(test)]
mod tests {
    use crate::tests::run_test;

    #[test]
    fn checked_close_through_a_nullable_consuming_helper() {
        let code = r#"
#[repr(C)]
struct Output { fp: *mut FILE }
unsafe fn finish(mut fp: *mut FILE) -> i32 {
    if !fp.is_null() { return fclose(fp); }
    return 0;
}
unsafe fn run(mut out: &mut Output, name: &[i8]) -> i32 {
    let mut f: *mut FILE = fopen(name.as_ptr(), b"w\0".as_ptr() as *const i8);
    if f.is_null() { return finish(std::ptr::null_mut()); }
    out.fp = f;
    fputc(1, out.fp);
    return finish(out.fp);
}
"#;
        run_test(
            code,
            &[
                "fn finish(mut fp: Option<std::io::BufWriter<std::fs::File>>",
                "finish(None)",
                "Write::flush",
                "::nix::unistd::close(__x.into_parts().0)",
                "Errno::set_raw(code)",
            ],
            &["finish<TT0>", "let __v = 0;"],
        );
        let mixed = code.to_string()
            + r#"
unsafe fn read(name: &[i8]) -> i32 {
    let mut f: *mut FILE = fopen(name.as_ptr(), b"r\0".as_ptr() as *const i8);
    fgetc(f);
    return finish(f);
}
"#;
        run_test(
            &mixed,
            &["finish<TT0>"],
            &["::nix::unistd::close(__x.into_parts().0)"],
        );
    }

    #[test]
    fn unbuffered_write_borrows_the_stream_owning_the_saved_descriptor() {
        let code = r#"
extern "C" { fn write(fd: i32, buf: *const libc::c_void, n: usize) -> isize; }
#[repr(C)]
struct Output { fd: i32, fp: *mut FILE }
unsafe fn create(name: &[i8]) -> i32 { return open(name.as_ptr(), 1); }
unsafe fn send(fd: i32, bytes: &[u8]) -> isize {
    return write(fd, bytes.as_ptr() as *const _, bytes.len());
}
unsafe fn finish_entry(mut fp: *mut FILE) -> i32 {
    if !fp.is_null() { return fclose(fp); }
    return 0;
}
unsafe fn write_entry(files: &mut [Output], i: usize, name: &[i8], buffered: bool) -> i32 {
    files[i].fd = -1;
    let mut fd: i32 = create(name);
    if fd < 0 { return finish_entry(std::ptr::null_mut()); }
    files[i].fd = fd;
    let mut fp: *mut FILE = fdopen(fd, b"a\0".as_ptr() as *const i8);
    if fp.is_null() { return -1; }
    files[i].fp = fp;
    if buffered { fputc(1, files[i].fp); } else { send(files[i].fd, b"x"); }
    let status = finish_entry(files[i].fp);
    files[i].fp = std::ptr::null_mut();
    files[i].fd = -2;
    return status;
}
"#;
        let with_hook = crate::tests::CHECKED_OUTPUTS.to_owned() + code;
        run_test(
            &with_hook,
            &["report(); crate::__crat_files::flush_all();"],
            &["from_raw_fd("],
        );
        let direct = code.replace(
            r#"send(files[i].fd, b"x")"#,
            r#"write(files[i].fd, b"x".as_ptr() as *const _, 1)"#,
        );
        for input in [code, direct.as_str()] {
            run_test(
                input,
                &[
                    "crate::__crat_files::Writer::new(",
                    "crate::__crat_files::with(",
                    "crate::__crat_files::take(",
                    "Option<crate::__crat_files::Writer>",
                    "::nix::unistd::write",
                    "Write::flush",
                    "::nix::unistd::close(__x.into_file())",
                    "files[i].fd = -2;",
                ],
                &["from_raw_fd(", "fdopen(", "::flush_all();"],
            );
        }
    }
}
