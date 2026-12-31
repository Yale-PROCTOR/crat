//! Open descriptors as owners, including wrappers that keep newly opened
//! files out of the standard descriptor range.
use rustc_hir::{ExprKind as E, StmtKind as S};
use utils::hir::{
    block_result, called_function, eval_to_int, foreign_c_symbol, optional_reborrow, return_parts,
    unwrap_drop_temps,
};

use super::*;

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Open {
    Direct,
    Safer,
}

// Pointer promotion can leave just the first byte in a helper's formal
// parameter. Recover the full path before entering that helper.
pub(super) fn first_path<'tcx>(
    tcx: TyCtxt<'tcx>,
    ty: rustc_middle::ty::Ty<'tcx>,
    base: &str,
    bytemuck: &mut bool,
) -> Option<String> {
    let (TyKind::Array(elem, _) | TyKind::Slice(elem)) = ty.peel_refs().kind() else {
        return None;
    };
    let bytes = if *elem == tcx.types.i8 {
        *bytemuck = true;
        format!("::bytemuck::cast_slice(&({base})[..])")
    } else if *elem == tcx.types.u8 {
        format!("&({base})[..]")
    } else {
        return None;
    };
    Some(format!(
        "::std::ffi::CStr::from_bytes_until_nul({bytes}).ok()"
    ))
}

pub(super) fn is_errno(tcx: TyCtxt<'_>, e: &hir::Expr<'_>) -> bool {
    matches!(e.kind, E::Unary(UnOp::Deref, p)
        if called_function(p).and_then(|d| foreign_c_symbol(tcx, d))
            .is_some_and(|s| s.as_str() == "__errno_location"))
}

pub(super) fn saved_close(tcx: TyCtxt<'_>, stmts: &[hir::Stmt<'_>], fd: HirId) -> Option<()> {
    let [save, close, restore] = stmts else { return None };
    let S::Let(save) = save.kind else { return None };
    let S::Semi(close) = close.kind else { return None };
    let S::Semi(restore) = restore.kind else { return None };
    let E::Call(_, [arg]) = close.kind else { return None };
    let E::Assign(target, value, _) = restore.kind else { return None };
    (local_id(arg)? == fd
        && foreign_c_symbol(tcx, called_function(close)?)?.as_str() == "close"
        && is_errno(tcx, save.init?)
        && is_errno(tcx, target)
        && local_id(value)? == save.pat.hir_id)
        .then_some(())
}

// Recognize the range test, duplicate, close and errno preservation together.
// The outer wrapper forwards descriptors above stderr and failures unchanged.
pub(crate) fn safer(tcx: TyCtxt<'_>, call: &hir::Expr<'_>) -> Option<()> {
    let body = tcx.hir_maybe_body_owned_by(called_function(call)?.as_local()?)?;
    let [fd] = body.params else { return None };
    let fd = fd.pat.hir_id;
    let ([stmt], result) = return_parts(body)? else { return None };
    let S::Expr(branch) = stmt.kind else { return None };
    let E::If(test, yes, None) = branch.kind else { return None };
    let E::Binary(and, low, high) = unwrap_drop_temps(test).kind else { return None };
    let E::Binary(le1, first, a) = low.kind else { return None };
    let E::Binary(le2, b, last) = high.kind else { return None };
    if local_id(result)? != fd
        || and.node != BinOpKind::And
        || le1.node != BinOpKind::Le
        || le2.node != BinOpKind::Le
        || local_id(a)? != fd
        || local_id(b)? != fd
        || eval_to_int(first, tcx)? != 0
        || eval_to_int(last, tcx)? != 2
    {
        return None;
    }
    let ([dup, tail @ ..], assign) = block_result(yes)? else { return None };
    let S::Let(dup) = dup.kind else { return None };
    saved_close(tcx, tail, fd)?;
    let E::Assign(dest, source, _) = assign.kind else { return None };
    if local_id(dest)? != fd || local_id(source)? != dup.pat.hir_id {
        return None;
    }
    let dup = dup.init?;
    let E::Call(_, [source, ..]) = dup.kind else { return None };
    if local_id(source)? != fd {
        return None;
    }
    // A one-argument helper can supply both the action and minimum descriptor.
    let op = if let E::Call(_, [_]) = dup.kind {
        let body = tcx.hir_maybe_body_owned_by(called_function(dup)?.as_local()?)?;
        let [arg] = body.params else { return None };
        let ([], op) = return_parts(body)? else { return None };
        let E::Call(_, [source, ..]) = op.kind else { return None };
        (local_id(source)? == arg.pat.hir_id).then_some(op)?
    } else {
        dup
    };
    (control::duplication_floor(tcx, op)? == 3).then_some(())
}

// A variadic wrapper unpacks the third argument only for O_CREAT. Restrict
// recovery to the straight-line va_copy and single mode read.
fn variadic_mode(
    tcx: TyCtxt<'_>,
    stmts: &[hir::Stmt<'_>],
    flags: HirId,
    mode: HirId,
    args: HirId,
) -> Option<()> {
    let [init, branch] = stmts else { return None };
    let S::Let(zero) = init.kind else { return None };
    let S::Expr(branch) = branch.kind else { return None };
    let E::If(test, yes, None) = branch.kind else { return None };
    let E::Binary(ne, mask, rhs) = unwrap_drop_temps(test).kind else { return None };
    let E::Binary(and, value, bits) = mask.kind else { return None };
    let ([decl, copy], set) = block_result(yes)? else { return None };
    let S::Let(ap) = decl.kind else { return None };
    let S::Semi(copy) = copy.kind else { return None };
    let E::Assign(dest, clone, _) = copy.kind else { return None };
    let E::MethodCall(clone, source, [], _) = clone.kind else { return None };
    let E::Assign(target, read, _) = set.kind else { return None };
    let E::MethodCall(arg, list, [], _) = read.kind else { return None };
    (zero.pat.hir_id == mode
        && eval_to_int(zero.init?, tcx)? == 0
        && ne.node == BinOpKind::Ne
        && eval_to_int(rhs, tcx)? == 0
        && and.node == BinOpKind::BitAnd
        && local_id(value)? == flags
        && eval_to_int(bits, tcx)? == 0o100
        && ap.init.is_none()
        && local_id(dest)? == ap.pat.hir_id
        && clone.ident.as_str() == "clone"
        && local_id(source)? == args
        && local_id(target)? == mode
        && arg.ident.as_str() == "arg"
        && local_id(list)? == ap.pat.hir_id)
        .then_some(())
}

pub(super) fn classify(tcx: TyCtxt<'_>, call: &hir::Expr<'_>) -> Option<Open> {
    let did = called_function(call)?;
    if let Some(name) = foreign_c_symbol(tcx, did) {
        return (name.as_str() == "open").then_some(Open::Direct);
    }
    let body = tcx.hir_maybe_body_owned_by(did.as_local()?)?;
    let [file, flags, third] = body.params else { return None };
    let (stmts, wrap) = return_parts(body)?;
    let E::Call(_, [open]) = wrap.kind else { return None };
    let E::Call(_, [path, mask, mode]) = open.kind else { return None };
    if foreign_c_symbol(tcx, called_function(open)?)?.as_str() != "open"
        || local_id(optional_reborrow(tcx, path).unwrap_or(path))? != file.pat.hir_id
        || local_id(mask)? != flags.pat.hir_id
    {
        return None;
    }
    let mode = local_id(mode)?;
    if tcx
        .fn_sig(did)
        .instantiate_identity()
        .skip_binder()
        .c_variadic
    {
        variadic_mode(tcx, stmts, flags.pat.hir_id, mode, third.pat.hir_id)?;
    } else if !stmts.is_empty() || mode != third.pat.hir_id {
        return None;
    }
    safer(tcx, wrap)?;
    Some(Open::Safer)
}

impl TransformVisitor<'_> {
    // A native creator can still supply an integer. In the only arm that
    // needs a borrow, the range check identifies the exact standard stream.
    pub(super) fn safer_fd(&mut self, call: &hir::Expr<'_>, args: &[P<Expr>]) -> Option<Expr> {
        let [fd] = args else { return None };
        safer(self.tcx, call)?;
        let fd = pprust::expr_to_string(fd);
        self.nix_fs = true;
        Some(expr!(
            "{{
            let ___fd = {fd};
            if (0..=2).contains(&___fd) {{
                let ___cmd = ::nix::fcntl::FcntlArg::F_DUPFD(3);
                let ___dup = match ___fd {{
                    0 => ::nix::fcntl::fcntl(::std::io::stdin(), ___cmd),
                    1 => ::nix::fcntl::fcntl(::std::io::stdout(), ___cmd),
                    _ => ::nix::fcntl::fcntl(::std::io::stderr(), ___cmd),
                }};
                let ___saved = ::nix::errno::Errno::last_raw();
                let _ = ::nix::unistd::close(___fd);
                ::nix::errno::Errno::set_raw(___saved);
                ___dup.unwrap_or(-1)
            }} else {{ ___fd }}
        }}"
        ))
    }

    fn open_path(&mut self, path: &Expr, open: impl FnOnce(&str) -> String) -> Option<String> {
        let tcx = self.tcx;
        // A promoted helper receives only an optional first byte. Recover
        // the full slice at the call site, before that information is lost.
        if let ExprKind::MethodCall(call) = &unwrap_paren(path).kind
            && call.args.is_empty()
            && matches!(call.seg.ident.as_str(), "first" | "as_ref")
        {
            let base = unwrap_paren(&call.receiver);
            let hir = self.ast_to_hir.get_expr(base.id, tcx)?;
            let ty = tcx.typeck(hir.hir_id.owner).expr_ty(hir);
            let base = pprust::expr_to_string(base);
            let path = match (call.seg.ident.as_str(), ty.peel_refs().kind()) {
                ("first", _) => first_path(tcx, ty, &base, &mut self.bytemuck)?,
                ("as_ref", TyKind::RawPtr(elem, _))
                    if *elem == tcx.types.i8 || *elem == tcx.types.u8 =>
                {
                    // Keep plain variable uses visible to later string recovery.
                    // Evaluate projections and other expressions exactly once.
                    if matches!(hir.kind, E::Path(_)) {
                        format!(
                            "if ({base}).is_null() {{ None }} else {{ Some(::std::ffi::CStr::from_ptr(({base}) as _)) }}"
                        )
                    } else {
                        format!(
                            "{{ let ___ptr = {base}; if ___ptr.is_null() {{ None }} else {{ Some(::std::ffi::CStr::from_ptr(___ptr as _)) }} }}"
                        )
                    }
                }
                _ => return None,
            };
            let create = open("___path");
            return Some(format!(
                "match {path} {{
                Some(___path) => {create},
                None => {{ ::nix::errno::Errno::EFAULT.set(); None }}
            }}"
            ));
        }
        if let Some(bytes) = self.c_byte_slice(path) {
            return Some(open(&format!(
                "::std::ffi::CStr::from_bytes_until_nul({bytes}).unwrap()"
            )));
        }
        // An unresolved C string (e.g. a raw argv element) does not
        // prevent owning the file returned by open.
        let arg = self.ast_to_hir.get_expr(unwrap_paren(path).id, tcx)?;
        // An optional reference to the first byte inside a helper has
        // already lost its extent. Recover only the caller's full path.
        if optional_reborrow(tcx, arg).is_some() {
            return None;
        }
        let TyKind::RawPtr(elem, _) = tcx.typeck(arg.hir_id.owner).expr_ty(arg).kind() else {
            return None;
        };
        if *elem != tcx.types.i8 && *elem != tcx.types.u8 {
            return None;
        }
        Some(open(&format!(
            "::std::ffi::CStr::from_ptr(({}) as _)",
            pprust::expr_to_string(path)
        )))
    }

    pub(super) fn open_file(&mut self, kind: Open, args: &[P<Expr>]) -> Option<String> {
        let [path, flags, rest @ ..] = args else { return None };
        let mode = match rest {
            // A two-argument call cannot supply the mode required for creation.
            [] if self
                .ast_to_hir
                .constant_int(flags, self.tcx)
                .is_none_or(|n| n & (0o100 | 0o20000000) == 0) =>
            {
                "::nix::sys::stat::Mode::empty()".to_string()
            }
            [mode] => format!(
                "::nix::sys::stat::Mode::from_bits_truncate(({}) as _)",
                pprust::expr_to_string(mode)
            ),
            _ => return None,
        };
        let flags = pprust::expr_to_string(flags);
        let open = self.open_path(path, |name| {
            format!(
                "::nix::fcntl::open(
                {name},
                ::nix::fcntl::OFlag::from_bits_retain({flags}), {mode}
            ).ok()"
            )
        })?;
        self.nix_fs = true;
        if kind == Open::Safer {
            self.rustix_features.insert("fs");
            Some(safer_file(&open))
        } else {
            Some(format!("{open}.map(::std::fs::File::from)"))
        }
    }
}

// Linux rustix returns an OwnedFd for F_DUPFD_CLOEXEC. Clear
// close-on-exec to preserve the wrapper's F_DUPFD semantics.
pub(crate) fn safer_file(open: &str) -> String {
    format!("{open}.and_then(|___fd| {{
        if ::std::os::fd::AsRawFd::as_raw_fd(&___fd) > 2 {{
            Some(___fd)
        }} else {{
            let ___dup = ::rustix::io::fcntl_dupfd_cloexec(&___fd, 3).and_then(|fd| {{
                ::rustix::io::fcntl_setfd(&fd, ::rustix::io::FdFlags::empty()).map(|_| fd)
            }});
            let ___saved = ___dup.as_ref().err().map_or_else(::nix::errno::Errno::last_raw, |e| e.raw_os_error());
            ::std::mem::drop(___fd);
            ::nix::errno::Errno::set_raw(___saved);
            ___dup.ok()
        }}
    }}).map(::std::fs::File::from)")
}

#[cfg(test)]
mod tests {
    use super::super::tests::run_test;

    const OPEN: &str = r#"
extern "C" {
    fn open(p: *const i8, flags: i32, ...) -> i32;
    fn close(fd: i32) -> i32;
    fn __errno_location() -> *mut i32;
    fn fcntl(fd: i32, cmd: i32, ...) -> i32;
}
unsafe fn duplicate(fd: i32) -> i32 { fcntl(fd, 0, 2 + 1) }
unsafe fn keep_standard_free(mut n: i32) -> i32 {
    if 0 <= n && n <= 2 {
        let copy = duplicate(n);
        let save = *__errno_location();
        close(n);
        *__errno_location() = save;
        n = copy;
    }
    n
}
unsafe fn create(name: Option<&i8>, flags: i32, mode: u32) -> i32 {
    keep_standard_free(open(name.as_deref().map_or(std::ptr::null::<i8>(), |x| x), flags, mode))
}
unsafe fn use_it(name: &[i8], flags: i32, mode: u32) -> i32 {
    let fd = create(name.first(), flags, mode);
    if fd < 0 { return -1; }
    close(fd)
}
"#;

    #[test]
    fn open_wrapper_preserves_mode_and_reserves_standard_descriptors() {
        let r = run_test(
            OPEN,
            &[
                "Option<::std::fs::File>",
                "fcntl_dupfd_cloexec",
                "fcntl_setfd",
                "from_bytes_until_nul",
                "Errno::set_raw",
                "Mode::from_bits_truncate",
            ],
            &["create(name.first()", "from_raw_fd", "CStr::from_ptr"],
        );
        assert!(r.dependencies.nix_fs && r.dependencies.bytemuck.get());
        assert!(r.dependencies.rustix_features.contains(&"fs"));
    }

    #[test]
    fn retain_nullable_paths_and_numeric_owners() {
        let input = OPEN
            .replace("name: &[i8]", "name: *const i8")
            .replace("name.first()", "name.as_ref()");
        run_test(
            &input,
            &["(name).is_null()", "CStr::from_ptr", "Errno::EFAULT.set()"],
            &["create(name.as_ref()"],
        );
        run_test(
            &(OPEN.to_owned() + "unsafe fn transfer(fd: i32) -> i32 { keep_standard_free(fd) }"),
            &[
                "FcntlArg::F_DUPFD(3)",
                "close(___fd)",
                "Errno::set_raw(___saved)",
            ],
            &["keep_standard_free(fd)", "from_raw_fd"],
        );
    }

    #[test]
    fn unpack_a_conditional_creation_mode() {
        let input = format!("#![feature(c_variadic)]\n{}", OPEN.replace(
            "unsafe fn create(name: Option<&i8>, flags: i32, mode: u32) -> i32 {",
            r#"unsafe extern "C" fn create(name: Option<&i8>, flags: i32, mut args: ...) -> i32 {
                let mut mode: u32 = 0;
                if flags & 0o100 != 0 {
                    let mut list: ::core::ffi::VaListImpl;
                    list = args.clone();
                    mode = list.arg::<u32>();
                }"#,
        ));
        run_test(
            &input,
            &["fcntl_dupfd_cloexec", "Mode::from_bits_truncate"],
            &["create(name.first()"],
        );
        run_test(
            &input.replace("flags & 0o100", "flags & 0o200"),
            &["create(name.first()"],
            &["fcntl_dupfd_cloexec"],
        );
    }

    #[test]
    fn reject_unknown_descriptor_or_argument_changes() {
        for s in [
            OPEN.replace("n <= 2", "n <= 3"),
            OPEN.replace("2 + 1", "1 + 1"),
            OPEN.replace("close(n);", "close(copy);"),
            OPEN.replace("*__errno_location() = save;", "*__errno_location() = 0;"),
            OPEN.replace("flags, mode))", "flags | 1024, mode))"),
            OPEN.replace("flags, mode))", "flags, 0u32))"),
            OPEN.replace("name: &[i8]", "name: Option<&i8>")
                .replace("name.first()", "name"),
        ] {
            run_test(
                &s,
                &["let fd = create("],
                &["fcntl_dupfd_cloexec", "CStr::from_ptr"],
            );
        }
    }
}
