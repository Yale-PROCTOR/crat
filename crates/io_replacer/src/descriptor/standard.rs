//! Resolve a standard stream or control argument through private helpers.
//! An integer descriptor can double as the target of dup2, so changing a
//! forwarded parameter to BorrowedFd is not always possible.
use rustc_hir::{ExprKind as E, StmtKind as S};
use utils::hir::{
    block_result, called_function, eval_to_int, foreign_c_symbol, optional_reborrow, return_parts,
    unwrap_drop_temps,
};

use super::*;

pub(super) fn stream_static(tcx: TyCtxt<'_>, e: &hir::Expr<'_>) -> Option<i32> {
    if let E::Path(hir::QPath::Resolved(_, path)) = e.kind
        && let Res::Def(DefKind::Static { .. }, id) = path.res
        && tcx.is_foreign_item(id)
    {
        // freopen may redirect a standard stream in place, but
        // replacing the FILE pointer can change its descriptor.
        for path in utils::ir::path_uses(tcx, path.res) {
            match parent_expr(tcx, path)?.kind {
                E::Assign(lhs, _, _) if lhs.hir_id == path => return None,
                E::AddrOf(..) => return None,
                _ => {}
            }
        }
        let symbol = tcx
            .codegen_fn_attrs(id)
            .link_name
            .unwrap_or_else(|| tcx.item_name(id));
        return match symbol.as_str() {
            "stdin" => Some(0),
            "stdout" => Some(1),
            "stderr" => Some(2),
            _ => None,
        };
    }
    None
}

impl TransformVisitor<'_> {
    // C2Rust marks parameters mut even if the value is only ever copied.
    // Require direct callers and reject assignments, address-taking, and
    // captures. Preserve the single-use rule for optional offset references.
    pub(super) fn forwarded_constant<T: Eq>(
        &self,
        param: &hir::Expr<'_>,
        mut evaluate: impl std::ops::FnMut(&hir::Expr<'_>) -> Option<T>,
    ) -> Option<T> {
        let tcx = self.tcx;
        let binding = local_id(param)?;
        let owner = binding.owner.def_id;
        if tcx.def_kind(owner) != DefKind::Fn
            || tcx.visibility(owner).is_public()
            || tcx.codegen_fn_attrs(owner).contains_extern_indicator()
        {
            return None;
        }
        let index = tcx
            .hir_body_owned_by(owner)
            .params
            .iter()
            .position(|p| p.pat.hir_id == binding)?;
        let ty = tcx.typeck(owner).node_type(binding);
        for &id in self.uses.locals.get(&binding)? {
            if id == param.hir_id {
                continue;
            }
            if id.owner != binding.owner || !(ty.is_integral() || ty.is_raw_ptr()) {
                return None;
            }
            match parent_expr(tcx, id)?.kind {
                E::Call(..) | E::Binary(..) | E::Cast(..) => {}
                E::MethodCall(method, _, [], _)
                    if ty.is_raw_ptr() && method.ident.as_str() == "is_null" => {}
                _ => return None,
            }
        }
        let mut value = None;
        for id in direct_calls(tcx, owner, None)? {
            let E::Call(_, args) = tcx.hir_expect_expr(id).kind else { return None };
            let current = evaluate(args.get(index)?)?;
            if value.as_ref().is_some_and(|v| v != &current) {
                return None;
            }
            value = Some(current);
        }
        value
    }

    fn fixed_argument(
        &self,
        mut e: &hir::Expr<'_>,
        stream: bool,
        active: &mut FxHashSet<HirId>,
    ) -> Option<i32> {
        let tcx = self.tcx;
        if stream {
            if let Some(number) = stream_static(tcx, e) {
                return Some(number);
            }
        } else {
            // A signedness cast preserves all 32 bits on either side of a call.
            let types = tcx.typeck(e.hir_id.owner);
            loop {
                let ty = types.expr_ty(e);
                if ty != tcx.types.i32 && ty != tcx.types.u32 {
                    return None;
                }
                let E::Cast(inner, _) = e.kind else { break };
                e = inner;
            }
            if let Some(n) = utils::hir::eval_to_int(e, tcx) {
                return Some(n);
            }
        }
        let id = local_id(e)?;
        if !active.insert(id) {
            return None;
        }
        let result = self.forwarded_constant(e, |arg| self.fixed_argument(arg, stream, active));
        active.remove(&id);
        result
    }

    pub(super) fn control_integer(&self, arg: &Expr) -> Option<i32> {
        let expr = self.ast_to_hir.get_expr(unwrap_paren(arg).id, self.tcx)?;
        self.fixed_argument(expr, false, &mut FxHashSet::default())
    }

    pub(super) fn stream_number(&self, call: &hir::Expr<'_>) -> Option<i32> {
        let E::Call(_, [fp]) = call.kind else { return None };
        if foreign_c_symbol(self.tcx, called_function(call)?)?.as_str() != "fileno" {
            return None;
        }
        self.fixed_argument(fp, true, &mut FxHashSet::default())
    }

    // An open followed by dup2 and checked errno preservation can be
    // handled at the call site, where the full file name is still available.
    pub(super) fn collect_reopen(&mut self, calls: &Calls<'_>) {
        for (&id, &args) in &calls.args {
            let [target, tail @ ..] = args else { continue };
            if tail.len() != 3 || self.replacements.contains_key(&id) {
                continue;
            }
            let hir::Node::Expr(call) = self.tcx.hir_node(id) else { continue };
            if reopen(self.tcx, call).is_none() {
                continue;
            }
            let Some(number) = self.control_integer(target) else { continue };
            if (0..=2).contains(&number)
                && let Some(open) = self.open_file(open::Open::Direct, tail)
                && let Some(code) = install(&open, number)
            {
                self.replacements.insert(id, expr!("{}", code));
            }
        }
    }
}

// If open itself returned the requested descriptor, give it to the stream.
// Otherwise preserve dup2's errno across the temporary file's implicit close.
pub(super) fn install(open: &str, number: i32) -> Option<String> {
    let duplicate = duplicate("&___file", number)?;
    Some(format!(
        "match {open} {{
            None => -1i32,
            Some(___file) if ::std::os::fd::AsRawFd::as_raw_fd(&___file) == {number} =>
                ::std::os::fd::IntoRawFd::into_raw_fd(___file),
            Some(___file) => {{
                let ___result = {duplicate};
                let ___saved = ::nix::errno::Errno::last_raw();
                drop(___file);
                ::nix::errno::Errno::set_raw(___saved);
                ___result
            }}
        }}"
    ))
}

pub(super) fn duplicate(file: &str, target: i32) -> Option<String> {
    let name = match target {
        0 => "stdin",
        1 => "stdout",
        2 => "stderr",
        _ => return None,
    };
    Some(format!(
        "::nix::unistd::dup2_{name}({file}).map_or(-1, |_| {target})"
    ))
}

fn reopen(tcx: TyCtxt<'_>, call: &hir::Expr<'_>) -> Option<()> {
    let body = tcx.hir_maybe_body_owned_by(called_function(call)?.as_local()?)?;
    let [target, path, flags, mode] = body.params else { return None };
    let ([decl], test) = return_parts(body)? else { return None };
    let S::Let(opened) = decl.kind else { return None };
    let open = opened.init?;
    let E::Call(_, [file, options, bits]) = open.kind else { return None };
    let fd = opened.pat.hir_id;
    if open::classify(tcx, open)? != open::Open::Direct
        || local_id(optional_reborrow(tcx, file).unwrap_or(file))? != path.pat.hir_id
        || local_id(options)? != flags.pat.hir_id
        || local_id(bits)? != mode.pat.hir_id
    {
        return None;
    }
    let E::If(cond, yes, Some(no)) = test.kind else { return None };
    let E::Binary(or, eq, lt) = unwrap_drop_temps(cond).kind else { return None };
    let E::Binary(equal, a, b) = eq.kind else { return None };
    let E::Binary(less, c, zero) = lt.kind else { return None };
    let ([], unchanged) = block_result(yes)? else { return None };
    let ([first, rest @ ..], result) = block_result(no)? else { return None };
    let S::Let(dup) = first.kind else { return None };
    let duplicate = dup.init?;
    let E::Call(_, [src, dst]) = duplicate.kind else { return None };
    if or.node != BinOpKind::Or
        || equal.node != BinOpKind::Eq
        || less.node != BinOpKind::Lt
        || local_id(a)? != fd
        || local_id(b)? != target.pat.hir_id
        || local_id(c)? != fd
        || eval_to_int(zero, tcx)? != 0
        || local_id(unchanged)? != fd
        || local_id(result)? != dup.pat.hir_id
        || foreign_c_symbol(tcx, called_function(duplicate)?)?.as_str() != "dup2"
        || local_id(src)? != fd
        || local_id(dst)? != target.pat.hir_id
    {
        return None;
    }
    open::saved_close(tcx, rest, fd)
}

#[cfg(test)]
mod tests {
    use super::super::tests::run_test;

    #[test]
    fn forwarded_standard_descriptor_stays_numeric_during_redirection() {
        let code = r#"
use std::os::fd::AsRawFd;
extern "C" {
    fn read(fd: i32, data: *mut u8, len: usize) -> isize;
    fn dup2(fd: i32, target: i32) -> i32;
    fn lseek(fd: i32, offset: i64, whence: i32) -> i64;
}
unsafe fn read_and_replace(mut fd: i32, temp: &std::fs::File, bytes: &mut [u8]) -> i32 {
    if read(fd, bytes.as_mut_ptr(), bytes.len()) < 0 { return -1; }
    dup2(temp.as_raw_fd(), fd)
}
unsafe fn relay(mut input: i32, temp: &std::fs::File, bytes: &mut [u8]) -> i32 {
    if lseek(input, 0, 1) >= 0 { return 0; }
    read_and_replace(input, temp, bytes)
}
unsafe fn run(file: &std::fs::File, bytes: &mut [u8]) {
    relay(0, file, bytes);
    relay(0, file, bytes);
}
"#;
        run_test(
            code,
            &[
                "::nix::unistd::dup2_stdin(",
                "::nix::unistd::read(",
                "::nix::unistd::lseek(",
                "std::io::stdin()",
            ],
            &["read(fd,", "lseek(input,", "dup2(temp."],
        );
        for bad in [
            code.replacen("relay(0, file", "relay(2, file", 1),
            code.replace("if lseek", "input = 1; if lseek"),
            code.replace("if read", "fd += 1; if read"),
            code.replace("if read", "let _ptr = &raw mut fd; if read"),
            code.replace("unsafe fn relay", "pub unsafe fn relay"),
            format!("{code} fn indirect() {{ let f = relay; }}"),
            code.replace("if lseek", "relay(input, temp, bytes); if lseek"),
        ] {
            run_test(&bad, &["dup2(temp."], &["::nix::unistd::dup2_"]);
        }
    }

    #[test]
    fn advice_follows_the_standard_stream_and_control_through_helpers() {
        let code = r#"
#[repr(C)]
pub struct _IO_FILE { unused: i32 }
type FILE = _IO_FILE;
extern "C" {
    static mut stdin: *mut FILE;
    static mut stdout: *mut FILE;
    fn fileno(fp: *mut FILE) -> i32;
    fn posix_fadvise(fd: i32, off: i64, len: i64, hint: i32) -> i32;
    fn freopen(p: *const i8, mode: *const i8, stream: *mut FILE) -> *mut FILE;
}
unsafe fn advise(fd: i32, hint: u32) {
   posix_fadvise(fd, 0, 0, hint as i32);
}
unsafe fn apply(fp: *mut FILE, mut hint: u32) {
    if !fp.is_null() { advise(fileno(fp), hint); }
}
unsafe fn run(path: *const i8) {
    freopen(path, b"r\0".as_ptr().cast(), stdin);
    apply(stdin, 2);
}
"#;
        run_test(
            code,
            &["POSIX_FADV_SEQUENTIAL", "::std::io::stdin()"],
            &["fileno(fp)", "0, hint as i32"],
        );
        for bad in [
            code.replace("apply(stdin, 2);", "apply(stdin, 2); apply(stdout, 2);"),
            code.replace("if !fp", "hint = 1; if !fp"),
            code.replace("apply(stdin, 2);", "stdin = stdout; apply(stdin, 2);"),
        ] {
            run_test(&bad, &["posix_fadvise(fd,"], &["POSIX_FADV_SEQUENTIAL"]);
        }
    }

    #[test]
    fn reopening_standard_streams_reuses_a_matching_open_or_duplicates_and_closes() {
        let code = r#"
extern "C" {
    fn open(path: *const i8, flags: i32, mode: u32) -> i32;
    fn close(fd: i32) -> i32;
    fn dup2(fd: i32, target: i32) -> i32;
    fn __errno_location() -> *mut i32;
}
unsafe fn replace(dst: i32, path: Option<&i8>, flags: i32, mode: u32) -> i32 {
    let fd = open(path.as_deref().map_or(std::ptr::null::<i8>(), |r| r), flags, mode);
    if fd == dst || fd < 0 {
        return fd
    } else {
        let result = dup2(fd, dst);
        let saved = *__errno_location();
        close(fd);
        *__errno_location() = saved;
        return result;
    };
}
unsafe fn run(path: &[i8]) -> i32 {
    replace(1, path.first(), 1, 0)
}
"#;
        run_test(
            code,
            &[
                "::std::ffi::CStr::from_bytes_until_nul",
                "::std::os::fd::IntoRawFd::into_raw_fd",
                "::nix::unistd::dup2_stdout",
                "drop(___file)",
                "set_raw(___saved)",
            ],
            &["replace(1,"],
        );
        let raw = code.replace(
            "unsafe fn run(path: &[i8]) -> i32 {\n    replace(1, path.first()",
            "static mut NAME: *const i8 = std::ptr::null();\nunsafe fn run() -> i32 {\n    replace(0, NAME.as_ref()",
        );
        run_test(
            &raw,
            &[
                "::nix::unistd::dup2_stdin",
                "CStr::from_ptr((NAME)",
                "NAME).is_null()",
            ],
            &["replace(0,"],
        );
        for unsupported in [
            code.replace("replace(1,", "replace(4,"),
            code.replace("fd == dst", "fd != dst"),
            code.replace("dup2(fd, dst)", "dup2(dst, fd)"),
            code.replace("close(fd);", "close(dst);"),
            code.replace("= saved;", "= 0;"),
        ] {
            run_test(&unsupported, &["path.first()"], &["drop(___file)"]);
        }
    }
}
