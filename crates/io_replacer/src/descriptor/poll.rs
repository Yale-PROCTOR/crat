//! Recover poll on a local array whose descriptor writes all come from
//! known owners. A negative descriptor is omitted from the syscall.
use rustc_hir::ExprKind as E;
use utils::hir::{called_function, eval_to_int, foreign_c_symbol};

use super::*;

fn lookup(other: &str) -> String {
    format!(
        r#"use ::std::os::fd::AsFd as _;
        let ___stdin = ::std::io::stdin();
        let ___stdout = ::std::io::stdout();
        let ___stderr = ::std::io::stderr();
        let ___lookup = |id: i32| match id {{
            0 => Some(___stdin.as_fd()),
            1 => Some(___stdout.as_fd()),
            2 => Some(___stderr.as_fd()),
            _ => {other},
        }};"#
    )
}

// Unlike single-descriptor operations, polling needs to retain several
// borrows simultaneously. None of them can escape the closure.
pub(super) fn registry(buffered: bool) -> String {
    let mut files = "files.get(&id)".to_owned();
    if buffered {
        files.push_str(".or_else(|| writers.get(&id).map(|writer| writer.get_ref()))");
    }
    let lookup = lookup(&format!("{files}.map(|file| file.as_fd())"));
    let mut body = format!("{{ {lookup} op(&___lookup) }}");
    if buffered {
        body = format!("WRITERS.with_borrow(|writers| {body})");
    }
    format!(
        "pub fn with_descriptors<R>(op: impl for<'a> FnOnce(&dyn Fn(i32) -> Option<BorrowedFd<'a>>) -> R) -> R {{
           FILES.with_borrow(|files| {body})
        }}"
    )
}

impl TransformVisitor<'_> {
    fn poll_source(&self, fd: &hir::Expr<'_>, active: &mut FxHashSet<HirId>) -> Option<()> {
        if self.numbers.contains(&fd.hir_id) {
            return Some(());
        }
        if let Some(n) = eval_to_int(fd, self.tcx) {
            return (n <= 2).then_some(());
        }
        if let E::Unary(hir::UnOp::Neg, n) = fd.kind {
            return (eval_to_int(n, self.tcx)? >= 0).then_some(());
        }
        let id = local_id(fd)?;
        if !active.insert(id) {
            return None;
        }
        let result = self.forwarded_constant(fd, |arg| self.poll_source(arg, active));
        active.remove(&id);
        result
    }

    fn poll_entry(&self, mut entry: &hir::Expr<'_>) -> Option<()> {
        if let E::Block(block, _) = entry.kind {
            // C2Rust emits record literals via a one-use temporary.
            let [stmt] = block.stmts else { return None };
            let hir::StmtKind::Let(local) = stmt.kind else { return None };
            if local_id(block.expr?)? != local.pat.hir_id {
                return None;
            }
            entry = local.init?;
        }
        let E::Struct(_, fields, hir::StructTailExpr::None) = entry.kind else { return None };
        let fd = fields.iter().find(|f| f.ident.as_str() == "fd")?;
        self.poll_source(fd.expr, &mut FxHashSet::default())
    }

    fn poll_array(&self, ptr: &hir::Expr<'_>) -> Option<HirId> {
        let tcx = self.tcx;
        let E::MethodCall(method, array, [], _) = ptr.kind else { return None };
        let binding = local_id(array)?;
        if binding.owner != array.hir_id.owner {
            return None;
        }
        let hir::Node::LetStmt(local) = tcx.parent_hir_node(binding) else { return None };
        let types = tcx.typeck(binding.owner);
        let TyKind::Array(elem, _) = types.expr_ty(array).kind() else { return None };
        let TyKind::Adt(def, params) = *elem.kind() else { return None };
        if method.ident.as_str() != "as_mut_ptr"
            || tcx
                .crate_name(types.type_dependent_def_id(ptr.hir_id)?.krate)
                .as_str()
                != "core"
            || !def.is_struct()
            || !def
                .non_enum_variant()
                .fields
                .iter()
                .map(|f| (f.name.as_str(), f.ty(tcx, params)))
                .eq([
                    ("fd", tcx.types.i32),
                    ("events", tcx.types.i16),
                    ("revents", tcx.types.i16),
                ])
        {
            return None;
        }
        match local.init?.kind {
            E::Repeat(init, _) => self.poll_entry(init)?,
            E::Array(entries) => {
                for entry in entries {
                    self.poll_entry(entry)?;
                }
            }
            _ => return None,
        }
        for &id in self.uses.locals.get(&binding)? {
            if id == array.hir_id {
                continue;
            }
            if id.owner != binding.owner {
                return None;
            }
            let usage = parent_expr(tcx, id)?;
            if let E::MethodCall(m, _, [], _) = usage.kind {
                let did = types.type_dependent_def_id(usage.hir_id)?;
                if tcx.crate_name(did.krate).as_str() != "core" {
                    return None;
                }
                match m.ident.as_str() {
                    "len" => continue,
                    "as_mut_ptr" => {
                        let other = parent_expr(tcx, usage.hir_id)?;
                        if foreign_c_symbol(tcx, called_function(other)?)?.as_str() == "poll"
                            && matches!(other.kind, E::Call(_, [first, _, _]) if first.hir_id == usage.hir_id)
                        {
                            continue;
                        }
                    }
                    _ => {}
                }
                return None;
            }
            let E::Index(base, _, _) = usage.kind else { return None };
            if base.hir_id != id {
                return None;
            }
            let field = parent_expr(tcx, usage.hir_id)?;
            let E::Field(_, name) = field.kind else { return None };
            if name.as_str() == "fd" {
                match parent_expr(tcx, field.hir_id)?.kind {
                    E::Assign(dst, rhs, _) if dst.hir_id == field.hir_id => {
                        self.poll_source(rhs, &mut FxHashSet::default())?
                    }
                    E::Binary(..) | E::Cast(..) | E::Call(..) => {}
                    _ => return None,
                }
            }
        }
        Some(binding)
    }

    pub(super) fn poll(&mut self, call: &hir::Expr<'_>, args: &[P<Expr>]) -> Option<Expr> {
        let tcx = self.tcx;
        let E::Call(_, [ptr, n, delay]) = call.kind else { return None };
        let [_, count, timeout] = args else { return None };
        let types = tcx.typeck(call.hir_id.owner);
        if foreign_c_symbol(tcx, called_function(call)?)?.as_str() != "poll"
            || !types.expr_ty(n).is_integral()
            || types.expr_ty(delay) != tcx.types.i32
            || types.expr_ty(call) != tcx.types.i32
        {
            return None;
        }
        let array = tcx.hir_name(self.poll_array(ptr)?);
        let count = pprust::expr_to_string(count);
        let timeout = pprust::expr_to_string(timeout);
        self.rustix_features.insert("event");
        self.nix = true;
        let poll = if self.numbers.is_empty() {
            let lookup = lookup("None");
            format!("{{ {lookup} {POLL} }}")
        } else {
            self.polls_registered = true;
            format!("crate::__crat_files::with_descriptors(|___lookup| {{ {POLL} }})")
        };
        Some(expr!(
            r#"{{
            let ___count = ({count}) as usize;
            let ___milliseconds: i32 = {timeout};
            if let Some(___entries) = {array}.get_mut(..___count) {{
                {poll}
            }} else {{
                ::nix::errno::Errno::EINVAL.set(); -1i32
            }}
        }}"#
        ))
    }
}

// Omit negative descriptors, but keep zero-event entries to observe HUP
// and ERR. A missing owner counts as NVAL and forces a nonblocking check
// of the other entries. Linux clears the scanned entries on interruption.
// The source program decides whether to retry.
const POLL: &str = r#"
    use ::rustix::event::{PollFd, PollFlags, Timespec};
    let mut ___active = ::std::vec::Vec::with_capacity(___entries.len());
    let mut ___invalid = 0i32;
    for ___e in ___entries.iter() {
        if ___e.fd >= 0 {
            if let Some(___fd) = ___lookup(___e.fd) {
                ___active.push(PollFd::from_borrowed_fd(___fd, PollFlags::from_bits_retain(___e.events as _)));
            } else {
                ___invalid += 1;
            }
        }
    }
    let ___ms = if ___invalid != 0 { 0 } else { ___milliseconds };
    let ___limit = (___ms >= 0).then(|| Timespec {
        tv_sec: (___ms / 1000) as _,
        tv_nsec: ((___ms % 1000) * 1_000_000) as _,
    });
    match ::rustix::event::poll(&mut ___active, ___limit.as_ref()) {
        Ok(___n) => {
            let mut ___ready = ___active.iter();
            for ___e in ___entries {
                ___e.revents = if ___e.fd < 0 {
                    0
                } else if ___lookup(___e.fd).is_none() {
                    PollFlags::NVAL.bits() as i16
                } else {
                    ___ready.next().unwrap().revents().bits() as i16
                };
            }
            ___n as i32 + ___invalid
        }
        Err(___error) => {
            if ___error == ::rustix::io::Errno::INTR {
                for ___e in ___entries { ___e.revents = 0; }
            }
            ::nix::errno::Errno::set_raw(___error.raw_os_error());
            -1i32
        }
    }
"#;

#[cfg(test)]
mod tests {
    use super::super::tests::run_test;

    const API: &str = r#"
#[derive(Copy, Clone)]
#[repr(C)]
struct Record { fd: i32, events: i16, revents: i16 }
extern "C" { fn poll(fds: *mut Record, count: u64, timeout: i32) -> i32; }
"#;

    #[test]
    fn standard_streams_and_ignored_entries_through_helpers() {
        let code = format!(
            r#"{API}
unsafe fn watch(mut input: i32, mut output: i32, wait: bool) -> i32 {{
    if input == -1 && output == -1 {{ return 0; }}
    let mut entries = [
        {{ let mut init = Record {{ fd: input, events: 1, revents: 0 }}; init }},
        Record {{ fd: output, events: 0, revents: 0 }},
    ];
    let n = poll(entries.as_mut_ptr(), 2, if wait {{ -1 }} else {{ 0 }});
    if n > 0 && entries[1].revents != 0 {{ return 1; }}
    n
}}
unsafe fn forward(a: i32, b: i32) -> i32 {{ watch(a, b, false) }}
unsafe fn run() {{ forward(-1, 1); forward(0, 2); }}
"#
        );
        let result = run_test(
            &code,
            &[
                "::rustix::event::poll(",
                "PollFd::from_borrowed_fd",
                "___e.fd < 0",
                "___e.revents =",
                "::rustix::io::Errno::INTR",
                "___e.revents = 0",
                "Errno::set_raw(",
            ],
            &["poll(entries.as_mut_ptr()", "__crat_files"],
        );
        assert!(result.dependencies.rustix_features.contains(&"event"));
        let repeat = code.replace(
            "let n = poll",
            "poll(entries.as_mut_ptr(), entries.len() as u64, 0); let n = poll",
        );
        let repeated = run_test(&repeat, &[], &["poll(entries.as_mut_ptr()"]);
        assert_eq!(repeated.code.matches("::rustix::event::poll(").count(), 2);
        for bad in [
            code.replace("forward(0, 2)", "forward(0, 5)"),
            code.replace("unsafe fn forward(", "pub unsafe fn forward("),
            code.replace("let mut entries", "input = 7; let mut entries"),
            code.replace("let n = poll", "let _alias = &mut entries[0]; let n = poll"),
            code.replace(
                "let n = poll",
                "let ref mut alias = entries[0].fd; *alias = 6; let n = poll",
            ),
            code.replace(
                "let n = poll",
                "let _ptr = entries.as_mut_ptr(); let n = poll",
            ),
        ] {
            run_test(
                &bad,
                &["poll(entries.as_mut_ptr()"],
                &["::rustix::event::poll("],
            );
        }
    }

    #[test]
    fn registered_descriptors_poll_a_bounded_prefix_with_full_millisecond_timeouts() {
        let code = format!(
            r#"{API}
extern "C" {{ fn open(path: *const i8, flags: i32, ...) -> i32; }}
unsafe fn create(name: &[i8]) -> i32 {{ open(name.as_ptr(), 0) }}
unsafe fn run(name: &[i8], extra: bool, foreign: i32) -> i32 {{
    let wd = create(name);
    let mut p = [Record {{ fd: 0, events: 0, revents: 0 }}; 3];
    p[0].fd = wd;
    p[0].events = 1;
    p[1].fd = 1;
    p[2].fd = -2;
    let n = poll(p.as_mut_ptr(), (1 + extra as i32) as u64, 100000);
    n + p[1].revents as i32
}}
"#
        );
        run_test(
            &code,
            &[
                "crate::__crat_files::with_descriptors(",
                "entries",
                "p.get_mut(..___count)",
                "PollFlags::NVAL",
                "___ms / 1000",
                "___ms % 1000",
                "100000",
            ],
            &["poll(p.as_mut_ptr()"],
        );
        for bad in [
            code.replace("p[1].fd = 1;", "p[1].fd = foreign;"),
            code.replace("p[1].fd = 1;", "p[1].fd += 7;"),
            code.replace("p[1].fd = 1;", "let ptr = &mut p[1].fd; *ptr = 7;"),
            code.replace("p[1].fd = 1;", "if extra { p[0].fd = 86; }"),
            code.replace(
                "let wd = create(name);",
                "let wd = if extra {create(name)} else {foreign};",
            ),
        ] {
            run_test(&bad, &["poll(p.as_mut_ptr()"], &["::rustix::event::poll("]);
        }
    }
}
