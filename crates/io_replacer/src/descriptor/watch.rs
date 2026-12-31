//! Inotify watch descriptors are integers distinct from the owning file.
//! Keep them in the caller's watch table and borrow the inotify file only
//! for the duration of each operation.
use rustc_hir::{ExprKind as E, StmtKind as S};
use utils::hir::{block_result, called_function, eval_to_int, foreign_c_symbol, unwrap_drop_temps};

use super::*;

impl<'tcx> TransformVisitor<'tcx> {
    pub(super) fn watch(&mut self, call: &hir::Expr<'_>, args: &[P<Expr>]) -> Option<Expr> {
        match (self.numbered_watch(call)?.as_str(), args) {
            ("inotify_add_watch", [fd, path, flags]) => {
                let path = if let ExprKind::If(cond, yes, Some(no)) = &unwrap_paren(path).kind {
                    let ExprKind::Block(no, _) = &no.kind else { return None };
                    let cond = pprust::expr_to_string(cond);
                    let yes = self.watch_path(arm(yes)?)?;
                    let no = self.watch_path(arm(no)?)?;
                    format!("if {cond} {{ {yes} }} else {{ {no} }}")
                } else {
                    self.watch_path(path)?
                };
                Some(self.add_watch(fd, &path, flags))
            }
            ("inotify_rm_watch", [fd, id]) => {
                let id = pprust::expr_to_string(id);
                Some(self.watch_operation(
                    fd,
                    &id,
                    "___watch",
                    "::rustix::fs::inotify::remove_watch(___fd, ___watch).map(|_| 0)",
                ))
            }
            _ => None,
        }
    }

    fn numbered_watch(&self, call: &hir::Expr<'_>) -> Option<rustc_span::Symbol> {
        let E::Call(_, [source, ..]) = call.kind else { return None };
        if !self.numbers.contains(&source.hir_id) {
            return None;
        }
        self.watch_symbol(call)
    }

    pub(super) fn watch_symbol(&self, call: &hir::Expr<'_>) -> Option<rustc_span::Symbol> {
        let tcx = self.tcx;
        let id = called_function(call)?;
        let name = foreign_c_symbol(tcx, id)?;
        let sig = tcx.fn_sig(id).instantiate_identity().skip_binder();
        let int = tcx.types.i32;
        (sig.output() == int && match (name.as_str(), sig.inputs()) {
            ("inotify_rm_watch", [fd, wd]) => *fd == int && *wd == int,
            ("inotify_add_watch", [fd, path, mask]) =>
                *fd == int && *mask == tcx.types.u32
                    && matches!(path.kind(), TyKind::RawPtr(elem, _) if *elem == tcx.types.i8 || *elem == tcx.types.u8),
            _ => false,
        }).then_some(name)
    }

    fn watch_path(&mut self, expr: &Expr) -> Option<String> {
        let bytes = self.c_byte_slice(expr)?;
        Some(format!(
            "::std::ffi::CStr::from_bytes_until_nul({bytes}).ok().map(::std::ffi::CStr::to_bytes)"
        ))
    }

    fn add_watch(&mut self, fd: &Expr, path: &str, flags: &Expr) -> Expr {
        let flags = pprust::expr_to_string(flags);
        self.watch_operation(
            fd,
            &format!("{path}, ::rustix::fs::inotify::WatchFlags::from_bits_retain({flags})"),
            "___name, ___flags",
            "match ___name {
                Some(___path) => ::rustix::fs::inotify::add_watch(___fd, ___path, ___flags),
                None => Err(::rustix::io::Errno::FAULT),
            }",
        )
    }

    fn watch_operation(&mut self, fd: &Expr, args: &str, bindings: &str, operation: &str) -> Expr {
        self.rustix_features.insert("fs");
        // Evaluate arguments once, even for a closed descriptor, and before
        // borrowing the registry in case an argument itself opens a file.
        let fd = pprust::expr_to_string(fd);
        let op = expr!(
            "({operation}).unwrap_or_else(|e| {{ ::nix::errno::Errno::set_raw(e.raw_os_error()); -1i32 }})"
        );
        let call = pprust::expr_to_string(&numbered::borrow("___number", &op, "-1"));
        expr!("match ({fd}, {args}) {{ (___number, {bindings}) => {call} }}")
    }

    // A record array may still store a raw string pointer, particularly
    // when a prefix was obtained by temporarily putting a NUL in the string.
    // Require prior C string use of that field on the same array. Keep
    // arbitrary raw arguments native.
    pub(super) fn collect_watch_prefixes(&mut self, calls: &Calls<'_>) {
        for (&id, args) in &calls.args {
            let [fd, _, flags] = *args else { continue };
            let call = self.tcx.hir_expect_expr(id);
            let E::Call(_, [source, path, _]) = call.kind else { continue };
            if local_id(source).is_none()
                || self
                    .numbered_watch(call)
                    .is_none_or(|s| s.as_str() != "inotify_add_watch")
            {
                continue;
            }
            let Some((path, stores)) = self.record_path(calls, call, path) else { continue };
            let replacement = self.add_watch(fd, &path, flags);
            self.replacements.insert(id, replacement);
            if let Some([save, clear, restore]) = stores {
                self.replacements.insert(save, expr!("0"));
                self.unused_stores.extend([clear, restore]);
            }
        }
    }

    fn record_path(
        &self,
        calls: &Calls<'_>,
        call: &hir::Expr<'_>,
        path: &'tcx hir::Expr<'tcx>,
    ) -> Option<(String, Option<[HirId; 3]>)> {
        let tcx = self.tcx;
        let (name, prefix) = if let E::If(test, yes, Some(no)) = path.kind {
            let E::Binary(op, len, zero) = unwrap_drop_temps(test).kind else { return None };
            if op.node != BinOpKind::Ne || eval_to_int(zero, tcx)? != 0 {
                return None;
            }
            let ([], field) = block_result(yes)? else { return None };
            let ([], fallback) = block_result(no)? else { return None };
            let bytes = utils::file::scan::literal_format(tcx, strip(fallback))?;
            let end = bytes.iter().position(|&b| b == 0)?;
            (strip(field), Some((local_id(len)?, &bytes[..end])))
        } else {
            (strip(path), None)
        };
        let member = Member::new(tcx, name)?;
        let proven = calls.args.keys().any(|&id| {
            let earlier = tcx.hir_expect_expr(id);
            let E::Call(_, [arg]) = earlier.kind else { return false };
            id.owner == call.hir_id.owner
                && earlier.span.hi() <= call.span.lo()
                && called_function(earlier)
                    .and_then(|id| foreign_c_symbol(tcx, id))
                    .is_some_and(|s| s.as_str() == "strlen")
                && Member::new(tcx, strip(arg))
                    .is_some_and(|m| member.array == m.array && member.field == m.field)
        });
        if !proven {
            return None;
        }
        let ptr = pprust::expr_to_string(calls.places.get(&name.hir_id)?);
        let full = format!(
            "{{ let ___name = {ptr};
                if ___name.is_null() {{ None }}
                else {{ Some(::std::ffi::CStr::from_ptr(___name as _).to_bytes()) }}
            }}"
        );
        if let Some((len, fallback)) = prefix {
            let stores = self.prefix_stores(call, member, len)?;
            let fallback = fallback.escape_ascii();
            let len = tcx.hir_name(len);
            let path = format!(
                "if {len} != 0 {{
                    {full}.and_then(|___bytes| ___bytes.get(..{len}))
                }} else {{ Some(&b\"{fallback}\"[..]) }}"
            );
            Some((path, Some(stores)))
        } else {
            Some((full, None))
        }
    }

    fn prefix_stores(
        &self,
        call: &hir::Expr<'_>,
        member: Member,
        len: HirId,
    ) -> Option<[HirId; 3]> {
        let tcx = self.tcx;
        let assign = parent_expr(tcx, call.hir_id)?;
        let E::Assign(_, rhs, _) = assign.kind else { return None };
        if rhs.hir_id != call.hir_id || tcx.typeck(len.owner).node_type(len) != tcx.types.usize {
            return None;
        }
        let hir::Node::Stmt(stmt) = tcx.parent_hir_node(assign.hir_id) else { return None };
        let hir::Node::Block(block) = tcx.parent_hir_node(stmt.hir_id) else { return None };
        let i = block.stmts.iter().position(|s| s.hir_id == stmt.hir_id)?;
        let S::Semi(clear) = block.stmts.get(i.checked_sub(1)?)?.kind else { return None };
        let S::Semi(restore) = block.stmts.get(i + 1)?.kind else { return None };
        let E::Assign(before, zero, _) = clear.kind else { return None };
        let E::Assign(after, old, _) = restore.kind else { return None };
        let saved = local_id(old)?;
        let hir::Node::LetStmt(decl) = tcx.parent_hir_node(saved) else { return None };
        let init = decl.init?;
        // The saved byte must still belong to this name. Computing other
        // fields of the same record in between is permitted.
        let start = block
            .stmts
            .iter()
            .position(|s| matches!(s.kind, S::Let(l) if l.hir_id == decl.hir_id))?;
        for stmt in block.stmts.get(start + 1..i - 1)? {
            let S::Semi(e) = stmt.kind else { return None };
            let E::Assign(dst, _, _) = e.kind else { return None };
            if !matches!(dst.kind, E::Field(..))
                || fields::binding(tcx, dst)? == member.field
                || local_id(utils::hir::lhs_base(dst))? != member.array
            {
                return None;
            }
        }
        if self.uses.locals.get(&saved)? != &[old.hir_id]
            || !(eval_to_int(zero, tcx) == Some(0)
                || matches!(strip(zero).kind, E::Lit(l) if l.node == LitKind::Char('\0')))
        {
            return None;
        }
        for byte in [before, after, init] {
            let E::Unary(UnOp::Deref, offset) = byte.kind else { return None };
            let E::MethodCall(m, base, [index], _) = offset.kind else { return None };
            if m.ident.as_str() != "offset"
                || Member::new(tcx, base)? != member
                || index_id(tcx, index)? != len
            {
                return None;
            }
        }
        Some([init.hir_id, clear.hir_id, restore.hir_id])
    }
}

#[derive(PartialEq, Eq)]
struct Member {
    array: HirId,
    index: HirId,
    field: HirId,
}

impl Member {
    fn new(tcx: TyCtxt<'_>, e: &hir::Expr<'_>) -> Option<Self> {
        let E::Field(record, _) = e.kind else { return None };
        let E::Index(array, index, _) = record.kind else { return None };
        let TyKind::RawPtr(elem, _) = tcx.typeck(e.hir_id.owner).expr_ty(e).kind() else {
            return None;
        };
        if *elem != tcx.types.i8 && *elem != tcx.types.u8 {
            return None;
        }
        Some(Self {
            array: local_id(array)?,
            index: index_id(tcx, index)?,
            field: fields::binding(tcx, e)?,
        })
    }
}

// C2Rust may cast an index through isize and back. Narrowing it could
// select a different record or byte.
fn index_id(tcx: TyCtxt<'_>, mut e: &hir::Expr<'_>) -> Option<HirId> {
    while let E::Cast(inner, _) = e.kind {
        let ty = tcx.typeck(e.hir_id.owner).expr_ty(e);
        if ty != tcx.types.usize && ty != tcx.types.isize {
            return None;
        }
        e = inner;
    }
    local_id(e)
}

fn strip<'a>(mut e: &'a hir::Expr<'a>) -> &'a hir::Expr<'a> {
    while let E::Cast(inner, _) = e.kind {
        e = inner;
    }
    e
}

fn arm(block: &Block) -> Option<&Expr> {
    let [stmt] = block.stmts.as_slice() else { return None };
    let StmtKind::Expr(e) = &stmt.kind else { return None };
    Some(e)
}

#[cfg(test)]
mod tests {
    use super::super::tests::run_test;

    const API: &str = r#"
extern "C" {
    fn inotify_init() -> i32;
    fn inotify_add_watch(fd: i32, path: *const i8, flags: u32) -> i32;
    fn inotify_rm_watch(fd: i32, watch: i32) -> i32;
    fn strlen(path: *const i8) -> usize;
}
"#;

    #[test]
    fn control_flow_in_watch_arguments_keeps_its_enclosing_function() {
        let code = format!(
            r#"{API}
unsafe fn start(path: &[i8]) -> bool {{
    let fd = inotify_init();
    let watch = inotify_add_watch(fd, path.as_ptr(), if fd < 0 {{ return false; }} else {{ 1 }});
    inotify_rm_watch(fd, if watch < 0 {{ return false; }} else {{ watch }}) == 0
}}"#
        );
        run_test(
            &code,
            &["::inotify::add_watch", "::inotify::remove_watch"],
            &["inotify_add_watch(fd,", "inotify_rm_watch(fd,"],
        );
    }

    #[test]
    fn borrows_the_owner_and_keeps_the_watch_id_and_mask() {
        let code = format!(
            "{API}{}",
            r#"
unsafe fn watch(fd: i32, name: &[i8], n: usize, mask: u32) -> i32 {
    let mut part = name[..n].to_vec();
    part.push(0);
    let parent = inotify_add_watch(fd, if n != 0 { part.as_ptr() } else {
        b".\0" as *const u8 as *const i8
    }, 0x80000001);
    if parent < 0 { return -1; }
    let id = inotify_add_watch(fd, name.as_ptr(), mask);
    if id < 0 { return -1; }
    inotify_rm_watch(fd, id)
}
unsafe fn start(path: &[i8]) -> i32 { let fd = inotify_init(); watch(fd, path, 2, 0x7fff) }
"#
        );
        let result = run_test(
            &code,
            &[
                "::inotify::add_watch",
                "::inotify::remove_watch",
                "from_bits_retain(mask)",
                "Errno::set_raw",
                "EBADF",
                "CStr::from_bytes_until_nul",
            ],
            &[
                "inotify_add_watch(fd,",
                "inotify_rm_watch(fd, id)",
                "CStr::from_ptr",
                "from_raw_parts",
            ],
        );
        assert!(result.dependencies.rustix_features.contains(&"fs"));
        assert!(result.dependencies.bytemuck.get());
        assert_eq!(result.code.matches("::inotify::add_watch").count(), 2);
        run_test(
            &code.replace("let fd = inotify_init();", "let fd = 77;"),
            &["inotify_add_watch(fd,", "inotify_rm_watch(fd, id)"],
            &["::inotify::add_watch", "::inotify::remove_watch"],
        );
    }

    const RECORD: &str = r#"
struct Entry { name: *mut i8, parent: i32, wd: i32 }
unsafe fn start(items: &mut [Entry], i: usize, j: usize, n: usize) -> i32 {
    let fd = inotify_init();
    let size = strlen(items[i].name);
    let old: i8 = *items[i].name.offset(n as isize);
    *items[i].name.offset(n as isize) = '\0' as i32 as i8;
    items[i].parent = inotify_add_watch(fd,
        if n != 0 { items[i].name as *const i8 } else { b".\0" as *const u8 as *const i8 }, 4);
    *items[i].name.offset(n as isize) = old;
    items[j].wd = inotify_add_watch(fd, items[j].name, 2);
    items[i].parent
}
"#;

    #[test]
    fn borrows_the_checked_prefix_without_mutating_a_record_name() {
        let code = format!("{API}{RECORD}");
        let result = run_test(
            &code,
            &[
                "::inotify::add_watch",
                ".get(..n)",
                "if n != 0",
                "CStr::from_ptr",
            ],
            &[
                ".offset(n as isize)",
                "from_raw_parts",
                "inotify_add_watch(fd,",
            ],
        );
        assert_eq!(result.code.matches("::inotify::add_watch").count(), 2);
        run_test(
            &code.replace(r#"b".\0""#, r#"b"../\0""#),
            &[r#"b"../""#, ".get(..n)"],
            &[".offset(n as isize)"],
        );
        for input in [
            code.replace("strlen(items[i].name)", "1usize"),
            code.replace(
                "items[i].name.offset(n as isize) = old;",
                "items[j].name.offset(n as isize) = old;",
            ),
            code.replace(
                "items[i].name.offset(n as isize) = old;",
                "items[i].name.offset(i as isize) = old;",
            ),
            code.replace("= old;", "= old; let _ = old;"),
            code.replace(
                "offset(n as isize) = old;",
                "offset(n as u8 as isize) = old;",
            ),
            code.replace(
                "    *items[i].name.offset(n as isize) = '",
                "    items[i].name = items[j].name; *items[i].name.offset(n as isize) = '",
            ),
        ] {
            run_test(
                &input,
                &["inotify_add_watch(fd,", ".offset(n as isize)"],
                &[".get(..n)"],
            );
        }
    }
}
