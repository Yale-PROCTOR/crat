//! A DIR owns its descriptor and the unread entries of one directory batch.
//! Keep the descriptor available for metadata, directory changes and a
//! checked close. A selected entry can outlive the next read.
use rustc_hir::{ExprKind as E, UnOp::Deref};
use utils::hir::{called_function, foreign_c_symbol, is_null_pointer, optional_reborrow};

use super::*;

const ENTRY: &str = "(u64, Vec<i8>)";
const DIRECTORY: &str = "(::std::os::fd::OwnedFd, ::std::collections::VecDeque<(u64, Vec<i8>)>)";

#[derive(Default)]
struct Directory {
    types: FxHashMap<HirId, Ty>,
    edits: FxHashMap<HirId, Expr>,
}

fn method<'tcx>(tcx: TyCtxt<'tcx>, source: HirId, name: &str) -> Option<&'tcx hir::Expr<'tcx>> {
    let call = parent_expr(tcx, source)?;
    matches!(call.kind, E::MethodCall(m, recv, [], _) if m.ident.as_str() == name && recv.hir_id == source)
        .then_some(call)
}

fn none(tcx: TyCtxt<'_>, e: &hir::Expr<'_>) -> bool {
    matches!(e.kind, E::Path(hir::QPath::Resolved(_, p))
        if matches!(p.res, Res::Def(DefKind::Ctor(..), d) if tcx.is_lang_item(tcx.parent(d), hir::LangItem::OptionNone)))
}

// Accept a local initialized by the call or assigned after a null initializer.
fn destination(tcx: TyCtxt<'_>, value: HirId, plan: &mut Directory) -> Option<HirId> {
    let (binding, init) = match tcx.parent_hir_node(value) {
        hir::Node::LetStmt(stmt) => {
            let hir::PatKind::Binding(_, id, _, None) = stmt.pat.kind else { return None };
            (id, None)
        }
        hir::Node::Expr(hir::Expr {
            kind: E::Assign(lhs, rhs, _),
            ..
        }) if rhs.hir_id == value => {
            let id = local_id(lhs)?;
            let hir::Node::LetStmt(stmt) = tcx.parent_hir_node(id) else { return None };
            (id, stmt.init)
        }
        _ => return None,
    };
    if let Some(init) = init
        && !none(tcx, init)
    {
        if tcx.typeck(binding.owner).node_type(binding) == tcx.types.i32 {
            return (utils::hir::eval_to_int(init, tcx) == Some(0) || negative_one(init))
                .then_some(binding);
        }
        if !is_null_pointer(tcx, init) {
            return None;
        }
        plan.edits.insert(init.hir_id, expr!("None"));
    }
    Some(binding)
}

fn unchanged(tcx: TyCtxt<'_>, id: HirId, source: HirId, plan: &mut Directory) -> Option<bool> {
    let p = parent_expr(tcx, id)?;
    if let E::Assign(lhs, rhs, _) = p.kind
        && lhs.hir_id == id
    {
        return (rhs.hir_id == source || none(tcx, rhs)).then_some(true);
    }
    if method(tcx, id, "is_null").is_some() {
        let name = tcx.hir_name(local_id(tcx.hir_expect_expr(id))?);
        plan.edits.insert(p.hir_id, expr!("{name}.is_none()"));
        return Some(true);
    }
    Some(method(tcx, id, "is_none").is_some() || method(tcx, id, "is_some").is_some())
}

// The pointer pass may expose a mutable optional borrow to C through a
// match, or reborrow it for a local helper via as_mut().map(|r| &mut **r).
fn directory_arg(tcx: TyCtxt<'_>, id: HirId) -> Option<HirId> {
    let p = parent_expr(tcx, id)?;
    match p.kind {
        E::Call(_, [_]) => Some(id),
        E::AddrOf(hir::BorrowKind::Ref, Mutability::Mut, _) => {
            let m = parent_expr(tcx, p.hir_id)?;
            let E::Match(_, [yes, no], _) = m.kind else { return None };
            let hir::PatKind::TupleStruct(_, [x], _) = yes.pat.kind else { return None };
            let E::Cast(ptr, _) = yes.body.kind else { return None };
            let E::Unary(Deref, local) = ptr.kind else { return None };
            (yes.guard.is_none()
                && no.guard.is_none()
                && local_id(local)? == x.hir_id
                && is_null_pointer(tcx, no.body))
            .then_some(m.hir_id)
        }
        E::MethodCall(m, _, [], _) if m.ident.as_str() == "as_mut" => {
            let map = parent_expr(tcx, p.hir_id)?;
            let E::MethodCall(method, _, [f], _) = map.kind else { return None };
            let E::Closure(closure) = f.kind else { return None };
            let body = tcx.hir_body(closure.body);
            let [param] = body.params else { return None };
            let E::AddrOf(hir::BorrowKind::Ref, Mutability::Mut, target) = body.value.kind else {
                return None;
            };
            let E::Unary(Deref, inner) = target.kind else { return None };
            let E::Unary(Deref, r) = inner.kind else { return None };
            (method.ident.as_str() == "map" && local_id(r)? == param.pat.hir_id)
                .then_some(map.hir_id)
        }
        _ => None,
    }
}

fn read_batch(name: &str, borrowed: bool) -> Expr {
    let access = if borrowed { "as_deref_mut" } else { "as_mut" };
    // RawDir borrows its scratch space. Drain one kernel read but do not
    // refill until the queue is empty, so later read errors stay delayed.
    expr!("{{
        let (___fd, ___pending) = {name}.{access}().unwrap();
        if ___pending.is_empty() {{
            let ___saved = ::nix::errno::Errno::last_raw();
            let mut ___buf = Vec::<u8>::with_capacity(32768);
            let mut ___iter = ::rustix::fs::RawDir::new(&*___fd, ___buf.spare_capacity_mut());
            loop {{
                match ___iter.next() {{
                    Some(Ok(entry)) => {{
                        let name = entry.file_name().to_bytes_with_nul().iter().map(|b| *b as i8).collect();
                        ___pending.push_back((entry.ino(), name));
                    }}
                    Some(Err(error)) if error != ::rustix::io::Errno::NOENT => {{
                        ::nix::errno::Errno::set_raw(error.raw_os_error());
                        break;
                    }}
                    _ => {{ ::nix::errno::Errno::set_raw(___saved); break; }}
                }}
                if ___iter.is_buffer_empty() {{ break; }}
            }}
        }}
        ___pending.pop_front()
    }}")
}

impl<'tcx> TransformVisitor<'tcx> {
    pub(super) fn collect_directories(&mut self, calls: &Calls<'_>) {
        for (&id, &args) in &calls.args {
            let [path] = args else { continue };
            let hir::Node::Expr(call) = self.tcx.hir_node(id) else { continue };
            let Some(op) = called_function(call).and_then(|d| foreign_c_symbol(self.tcx, d)) else {
                continue;
            };
            match op.as_str() {
                "opendir" => {
                    let saved = (self.nix_fs, self.bytemuck);
                    let Some(plan) = self.directory(calls, call, path) else {
                        (self.nix_fs, self.bytemuck) = saved;
                        continue;
                    };
                    self.file_types.extend(plan.types);
                    self.replacements.extend(plan.edits);
                    self.rustix_features.insert("fs");
                    self.nix_fs = true;
                }
                "chdir" => {
                    if let Some(bytes) = self.c_byte_slice(path) {
                        self.nix_fs = true;
                        self.replacements.insert(id, expr!("::nix::unistd::chdir(
                            ::std::ffi::CStr::from_bytes_until_nul({bytes}).unwrap()).map_or(-1, |_| 0)"));
                    }
                }
                _ => {}
            }
        }
    }

    fn directory(
        &mut self,
        calls: &Calls<'_>,
        call: &'tcx hir::Expr<'tcx>,
        path: &Expr,
    ) -> Option<Directory> {
        let tcx = self.tcx;
        let mut plan = Directory::default();
        let source = method(tcx, call.hir_id, "as_mut").unwrap_or(call);
        let dir = destination(tcx, source.hir_id, &mut plan)?;
        let hir::Node::LetStmt(local) = tcx.parent_hir_node(dir) else { return None };
        if !matches!(local.pat.kind, hir::PatKind::Binding(mode, _, _, None) if mode.1.is_mut()) {
            return None;
        }
        let name = tcx.hir_name(dir).to_string();
        let bytes = self.c_byte_slice(path)?;
        plan.types.insert(dir, utils::ty!("Option<{DIRECTORY}>"));
        plan.edits.insert(source.hir_id, expr!("::nix::fcntl::open(
            ::std::ffi::CStr::from_bytes_until_nul({bytes}).unwrap(),
            ::nix::fcntl::OFlag::O_RDONLY | ::nix::fcntl::OFlag::O_DIRECTORY |
            ::nix::fcntl::OFlag::O_CLOEXEC | ::nix::fcntl::OFlag::O_NONBLOCK,
            ::nix::sys::stat::Mode::empty()).ok().map(|fd| (fd, ::std::collections::VecDeque::new()))"));
        for id in self.uses.locals.get(&dir)?.clone() {
            if unchanged(tcx, id, source.hir_id, &mut plan)? {
                continue;
            }
            let arg = directory_arg(tcx, id)?;
            let user = parent_expr(tcx, arg)?;
            let callee = called_function(user)?;
            let symbol = foreign_c_symbol(tcx, callee);
            match symbol.as_ref().map(|s| s.as_str()) {
                Some("closedir") => {
                    plan.edits.insert(
                        user.hir_id,
                        expr!("::nix::unistd::close({name}.take().unwrap().0).map_or(-1, |_| 0)"),
                    );
                }
                Some("dirfd") => self.directory_fd(calls, user, &name, &mut plan)?,
                Some("readdir") => self.directory_read(user, &name, None, &mut plan)?,
                None => {
                    let reader = callee.as_local()?;
                    let [param] = tcx.hir_maybe_body_owned_by(reader)?.params else { return None };
                    if !matches!(param.pat.kind, hir::PatKind::Binding(mode, _, _, None) if mode.1.is_mut())
                        || tcx.visibility(reader).is_public()
                        || tcx.codegen_fn_attrs(reader).contains_extern_indicator()
                    {
                        return None;
                    }
                    let [read] = self.uses.locals.get(&param.pat.hir_id)?.as_slice() else {
                        return None;
                    };
                    let reader_call = parent_expr(tcx, directory_arg(tcx, *read)?)?;
                    if foreign_c_symbol(tcx, called_function(reader_call)?)?.as_str() != "readdir" {
                        return None;
                    }
                    let param_name = tcx.hir_name(param.pat.hir_id).to_string();
                    self.directory_read(reader_call, &param_name, Some(user), &mut plan)?;
                    plan.edits.insert(arg, expr!("{name}.as_mut()"));
                    plan.types
                        .insert(param.pat.hir_id, utils::ty!("Option<&mut {DIRECTORY}>"));
                }
                _ => return None,
            }
        }
        Some(plan)
    }

    fn directory_fd(
        &mut self,
        calls: &Calls<'_>,
        call: &'tcx hir::Expr<'tcx>,
        name: &str,
        plan: &mut Directory,
    ) -> Option<()> {
        let tcx = self.tcx;
        let fd = destination(tcx, call.hir_id, plan)?;
        let file = format!("&{name}.as_ref().unwrap().0");
        plan.edits.insert(
            call.hir_id,
            expr!("::std::os::fd::AsRawFd::as_raw_fd({file})"),
        );
        for id in self.uses.locals.get(&fd)?.clone() {
            let p = parent_expr(tcx, id)?;
            if matches!(p.kind, E::Assign(lhs, rhs, _) if lhs.hir_id == id && rhs.hir_id == call.hir_id)
                || error_test(p, id).is_some()
            {
                continue;
            }
            let operation = foreign_c_symbol(tcx, called_function(p)?)?;
            let [_, rest @ ..] = *calls.args.get(&p.hir_id)? else { return None };
            if !matches!(operation.as_str(), "fchdir" | "fstat") {
                return None;
            }
            let ty = tcx.typeck(p.hir_id.owner).expr_ty(p);
            let new = self.descriptor_operation(&file, operation.as_str(), rest, ty, false)?;
            plan.edits.insert(p.hir_id, new);
        }
        Some(())
    }

    fn directory_read(
        &self,
        call: &'tcx hir::Expr<'tcx>,
        name: &str,
        caller: Option<&'tcx hir::Expr<'tcx>>,
        plan: &mut Directory,
    ) -> Option<()> {
        let tcx = self.tcx;
        let value = method(tcx, call.hir_id, "as_ref").unwrap_or(call);
        plan.edits
            .insert(value.hir_id, read_batch(name, caller.is_some()));
        let ret = self.entry(value.hir_id, plan)?;
        if let Some(caller) = caller {
            let owner = call.hir_id.owner.def_id;
            if direct_calls(tcx, owner, Some(ret?))? != [caller.hir_id] {
                return None;
            }
            plan.types.insert(
                tcx.local_def_id_to_hir_id(owner),
                utils::ty!("Option<{ENTRY}>"),
            );
            if self.entry(caller.hir_id, plan)?.is_some() {
                return None;
            }
        } else if ret.is_some() {
            return None;
        }
        Some(())
    }

    fn entry(&self, value: HirId, plan: &mut Directory) -> Option<Option<HirId>> {
        let tcx = self.tcx;
        let mut ret = None;
        let id = destination(tcx, value, plan)?;
        let name = tcx.hir_name(id);
        plan.types.insert(id, utils::ty!("Option<{ENTRY}>"));
        for &path in self.uses.locals.get(&id)? {
            if unchanged(tcx, path, value, plan)? {
                continue;
            }
            if let Some(view) = method(tcx, path, "as_deref") {
                let ptr = parent_expr(tcx, view.hir_id)?;
                let returned = parent_expr(tcx, ptr.hir_id)?;
                if !matches!(returned.kind, E::Ret(_))
                    || local_id(optional_reborrow(tcx, ptr)?) != Some(id)
                {
                    return None;
                }
                ret = Some(returned.hir_id);
                plan.edits.insert(ptr.hir_id, expr!("{name}"));
                continue;
            }
            let ptr = method(tcx, path, "unwrap").map_or(path, |e| e.hir_id);
            let load = parent_expr(tcx, ptr)?;
            let E::Unary(Deref, _) = load.kind else { return None };
            let field = parent_expr(tcx, load.hir_id)?;
            let E::Field(_, key) = field.kind else { return None };
            // Entries are observed through a shared borrow, including indexed name bytes.
            let place = parent_expr(tcx, field.hir_id)
                .filter(|e| matches!(e.kind, E::Index(base, ..) if base.hir_id == field.hir_id))
                .unwrap_or(field);
            if utils::hir::is_lhs(place, tcx)
                || matches!(
                    parent_expr(tcx, place.hir_id).map(|e| &e.kind),
                    Some(E::AddrOf(_, Mutability::Mut, _))
                )
                || matches!(
                    tcx.typeck(path.owner).expr_ty_adjusted(place).kind(),
                    TyKind::Ref(_, _, Mutability::Mut)
                )
            {
                return None;
            }
            let ty = tcx.typeck(path.owner).expr_ty(field);
            let index = match key.as_str() {
                "d_ino" if ty == tcx.types.u64 => "0",
                "d_name" if matches!(ty.kind(), TyKind::Array(t, _) if *t == tcx.types.i8) => {
                    let context = parent_expr(tcx, field.hir_id)?;
                    match context.kind {
                        E::MethodCall(m, _, [], _) if m.ident.as_str() == "as_ptr" => {}
                        E::AddrOf(hir::BorrowKind::Ref, Mutability::Not, _) => {
                            let ty = tcx.typeck(path.owner).expr_ty_adjusted(context);
                            if !ty.peel_refs().is_slice()
                                && !matches!(parent_expr(tcx, context.hir_id)?.kind, E::Index(..))
                            {
                                return None;
                            }
                        }
                        E::Index(..) => {}
                        _ => return None,
                    }
                    "1"
                }
                _ => return None,
            };
            plan.edits
                .insert(field.hir_id, expr!("{name}.as_ref().unwrap().{index}"));
        }
        Some(ret)
    }
}

#[cfg(test)]
mod tests {
    use super::super::tests::run_test;

    const HEADER: &str = r#"
struct Info { st_ino: u64, st_dev: u64, st_mode: u32 }
struct Dir { pad: [i8; 16] }
struct Entry { d_ino: u64, d_name: [i8; 256], d_type: u8 }
extern "C" {
    fn opendir(path: *const i8) -> *mut Dir;
    fn readdir(d: *mut Dir) -> *mut Entry;
    fn dirfd(d: *mut Dir) -> i32;
    fn closedir(d: *mut Dir) -> i32;
    fn fchdir(fd: i32) -> i32;
    fn chdir(path: *const i8) -> i32;
    fn fstat(fd: i32, stat: *mut Info) -> i32;
    fn stat(path: *const i8, stat: *mut Info) -> i32;
}
"#;
    const READER: &str = r#"
unsafe fn read(mut input: Option<&mut Dir>) -> *const Entry {
    loop {
        let dp: Option<&Entry> = readdir(match &mut input {
            Some(x) => *x as *mut Dir, None => std::ptr::null_mut()
        }).as_ref();
        if dp.is_none() || (*dp.unwrap()).d_name[0] != 46 {
            return dp.as_deref().map_or(std::ptr::null::<Entry>(), |p| p);
        }
    };
}
unsafe fn scan(mut state: Option<&mut Info>) -> i32 {
    let mut d: Option<&mut Dir> = None;
    let mut parent = Info { st_ino: 0, st_dev: 0, st_mode: 0 };
    let mut fd = 0;
    d = opendir(b"..\0" as *const u8 as *const i8).as_mut();
    if d.is_none() { return -1; }
    fd = dirfd(match &mut d { Some(x) => *x as *mut Dir, None => std::ptr::null_mut() });
    if (if 0 <= fd { fchdir(fd) } else { chdir(b"..\0".as_ptr() as *const i8) }) != 0 { return -1; }
    if (if 0 <= fd { fstat(fd, &raw mut parent) } else { stat(b".\0".as_ptr() as *const i8, &raw mut parent) }) != 0 { return -1; }
    let mut dp: *const Entry = std::ptr::null();
    dp = read(d.as_mut().map(|r| &mut **r));
    if !dp.is_null() && (*dp).d_ino == (*state.as_deref().unwrap()).st_ino {
        *state.as_deref_mut().unwrap() = parent;
    }
    closedir(match &mut d { Some(x) => *x as *mut Dir, None => std::ptr::null_mut() })
}
unsafe fn start() -> u64 {
    let mut initial = Info { st_ino: 0, st_dev: 0, st_mode: 0 };
    fstat(0, &raw mut initial);
    scan(Some(&mut initial));
    initial.st_dev
}
"#;
    #[test]
    fn directory_entry_can_cross_private_reader_boundary() {
        let src = HEADER.to_owned() + READER;
        let res = run_test(
            &src,
            &[
                "::rustix::fs::RawDir::new",
                "___iter.is_buffer_empty()",
                "file_name().to_bytes_with_nul()",
                "::nix::unistd::close(",
                "::nix::unistd::fchdir(",
                "::nix::unistd::chdir(",
                "initial.st_ino =",
                "parent.st_dev =",
                "Errno::set_raw(error.raw_os_error())",
            ],
            &[
                "dp.is_null()",
                "dirfd(match",
                "readdir(match",
                "closedir(match",
                "parent.st_mode =",
            ],
        );
        assert!(res.dependencies.nix_fs);
        let direct = src
            .replace("mut state: Option<&mut Info>", "mut state: &mut Info")
            .replace("state.as_deref().unwrap()", "state")
            .replace("state.as_deref_mut().unwrap()", "state")
            .replace(
                "scan(Some(&mut initial))",
                "scan(Some(&mut initial).unwrap())",
            );
        run_test(
            &direct,
            &["parent.st_dev =", "initial.st_ino =", "RawDir::new"],
            &[],
        );
    }

    #[test]
    fn directory_iterator_keeps_unsupported_record_and_handle_uses_native() {
        let src = HEADER.to_owned() + READER;
        for input in [
            src.replace("(*dp).d_ino", "(*dp).d_type as u64"),
            src.replace(
                "(*dp.unwrap()).d_name[0]",
                "(*dp.unwrap()).d_name.len() as i8",
            ),
            src.replace("initial.st_dev\n", "let p = &initial; initial.st_dev\n"),
            src.replace("unsafe fn scan", "pub unsafe fn scan"),
            src.replace("let mut dp:", "let alias = &d; let mut dp:"),
            src.replace("unsafe fn read", "pub unsafe fn read"),
            src.replace("mut input: Option<&mut Dir>", "input: *mut Dir")
                .replace("match &mut input {\n            Some(x) => *x as *mut Dir, None => std::ptr::null_mut()\n        }", "input")
                .replace("read(d.as_mut().map(|r| &mut **r))", "read(match &mut d { Some(x) => *x as *mut Dir, None => std::ptr::null_mut() })"),
            src.replace("fd = dirfd", "fd = 10; fd = dirfd"),
            src.replace(
                "Some(x) => *x as *mut Dir",
                "Some(x) => { let _ = 1; *x as *mut Dir }",
            ),
        ] {
            run_test(
                &input,
                &["dirfd(match", "readdir(", "closedir(match"],
                &["RawDir::new"],
            );
        }
    }

    #[test]
    fn unsupported_directory_destinations_and_mutations_stay_native() {
        for usage in [
            "let _ = readdir(d);",
            "let dp = readdir(d); (*dp).d_ino = 1;",
            "let dp = readdir(d); (*dp).d_name[0] = 0;",
            "let dp = readdir(d); let _ = &mut (*dp).d_ino;",
            "let dp = readdir(d); let _ = &mut (*dp).d_name[0];",
        ] {
            let src = format!(
                r#"{HEADER}
unsafe fn walk() -> i32 {{
    let mut d = opendir(b".\0" as *const u8 as *const i8);
    {usage}
    closedir(d)
}}
"#
            );
            run_test(&src, &["readdir(d)", "closedir(d)"], &["RawDir::new"]);
        }
    }

    #[test]
    fn direct_directory_iterations_keep_the_error_check_on_close() {
        let src = HEADER.to_owned()
            + r#"
unsafe fn walk() -> i32 {
    let mut d = opendir(b".\0" as *const u8 as *const i8);
    if d.is_null() { return -1; }
    loop {
        let dp = readdir(d);
        if dp.is_null() || (*dp).d_ino == 10 { break; }
    }
    closedir(d)
}
"#;
        run_test(
            &src,
            &[
                "::nix::unistd::close(",
                "___pending.pop_front()",
                "dp.is_none()",
            ],
            &["closedir(d)", "opendir(b"],
        );
    }
}
