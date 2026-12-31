//! An allocating getcwd and a validated environment string can flow into
//! the same raw pointer. Change every producer and consumer together or
//! leave the original ownership and signatures alone.
use rustc_hir::{ExprKind as E, intravisit};
use utils::hir::{called_function, eval_to_int, foreign_c_symbol, is_null_pointer, tests_null};

use super::*;

fn path_type() -> Ty {
    utils::ty!("Option<::std::ffi::CString>")
}

pub(super) fn checked_slice(tcx: TyCtxt<'_>, id: HirId) -> Option<(HirId, bool)> {
    let hir::Node::LetStmt(local) = tcx.parent_hir_node(id) else { return None };
    let hir::Node::Stmt(stmt) = tcx.parent_hir_node(local.hir_id) else { return None };
    let hir::Node::Block(block) = tcx.parent_hir_node(stmt.hir_id) else { return None };
    let (ptr, bytes, ASSUMED_RAW_SLICE_LEN, mutable) = spawn::checked_view(tcx, block.expr?)?
    else {
        return None;
    };
    (block.stmts.len() == 1
        && local.init?.hir_id == id
        && local_id(ptr)? == local.pat.hir_id
        && local_id(bytes)? == local.pat.hir_id)
        .then(|| (tcx.parent_hir_id(block.hir_id), mutable))
}

// Track the outermost pointer cast, the destination local, and (for a
// later write to that local) the assignment used for inserting storage.
pub(super) fn destination(tcx: TyCtxt<'_>, mut id: HirId) -> Option<(HirId, HirId, Option<HirId>)> {
    while let Some(cast) = parent_expr(tcx, id)
        && matches!(cast.kind, E::Cast(..))
    {
        if !tcx.typeck(id.owner).expr_ty(cast).is_raw_ptr() {
            return None;
        }
        id = cast.hir_id;
    }
    match tcx.parent_hir_node(id) {
        hir::Node::LetStmt(l) if l.init?.hir_id == id => Some((id, l.pat.hir_id, None)),
        hir::Node::Expr(hir::Expr {
            hir_id,
            kind: E::Assign(lhs, rhs, _),
            ..
        }) if rhs.hir_id == id => Some((id, local_id(lhs)?, Some(*hir_id))),
        _ => None,
    }
}

pub(super) fn borrows_data(tcx: TyCtxt<'_>, e: &hir::Expr<'_>) -> bool {
    tcx.typeck(e.hir_id.owner)
        .expr_ty(e)
        .walk()
        .any(|t| t.as_type().is_some_and(|ty| ty.is_ref() || ty.is_raw_ptr()))
}

// Follow a CStr view only through immediate calls, e.g. byte conversions
// consumed by a writer. A saved or returned borrow may outlive the owner.
fn consumed(tcx: TyCtxt<'_>, mut id: HirId) -> bool {
    while let Some(call) = parent_expr(tcx, id)
        && matches!(call.kind, E::MethodCall(..) | E::Call(..))
    {
        if !borrows_data(tcx, call) {
            return true;
        }
        if tcx.typeck(id.owner).expr_ty(call).is_raw_ptr() {
            return false;
        }
        id = call.hir_id;
    }
    false
}

#[derive(Default)]
struct Outputs<'tcx>(Vec<&'tcx hir::Expr<'tcx>>);
impl<'tcx> intravisit::Visitor<'tcx> for Outputs<'tcx> {
    fn visit_expr(&mut self, e: &'tcx hir::Expr<'tcx>) {
        if let E::Ret(Some(value)) = e.kind {
            self.0.push(value);
        }
        intravisit::walk_expr(self, e);
    }
}

#[derive(Default)]
struct Plan {
    slots: FxHashSet<HirId>,
    functions: FxHashSet<LocalDefId>,
    edits: FxHashMap<HirId, Expr>,
    casts: FxHashSet<HirId>,
    environment: bool,
    cwd: bool,
}

impl<'tcx> TransformVisitor<'tcx> {
    pub(super) fn recover_paths(&mut self, krate: &Crate, exports: &[String]) {
        let tcx = self.tcx;
        if !tcx.hir_crate_items(()).foreign_items().any(|i| {
            let def = i.owner_id.to_def_id();
            tcx.def_kind(def) == DefKind::Fn
                && foreign_c_symbol(tcx, def)
                    .is_some_and(|name| matches!(name.as_str(), "getcwd" | "getenv" | "strstr"))
        }) {
            return;
        }
        let mut sites = env_values::Sites(&self.ast_to_hir, Default::default());
        sites.visit_crate(krate);
        let nodes = sites.1;
        for (&id, site) in &nodes {
            let ExprKind::Call(_, values) = &site.kind else { continue };
            let hir::Node::Expr(call) = tcx.hir_node(id) else { continue };
            let Some(symbol) = called_function(call).and_then(|d| foreign_c_symbol(tcx, d)) else {
                continue;
            };
            let mut plan = Plan::default();
            let saved = self.bytemuck;
            let result = match symbol.as_str() {
                "strstr" => {
                    self.checked_substring(id, values);
                    continue;
                }
                "getcwd" => destination(tcx, id)
                    .and_then(|(_, local, _)| self.path_slot(local, &nodes, exports, &mut plan)),
                "getenv" if checked_slice(tcx, id).is_some() => {
                    self.path_function(id.owner.def_id, &nodes, exports, &mut plan)
                }
                _ => continue,
            };
            if result.is_none() || !(plan.cwd || plan.environment) {
                self.bytemuck = saved;
                continue;
            }
            self.nix |= plan.cwd;
            self.bytemuck |= plan.environment;
            self.replacements.extend(plan.edits);
            self.binding_types
                .extend(plan.slots.into_iter().map(|id| (id, path_type())));
            self.return_types
                .extend(plan.functions.into_iter().map(|id| (id, path_type())));
            self.remove_casts.extend(plan.casts);
        }
        self.recover_environment_values(&nodes, exports);
    }

    // The real suffix already includes the trailing NUL. Do not recreate
    // a raw pointer and an invented length after searching a shared slice.
    fn checked_substring(&mut self, id: HirId, args: &[P<Expr>]) -> Option<()> {
        let (block, false) = checked_slice(self.tcx, id)? else { return None };
        let [input, needle] = args else { return None };
        let E::Call(_, [source, _]) = self.tcx.hir_expect_expr(id).kind else { return None };
        let E::MethodCall(method, recv, [], _) = source.kind else { return None };
        let ty = self.tcx.typeck(id.owner).expr_ty(recv);
        if method.ident.as_str() != "as_ptr"
            || local_id(recv)? != destination(self.tcx, block)?.1
            || !matches!(ty.kind(), TyKind::Ref(_, t, Mutability::Not) if t.is_slice())
        {
            return None;
        }
        let haystack = self.c_char_slice(input)?;
        let needle = self.c_char_slice(needle)?;
        self.replacements.insert(
            block,
            expr!("::proctor_libc::strstr({haystack}, {needle}).unwrap_or(&[])"),
        );
        self.proctor_libc = true;
        Some(())
    }

    // A raw local can have multiple producers. Check each right-hand side,
    // and require all uses to agree on the change to an optional owner.
    fn path_slot(
        &mut self,
        slot: HirId,
        nodes: &FxHashMap<HirId, &Expr>,
        exports: &[String],
        plan: &mut Plan,
    ) -> Option<()> {
        let tcx = self.tcx;
        if !plan.slots.insert(slot) {
            return Some(());
        }
        let hir::Node::LetStmt(local) = tcx.parent_hir_node(slot) else { return None };
        let hir::PatKind::Binding(mode, _, ident, None) = local.pat.kind else { return None };
        if !matches!(tcx.typeck(slot.owner).node_type(slot).kind(), TyKind::RawPtr(t, _) if *t == tcx.types.i8)
        {
            return None;
        }
        let mut sources: Vec<_> = local.init.into_iter().collect();
        for id in self.uses.locals.get(&slot)?.clone() {
            let mut user = parent_expr(tcx, id)?;
            if let E::Assign(lhs, rhs, _) = user.kind
                && lhs.hir_id == id
            {
                sources.push(rhs);
                continue;
            }
            if tests_null(user, slot) {
                plan.edits.insert(user.hir_id, expr!("{ident}.is_none()"));
                continue;
            }
            while matches!(user.kind, E::Cast(..)) {
                user = parent_expr(tcx, user.hir_id)?;
            }
            let new = if is_cstr_from_ptr(tcx, user) && consumed(tcx, user.hir_id) {
                expr!("{ident}.as_deref().unwrap()")
            } else if matches!(user.kind, E::Ret(_)) {
                self.path_function(slot.owner.def_id, nodes, exports, plan)?;
                continue;
            } else if matches!(user.kind, E::Call(_, [_]))
                && foreign_c_symbol(tcx, called_function(user)?)?.as_str() == "free"
            {
                if mode.1.is_mut() {
                    expr!("drop({ident}.take())")
                } else {
                    expr!("drop({ident})")
                }
            } else {
                return None;
            };
            plan.edits.insert(user.hir_id, new);
        }
        for source in sources {
            let mut value = source;
            while let E::Cast(inner, _) = value.kind {
                value = inner;
            }
            let new = if is_null_pointer(tcx, source) {
                expr!("None")
            } else if let E::Call(_, [dst, len]) = value.kind
                && called_function(value)
                    .and_then(|def| foreign_c_symbol(tcx, def))
                    .is_some_and(|s| s.as_str() == "getcwd")
                && is_null_pointer(tcx, dst)
                && eval_to_int(len, tcx) == Some(0)
            {
                plan.cwd = true;
                expr!("match ::std::env::current_dir() {{
                    Ok(path) => Some(::std::ffi::CString::new(
                        ::std::os::unix::ffi::OsStringExt::into_vec(path.into_os_string())
                    ).unwrap()),
                    Err(error) => {{
                        if let Some(code) = error.raw_os_error() {{ ::nix::errno::Errno::set_raw(code); }}
                        None
                    }}
                }}")
            } else {
                let function = called_function(value)?.as_local()?;
                self.path_function(function, nodes, exports, plan)?;
                if source.hir_id != value.hir_id {
                    plan.casts.insert(source.hir_id);
                }
                continue;
            };
            plan.edits.insert(source.hir_id, new);
        }
        Some(())
    }

    fn path_function(
        &mut self,
        f: LocalDefId,
        nodes: &FxHashMap<HirId, &Expr>,
        exports: &[String],
        plan: &mut Plan,
    ) -> Option<()> {
        let tcx = self.tcx;
        if !plan.functions.insert(f) {
            return Some(());
        }
        if tcx.def_kind(f) != DefKind::Fn
            || tcx.visibility(f).is_public()
            || crate::exposed(tcx, f, exports)
            || !matches!(tcx.fn_sig(f).instantiate_identity().skip_binder().output().kind(), TyKind::RawPtr(t, _) if *t == tcx.types.i8)
        {
            return None;
        }
        let body = tcx.hir_maybe_body_owned_by(f)?;
        let E::Block(block, _) = body.value.kind else { return None };
        let mut outputs = Outputs::default();
        intravisit::Visitor::visit_body(&mut outputs, body);
        if let Some(tail) = block.expr
            && !matches!(tail.kind, E::Ret(_))
        {
            outputs.0.push(tail);
        }
        for value in outputs.0 {
            if is_null_pointer(tcx, value) {
                plan.edits.insert(value.hir_id, expr!("None"));
            } else if let Some(slot) = local_id(value) {
                self.path_slot(slot, nodes, exports, plan)?;
            } else if let E::MethodCall(m, recv, [], _) = value.kind
                && m.ident.as_str() == "as_ptr"
            {
                self.returned_environment(value, local_id(recv)?, nodes, plan)?;
            } else {
                return None;
            }
        }
        for call in variadic::direct_calls(tcx, f)? {
            let (_, slot, _) = destination(tcx, call)?;
            self.path_slot(slot, nodes, exports, plan)?;
        }
        Some(())
    }

    fn returned_environment(
        &mut self,
        value: &hir::Expr<'_>,
        local: HirId,
        nodes: &FxHashMap<HirId, &Expr>,
        plan: &mut Plan,
    ) -> Option<()> {
        let tcx = self.tcx;
        let hir::Node::LetStmt(decl) = tcx.parent_hir_node(local) else { return None };
        let E::Block(block, _) = decl.init?.kind else { return None };
        let [stmt] = block.stmts else { return None };
        let hir::StmtKind::Let(input) = stmt.kind else { return None };
        let call = input.init?;
        let (id, mutable) = checked_slice(tcx, call.hir_id)?;
        if foreign_c_symbol(tcx, called_function(call)?)?.as_str() != "getenv" {
            return None;
        }
        for &path in self.uses.locals.get(&local)? {
            let parent = parent_expr(tcx, path)?;
            match parent.kind {
                E::MethodCall(m, _, [], _) if m.ident.as_str() == "is_empty" => {}
                E::MethodCall(m, _, [], _) if m.ident.as_str() == "as_ptr" => {
                    let op = parent_expr(tcx, parent.hir_id)?;
                    if !matches!(op.kind, E::Ret(_))
                        && !matches!(foreign_name(tcx, op)?.as_str(), "stat" | "lstat" | "strlen")
                    {
                        return None;
                    }
                }
                E::Assign(lhs, rhs, _) if rhs.hir_id == path => {
                    let hir::Node::LetStmt(_) = tcx.parent_hir_node(local_id(lhs)?) else {
                        return None;
                    };
                    let ty = tcx.typeck(local.owner).expr_ty(lhs);
                    if !matches!(ty.kind(), TyKind::Ref(_, t, Mutability::Not) if t.is_slice()) {
                        return None;
                    }
                }
                E::Index(..)
                    if !utils::hir::is_lhs(parent, tcx)
                        && !matches!(
                            parent_expr(tcx, parent.hir_id).map(|e| &e.kind),
                            Some(E::AddrOf(_, Mutability::Mut, _))
                        ) => {}
                _ => return None,
            }
        }
        let ExprKind::Call(_, args) = &nodes.get(&call.hir_id)?.kind else { return None };
        let [key] = args.as_slice() else { return None };
        let bytes = env_values::value_bytes(&self.environment_key(key)?);
        let borrow = if mutable { "&mut" } else { "&" };
        let name = tcx.hir_name(local);
        plan.edits.insert(id, expr!("{borrow} {bytes}"));
        plan.edits.insert(value.hir_id, expr!("::std::ffi::CStr::from_bytes_until_nul(::bytemuck::cast_slice(&*{name})).ok().map(::std::ffi::CStr::to_owned)"));
        plan.environment = true;
        Some(())
    }
}

#[cfg(test)]
mod tests {
    use super::super::tests::run_test;

    const SOURCE: &str = r#"
extern "C" {
    fn getcwd(buf: *mut i8, size: usize) -> *mut i8;
    fn getenv(key: *const i8) -> *mut i8;
    fn strstr(s: *const i8, needle: *const i8) -> *mut i8;
    fn free(p: *mut core::ffi::c_void);
    fn __errno_location() -> *mut i32;
}
unsafe fn physical() -> *const i8 {
    let cwd = getcwd(std::ptr::null_mut(), 0);
    if cwd.is_null() && *__errno_location() == 12 { std::process::abort(); }
    return cwd;
}
unsafe fn logical() -> *const i8 {
    let name: &mut [i8] = {
        let s = getenv(b"LANGUAGE\0" as *const u8 as *const i8);
        if s.is_null() { &mut [] } else { std::slice::from_raw_parts_mut(s, 2_000_000) }
    };
    if name.is_empty() { return std::ptr::null(); }
    let mut rest: &[i8] = &[];
    rest = name;
    rest = {
        let pos = strstr(rest.as_ptr(), b"/.\0" as *const u8 as *const i8);
        if pos.is_null() { &[] } else { std::slice::from_raw_parts(pos, 2_000_000) }
    };
    if rest.is_empty() { return name.as_ptr(); }
    return std::ptr::null();
}
unsafe fn combine(first: bool) -> usize {
    let mut path: *mut i8 = std::ptr::null_mut();
    if first {
        path = logical() as *mut i8;
        if !path.is_null() { return std::ffi::CStr::from_ptr(path as _).count_bytes(); }
    }
    path = physical() as *mut i8;
    if path.is_null() { return 42; }
    let len = std::ffi::CStr::from_ptr(path).count_bytes();
    free(path as *mut _);
    len
}
"#;

    #[test]
    fn allocating_path_and_checked_environment_share_a_nullable_owner() {
        let result = run_test(
            SOURCE,
            &[
                "Option<::std::ffi::CString>",
                "::std::env::current_dir()",
                "OsStringExt::into_vec",
                "Errno::set_raw(code)",
                "Errno::last_raw()",
                "var_os(\"LANGUAGE\")",
                "path.as_deref().unwrap()",
                "drop(path.take())",
                "::proctor_libc::strstr",
                ".unwrap_or(&[])",
            ],
            &[
                "getenv(b",
                "getcwd(std",
                "from_ptr(",
                "from_raw_parts",
                "free(path",
                "physical() as *mut",
                "logical() as *mut",
            ],
        );
        assert!(result.nix && result.bytemuck);
    }

    #[test]
    fn unsupported_path_uses_preserve_every_producer_and_consumer() {
        for src in [
            SOURCE.replace("unsafe fn logical", "pub unsafe fn logical"),
            SOURCE.replace("if first {", "let _f = physical; if first {"),
            SOURCE.replace("if first {", "let alias = path; if first {"),
            SOURCE.replace("let len =", "let _view = std::ffi::CStr::from_ptr(path); let len ="),
            SOURCE.replace("let len =", "let _view = std::ffi::CStr::from_ptr(path).to_bytes(); let len ="),
            SOURCE.replace("unsafe fn combine", "unsafe fn leak() -> &'static std::ffi::CStr { let p = physical(); std::ffi::CStr::from_ptr(p) } unsafe fn combine"),
            SOURCE.replace("std::ptr::null_mut(), 0", "std::ptr::null_mut(), 9"),
            SOURCE.replace("name.is_empty()", "{ name[0] = 1; name.is_empty() }"),
            SOURCE.replace("rest = name;", "let _p = &mut name[0]; rest = name;"),
            SOURCE.replace("rest = name;", "static mut SLOT: &[i8] = &[]; SLOT = name;"),
            SOURCE.replace(
                "free(path",
                "let _alias = logical(); let p = _alias; free(path",
            ),
        ] {
            run_test(
                &src,
                &["getcwd(std", "free(path", "physical() as *mut"],
                &["::std::env::current_dir()", "path.as_deref()"],
            );
        }
    }

    #[test]
    fn fixed_length_substring_view_stays_bounded() {
        let src = SOURCE.replace("from_raw_parts(pos, 2_000_000)", "from_raw_parts(pos, 1)");
        run_test(&src, &["from_raw_parts(pos, 1)"], &[".unwrap_or(&[])"]);
    }
}
