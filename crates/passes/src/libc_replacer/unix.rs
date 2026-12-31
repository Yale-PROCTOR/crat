pub(super) use utils::hir::is_null_pointer;

use super::*;

mod sleep;

pub(super) fn c_int_function(tcx: TyCtxt<'_>, def: hir::def_id::DefId, name: &str) -> bool {
    if utils::hir::foreign_c_symbol(tcx, def).is_none_or(|sym| sym.as_str() != name) {
        return false;
    }
    let sig = tcx.fn_sig(def).instantiate_identity().skip_binder();
    !sig.c_variadic && sig.output() == tcx.types.i32
}

// Only repeat projections rooted at a local variable or reference.
pub(super) fn record_place(tcx: TyCtxt<'_>, e: &hir::Expr<'_>) -> bool {
    match e.kind {
        hir::ExprKind::Field(base, _) => record_place(tcx, base),
        hir::ExprKind::Unary(hir::UnOp::Deref, base) => {
            tcx.typeck(base.hir_id.owner).expr_ty(base).is_ref() && local_id(base).is_some()
        }
        _ => local_id(e).is_some(),
    }
}

impl<'tcx> TransformVisitor<'tcx> {
    pub(super) fn record_argument(
        &self,
        arg: &Expr,
        output: bool,
    ) -> Option<(String, rustc_middle::ty::Ty<'tcx>)> {
        let ExprKind::AddrOf(_, mutability, place) = &utils::ast::unwrap_cast_and_paren(arg).kind
        else {
            return None;
        };
        let place = unwrap_paren(place);
        let value = self.ast_to_hir.get_expr(place.id, self.tcx)?;
        if output && *mutability != Mutability::Mut || !record_place(self.tcx, value) {
            return None;
        }
        let ty = self.tcx.typeck(value.hir_id.owner).expr_ty(value);
        Some((expr_to_parenthesized_string(place), ty))
    }

    fn optional_time_record(&self, arg: &Expr) -> Option<(String, rustc_middle::ty::Ty<'tcx>)> {
        let expr = self.ast_to_hir.get_expr(unwrap_paren(arg).id, self.tcx)?;
        let id = local_id(utils::hir::optional_reborrow(self.tcx, expr)?)?;
        let hir::Node::Pat(pat) = self.tcx.hir_node(id) else { return None };
        if !matches!(pat.kind, hir::PatKind::Binding(hir::BindingMode::MUT, ..)) {
            return None;
        }
        let ty = self.tcx.typeck(id.owner).node_type(id);
        let TyKind::Adt(adt, values) = ty.kind() else { return None };
        if !utils::ir::is_option(adt.did(), self.tcx) {
            return None;
        }
        let TyKind::Ref(_, inner, Mutability::Mut) = values.type_at(0).kind() else {
            return None;
        };
        Some((format!("{}.as_deref_mut()", self.tcx.hir_name(id)), *inner))
    }

    // The caller owns a C time record. Copy its fields rather than relying on
    // the layout of rustix's native time type.
    fn time_record(&self, call: &str, arg: &Expr) -> Option<String> {
        let (place, ty) = self.record_argument(arg, true).or_else(|| {
            // Unlike the nullable remainder of a sleep, a clock query
            // requires a writable output record.
            let (option, inner) = self.optional_time_record(arg)?;
            Some((format!("(*{option}.unwrap())"), inner))
        })?;
        let record = if call == "gettimeofday" {
            "timeval"
        } else {
            "timespec"
        };
        let TyKind::Adt(adt, _) = ty.kind() else { return None };
        if !adt.is_struct() || self.tcx.item_name(adt.did()).as_str() != record {
            return None;
        }
        Some(place)
    }

    pub(super) fn clock_call(&mut self, name: &str, args: &[P<Expr>]) -> Option<Expr> {
        let [first, second] = args else { return None };
        let (dst, clock, fraction) = match name {
            "clock_gettime" => {
                let clock = self.ast_to_hir.get_expr(unwrap_paren(first).id, self.tcx)?;
                let clock = match errno::eval_to_int(clock, self.tcx)? {
                    0 => "Realtime",
                    1 => "Monotonic",
                    _ => return None,
                };
                (
                    self.time_record(name, second)?,
                    clock,
                    "tv_nsec = ___time.tv_nsec",
                )
            }
            "gettimeofday" => {
                if !self.ast_to_hir.is_null(second, self.tcx) {
                    return None;
                }
                (
                    self.time_record(name, first)?,
                    "Realtime",
                    "tv_usec = (___time.tv_nsec / 1000)",
                )
            }
            "nanosleep" => return self.nanosleep(first, second),
            _ => return None,
        };
        self.rustix_features.insert("time");
        Some(expr!(
            r#"{{
            let ___time = ::rustix::time::clock_gettime(::rustix::time::ClockId::{clock});
            {dst}.tv_sec = ___time.tv_sec as _;
            {dst}.{fraction} as _;
            0i32
        }}"#
        ))
    }

    pub(super) fn signal_call(&mut self, name: &str, args: &[P<Expr>]) -> Option<Expr> {
        let result = match (name, args) {
            ("__libc_current_sigrtmin" | "__libc_current_sigrtmax", []) => {
                self.nix = true;
                return Some(if name == "__libc_current_sigrtmin" {
                    expr!("::nix::libc::SIGRTMIN()")
                } else {
                    expr!("::nix::libc::SIGRTMAX()")
                });
            }
            ("kill", [pid, sig]) if self.ast_to_hir.constant_int(sig, self.tcx) == Some(0) => {
                let pid = pprust::expr_to_string(pid);
                expr!(
                    "::nix::sys::signal::kill(::nix::unistd::Pid::from_raw({pid}), None).map_or(-1, |_| 0)"
                )
            }
            ("raise", [sig]) if self.ast_to_hir.constant_int(sig, self.tcx) == Some(13) => {
                expr!(
                    "::nix::sys::signal::raise(::nix::sys::signal::Signal::SIGPIPE).map_or(-1, |_| 0)"
                )
            }
            ("pause", []) => expr!("{{ ::nix::unistd::pause(); -1i32 }}"),
            _ => return None,
        };
        self.nix_signal = true;
        Some(result)
    }

    pub(super) fn system_name(&mut self, args: &[P<Expr>]) -> Option<Expr> {
        let [arg] = args else { return None };
        let expr = self.ast_to_hir.get_expr(unwrap_paren(arg).id, self.tcx)?;
        let hir::ExprKind::AddrOf(_, Mutability::Mut, dst) = expr.kind else { return None };
        let binding = local_id(dst)?;
        let name = self.tcx.hir_name(binding);
        let mut fields = std::collections::BTreeSet::new();
        for &id in self.uses.locals.get(&binding)? {
            if id == dst.hir_id {
                continue;
            }
            let read = parent_expr(self.tcx, id)?;
            let hir::ExprKind::Field(_, field) = read.kind else { return None };
            let ty = self.tcx.typeck(binding.owner).expr_ty(read);
            if !matches!(ty.kind(), TyKind::Array(elem, _) if *elem == self.tcx.types.i8 || *elem == self.tcx.types.u8)
                || !matches!(
                    field.as_str(),
                    "sysname" | "nodename" | "release" | "version" | "machine" | "domainname"
                )
            {
                return None;
            }
            fields.insert(field.to_string());
        }
        let copies = fields.into_iter().map(|field| format!(
            "for (dst, &src) in {name}.{field}.iter_mut().zip(___uname.{field}().to_bytes_with_nul()) {{
                *dst = src as _;
            }}"
        )).collect::<String>();
        self.rustix_features.insert("system");
        Some(expr!(
            "{{ let ___uname = ::rustix::system::uname(); {copies} 0i32 }}"
        ))
    }

    pub(super) fn effective_access(&mut self, args: &[P<Expr>]) -> Option<Expr> {
        let [path, mode] = args else { return None };
        let bytes = self.c_byte_slice(path)?;
        let mode = pprust::expr_to_string(mode);
        self.rustix_features.insert("fs");
        Some(expr!(
            "{{
                let ___path = ::std::ffi::CStr::from_bytes_until_nul({bytes}).unwrap();
                let ___access = ::rustix::fs::Access::from_bits_retain(({mode}) as _);
                match ::rustix::fs::accessat(::rustix::fs::CWD, ___path, ___access, ::rustix::fs::AtFlags::EACCESS) {{
                    Ok(()) => 0,
                    Err(_) => -1,
                }}
            }}"
        ))
    }

    pub(super) fn current_directory(&mut self, args: &[P<Expr>]) -> Option<Expr> {
        let [dst, len] = args else { return None };
        let bytes = self.byte_slice(dst, false, utils::ir::bytes::ByteAccess::WriteInPlace)?;
        let len = pprust::expr_to_string(len);
        Some(expr!(
            "{{
                let ___capacity = ({len}) as usize;
                match (::std::env::current_dir(), {bytes}) {{
                    (Ok(path), ___buf) if path.as_os_str().len() < ___capacity.min(___buf.len()) => {{
                        let ___name = ::std::os::unix::ffi::OsStrExt::as_bytes(path.as_os_str());
                        ___buf[..___name.len()].copy_from_slice(___name);
                        ___buf[___name.len()] = 0;
                        ___buf.as_mut_ptr().cast::<i8>()
                    }}
                    _ => ::std::ptr::null_mut(),
                }}
            }}"
        ))
    }

    pub(super) fn stat_metadata(&mut self, name: &str, args: &[P<Expr>]) -> Option<Expr> {
        let [path, dst] = args else { return None };
        let bytes = self.c_byte_slice(path)?;
        let op = if name == "lstat" {
            "symlink_metadata"
        } else {
            "metadata"
        };
        let source = format!(
            "::std::fs::{op}(<::std::ffi::OsStr as ::std::os::unix::ffi::OsStrExt>::from_bytes(
                ::std::ffi::CStr::from_bytes_until_nul({bytes}).unwrap().to_bytes()))"
        );
        utils::file::metadata::Metadata {
            tcx: self.tcx,
            ast_to_hir: &self.ast_to_hir,
            uses: &self.uses,
        }
        .output(dst, &source, |binding| {
            self.errno_calls
                .reads
                .iter()
                .any(|id| id.owner == binding.owner)
        })
    }
}
fn c_literal(mut e: &hir::Expr<'_>) -> Option<String> {
    loop {
        match e.kind {
            hir::ExprKind::Cast(inner, _) => e = inner,
            hir::ExprKind::Block(block, _) if block.stmts.is_empty() => e = block.expr?,
            hir::ExprKind::Lit(lit) => {
                let LitKind::ByteStr(bytes, _) = &lit.node else { return None };
                return Some(
                    std::ffi::CStr::from_bytes_until_nul(bytes)
                        .ok()?
                        .to_str()
                        .ok()?
                        .to_owned(),
                );
            }
            _ => return None,
        }
    }
}

fn command_exec(tcx: TyCtxt<'_>, stmt: &hir::Stmt<'_>) -> Option<HirId> {
    let mut e = match stmt.kind {
        hir::StmtKind::Semi(e) => e,
        hir::StmtKind::Let(decl) => decl.init?,
        _ => return None,
    };
    if let hir::ExprKind::Block(block, _) = e.kind {
        e = block.expr?;
    }
    let hir::ExprKind::Call(f, [_]) = e.kind else { return None };
    let TyKind::FnDef(def, _) = tcx.typeck(f.hir_id.owner).expr_ty(f).kind() else { return None };
    (tcx.crate_name(def.krate).as_str() == "std"
        && tcx.def_path_str(*def).ends_with("::CommandExt::exec"))
    .then_some(e.hir_id)
}

// CommandExt returns the OS error directly. Do not depend on errno surviving
// command cleanup when the very next statement reports the failure.
pub(super) fn preceding_exec_error(tcx: TyCtxt<'_>, call: HirId) -> Option<String> {
    let hir::Node::Stmt(stmt) = tcx.parent_hir_node(call) else { return None };
    let hir::Node::Block(block) = tcx.parent_hir_node(stmt.hir_id) else { return None };
    let pos = block.stmts.iter().position(|s| s.hir_id == stmt.hir_id)?;
    let previous = block.stmts.get(pos.checked_sub(1)?)?;
    let hir::StmtKind::Let(decl) = previous.kind else { return None };
    let hir::PatKind::Binding(_, _, ident, _) = decl.pat.kind else { return None };
    command_exec(tcx, previous)?;
    Some(ident.to_string())
}

fn account_fallback(
    tcx: TyCtxt<'_>,
    field: HirId,
    account: HirId,
) -> Option<(&hir::Expr<'_>, String)> {
    let value = tcx
        .hir_parent_iter(field)
        .find_map(|(_, node)| match node {
            hir::Node::Expr(e) if matches!(e.kind, hir::ExprKind::If(..)) => Some(e),
            _ => None,
        })?;
    let hir::ExprKind::If(cond, yes, Some(no)) = value.kind else { return None };
    let hir::ExprKind::Unary(hir::UnOp::Not, cond) = utils::hir::unwrap_drop_temps(cond).kind
    else {
        return None;
    };
    let hir::ExprKind::MethodCall(method, owner, [], _) = cond.kind else { return None };
    let hir::ExprKind::Block(yes, _) = yes.kind else { return None };
    let hir::ExprKind::Cast(dir, _) = yes.expr?.kind else { return None };
    if !matches!(method.ident.as_str(), "is_none" | "is_null")
        || local_id(owner)? != account
        || !yes.stmts.is_empty()
        || dir.hir_id != field
    {
        return None;
    }
    Some((value, c_literal(no)?))
}

// The environment value must be captured before the account can be cleared.
// Only forward a direct overwrite to a later exec in the same block.
fn directory_env(
    tcx: TyCtxt<'_>,
    call: &hir::Expr<'_>,
    account: HirId,
    fallback: &str,
) -> Option<(HirId, HirId, String, Stmt)> {
    let hir::ExprKind::Call(_, [key, _, overwrite]) = call.kind else { return None };
    let hir::ExprKind::Lit(lit) = overwrite.kind else { return None };
    if !matches!(lit.node, LitKind::Int(n, _) if n.0 == 1) {
        return None;
    }
    let key = c_literal(key)?;
    let hir::Node::Stmt(stmt) = tcx.parent_hir_node(call.hir_id) else { return None };
    let hir::Node::Block(block) = tcx.parent_hir_node(stmt.hir_id) else { return None };
    let pos = block.stmts.iter().position(|s| s.hir_id == stmt.hir_id)?;
    for later in &block.stmts[pos + 1..] {
        if let hir::StmtKind::Semi(e) | hir::StmtKind::Expr(e) = later.kind
            && foreign_name(tcx, e).is_some_and(|name| {
                matches!(
                    name.as_str(),
                    "setenv" | "getenv" | "unsetenv" | "clearenv" | "putenv"
                )
            })
        {
            return None;
        }
        if let Some(exec) = command_exec(tcx, later) {
            let name = tcx.hir_name(account);
            let capture = utils::stmt!(
                "let ___exec_env_value = {name}.as_ref().map_or_else(
                    || ::std::path::PathBuf::from({fallback:?}), |entry| entry.dir.clone());"
            );
            return Some((call.hir_id, exec, key, capture));
        }
    }
    None
}

fn lookup(
    tcx: TyCtxt<'_>,
    value: &hir::Expr<'_>,
    bytemuck: &mut bool,
) -> Option<(&'static str, Expr)> {
    let call = match value.kind {
        hir::ExprKind::MethodCall(method, call, [], _)
            if matches!(method.ident.as_str(), "as_mut" | "as_ref") =>
        {
            call
        }
        hir::ExprKind::Call(..) => value,
        _ => return None,
    };
    let hir::ExprKind::Call(_, [arg]) = call.kind else { return None };
    if !matches!(tcx.typeck(call.hir_id.owner).expr_ty(call).kind(),
        TyKind::RawPtr(inner, _) if inner.is_adt())
    {
        return None;
    }
    let (ty, lookup) = match foreign_name(tcx, call)?.as_str() {
        "getpwuid" => {
            let uid = match arg.kind {
                hir::ExprKind::Field(record, _)
                    if matches!(record.kind, hir::ExprKind::Path(..))
                        && !arg.span.from_expansion() =>
                {
                    tcx.sess.source_map().span_to_snippet(arg.span).ok()?
                }
                _ => tcx.hir_name(local_id(arg)?).to_string(),
            };
            if tcx.typeck(arg.hir_id.owner).expr_ty(arg) != tcx.types.u32 {
                return None;
            }
            (
                "User",
                format!("from_uid(::nix::unistd::Uid::from_raw({uid}))"),
            )
        }
        name @ ("getpwnam" | "getgrnam") => {
            let hir::ExprKind::MethodCall(ptr, base, [], _) = arg.kind else { return None };
            let ty = tcx.typeck(base.hir_id.owner).expr_ty(base).peel_refs();
            if ptr.ident.as_str() != "as_ptr" {
                return None;
            }
            let account = if name == "getpwnam" { "User" } else { "Group" };
            if matches!(ty.kind(), TyKind::Slice(t) if *t == tcx.types.i8)
                || matches!(ty.kind(), TyKind::Adt(adt, args) if
                    tcx.is_diagnostic_item(rustc_span::sym::Vec, adt.did()) && args.type_at(0) == tcx.types.i8)
            {
                if base.span.from_expansion()
                    || !matches!(
                        base.kind,
                        hir::ExprKind::Path(..)
                            | hir::ExprKind::Index(..)
                            | hir::ExprKind::MethodCall(..)
                    )
                {
                    return None;
                }
                let source = tcx.sess.source_map().span_to_snippet(base.span).ok()?;
                *bytemuck = true;
                return Some((
                    account,
                    expr!(
                    "::std::ffi::CStr::from_bytes_until_nul(::bytemuck::cast_slice(&{source})).ok()
                    .and_then(|s| s.to_str().ok())
                    .and_then(|s| ::nix::unistd::{account}::from_name(s).unwrap_or(None))"
                ),
                ));
            }
            let TyKind::Adt(adt, _) = ty.kind() else { return None };
            if adt.did().is_local() || tcx.item_name(adt.did()).as_str() != "CString" {
                return None;
            }
            let source = tcx.hir_name(local_id(base)?);
            (account, format!("from_name({source}.to_str().unwrap())"))
        }
        _ => return None,
    };
    Some((ty, expr!("::nix::unistd::{ty}::{lookup}.unwrap_or(None)")))
}

// Keep the destination and its allocator intact. Lend a temporary C string
// only to a direct consumer, never to a stored pointer or a write.
fn account_string_read(
    tcx: TyCtxt<'_>,
    source: HirId,
    bytes: &str,
    views: &mut Vec<(HirId, String)>,
) -> Option<(HirId, Expr)> {
    let call = parent_expr(tcx, source)?;
    if is_cstr_from_ptr(tcx, call) {
        if !matches!(parent_expr(tcx, call.hir_id)?.kind, hir::ExprKind::Call(..)) {
            return None;
        }
        return Some((
            call.hir_id,
            expr!("::std::ffi::CString::new({bytes}).unwrap().as_c_str()"),
        ));
    }
    match (foreign_name(tcx, call)?.as_str(), call.kind) {
        ("strlen", hir::ExprKind::Call(_, [_])) => Some((call.hir_id, expr!("{bytes}.len()"))),
        ("strcpy", hir::ExprKind::Call(_, [_, src])) if src.hir_id == source => {
            // The destination can now be a slice owned by a record field.
            // Give the string rewrite a view while keeping the raw ABI fallback.
            let string = format!("::std::ffi::CString::new({bytes}).unwrap()");
            views.push((
                source,
                format!("::bytemuck::cast_slice::<_, i8>({string}.as_bytes_with_nul())"),
            ));
            Some((source, expr!("{string}.as_ptr()")))
        }
        _ => None,
    }
}

// nix represents missing account strings as empty. Only collapse a null
// check paired with a test of byte zero or the pointer pass's shared view.
fn account_string_guard(
    tcx: TyCtxt<'_>,
    check: &hir::Expr<'_>,
    read: HirId,
    bytes: &str,
    bytemuck: &mut bool,
) -> Option<(HirId, Expr)> {
    use hir::ExprKind as E;
    let outer = parent_expr(tcx, check.hir_id)?;
    let test = parent_expr(tcx, outer.hir_id)?;
    if let E::Unary(hir::UnOp::Not, _) = outer.kind {
        let E::Binary(and, first, rest) = test.kind else { return None };
        let E::Binary(ne, byte, zero) = rest.kind else { return None };
        let byte = if let E::Cast(e, _) = byte.kind {
            e
        } else {
            byte
        };
        let E::Unary(hir::UnOp::Deref, ptr) = byte.kind else { return None };
        let E::MethodCall(m, source, [index], _) = ptr.kind else { return None };
        return (and.node == hir::BinOpKind::And
            && first.hir_id == outer.hir_id
            && ne.node == hir::BinOpKind::Ne
            && errno::eval_to_int(zero, tcx) == Some(0)
            && matches!(m.ident.as_str(), "offset" | "add")
            && source.hir_id == read
            && errno::eval_to_int(index, tcx) == Some(0))
        .then(|| (test.hir_id, expr!("!{bytes}.is_empty()")));
    }
    let (ptr, source, 2_000_000, false) = spawn::checked_view(tcx, test)? else { return None };
    if tcx.parent_hir_id(ptr.hir_id) != check.hir_id
        || source.hir_id != read
        || !matches!(parent_expr(tcx, test.hir_id)?.kind, E::Call(..))
    {
        return None;
    }
    *bytemuck = true;
    Some((
        test.hir_id,
        expr!(
            "::bytemuck::cast_slice::<u8, i8>(::std::ffi::CString::new({bytes}).unwrap().as_bytes_with_nul())"
        ),
    ))
}

// nix owns the group list. Keep the caller's count-and-retry protocol,
// including the required length returned on insufficient space.
fn account_groups(tcx: TyCtxt<'_>, user: &str, field: HirId) -> Option<(HirId, Expr)> {
    let call = parent_expr(tcx, field)?;
    let hir::ExprKind::Call(_, [name, gid, ptr, count]) = call.kind else { return None };
    if name.hir_id != field || foreign_name(tcx, call)?.as_str() != "getgrouplist" {
        return None;
    }
    let hir::ExprKind::MethodCall(method, dest, [], _) = ptr.kind else { return None };
    let hir::ExprKind::AddrOf(_, Mutability::Mut, count) = count.kind else { return None };
    let types = tcx.typeck(field.owner);
    if dest.span.from_expansion()
        || method.ident.as_str() != "as_mut_ptr"
        || !matches!(types.expr_ty(dest).peel_refs().kind(), TyKind::Slice(t) | TyKind::Array(t, _) if *t == tcx.types.u32)
        || types.expr_ty(count) != tcx.types.i32
        || types.expr_ty(gid) != tcx.types.u32
    {
        return None;
    }
    let gid = tcx.hir_name(local_id(gid)?);
    let count = tcx.hir_name(local_id(count)?);
    let dest = tcx.sess.source_map().span_to_snippet(dest.span).ok()?;
    Some((
        call.hir_id,
        expr!(
            "{{
                let ___user = ::std::ffi::CString::new({user}.name.as_bytes()).unwrap();
                let ___gid = ::nix::unistd::Gid::from_raw({gid});
                let ___out = &mut ({dest})[..];
                match ::nix::unistd::getgrouplist(&___user, ___gid) {{
                    Ok(___groups) => {{
                        let ___cap = ({count} as usize).min(___out.len());
                        {count} = ___groups.len() as i32;
                        for (slot, id) in ___out[..___cap].iter_mut().zip(___groups) {{
                            *slot = id.as_raw();
                        }}
                        if {count} as usize > ___cap {{ -1 }} else {{ {count} }}
                    }}
                    Err(error) => {{ error.set(); -1 }}
                }}
            }}"
        ),
    ))
}

impl TransformVisitor<'_> {
    // Replace a pointer or borrow of libc's shared account record with an
    // owned lookup result only if every field use can follow that change.
    pub(super) fn account_type(
        &mut self,
        stmt: &hir::LetStmt<'_>,
        uses: &[HirId],
    ) -> Option<&'static str> {
        let tcx = self.tcx;
        let account = stmt.pat.hir_id;
        let name = tcx.hir_name(account);
        let mut replacements = Vec::new();
        let mut views = Vec::new();
        let mut env = None;
        let mut ty = None;
        let mut bytemuck = false;
        let raw = tcx.typeck(account.owner).node_type(account).is_raw_ptr();
        let mut stores = vec![stmt.init?];
        let mut fields = Vec::new();
        for &id in uses {
            let parent = parent_expr(tcx, id)?;
            match parent.kind {
                hir::ExprKind::Assign(dst, src, _) if dst.hir_id == id => stores.push(src),
                hir::ExprKind::MethodCall(m, _, [], _) if raw && m.ident.as_str() == "is_null" => {
                    replacements.push((parent.hir_id, expr!("{name}.is_none()")));
                }
                hir::ExprKind::MethodCall(m, _, [], _)
                    if matches!(m.ident.as_str(), "is_none" | "is_some") => {}
                hir::ExprKind::Unary(hir::UnOp::Deref, _) if raw => {
                    fields.push(parent_expr(tcx, parent.hir_id)?);
                }
                hir::ExprKind::MethodCall(m, _, [], _) if !raw => {
                    let unwrap = if m.ident.as_str() == "as_deref" {
                        parent_expr(tcx, parent.hir_id)?
                    } else {
                        parent
                    };
                    let deref = parent_expr(tcx, unwrap.hir_id)?;
                    if !matches!(unwrap.kind, hir::ExprKind::MethodCall(method, _, [], _) if method.ident.as_str() == "unwrap")
                        || !matches!(deref.kind, hir::ExprKind::Unary(hir::UnOp::Deref, _))
                    {
                        return None;
                    }
                    fields.push(parent_expr(tcx, deref.hir_id)?);
                }
                _ => return None,
            }
        }
        for rhs in stores {
            if raw && is_null_pointer(tcx, rhs) {
                replacements.push((rhs.hir_id, expr!("None")));
                continue;
            }
            if matches!(rhs.kind, hir::ExprKind::Path(hir::QPath::Resolved(_, p))
                if matches!(p.res, Res::Def(DefKind::Ctor(..), def)
                    if tcx.is_lang_item(tcx.parent(def), hir::LangItem::OptionNone)))
            {
                continue;
            }
            let (kind, expr) = lookup(tcx, rhs, &mut bytemuck)?;
            if ty.replace(kind).is_some_and(|prior| prior != kind) {
                return None;
            }
            replacements.push((rhs.hir_id, expr));
        }
        let ty = ty?;
        let base = format!("{name}.as_ref().unwrap()");
        let mut fields = fields.into_iter();
        while let Some(field) = fields.next() {
            let hir::ExprKind::Field(_, key) = field.kind else { return None };
            if utils::hir::is_lhs(field, tcx)
                || matches!(
                    parent_expr(tcx, field.hir_id).map(|e| e.kind),
                    Some(hir::ExprKind::AddrOf(..))
                )
            {
                return None;
            }
            let id = field.hir_id;
            match (ty, key.as_str()) {
                ("User", "pw_uid") => replacements.push((id, expr!("{base}.uid.as_raw()"))),
                ("User", "pw_gid") | ("Group", "gr_gid") => {
                    replacements.push((id, expr!("{base}.gid.as_raw()")))
                }
                ("User", "pw_name" | "pw_dir" | "pw_shell") => {
                    use hir::ExprKind as E;
                    let member = key.as_str().strip_prefix("pw_")?;
                    let bytes = |base: &str| match member {
                        "name" => format!("{base}.name.as_bytes()"),
                        _ => format!(
                            "::std::os::unix::ffi::OsStrExt::as_bytes({base}.{member}.as_os_str())"
                        ),
                    };
                    let parent = parent_expr(tcx, id)?;
                    if member == "name"
                        && let Some(groups) = account_groups(tcx, &base, id)
                    {
                        replacements.push(groups);
                    } else if matches!(parent.kind, E::MethodCall(m, _, [], _) if m.ident.as_str() == "is_null")
                    {
                        let read = fields.next()?;
                        if !matches!(read.kind, E::Field(_, k) if k.name == key.name) {
                            return None;
                        }
                        replacements.push(account_string_guard(
                            tcx,
                            parent,
                            read.hir_id,
                            &bytes(&base),
                            &mut bytemuck,
                        )?);
                    } else if matches!(parent.kind, E::Cast(..)) {
                        let (source, fallback) = account_fallback(tcx, id, account)?;
                        let call = parent_expr(tcx, source.hir_id)?;
                        if member == "dir"
                            && env.is_none()
                            && matches!(call.kind, E::Call(_, [_, arg, _]) if arg.hir_id == source.hir_id)
                            && foreign_name(tcx, call)?.as_str() == "setenv"
                        {
                            env = Some(directory_env(tcx, call, account, &fallback)?);
                            continue;
                        }
                        let value = format!(
                            "{name}.as_ref().map_or({fallback:?}.as_bytes(), |entry| {})",
                            bytes("entry")
                        );
                        replacements.push(account_string_read(
                            tcx,
                            source.hir_id,
                            &value,
                            &mut views,
                        )?);
                    } else {
                        replacements.push(account_string_read(tcx, id, &bytes(&base), &mut views)?);
                    }
                }
                _ => return None,
            }
        }
        if let Some((set, exec, key, capture)) = env {
            if self.command_envs.contains_key(&exec) {
                return None;
            }
            self.statement_replacements.insert(set, capture);
            self.command_envs.insert(exec, key);
        }
        self.bytemuck |= bytemuck || !views.is_empty();
        self.option_views.extend(views);
        self.replacements.extend(replacements);
        Some(ty)
    }

    pub(super) fn credential_call(&self, name: &str, args: &[P<Expr>]) -> Option<Expr> {
        let result = match (name, args) {
            ("getuid" | "getgid" | "geteuid" | "getegid", []) => {
                return Some(expr!("::nix::unistd::{name}().as_raw()"));
            }
            ("setuid" | "setgid", [arg]) => {
                let ty = if name == "setuid" { "Uid" } else { "Gid" };
                let value = pprust::expr_to_string(arg);
                format!("::nix::unistd::{name}(::nix::unistd::{ty}::from_raw({value}))")
            }
            ("setgroups", [count, groups]) => {
                if let Some((array, elem)) =
                    utils::ir::array_of_as_ptr(groups, &self.ast_to_hir, self.tcx)
                    && elem == self.tcx.types.u32
                {
                    let count = pprust::expr_to_string(count);
                    let array = pprust::expr_to_string(array);
                    return Some(expr!(
                        "{{
                            let ___count = {count};
                            let ___ids = ({array})[..___count].iter().copied()
                                .map(::nix::unistd::Gid::from_raw).collect::<Vec<_>>();
                            ::nix::unistd::setgroups(&___ids).map_or(-1i32, |_| 0i32)
                        }}"
                    ));
                }
                let count = self.ast_to_hir.get_expr(count.id, self.tcx)?;
                let groups = self.ast_to_hir.get_expr(groups.id, self.tcx)?;
                let gids = match (count.kind, groups.kind) {
                    (hir::ExprKind::Lit(lit), hir::ExprKind::AddrOf(_, _, gid)) if matches!(lit.node, LitKind::Int(n, _) if n.0 == 1) =>
                    {
                        let gid = self.tcx.hir_name(local_id(gid)?);
                        format!("&[::nix::unistd::Gid::from_raw({gid})]")
                    }
                    (
                        hir::ExprKind::MethodCall(len, list, [], _),
                        hir::ExprKind::MethodCall(cast, ptr, [], _),
                    ) => {
                        let hir::ExprKind::MethodCall(as_ptr, base, [], _) = ptr.kind else {
                            return None;
                        };
                        let binding = local_id(list)?;
                        let ty = self.tcx.typeck(binding.owner).node_type(binding);
                        let TyKind::Adt(vec, params) = ty.kind() else { return None };
                        if !self.tcx.is_diagnostic_item(rustc_span::sym::Vec, vec.did()) {
                            return None;
                        }
                        let TyKind::Adt(gid, _) = params.type_at(0).kind() else { return None };
                        if len.ident.as_str() != "len"
                            || cast.ident.as_str() != "cast"
                            || as_ptr.ident.as_str() != "as_ptr"
                            || local_id(base)? != binding
                            || self.tcx.def_path_str(gid.did()) != "nix::unistd::Gid"
                        {
                            return None;
                        }
                        format!("&{}", self.tcx.hir_name(binding))
                    }
                    _ => return None,
                };
                format!("::nix::unistd::setgroups({gids})")
            }
            _ => return None,
        };
        Some(expr!("({result}.map_or(-1i32, |_| 0i32))"))
    }
}

#[cfg(test)]
mod tests {
    use super::super::tests::run_test;

    #[test]
    fn realtime_bounds_use_the_runtime_c_library() {
        let input = r#"
extern "C" {
    fn __libc_current_sigrtmin() -> i32;
    fn __libc_current_sigrtmax() -> i32;
}
unsafe fn bounds() -> (i32, i32) {
    (__libc_current_sigrtmin(), __libc_current_sigrtmax())
}
"#;
        let res = run_test(
            input,
            &["::nix::libc::SIGRTMIN()", "::nix::libc::SIGRTMAX()"],
            &["__libc_current_sigrtmin(),"],
        );
        assert!(res.nix && !res.nix_signal);
        let other = input
            .replace(
                "fn __libc_current_sigrtmin",
                r#"#[link_name = "custom"] fn __libc_current_sigrtmin"#,
            )
            .replace("sigrtmax() -> i32", "sigrtmax() -> i64")
            .replace("(i32, i32)", "(i32, i64)");
        run_test(
            &other,
            &["__libc_current_sigrtmin(), __libc_current_sigrtmax()"],
            &["::nix::libc"],
        );
    }
}
