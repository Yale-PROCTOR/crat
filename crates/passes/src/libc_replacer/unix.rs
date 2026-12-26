use super::*;

impl TransformVisitor<'_> {
    // The caller owns a C time record. Copy its fields rather than relying on
    // the layout of rustix's native time type.
    fn time_record(&self, arg: &Expr, record: &str, output: bool) -> Option<String> {
        let expr = self
            .ast_to_hir
            .get_expr(utils::ast::unwrap_cast_and_paren(arg).id, self.tcx)?;
        let hir::ExprKind::AddrOf(_, mutability, value) = expr.kind else { return None };
        if output && mutability != Mutability::Mut {
            return None;
        }
        let id = local_id(value)?;
        let ty = self.tcx.typeck(id.owner).node_type(id);
        let TyKind::Adt(adt, _) = ty.kind() else { return None };
        if !adt.is_struct() || self.tcx.item_name(adt.did()).as_str() != record {
            return None;
        }
        Some(self.tcx.hir_name(id).to_string())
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
                    self.time_record(second, "timespec", true)?,
                    clock,
                    "tv_nsec = ___time.tv_nsec",
                )
            }
            "gettimeofday" => {
                let tz = self
                    .ast_to_hir
                    .get_expr(utils::ast::unwrap_cast_and_paren(second).id, self.tcx)?;
                let hir::ExprKind::Call(f, []) = tz.kind else { return None };
                let TyKind::FnDef(def, _) = self.tcx.typeck(f.hir_id.owner).expr_ty(f).kind()
                else {
                    return None;
                };
                if def.is_local() || self.tcx.item_name(*def).as_str() != "null_mut" {
                    return None;
                }
                (
                    self.time_record(first, "timeval", true)?,
                    "Realtime",
                    "tv_usec = (___time.tv_nsec / 1000)",
                )
            }
            "nanosleep" => {
                let req = self.time_record(first, "timespec", false)?;
                let rem = self.time_record(second, "timespec", true)?;
                self.rustix_features.insert("thread");
                self.nix = true;
                return Some(expr!(
                    r#"{{
                    let ___request = ::rustix::thread::Timespec {{
                        tv_sec: {req}.tv_sec as _, tv_nsec: {req}.tv_nsec as _
                    }};
                    match ::rustix::thread::nanosleep(&___request) {{
                        ::rustix::thread::NanosleepRelativeResult::Ok => 0i32,
                        ::rustix::thread::NanosleepRelativeResult::Interrupted(___time) => {{
                            {rem}.tv_sec = ___time.tv_sec as _;
                            {rem}.tv_nsec = ___time.tv_nsec as _;
                            ::nix::errno::Errno::EINTR.set();
                            -1i32
                        }}
                        ::rustix::thread::NanosleepRelativeResult::Err(error) => {{
                            ::nix::errno::Errno::set_raw(error.raw_os_error());
                            -1i32
                        }}
                    }}
                }}"#
                ));
            }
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

    // Borrow the original owner without taking ownership of a raw descriptor.
    pub(super) fn descriptor_borrow(&self, fd: &Expr, expected: &str) -> Option<String> {
        let ExprKind::MethodCall(call) = &unwrap_paren(fd).kind else { return None };
        if call.seg.ident.as_str() != "as_raw_fd" || !call.args.is_empty() {
            return None;
        }
        let receiver = self
            .ast_to_hir
            .get_expr(unwrap_paren(&call.receiver).id, self.tcx)?;
        let ty = self.tcx.typeck(receiver.hir_id.owner).expr_ty(receiver);
        let TyKind::Adt(adt, _) = ty.peel_refs().kind() else { return None };
        if self.tcx.def_path_str(adt.did()) != expected {
            return None;
        }
        let receiver = pprust::expr_to_string(&call.receiver);
        Some(format!("&({receiver}) as &::{expected}"))
    }

    pub(super) fn descriptor_call(&mut self, name: &str, args: &[P<Expr>]) -> Option<Expr> {
        let [fd, rest @ ..] = args else { return None };
        if name == "isatty" && rest.is_empty() {
            let fd_expr = self.ast_to_hir.get_expr(unwrap_paren(fd).id, self.tcx)?;
            let stream = match errno::eval_to_int(fd_expr, self.tcx) {
                Some(0) => "&::std::io::stdin()".to_owned(),
                Some(1) => "&::std::io::stdout()".to_owned(),
                Some(2) => "&::std::io::stderr()".to_owned(),
                _ => self.descriptor_borrow(fd, "std::fs::File")?,
            };
            return Some(expr!(
                "(::std::io::IsTerminal::is_terminal({stream}) as i32)"
            ));
        }
        let file = self.descriptor_borrow(fd, "std::fs::File")?;
        if let ("ioctl", [request, dst]) = (name, rest) {
            return self.window_size(&file, request, dst);
        }
        let [buf, count] = rest else { return None };
        let len = pprust::expr_to_string(count);
        let (op, bytes) = match name {
            "read" => (
                "Read::read",
                format!("&mut ({})[..___len]", self.c_byte_slice_mut(buf)?),
            ),
            "write" => (
                "Write::write",
                format!("&({})[..___len]", self.c_byte_slice(buf)?),
            ),
            _ => return None,
        };
        Some(expr!(
            r#"{{
                let mut ___file = {file};
                let ___len = ({len}) as usize;
                ::std::io::{op}(&mut ___file, {bytes}).map_or(-1isize, |n| n as isize)
            }}"#
        ))
    }

    fn window_size(&mut self, file: &str, request: &Expr, dst: &Expr) -> Option<Expr> {
        let request = self
            .ast_to_hir
            .get_expr(utils::ast::unwrap_cast_and_paren(request).id, self.tcx)?;
        let hir::ExprKind::Path(hir::QPath::Resolved(_, path)) = request.kind else { return None };
        let Res::Def(DefKind::Const, def) = path.res else { return None };
        if self.tcx.item_name(def).as_str() != "TIOCGWINSZ" {
            return None;
        }
        let out = self
            .ast_to_hir
            .get_expr(utils::ast::unwrap_cast_and_paren(dst).id, self.tcx)?;
        let hir::ExprKind::AddrOf(_, Mutability::Mut, dst) = out.kind else { return None };
        let binding = local_id(dst)?;
        let TyKind::Adt(adt, _) = self.tcx.typeck(dst.hir_id.owner).expr_ty(dst).kind() else {
            return None;
        };
        if !adt.is_struct()
            || self.tcx.item_name(adt.did()).as_str() != "winsize"
            || !adt
                .non_enum_variant()
                .fields
                .iter()
                .map(|f| f.name.as_str())
                .eq(["ws_row", "ws_col", "ws_xpixel", "ws_ypixel"])
        {
            return None;
        }
        let ws = self.tcx.hir_name(binding);
        self.rustix_features.insert("termios");
        Some(expr!(
            r#"match ::rustix::termios::tcgetwinsize({file}) {{
                    Ok(___size) => {{
                        {ws}.ws_row = ___size.ws_row;
                        {ws}.ws_col = ___size.ws_col;
                        {ws}.ws_xpixel = ___size.ws_xpixel;
                        {ws}.ws_ypixel = ___size.ws_ypixel;
                        0i32
                    }}
                    Err(_) => -1i32,
                }}"#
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
        let bytes = self.c_byte_slice_mut(dst)?;
        let len = pprust::expr_to_string(len);
        Some(expr!(
            "{{
                let ___capacity = ({len}) as usize;
                let ___buf = {bytes};
                match ::std::env::current_dir() {{
                    Ok(path) if path.as_os_str().len() < ___capacity.min(___buf.len()) => {{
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

    pub(super) fn stat_metadata(&mut self, args: &[P<Expr>]) -> Option<Expr> {
        let [path, dst] = args else { return None };
        let bytes = self.c_byte_slice(path)?;
        let source = format!(
            "::std::fs::metadata(<::std::ffi::OsStr as ::std::os::unix::ffi::OsStrExt>::from_bytes(
                ::std::ffi::CStr::from_bytes_until_nul({bytes}).unwrap().to_bytes()))"
        );
        self.metadata_output(dst, &source)
    }

    // Copy only fields read from this local record, including reads through
    // a direct helper that borrows the record without letting it escape.
    pub(super) fn metadata_output(&self, dst: &Expr, source: &str) -> Option<Expr> {
        let dst = self.ast_to_hir.get_expr(unwrap_paren(dst).id, self.tcx)?;
        let hir::ExprKind::AddrOf(_, Mutability::Mut, record) = dst.kind else { return None };
        let binding = local_id(record)?;
        let hir::Node::LetStmt(_) = self.tcx.parent_hir_node(binding) else { return None };
        let mut fields = std::collections::BTreeSet::new();
        for &id in self.uses.get(&binding)? {
            if id == record.hir_id {
                continue;
            }
            let parent = parent_expr(self.tcx, id)?;
            if let hir::ExprKind::AddrOf(hir::BorrowKind::Ref, Mutability::Not, _) = parent.kind {
                let mut arg = parent;
                let mut call = parent_expr(self.tcx, arg.hir_id)?;
                // The pointer pass can emit Some(&record).unwrap().
                if let hir::ExprKind::Call(ctor, [_]) = call.kind
                    && let hir::ExprKind::Path(hir::QPath::Resolved(_, path)) = ctor.kind
                    && let Res::Def(DefKind::Ctor(..), def) = path.res
                    && self
                        .tcx
                        .is_lang_item(self.tcx.parent(def), hir::LangItem::OptionSome)
                {
                    arg = parent_expr(self.tcx, call.hir_id)?;
                    let hir::ExprKind::MethodCall(method, _, [], _) = arg.kind else { return None };
                    if method.ident.as_str() != "unwrap" {
                        return None;
                    }
                    call = parent_expr(self.tcx, arg.hir_id)?;
                }
                let hir::ExprKind::Call(func, args) = call.kind else { return None };
                let TyKind::FnDef(def, _) = self.tcx.typeck(id.owner).expr_ty(func).kind() else {
                    return None;
                };
                if self.tcx.def_kind(*def) != DefKind::Fn || self.tcx.is_foreign_item(*def) {
                    return None;
                }
                let index = args.iter().position(|a| a.hir_id == arg.hir_id)?;
                let param = self
                    .tcx
                    .hir_body_owned_by(def.as_local()?)
                    .params
                    .get(index)?;
                let hir::PatKind::Binding(_, param_id, _, None) = param.pat.kind else {
                    return None;
                };
                for &read in self.uses.get(&param_id)? {
                    fields.insert(metadata_field(parent_expr(self.tcx, read)?)?);
                }
            } else {
                fields.insert(metadata_field(parent)?);
            }
        }
        let name = self.tcx.hir_name(binding);
        let stores = fields.into_iter().map(|(field, method)| {
            format!("{name}.{field} = ::std::os::unix::fs::MetadataExt::{method}(&___metadata) as _;")
        }).collect::<String>();
        // std can probe more than one system call. Use the returned error
        // even if a later probe changed errno.
        if self
            .errno_calls
            .reads
            .iter()
            .any(|id| id.owner == binding.owner)
        {
            Some(expr!(
                "{source}.map_or_else(|___err| {{
                    if let Some(code) = ___err.raw_os_error() {{ ::nix::errno::Errno::set_raw(code); }}
                    -1
                }}, |___metadata| {{ {stores} 0 }})"
            ))
        } else {
            Some(expr!("{source}.map_or(-1, |___metadata| {{ {stores} 0 }})"))
        }
    }
}

fn metadata_field(e: &hir::Expr<'_>) -> Option<(&'static str, &'static str)> {
    let hir::ExprKind::Field(_, field) = e.kind else { return None };
    match field.as_str() {
        "st_mode" => Some(("st_mode", "mode")),
        "st_size" => Some(("st_size", "size")),
        "st_blksize" => Some(("st_blksize", "blksize")),
        _ => None,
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

// The environment value must be captured before the account can be cleared.
// Only forward a direct overwrite to a later exec in the same block.
fn directory_env(
    tcx: TyCtxt<'_>,
    field: HirId,
    account: HirId,
) -> Option<(HirId, HirId, String, Stmt)> {
    let call = tcx.hir_parent_iter(field).find_map(|(_, node)| {
        if let hir::Node::Expr(e) = node
            && foreign_name(tcx, e)?.as_str() == "setenv"
        {
            Some(e)
        } else {
            None
        }
    })?;
    let hir::ExprKind::Call(_, [key, value, overwrite]) = call.kind else { return None };
    let hir::ExprKind::Lit(lit) = overwrite.kind else { return None };
    if !matches!(lit.node, LitKind::Int(n, _) if n.0 == 1) {
        return None;
    }
    let key = c_literal(key)?;
    let hir::ExprKind::If(cond, yes, Some(no)) = value.kind else { return None };
    let hir::ExprKind::Unary(hir::UnOp::Not, cond) = utils::hir::unwrap_drop_temps(cond).kind
    else {
        return None;
    };
    let hir::ExprKind::MethodCall(method, owner, [], _) = cond.kind else { return None };
    let hir::ExprKind::Block(yes, _) = yes.kind else { return None };
    let hir::ExprKind::Cast(dir, _) = yes.expr?.kind else { return None };
    if method.ident.as_str() != "is_none"
        || local_id(owner)? != account
        || !yes.stmts.is_empty()
        || dir.hir_id != field
    {
        return None;
    }
    let fallback = c_literal(no)?;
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
    let hir::ExprKind::MethodCall(method, call, [], _) = value.kind else { return None };
    if !matches!(method.ident.as_str(), "as_mut" | "as_ref") {
        return None;
    }
    let hir::ExprKind::Call(_, [arg]) = call.kind else { return None };
    let (ty, lookup) = match foreign_name(tcx, call)?.as_str() {
        "getpwuid" => {
            let uid = tcx.hir_name(local_id(arg)?);
            (
                "User",
                format!("from_uid(::nix::unistd::Uid::from_raw({uid}))"),
            )
        }
        name @ ("getpwnam" | "getgrnam") => {
            let hir::ExprKind::MethodCall(ptr, base, [], _) = arg.kind else { return None };
            let TyKind::Adt(adt, args) = tcx
                .typeck(base.hir_id.owner)
                .expr_ty(base)
                .peel_refs()
                .kind()
            else {
                return None;
            };
            if ptr.ident.as_str() != "as_ptr" || adt.did().is_local() {
                return None;
            }
            let source = tcx.hir_name(local_id(base)?);
            let account = if name == "getpwnam" { "User" } else { "Group" };
            if tcx.is_diagnostic_item(rustc_span::sym::Vec, adt.did())
                && args.type_at(0) == tcx.types.i8
            {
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
            if tcx.item_name(adt.did()).as_str() != "CString" {
                return None;
            }
            (account, format!("from_name({source}.to_str().unwrap())"))
        }
        _ => return None,
    };
    Some((ty, expr!("::nix::unistd::{ty}::{lookup}.unwrap_or(None)")))
}

impl TransformVisitor<'_> {
    // Replace an optional borrow of libc's shared account record with an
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
        let mut env = None;
        let mut ty = None;
        let mut bytemuck = false;
        let mut store = |rhs: &hir::Expr<'_>| {
            if matches!(rhs.kind, hir::ExprKind::Path(hir::QPath::Resolved(_, p))
                if p.segments.last()?.ident.as_str() == "None")
            {
                return Some(());
            }
            let (kind, expr) = lookup(tcx, rhs, &mut bytemuck)?;
            if ty.replace(kind).is_some_and(|prior| prior != kind) {
                return None;
            }
            replacements.push((rhs.hir_id, expr));
            Some(())
        };
        let mut fields = Vec::new();
        store(stmt.init?)?;
        for &id in uses {
            let parent = parent_expr(tcx, id)?;
            match parent.kind {
                hir::ExprKind::Assign(dst, src, _) if dst.hir_id == id => store(src)?,
                hir::ExprKind::MethodCall(m, _, [], _)
                    if matches!(m.ident.as_str(), "is_none" | "is_some") => {}
                hir::ExprKind::MethodCall(m, _, [], _) if m.ident.as_str() == "as_deref" => {
                    let unwrap = parent_expr(tcx, parent.hir_id)?;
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
        let ty = ty?;
        for field in fields {
            let hir::ExprKind::Field(_, key) = field.kind else { return None };
            let base = format!("{name}.as_ref().unwrap()");
            let id = field.hir_id;
            match (ty, key.as_str()) {
                ("User", "pw_uid") => replacements.push((id, expr!("{base}.uid.as_raw()"))),
                ("User", "pw_gid") | ("Group", "gr_gid") => {
                    replacements.push((id, expr!("{base}.gid.as_raw()")))
                }
                ("User", "pw_name" | "pw_dir") if is_cstr_from_ptr(tcx, parent_expr(tcx, id)?) => {
                    let call = parent_expr(tcx, id)?;
                    if !matches!(parent_expr(tcx, call.hir_id)?.kind, hir::ExprKind::Call(..)) {
                        return None;
                    }
                    let bytes = if key.as_str() == "pw_dir" {
                        format!("::std::os::unix::ffi::OsStrExt::as_bytes({base}.dir.as_os_str())")
                    } else {
                        format!("{base}.name.as_bytes()")
                    };
                    replacements.push((
                        call.hir_id,
                        expr!("::std::ffi::CString::new({bytes}).unwrap().as_c_str()"),
                    ));
                }
                ("User", "pw_dir") if env.is_none() => env = Some(directory_env(tcx, id, account)?),
                _ => return None,
            }
        }
        if let Some((set, exec, key, capture)) = env {
            if self.command_envs.contains_key(&exec) {
                return None;
            }
            self.env_captures.insert(set, capture);
            self.command_envs.insert(exec, key);
        }
        self.bytemuck |= bytemuck;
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
