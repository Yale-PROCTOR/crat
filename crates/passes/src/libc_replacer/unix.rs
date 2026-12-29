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

    fn constant_int(&self, arg: &Expr) -> Option<i32> {
        let e = self.ast_to_hir.get_expr(unwrap_paren(arg).id, self.tcx)?;
        errno::eval_to_int(e, self.tcx)
    }

    pub(super) fn signal_call(&mut self, name: &str, args: &[P<Expr>]) -> Option<Expr> {
        let result = match (name, args) {
            ("kill", [pid, sig]) if self.constant_int(sig) == Some(0) => {
                let pid = pprust::expr_to_string(pid);
                expr!(
                    "::nix::sys::signal::kill(::nix::unistd::Pid::from_raw({pid}), None).map_or(-1, |_| 0)"
                )
            }
            ("raise", [sig]) if self.constant_int(sig) == Some(13) => {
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

    fn descriptor(&self, fd: &Expr) -> Option<String> {
        match self.constant_int(fd) {
            Some(0) => Some("&::std::io::stdin()".to_owned()),
            Some(1) => Some("&::std::io::stdout()".to_owned()),
            Some(2) => Some("&::std::io::stderr()".to_owned()),
            _ => [
                "std::fs::File",
                "std::os::fd::BorrowedFd",
                "std::process::ChildStdin",
                "std::process::ChildStdout",
                "std::process::ChildStderr",
            ]
            .into_iter()
            .find_map(|ty| self.descriptor_borrow(fd, ty)),
        }
    }

    pub(super) fn io_bytes(&mut self, buf: &Expr, mutable: bool) -> Option<String> {
        let ExprKind::AddrOf(_, m, value) = &utils::ast::unwrap_cast_and_paren(buf).kind else {
            return if mutable {
                self.c_byte_slice_mut(buf)
            } else {
                self.c_byte_slice(buf)
            };
        };
        let hir = self.ast_to_hir.get_expr(unwrap_paren(value).id, self.tcx)?;
        let ty = self.tcx.typeck(hir.hir_id.owner).expr_ty(hir);
        if !ty.is_integral() {
            return if mutable {
                self.c_byte_slice_mut(buf)
            } else {
                self.c_byte_slice(buf)
            };
        }
        if mutable && !m.is_mut() {
            return None;
        }
        let value = pprust::expr_to_string(value);
        self.bytemuck = true;
        Some(if mutable {
            format!("bytemuck::bytes_of_mut(&mut ({value}))")
        } else {
            format!("bytemuck::bytes_of(&({value}))")
        })
    }

    pub(super) fn descriptor_call(
        &mut self,
        name: &str,
        args: &[P<Expr>],
        ty: rustc_middle::ty::Ty<'_>,
    ) -> Option<Expr> {
        let [fd, rest @ ..] = args else { return None };
        let file = self.descriptor(fd)?;
        if matches!(name, "read" | "write" | "copy_file_range") && !ty.is_signed() {
            return None;
        }
        if name == "isatty" && rest.is_empty() {
            return Some(expr!("(::std::io::IsTerminal::is_terminal({file}) as i32)"));
        }
        if !matches!(name, "read" | "write") {
            return self.descriptor_control(&file, name, rest, ty);
        }
        let [buf, count] = rest else { return None };
        let len = pprust::expr_to_string(count);
        let (op, bytes) = match name {
            "read" => (
                "Read::read",
                format!("&mut ({})[..___len]", self.io_bytes(buf, true)?),
            ),
            "write" => (
                "Write::write",
                format!("&({})[..___len]", self.io_bytes(buf, false)?),
            ),
            _ => return None,
        };
        if self.descriptor_borrow(fd, "std::fs::File").is_none() {
            // Borrowed descriptors need unbuffered I/O even for stdin and stdout.
            self.nix = true;
            return Some(expr!(
                "{{
                    let ___len = ({len}) as usize;
                    ::nix::unistd::{name}({file}, {bytes}).map_or(-1{ty}, |n| n as {ty})
                }}"
            ));
        }
        Some(expr!(
            r#"{{
                let mut ___file = {file};
                let ___len = ({len}) as usize;
                ::std::io::{op}(&mut ___file, {bytes}).map_or(-1{ty}, |n| n as {ty})
            }}"#
        ))
    }

    fn descriptor_control(
        &mut self,
        file: &str,
        op: &str,
        args: &[P<Expr>],
        ty: rustc_middle::ty::Ty<'_>,
    ) -> Option<Expr> {
        // Linux ioctl and fcntl request numbers.
        const FIONREAD: i32 = 0x541b;
        const F_GETFL: i32 = 3;
        const F_SETFL: i32 = 4;
        let result = match (op, args) {
            ("ioctl", [request, dst]) => {
                if self.constant_int(request) != Some(FIONREAD) {
                    return self.window_size(file, request, dst);
                }
                let output = self
                    .ast_to_hir
                    .get_expr(utils::ast::unwrap_cast_and_paren(dst).id, self.tcx)?;
                let hir::ExprKind::AddrOf(_, Mutability::Mut, place) = output.kind else {
                    return None;
                };
                let binding = local_id(place)?;
                if self.tcx.typeck(binding.owner).node_type(binding) != self.tcx.types.i32 {
                    return None;
                }
                let dst = self.tcx.hir_name(binding);
                self.rustix_features.insert("fs");
                self.nix = true;
                return Some(expr!(
                    "::rustix::io::ioctl_fionread({file}).map_or_else(
                        |e| {{ ::nix::errno::Errno::set_raw(e.raw_os_error()); -1 }},
                        |___count| {{ {dst} = ___count as i32; 0 }})"
                ));
            }
            ("copy_file_range", [off_in, dst, off_out, len, flags])
                if self.null_offset(off_in)
                    && self.null_offset(off_out)
                    && self.constant_int(flags) == Some(0) =>
            {
                let dst = self.descriptor(dst)?;
                let len = pprust::expr_to_string(len);
                self.rustix_features.insert("fs");
                self.nix = true;
                return Some(expr!(
                    "::rustix::fs::copy_file_range({file}, None, {dst}, None, {len})
                        .map_or_else(|e| {{ ::nix::errno::Errno::set_raw(e.raw_os_error()); -1 }},
                                     |n| n as {ty})"
                ));
            }
            ("lseek" | "ftruncate", _) => self.file_operation(file, op, args)?,
            ("fstat", [dst]) => {
                let (binding, fields) = self.metadata_fields(dst)?;
                let name = self.tcx.hir_name(binding);
                let stores = fields
                    .into_iter()
                    .map(|(field, _)| match field {
                        "st_mtim" => format!(
                            "{name}.st_mtim.tv_sec = ___stat.st_mtime as _;
                             {name}.st_mtim.tv_nsec = ___stat.st_mtime_nsec as _;"
                        ),
                        _ => format!("{name}.{field} = ___stat.{field} as _;"),
                    })
                    .collect::<String>();
                expr!("::nix::sys::stat::fstat({file}).map_or(-1, |___stat| {{ {stores} 0 }})")
            }
            ("fstatfs", [dst]) => {
                let dst = self.ast_to_hir.get_expr(unwrap_paren(dst).id, self.tcx)?;
                let hir::ExprKind::AddrOf(_, Mutability::Mut, record) = dst.kind else {
                    return None;
                };
                let binding = local_id(record)?;
                let hir::Node::LetStmt(_) = self.tcx.parent_hir_node(binding) else { return None };
                let uses = self.uses.get(&binding)?;
                if uses.len() < 2 {
                    return None;
                }
                for &id in uses {
                    if id != record.hir_id
                        && !matches!(parent_expr(self.tcx, id)?.kind,
                        hir::ExprKind::Field(_, field) if field.as_str() == "f_type")
                    {
                        return None;
                    }
                }
                let name = self.tcx.hir_name(binding);
                expr!(
                    "::nix::sys::statfs::fstatfs({file}).map_or(-1, |___fs| {{
                    {name}.f_type = ___fs.filesystem_type().0 as _;
                    0
                }})"
                )
            }
            ("fcntl", [action]) if self.constant_int(action) == Some(F_GETFL) => {
                expr!("::nix::fcntl::fcntl({file}, ::nix::fcntl::FcntlArg::F_GETFL).unwrap_or(-1)")
            }
            ("fcntl", [action, flags]) if self.constant_int(action) == Some(F_SETFL) => {
                let flags = pprust::expr_to_string(flags);
                expr!(
                    "::nix::fcntl::fcntl({file}, ::nix::fcntl::FcntlArg::F_SETFL(
                    ::nix::fcntl::OFlag::from_bits_retain(({flags}) as i32))).unwrap_or(-1)"
                )
            }
            ("posix_fadvise", [offset, len, advice]) => {
                let advice = match self.constant_int(advice)? {
                    0 => "NORMAL",
                    1 => "RANDOM",
                    2 => "SEQUENTIAL",
                    3 => "WILLNEED",
                    4 => "DONTNEED",
                    5 => "NOREUSE",
                    _ => return None,
                };
                let offset = pprust::expr_to_string(offset);
                let len = pprust::expr_to_string(len);
                expr!(
                    "::nix::fcntl::posix_fadvise({file}, {offset}, {len},
                    ::nix::fcntl::PosixFadviseAdvice::POSIX_FADV_{advice})
                    .map_or_else(|e| e as i32, |_| 0)"
                )
            }
            _ => return None,
        };
        self.nix_fs = true;
        Some(result)
    }

    pub(super) fn null_offset(&self, offset: &Expr) -> bool {
        let Some(e) = self
            .ast_to_hir
            .get_expr(utils::ast::unwrap_cast_and_paren(offset).id, self.tcx)
        else {
            return false;
        };
        is_null_pointer(self.tcx, e)
    }

    pub(super) fn system_name(&mut self, args: &[P<Expr>]) -> Option<Expr> {
        let [arg] = args else { return None };
        let expr = self.ast_to_hir.get_expr(unwrap_paren(arg).id, self.tcx)?;
        let hir::ExprKind::AddrOf(_, Mutability::Mut, dst) = expr.kind else { return None };
        let binding = local_id(dst)?;
        let name = self.tcx.hir_name(binding);
        let mut fields = std::collections::BTreeSet::new();
        for &id in self.uses.get(&binding)? {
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
        self.metadata_output(dst, &source)
    }

    // Copy only fields read from this local record, including reads through
    // a direct helper that borrows the record without letting it escape.
    fn metadata_fields(
        &self,
        dst: &Expr,
    ) -> Option<(
        HirId,
        std::collections::BTreeSet<(&'static str, &'static str)>,
    )> {
        let dst = self.ast_to_hir.get_expr(unwrap_paren(dst).id, self.tcx)?;
        let hir::ExprKind::AddrOf(_, Mutability::Mut, record) = dst.kind else { return None };
        let binding = local_id(record)?;
        let hir::Node::LetStmt(_) = self.tcx.parent_hir_node(binding) else { return None };
        let mut fields = std::collections::BTreeSet::new();
        let uses = self.uses.get(&binding)?;
        if uses
            .iter()
            .any(|&id| matches!(self.tcx.parent_hir_node(id), hir::Node::ExprField(_)))
        {
            // Once copied into a larger struct, the local's uses no longer
            // identify every read. Check projections of the entire record type.
            let ty = self.tcx.typeck(binding.owner).expr_ty(record);
            let TyKind::Adt(adt, _) = ty.kind() else { return None };
            if !adt.is_struct() || !adt.did().is_local() {
                return None;
            }
            for &field in &self.field_accesses {
                if let hir::ExprKind::Field(base, _) = field.kind
                    && self
                        .tcx
                        .typeck(base.hir_id.owner)
                        .expr_ty_adjusted(base)
                        .peel_refs()
                        == ty
                {
                    fields.insert(metadata_field(field)?);
                }
            }
            return (!fields.is_empty()).then_some((binding, fields));
        }
        for &id in uses {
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
        Some((binding, fields))
    }

    pub(super) fn metadata_output(&self, dst: &Expr, source: &str) -> Option<Expr> {
        let (binding, fields) = self.metadata_fields(dst)?;
        let name = self.tcx.hir_name(binding);
        let stores = fields.into_iter().map(|(field, method)| match field {
            "st_mtim" => format!(
                "{name}.st_mtim.tv_sec = ::std::os::unix::fs::MetadataExt::mtime(&___metadata) as _;
                 {name}.st_mtim.tv_nsec = ::std::os::unix::fs::MetadataExt::mtime_nsec(&___metadata) as _;"
            ),
            _ => format!("{name}.{field} = ::std::os::unix::fs::MetadataExt::{method}(&___metadata) as _;"),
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
        "st_dev" => Some(("st_dev", "dev")),
        "st_ino" => Some(("st_ino", "ino")),
        "st_mode" => Some(("st_mode", "mode")),
        "st_mtim" => Some(("st_mtim", "mtime")),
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
            let ty = tcx.typeck(base.hir_id.owner).expr_ty(base).peel_refs();
            if ptr.ident.as_str() != "as_ptr" {
                return None;
            }
            let account = if name == "getpwnam" { "User" } else { "Group" };
            if matches!(ty.kind(), TyKind::Slice(t) if *t == tcx.types.i8)
                || matches!(ty.kind(), TyKind::Adt(adt, args) if
                    tcx.is_diagnostic_item(rustc_span::sym::Vec, adt.did()) && args.type_at(0) == tcx.types.i8)
            {
                let source = match base.kind {
                    hir::ExprKind::Index(buffer, _, _) if !base.span.from_expansion() => {
                        local_id(buffer)?;
                        tcx.sess.source_map().span_to_snippet(base.span).ok()?
                    }
                    _ => tcx.hir_name(local_id(base)?).to_string(),
                };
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
                ("User", "pw_name") => replacements.push(account_groups(tcx, &base, id)?),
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

pub(super) fn is_null_pointer(tcx: TyCtxt<'_>, e: &hir::Expr<'_>) -> bool {
    if let hir::ExprKind::Call(f, []) = e.kind
        && let TyKind::FnDef(def, _) = tcx.typeck(f.hir_id.owner).expr_ty(f).kind()
    {
        return tcx.crate_name(def.krate).as_str() == "core"
            && matches!(tcx.item_name(*def).as_str(), "null_mut" | "null");
    }
    matches!(e.kind, hir::ExprKind::Lit(lit) if matches!(lit.node, LitKind::Int(v, _) if v.0 == 0))
}
