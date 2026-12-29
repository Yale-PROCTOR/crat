use super::*;

impl TransformVisitor<'_> {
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

    pub(super) fn descriptor(&self, fd: &Expr) -> Option<String> {
        // A concrete fileno already has a borrowed stream. Use that borrow
        // directly instead of reconstructing an owner from the descriptor.
        if let ExprKind::Call(f, args) = &unwrap_paren(fd).kind
            && let [stream] = args.as_slice()
            && let Some(call) = self.ast_to_hir.get_expr(unwrap_paren(fd).id, self.tcx)
            && foreign_name(self.tcx, call).is_some_and(|n| n.as_str() == "fileno")
            && pprust::expr_to_string(f) == "::std::os::fd::AsRawFd::as_raw_fd"
        {
            return Some(pprust::expr_to_string(stream));
        }
        match self.ast_to_hir.constant_int(fd, self.tcx) {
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
        let file_ref = self.descriptor_borrow(fd, "std::fs::File").is_some();
        self.descriptor_operation(&file, name, rest, ty, file_ref)
    }

    pub(super) fn descriptor_operation(
        &mut self,
        file: &str,
        name: &str,
        rest: &[P<Expr>],
        ty: rustc_middle::ty::Ty<'_>,
        file_ref: bool,
    ) -> Option<Expr> {
        if matches!(name, "read" | "write" | "copy_file_range") && !ty.is_signed() {
            return None;
        }
        if name == "isatty" && rest.is_empty() {
            return Some(expr!("(::std::io::IsTerminal::is_terminal({file}) as i32)"));
        }
        if !matches!(name, "read" | "write") {
            return self.descriptor_control(file, name, rest, ty);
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
        if !file_ref {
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
                if self.ast_to_hir.constant_int(request, self.tcx) != Some(FIONREAD) {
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
                if self.ast_to_hir.is_null(off_in, self.tcx)
                    && self.ast_to_hir.is_null(off_out, self.tcx)
                    && self.ast_to_hir.constant_int(flags, self.tcx) == Some(0) =>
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
            ("fchdir", []) => expr!("::nix::unistd::fchdir({file}).map_or(-1, |_| 0)"),
            ("dup2", [target]) => {
                let target = self.ast_to_hir.constant_int(target, self.tcx)?;
                let name = match target {
                    0 => "stdin",
                    1 => "stdout",
                    2 => "stderr",
                    _ => return None,
                };
                expr!("::nix::unistd::dup2_{name}({file}).map_or(-1, |_| {target})")
            }
            ("lseek" | "ftruncate", _) => self.file_operation(file, op, args)?,
            ("fstat", [dst]) => {
                let (binding, fields) = self.metadata().fields(dst)?;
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
                let uses = self.uses.locals.get(&binding)?;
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
            ("fcntl", [action])
                if self.ast_to_hir.constant_int(action, self.tcx) == Some(F_GETFL) =>
            {
                expr!("::nix::fcntl::fcntl({file}, ::nix::fcntl::FcntlArg::F_GETFL).unwrap_or(-1)")
            }
            ("fcntl", [action, flags])
                if self.ast_to_hir.constant_int(action, self.tcx) == Some(F_SETFL) =>
            {
                let flags = pprust::expr_to_string(flags);
                expr!(
                    "::nix::fcntl::fcntl({file}, ::nix::fcntl::FcntlArg::F_SETFL(
                    ::nix::fcntl::OFlag::from_bits_retain(({flags}) as i32))).unwrap_or(-1)"
                )
            }
            ("posix_fadvise", [offset, len, advice]) => {
                let advice = match self.ast_to_hir.constant_int(advice, self.tcx)? {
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

    pub(super) fn file_operation(&self, file: &str, op: &str, args: &[P<Expr>]) -> Option<Expr> {
        match (op, args) {
            ("ftruncate", [len]) => {
                let len = pprust::expr_to_string(len);
                Some(expr!(
                    "::nix::unistd::ftruncate({file}, {len}).map_or(-1, |_| 0)"
                ))
            }
            ("lseek", [offset, whence]) => {
                let mode = self
                    .ast_to_hir
                    .get_expr(unwrap_paren(whence).id, self.tcx)?;
                let offset = pprust::expr_to_string(offset);
                let whence = match utils::hir::eval_to_int(mode, self.tcx) {
                    Some(0) => "SeekSet",
                    Some(1) => "SeekCur",
                    Some(2) => "SeekEnd",
                    Some(3) => "SeekData",
                    Some(4) => "SeekHole",
                    _ => {
                        let mode = pprust::expr_to_string(whence);
                        return Some(expr!(
                            "{{
                                use ::nix::unistd::Whence;
                                let ___file = {file};
                                let ___offset = {offset};
                                let ___whence = match {mode} {{
                                    0 => Some(Whence::SeekSet),
                                    1 => Some(Whence::SeekCur),
                                    2 => Some(Whence::SeekEnd),
                                    3 => Some(Whence::SeekData),
                                    4 => Some(Whence::SeekHole),
                                    _ => None,
                                }};
                                if let Some(w) = ___whence {{
                                    ::nix::unistd::lseek(___file, ___offset, w).unwrap_or(-1)
                                }} else {{
                                    ::nix::errno::Errno::EINVAL.set();
                                    -1i64
                                }}
                            }}"
                        ));
                    }
                };
                Some(expr!(
                    "::nix::unistd::lseek({file}, {offset}, ::nix::unistd::Whence::{whence}).unwrap_or(-1)"
                ))
            }
            _ => None,
        }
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
}
