use utils::ast::unwrap_cast_and_paren;

use super::*;

#[derive(Default)]
struct DescriptorEdits {
    file: bool,
    nix_fs: bool,
    bindings: Vec<HirId>,
    returns: FxHashSet<LocalDefId>,
    stream_params: FxHashMap<LocalDefId, bool>,
    stream_calls: FxHashSet<HirId>,
    unused_stores: Vec<HirId>,
    replacements: Vec<(HirId, Expr)>,
}

struct Calls<'a, 'ast> {
    map: &'a utils::ir::AstToHir,
    args: FxHashMap<HirId, &'ast [P<Expr>]>,
}

impl<'ast> Visitor<'ast> for Calls<'_, 'ast> {
    fn visit_expr(&mut self, expr: &'ast Expr) {
        if let ExprKind::Call(_, args) = &expr.kind
            && let Some(&id) = self.map.local_map.get(&expr.id)
        {
            self.args.insert(id, args);
        }
        visit::walk_expr(self, expr);
    }
}

impl<'tcx> TransformVisitor<'tcx> {
    // A listener and the clients accepted from it must change together.
    // Keep file descriptors if any alias, operation or output escapes.
    pub(super) fn collect_descriptors(&mut self, krate: &Crate) {
        let mut calls = Calls {
            map: &self.ast_to_hir,
            args: FxHashMap::default(),
        };
        calls.visit_crate(krate);
        let calls = calls.args;
        // The address representation has to be known before deciding
        // whether all operations on a socket can be translated together.
        for (&id, &args) in &calls {
            let hir::Node::Expr(call) = self.tcx.hir_node(id) else { continue };
            if foreign_name(self.tcx, call).is_some_and(|s| s.as_str() == "getaddrinfo") {
                let bytemuck = self.bytemuck;
                if self.collect_address_list(call, args).is_none() {
                    self.bytemuck = bytemuck;
                }
            }
        }
        for (&id, &args) in &calls {
            let hir::Node::Expr(call) = self.tcx.hir_node(id) else { continue };
            let Some(name) = foreign_name(self.tcx, call) else { continue };
            let bytemuck = self.bytemuck;
            let mut edits = DescriptorEdits {
                file: name.as_str() == "open",
                ..Default::default()
            };
            let open = match (name.as_str(), args) {
                ("socket", [_, _, _]) => None,
                ("open", [path, flags]) => {
                    let Some(flags) = self.ast_to_hir.get_expr(unwrap_paren(flags).id, self.tcx)
                    else {
                        continue;
                    };
                    if utils::hir::eval_to_int(flags, self.tcx) != Some(0) {
                        continue;
                    }
                    let Some(bytes) = self.c_byte_slice(path) else { continue };
                    Some(expr!(
                        "::std::fs::File::open(<::std::ffi::OsStr as ::std::os::unix::ffi::OsStrExt>::from_bytes(
                            ::std::ffi::CStr::from_bytes_until_nul({bytes}).unwrap().to_bytes())).ok()"
                    ))
                }
                ("open", [path, flags, mode]) => {
                    let Some(bytes) = self.c_byte_slice(path) else { continue };
                    let flags = pprust::expr_to_string(flags);
                    let mode = pprust::expr_to_string(mode);
                    edits.nix_fs = true;
                    Some(expr!(
                        "::nix::fcntl::open(
                            ::std::ffi::CStr::from_bytes_until_nul({bytes}).unwrap(),
                            ::nix::fcntl::OFlag::from_bits_retain({flags}),
                            ::nix::sys::stat::Mode::from_bits_truncate(({mode}) as _)
                        ).ok().map(::std::fs::File::from)"
                    ))
                }
                _ => continue,
            };
            let call = if edits.file
                && let Some(cast) = parent_expr(self.tcx, id)
                && matches!(cast.kind, hir::ExprKind::Cast(..))
            {
                cast
            } else {
                call
            };
            if self.descriptor_uses(call, &calls, &mut edits).is_none()
                || !edits.stream_params.keys().all(|&did| {
                    direct_calls(self.tcx, did, None).is_some_and(|sites| {
                        sites.iter().all(|site| edits.stream_calls.contains(site))
                    })
                })
            {
                self.bytemuck = bytemuck;
                continue;
            }
            if edits.file {
                self.files.extend(edits.bindings);
                self.file_params.extend(edits.stream_params.into_keys());
                self.nix_fs |= edits.nix_fs;
            } else {
                self.sockets.extend(edits.bindings);
                self.stream_params.extend(edits.stream_params);
            }
            self.socket_returns.extend(edits.returns);
            self.unused_socket_stores.extend(edits.unused_stores);
            self.replacements.extend(edits.replacements);
            if let Some(open) = open {
                self.replacements.insert(call.hir_id, open);
            } else {
                self.socket_constructors.insert(call.hir_id);
            }
        }
    }

    // Read the arguments after visiting them, since they may refer to
    // fields of a translated resolver entry.
    pub(super) fn rewrite_socket_call(&self, expr: &mut Expr) -> bool {
        let ExprKind::Call(callee, args) = &expr.kind else { return false };
        let Some(id) = self.ast_to_hir.local_map.get(&expr.id) else { return false };
        if self.socket_constructors.contains(id) {
            let [domain, kind, protocol] = args.as_slice() else { unreachable!() };
            *expr = expr!(
                "::socket2::Socket::new_raw(({}).into(), ({}).into(), Some(({}).into())).ok()",
                pprust::expr_to_string(domain),
                pprust::expr_to_string(kind),
                pprust::expr_to_string(protocol)
            );
        } else if let Some(address) = self.socket_addresses.get(id) {
            // A descriptor that escapes still needs a native bind/connect.
            // Keep the typed address alive for the duration of that call.
            *expr = expr!(
                "{{ let ___address = {address}; {}({}, ___address.as_ptr() as _, ___address.len() as _) }}",
                pprust::expr_to_string(callee),
                pprust::expr_to_string(&args[0])
            );
        } else {
            return false;
        }
        true
    }

    fn descriptor_uses(
        &mut self,
        source: &hir::Expr<'_>,
        calls: &FxHashMap<HirId, &[P<Expr>]>,
        edits: &mut DescriptorEdits,
    ) -> Option<()> {
        let tcx = self.tcx;
        let file = edits.file;
        let (binding, assigned) = match tcx.parent_hir_node(source.hir_id) {
            hir::Node::LetStmt(stmt) => (stmt.pat.hir_id, None),
            hir::Node::Expr(expr) => {
                let hir::ExprKind::Assign(dst, _, _) = expr.kind else { return None };
                (local_id(dst)?, Some(dst.hir_id))
            }
            _ => return None,
        };
        let ty = tcx.typeck(binding.owner).node_type(binding);
        if edits.bindings.contains(&binding)
            || (ty != tcx.types.i32 && !(file && ty == tcx.types.i64))
        {
            return None;
        }
        let hir::Node::LetStmt(stmt) = tcx.parent_hir_node(binding) else { return None };
        let hir::PatKind::Binding(mode, _, name, None) = stmt.pat.kind else { return None };
        if let Some(init) = stmt.init
            && init.hir_id != source.hir_id
        {
            if !matches!(init.kind, hir::ExprKind::Lit(lit) if matches!(lit.node, LitKind::Int(n, _) if n.0 == 0))
                && !negative_one(init)
            {
                return None;
            }
            edits.replacements.push((init.hir_id, expr!("None")));
        }
        edits.bindings.push(binding);
        let uses = self.uses.locals.get(&binding)?.clone();
        for &id in &uses {
            if Some(id) == assigned {
                continue;
            }
            let mut parent = parent_expr(tcx, id)?;
            let mut id = id;
            if file
                && matches!(parent.kind, hir::ExprKind::Cast(..))
                && tcx.typeck(id.owner).expr_ty(parent) == tcx.types.i32
            {
                id = parent.hir_id;
                parent = parent_expr(tcx, id)?;
            }
            if !file
                && let hir::ExprKind::Ret(Some(value)) = parent.kind
                && value.hir_id == id
            {
                let did = id.owner.def_id;
                if !edits.returns.insert(did) {
                    return None;
                }
                for call in direct_calls(tcx, did, Some(parent.hir_id))? {
                    self.descriptor_uses(tcx.hir_expect_expr(call), calls, edits)?;
                }
                continue;
            }
            if let Some(test) = error_test(parent, id) {
                let method = if test { "is_none" } else { "is_some" };
                edits
                    .replacements
                    .push((parent.hir_id, expr!("{name}.{method}()")));
                continue;
            }
            let hir::ExprKind::Call(_, [first, ..]) = parent.kind else { return None };
            if first.hir_id != id {
                return None;
            }
            let call_id = parent.hir_id;
            if foreign_name(tcx, source).is_some_and(|s| s.as_str() == "accept")
                && foreign_name(tcx, parent).is_none()
            {
                // The worker consumes this stream. Other uses are limited to
                // the assignment and testing whether accept succeeded.
                for &other in &uses {
                    if other != id && Some(other) != assigned {
                        error_test(parent_expr(tcx, other)?, other)?;
                    }
                }
                self.stream_call(parent, true, calls, edits)?;
                edits
                    .replacements
                    .push((id, expr!("::std::net::TcpStream::from({name}.unwrap())")));
                continue;
            }
            let [_, args @ ..] = *calls.get(&call_id)? else { return None };
            let socket = format!("{name}.as_ref().unwrap()");
            if file && foreign_name(tcx, parent).is_none() {
                self.stream_call(parent, false, calls, edits)?;
                edits.replacements.push((id, expr!("{socket}")));
                continue;
            }
            let operation = match (foreign_name(tcx, parent)?.as_str(), args) {
                ("close", [])
                    if file
                        && parent_expr(tcx, call_id)
                            .is_some_and(|expr| error_test_zero(expr, call_id)) =>
                {
                    if Some(&id) != uses.last() {
                        return None;
                    }
                    edits.nix_fs = true;
                    let file = if mode.1 == Mutability::Mut {
                        format!("{name}.take()")
                    } else {
                        name.to_string()
                    };
                    edits.replacements.push((call_id, expr!(
                        "{file}.map_or(-1, |___file| ::nix::unistd::close(___file).map_or(-1, |_| 0))"
                    )));
                    continue;
                }
                ("close", []) => {
                    let hir::Node::Stmt(stmt) = tcx.parent_hir_node(call_id) else { return None };
                    if !matches!(stmt.kind, hir::StmtKind::Semi(_)) {
                        return None;
                    }
                    let close = if mode.1 == Mutability::Mut {
                        expr!("drop({name}.take())")
                    } else {
                        expr!("drop({name})")
                    };
                    edits.replacements.push((call_id, close));
                    continue;
                }
                ("read", [buf, len]) if file => {
                    let buf = self.c_byte_slice_mut(buf)?;
                    let len = pprust::expr_to_string(len);
                    let ty = tcx.typeck(call_id.owner).expr_ty(parent);
                    edits.replacements.push((
                        call_id,
                        expr!(
                            "{name}.as_ref().map_or(-1, |mut ___file| {{
                            let ___len = ({len}) as usize;
                            ::std::io::Read::read(&mut ___file, &mut ({buf})[..___len])
                                .map_or(-1, |n| n as {ty})
                        }})"
                        ),
                    ));
                    continue;
                }
                (op, args) if file => {
                    let replacement = self.file_operation(&socket, op, args)?;
                    edits.nix_fs = true;
                    edits.replacements.push((call_id, replacement));
                    continue;
                }
                ("accept", [addr, len]) => {
                    self.discard_output(addr, edits)?;
                    self.discard_output(len, edits)?;
                    self.descriptor_uses(parent, calls, edits)?;
                    edits.replacements.push((
                        call_id,
                        expr!("{socket}.accept_raw().ok().map(|(stream, _)| stream)"),
                    ));
                    continue;
                }
                ("setsockopt", [level, opt, val, len]) => {
                    self.socket_option(level, opt, val, len)?
                }
                ("bind", [addr, len]) => match self.socket_addresses.get(&call_id) {
                    Some(address) => format!("bind(&{address})"),
                    None => self.bind_address(addr, len)?,
                },
                ("connect", [_, _]) => {
                    format!("connect(&{})", self.socket_addresses.get(&call_id)?)
                }
                ("getsockname", [addr, len]) => {
                    let (record, ty) = self.ipv4_record(addr, true)?;
                    let name = tcx.hir_name(record);
                    let ExprKind::AddrOf(_, _, loc) = &unwrap_cast_and_paren(len).kind else {
                        return None;
                    };
                    let id = local_id(self.ast_to_hir.get_expr(unwrap_paren(loc).id, tcx)?)?;
                    let hir::Node::LetStmt(stmt) = tcx.parent_hir_node(id) else { return None };
                    let mut init = stmt.init?;
                    while let hir::ExprKind::Cast(inner, _) = init.kind {
                        init = inner;
                    }
                    let hir::ExprKind::Call(f, []) = init.kind else { return None };
                    let typeck = tcx.typeck(id.owner);
                    let TyKind::FnDef(def, substs) = typeck.expr_ty(f).kind() else { return None };
                    if !tcx.is_diagnostic_item(rustc_span::sym::mem_size_of, *def)
                        || substs.type_at(0) != ty
                        || self.uses.locals.get(&id)?.len() != 1
                    {
                        return None;
                    }
                    edits.replacements.push((
                        call_id,
                        expr!(
                            "match {socket}.local_addr().ok().and_then(|a| a.as_socket_ipv4()) {{
                            Some(___local) => {{
                                {name}.sin_port = ___local.port().to_be();
                                {name}.sin_addr.s_addr = u32::from_ne_bytes(___local.ip().octets());
                                0
                            }}
                            None => -1,
                        }}"
                        ),
                    ));
                    continue;
                }
                ("listen", [backlog]) => format!("listen({})", pprust::expr_to_string(backlog)),
                ("send", [buf, len, flags]) => {
                    let buf = self.c_byte_slice(buf)?;
                    let len = pprust::expr_to_string(len);
                    let flags = pprust::expr_to_string(flags);
                    format!("send_with_flags(&({buf})[..{len}], {flags})")
                }
                _ => return None,
            };
            let check = parent_expr(tcx, call_id)?;
            let failed = if self.socket_addresses.contains_key(&call_id)
                && error_test_zero(check, call_id)
            {
                matches!(check.kind, hir::ExprKind::Binary(op, ..) if op.node == hir::BinOpKind::Ne)
            } else {
                error_test(check, call_id)?
            };
            let test = if failed { "is_err" } else { "is_ok" };
            edits
                .replacements
                .push((check.hir_id, expr!("{socket}.{operation}.{test}()")));
        }
        Some(())
    }

    pub(super) fn file_operation(&self, file: &str, op: &str, args: &[P<Expr>]) -> Option<Expr> {
        match (op, args) {
            ("fstat", [dst]) => self
                .metadata()
                .output(dst, &format!("{file}.metadata()"), |_| true),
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

    // A worker can own an accepted stream. Other helpers borrow a file
    // or stream through their first argument. Check every call site.
    fn stream_call(
        &mut self,
        call: &hir::Expr<'_>,
        owned: bool,
        calls: &FxHashMap<HirId, &[P<Expr>]>,
        edits: &mut DescriptorEdits,
    ) -> Option<()> {
        let tcx = self.tcx;
        let hir::ExprKind::Call(func, _) = call.kind else { return None };
        let hir::ExprKind::Path(hir::QPath::Resolved(_, path)) = func.kind else { return None };
        let Res::Def(DefKind::Fn, def) = path.res else { return None };
        let did = def.as_local()?;
        if tcx.is_foreign_item(def) {
            return None;
        }
        edits.stream_calls.insert(call.hir_id);
        if let Some(prev) = edits.stream_params.insert(did, owned) {
            return (prev == owned).then_some(());
        }
        let param = tcx.hir_body_owned_by(did).params.first()?;
        let hir::PatKind::Binding(_, binding, name, _) = param.pat.kind else { return None };
        if tcx.typeck(did).node_type(binding) != tcx.types.i32 {
            return None;
        }
        let uses = self.uses.locals.get(&binding)?.clone();
        let mut closed = false;
        for &id in &uses {
            let parent = parent_expr(tcx, id)?;
            let hir::ExprKind::Call(_, [arg, ..]) = parent.kind else { return None };
            if arg.hir_id != id {
                return None;
            }
            let Some(operation) = foreign_name(tcx, parent) else {
                self.stream_call(parent, false, calls, edits)?;
                if owned {
                    edits.replacements.push((id, expr!("&{name}")));
                }
                continue;
            };
            let replacement = match operation.as_str() {
                op if edits.file => {
                    let [_, args @ ..] = *calls.get(&parent.hir_id)? else { return None };
                    edits.nix_fs = true;
                    self.file_operation(&name.to_string(), op, args)?
                }
                "close" if owned && Some(&id) == uses.last() => {
                    let hir::Node::Stmt(stmt) = tcx.parent_hir_node(parent.hir_id) else {
                        return None;
                    };
                    if !matches!(stmt.kind, hir::StmtKind::Semi(_)) {
                        return None;
                    }
                    closed = true;
                    expr!("drop({name})")
                }
                "send" | "recv" => {
                    let stream = if owned {
                        format!("&{name}")
                    } else {
                        name.to_string()
                    };
                    self.stream_io(
                        parent.hir_id,
                        &stream,
                        operation.as_str(),
                        calls.get(&parent.hir_id)?,
                    )?
                }
                _ => return None,
            };
            edits.replacements.push((parent.hir_id, replacement));
        }
        (!owned || closed).then_some(())
    }

    // On an early return RAII closes a socket that C left open. With unread
    // input this can reset the connection before pending writes reach the peer.
    pub(super) fn early_stream_return(&self, expr: &Expr) -> Option<Expr> {
        let tcx = self.tcx;
        let ret = self.ast_to_hir.get_expr(expr.id, tcx)?;
        let owner = tcx.hir_enclosing_body_owner(ret.hir_id);
        if self.stream_params.get(&owner) != Some(&true) {
            return None;
        }
        let param = tcx.hir_body_owned_by(owner).params.first()?;
        let hir::PatKind::Binding(_, id, name, _) = param.pat.kind else { return None };
        let close = tcx.hir_expect_expr(*self.uses.locals.get(&id)?.last()?);
        (ret.span.lo() < close.span.lo())
            .then(|| expr!("{{ let _ = {name}.shutdown(::std::net::Shutdown::Write); return; }}"))
    }

    pub(super) fn stream_io(
        &mut self,
        call: HirId,
        stream: &str,
        op: &str,
        args: &[P<Expr>],
    ) -> Option<Expr> {
        let [_, buf, len, flags] = args else { return None };
        let flags = self
            .ast_to_hir
            .get_expr(unwrap_cast_and_paren(flags).id, self.tcx)?;
        let peek = match flags.kind {
            hir::ExprKind::Lit(lit) if matches!(lit.node, LitKind::Int(n, _) if n.0 == 0) => false,
            hir::ExprKind::Path(hir::QPath::Resolved(_, path))
                if op == "recv"
                    && matches!(path.res, Res::Def(DefKind::Const, def) if self.tcx.item_name(def).as_str() == "MSG_PEEK") =>
            {
                true
            }
            _ => return None,
        };
        let bytes = self.io_bytes(buf, op == "recv").or_else(|| {
            if op == "send" {
                self.record_suffix(buf)
            } else {
                None
            }
        })?;
        let len = if let ExprKind::Call(_, args) = &unwrap_paren(len).kind
            && let [s] = args.as_slice()
            && let Some(call) = self.ast_to_hir.get_expr(unwrap_paren(len).id, self.tcx)
            && foreign_name(self.tcx, call).is_some_and(|n| n.as_str() == "strlen")
        {
            format!(
                "::std::ffi::CStr::from_bytes_until_nul({}).unwrap().count_bytes()",
                self.c_byte_slice(s)?
            )
        } else {
            pprust::expr_to_string(len)
        };
        let io = if op == "send" {
            format!("::std::io::Write::write(&mut &*({stream}), &({bytes})[..{len}])")
        } else if peek {
            format!("({stream}).peek(&mut ({bytes})[..{len}])")
        } else {
            format!("::std::io::Read::read(&mut &*({stream}), &mut ({bytes})[..{len}])")
        };
        if let hir::Node::Stmt(stmt) = self.tcx.parent_hir_node(call)
            && matches!(stmt.kind, hir::StmtKind::Semi(_))
        {
            Some(expr!("{{ let _ = {io}; }}"))
        } else {
            let ty = self.tcx.typeck(call.owner).node_type(call);
            Some(expr!("{io}.map_or(-1{ty}, |n| n as {ty})"))
        }
    }

    // C sends a partially written record again starting at a byte offset.
    fn record_suffix(&mut self, buf: &Expr) -> Option<String> {
        let ExprKind::MethodCall(method) = &unwrap_cast_and_paren(buf).kind else { return None };
        let [offset] = method.args.as_slice() else { return None };
        if !matches!(method.seg.ident.as_str(), "offset" | "add") {
            return None;
        }
        let base = unwrap_cast_and_paren(&method.receiver);
        let receiver = self
            .ast_to_hir
            .get_expr(unwrap_paren(&method.receiver).id, self.tcx)?;
        let source = self.ast_to_hir.get_expr(base.id, self.tcx)?;
        let typeck = self.tcx.typeck(source.hir_id.owner);
        let TyKind::RawPtr(byte, _) = typeck.expr_ty(receiver).kind() else { return None };
        let TyKind::Ref(_, record, _) = typeck.expr_ty(source).kind() else { return None };
        if (*byte != self.tcx.types.i8 && *byte != self.tcx.types.u8)
            || !matches!(record.kind(), TyKind::Adt(adt, _) if adt.is_struct())
            || !self.bytemuck_derives.require_type(
                self.tcx,
                &mut self.bytemuck_classifier,
                *record,
                utils::bytemuck::BytemuckRequirement::Pod,
            )
        {
            return None;
        }
        self.bytemuck = true;
        Some(format!(
            "&bytemuck::bytes_of({})[({}) as usize..]",
            pprust::expr_to_string(base),
            pprust::expr_to_string(offset)
        ))
    }

    fn discard_output(&self, arg: &Expr, edits: &mut DescriptorEdits) -> Option<()> {
        let tcx = self.tcx;
        let expr = self
            .ast_to_hir
            .get_expr(unwrap_cast_and_paren(arg).id, tcx)?;
        if let hir::ExprKind::Call(f, []) = expr.kind
            && let TyKind::FnDef(def, _) = tcx.typeck(f.hir_id.owner).expr_ty(f).kind()
            && !def.is_local()
            && tcx.item_name(*def).as_str() == "null_mut"
        {
            return Some(());
        }
        let hir::ExprKind::AddrOf(_, _, dst) = expr.kind else { return None };
        for &id in self.uses.locals.get(&local_id(dst)?)? {
            if id == dst.hir_id {
                continue;
            }
            let parent = parent_expr(tcx, id)?;
            let hir::ExprKind::Assign(lhs, mut rhs, _) = parent.kind else { return None };
            if lhs.hir_id != id {
                return None;
            }
            // The peer buffer's length is often reset before each accept.
            // Remove only stores with no effect beyond that reset.
            while let hir::ExprKind::Cast(inner, _) = rhs.kind {
                rhs = inner;
            }
            if matches!(rhs.kind, hir::ExprKind::Lit(_))
                || matches!(rhs.kind, hir::ExprKind::Call(f, [])
                    if matches!(tcx.typeck(f.hir_id.owner).expr_ty(f).kind(),
                        TyKind::FnDef(def, _) if tcx.is_diagnostic_item(rustc_span::sym::mem_size_of, *def)))
            {
                edits.unused_stores.push(parent.hir_id);
            }
        }
        Some(())
    }

    fn ipv4_record(&self, addr: &Expr, write: bool) -> Option<(HirId, rustc_middle::ty::Ty<'tcx>)> {
        let ExprKind::AddrOf(_, mutability, loc) = &unwrap_cast_and_paren(addr).kind else {
            return None;
        };
        if write && !mutability.is_mut() {
            return None;
        }
        let id = local_id(self.ast_to_hir.get_expr(unwrap_paren(loc).id, self.tcx)?)?;
        let ty = self.tcx.typeck(id.owner).node_type(id);
        let TyKind::Adt(adt, _) = ty.kind() else { return None };
        (self.tcx.item_name(adt.did()).as_str() == "sockaddr_in").then_some((id, ty))
    }

    fn bind_address(&self, addr: &Expr, len: &Expr) -> Option<String> {
        if let Some((id, ty)) = self.ipv4_record(addr, false) {
            if !utils::ir::bytes::size_matches_type(
                &self.ast_to_hir,
                self.tcx,
                len,
                ty,
                id.owner.def_id,
            ) {
                return None;
            }
            let name = self.tcx.hir_name(id);
            return Some(format!(
                "bind(&::std::net::SocketAddrV4::new(
                ::std::net::Ipv4Addr::from({name}.sin_addr.s_addr.to_ne_bytes()),
                u16::from_be({name}.sin_port)).into())"
            ));
        }
        let method = |arg: &Expr, name: &str| {
            let expr = self
                .ast_to_hir
                .get_expr(unwrap_cast_and_paren(arg).id, self.tcx)?;
            let hir::ExprKind::MethodCall(seg, recv, [], _) = expr.kind else { return None };
            (seg.ident.as_str() == name).then_some(local_id(recv)?)
        };
        let id = method(addr, "as_ptr")?;
        if method(len, "len")? != id {
            return None;
        }
        let ty = self.tcx.typeck(id.owner).node_type(id);
        let TyKind::Adt(adt, _) = ty.kind() else { return None };
        if self.tcx.crate_name(adt.did().krate).as_str() != "socket2"
            || self.tcx.item_name(adt.did()).as_str() != "SockAddr"
        {
            return None;
        }
        Some(format!("bind(&{})", self.tcx.hir_name(id)))
    }

    fn socket_option(&self, level: &Expr, opt: &Expr, val: &Expr, len: &Expr) -> Option<String> {
        let ExprKind::AddrOf(_, _, value) = &unwrap_cast_and_paren(val).kind else { return None };
        let arg = self.ast_to_hir.get_expr(value.id, self.tcx)?;
        let ty = self.tcx.typeck(arg.hir_id.owner).expr_ty(arg);
        if ty != self.tcx.types.i32
            || !utils::ir::bytes::size_matches_type(
                &self.ast_to_hir,
                self.tcx,
                len,
                ty,
                arg.hir_id.owner.def_id,
            )
        {
            return None;
        }
        let constant = |expr: &Expr| {
            let e = self
                .ast_to_hir
                .get_expr(unwrap_cast_and_paren(expr).id, self.tcx)?;
            let hir::ExprKind::Path(hir::QPath::Resolved(_, path)) = e.kind else { return None };
            let Res::Def(DefKind::Const, def) = path.res else { return None };
            Some(self.tcx.item_name(def))
        };
        let value = pprust::expr_to_string(value);
        Some(match (constant(level)?.as_str(), constant(opt)?.as_str()) {
            ("SOL_SOCKET", "SO_REUSEADDR") => format!("set_reuse_address(({value}) != 0)"),
            ("SOL_SOCKET", "SO_BUSY_POLL") => format!("set_busy_poll(({value}) as u32)"),
            ("IPPROTO_TCP", "TCP_NODELAY") => format!("set_tcp_nodelay(({value}) != 0)"),
            _ => return None,
        })
    }
}

fn negative_one(e: &hir::Expr<'_>) -> bool {
    matches!(e.kind, hir::ExprKind::Unary(hir::UnOp::Neg, operand)
        if matches!(operand.kind, hir::ExprKind::Lit(lit) if matches!(lit.node, LitKind::Int(n, _) if n.0 == 1)))
}

fn error_test_zero(e: &hir::Expr<'_>, value: HirId) -> bool {
    matches!(e.kind, hir::ExprKind::Binary(op, lhs, rhs)
        if lhs.hir_id == value && matches!(op.node, hir::BinOpKind::Eq | hir::BinOpKind::Ne)
        && matches!(rhs.kind, hir::ExprKind::Lit(lit) if matches!(lit.node, LitKind::Int(n, _) if n.0 == 0)))
}

fn error_test(e: &hir::Expr<'_>, value: HirId) -> Option<bool> {
    let hir::ExprKind::Binary(op, lhs, rhs) = e.kind else { return None };
    if rhs.hir_id == value
        && matches!(op.node, hir::BinOpKind::Le)
        && matches!(lhs.kind, hir::ExprKind::Lit(lit) if matches!(lit.node, LitKind::Int(n, _) if n.0 == 0))
    {
        return Some(false);
    }
    if lhs.hir_id != value {
        return None;
    }
    if matches!(op.node, hir::BinOpKind::Lt)
        && matches!(rhs.kind, hir::ExprKind::Lit(lit) if matches!(lit.node, LitKind::Int(n, _) if n.0 == 0))
    {
        return Some(true);
    }
    if !negative_one(rhs) {
        return None;
    }
    match op.node {
        hir::BinOpKind::Eq => Some(true),
        hir::BinOpKind::Ne => Some(false),
        _ => None,
    }
}

// Follow a changed signature only across direct calls. A second return
// path or a function-pointer use must keep the descriptor ABI intact.
fn direct_calls(tcx: TyCtxt<'_>, did: LocalDefId, ret: Option<HirId>) -> Option<Vec<HirId>> {
    if let Some(ret) = ret
        && let hir::ExprKind::Block(block, _) = tcx.hir_body_owned_by(did).value.kind
        && let Some(tail) = block.expr
        && tail.hir_id != ret
    {
        return None;
    }
    struct Find {
        did: LocalDefId,
        ret: Option<HirId>,
        paths: Vec<HirId>,
        other_return: bool,
    }
    impl<'tcx> hir::intravisit::Visitor<'tcx> for Find {
        fn visit_expr(&mut self, expr: &'tcx hir::Expr<'tcx>) {
            if let hir::ExprKind::Path(hir::QPath::Resolved(_, path)) = expr.kind
                && path.res == Res::Def(DefKind::Fn, self.did.to_def_id())
            {
                self.paths.push(expr.hir_id);
            }
            if self.ret.is_some()
                && self.did == expr.hir_id.owner.def_id
                && Some(expr.hir_id) != self.ret
                && matches!(expr.kind, hir::ExprKind::Ret(_))
            {
                self.other_return = true;
            }
            hir::intravisit::walk_expr(self, expr);
        }
    }
    let mut find = Find {
        did,
        ret,
        paths: vec![],
        other_return: false,
    };
    for owner in tcx.hir_body_owners() {
        hir::intravisit::Visitor::visit_body(&mut find, tcx.hir_body_owned_by(owner));
    }
    if find.other_return || find.paths.is_empty() {
        return None;
    }
    find.paths
        .into_iter()
        .map(|id| {
            let call = parent_expr(tcx, id)?;
            let hir::ExprKind::Call(func, _) = call.kind else { return None };
            (func.hir_id == id).then_some(call.hir_id)
        })
        .collect()
}
