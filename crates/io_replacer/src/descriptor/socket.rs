use utils::ast::unwrap_cast_and_paren;

use super::*;

#[derive(Default)]
struct SocketEdits {
    bindings: Vec<HirId>,
    returns: FxHashSet<LocalDefId>,
    global_streams: FxHashSet<LocalDefId>,
    global_accesses: FxHashMap<HirId, GlobalAccess>,
    stream_params: FxHashMap<LocalDefId, bool>,
    stream_calls: FxHashSet<HirId>,
    unused_stores: Vec<HirId>,
    replacements: Vec<(HirId, Expr)>,
}

pub(super) enum GlobalAccess {
    Store,
    Test(bool),
    Borrow,
    Close,
}

impl GlobalAccess {
    pub(super) fn rewrite(&self, e: &mut Expr) {
        *e = match (self, &mut e.kind) {
            (Self::Store, ExprKind::Assign(dst, src, _)) => expr!(
                "{}.set(({}).map(::std::net::TcpStream::from))",
                pprust::expr_to_string(dst),
                pprust::expr_to_string(src)
            ),
            (Self::Test(failed), ExprKind::Binary(_, socket, _)) => {
                // Native exit callbacks may run after thread-local destructors.
                let negate = if *failed { "!" } else { "" };
                expr!(
                    "{negate}{}.try_with(|stream| stream.try_borrow().is_ok_and(|s| s.is_some())).unwrap_or(false)",
                    pprust::expr_to_string(socket)
                )
            }
            (Self::Borrow, ExprKind::Call(_, args)) => {
                let socket = pprust::expr_to_string(&args[0]);
                args[0] = P(expr!("___stream.as_ref().unwrap()"));
                expr!(
                    "{socket}.with_borrow(|___stream| {})",
                    pprust::expr_to_string(e)
                )
            }
            (Self::Close, ExprKind::Call(_, args)) => {
                // An exit handler can interrupt a blocking read. Process exit
                // closes the stream if it is still borrowed by that operation.
                expr!(
                    "{{ let _ = {}.try_with(|stream| {{
                        if let Ok(mut stream) = stream.try_borrow_mut() {{ drop(stream.take()); }}
                    }}); }}",
                    pprust::expr_to_string(&args[0])
                )
            }
            _ => unreachable!(),
        }
    }
}

// A one-argument local wrapper can discard close's result on behalf of
// both the failed connection attempt and the owner of the live stream.
fn discarded_close(tcx: TyCtxt<'_>, call: &hir::Expr<'_>) -> bool {
    let hir::ExprKind::Call(callee, [_]) = call.kind else { return false };
    if !matches!(tcx.parent_hir_node(call.hir_id), hir::Node::Stmt(stmt) if matches!(stmt.kind, hir::StmtKind::Semi(_)))
    {
        return false;
    }
    let is_close = |e| foreign_name(tcx, e).is_some_and(|s| s.as_str() == "close");
    if is_close(call) {
        return true;
    }
    let hir::ExprKind::Path(hir::QPath::Resolved(_, path)) = callee.kind else { return false };
    let Res::Def(DefKind::Fn, def) = path.res else { return false };
    let Some(id) = def.as_local().filter(|_| !tcx.is_foreign_item(def)) else { return false };
    let body = tcx.hir_body_owned_by(id);
    let [param] = body.params else { return false };
    let hir::ExprKind::Block(block, _) = body.value.kind else { return false };
    let [stmt] = block.stmts else { return false };
    let hir::StmtKind::Semi(e) = stmt.kind else { return false };
    block.expr.is_none()
        && is_close(e)
        && matches!(e.kind, hir::ExprKind::Call(_, [arg]) if local_id(arg) == Some(param.pat.hir_id))
}

impl<'tcx> TransformVisitor<'tcx> {
    // A listener and the clients accepted from it must change together.
    pub(super) fn collect_sockets(&mut self, calls: &FxHashMap<HirId, &[P<Expr>]>) {
        // The address representation has to be known before deciding
        // whether all operations on a socket can be translated together.
        for (&id, &args) in calls {
            let hir::Node::Expr(call) = self.tcx.hir_node(id) else { continue };
            if foreign_name(self.tcx, call).is_some_and(|s| s.as_str() == "getaddrinfo") {
                let bytemuck = self.bytemuck;
                if self.collect_address_list(call, args).is_none() {
                    self.bytemuck = bytemuck;
                }
            }
        }
        for (&id, args) in calls {
            let hir::Node::Expr(call) = self.tcx.hir_node(id) else { continue };
            if args.len() != 3
                || foreign_name(self.tcx, call).is_none_or(|name| name.as_str() != "socket")
            {
                continue;
            }
            let bytemuck = self.bytemuck;
            let mut edits = SocketEdits::default();
            if self.socket_uses(call, calls, &mut edits).is_none()
                || !edits.stream_params.keys().all(|&did| {
                    direct_calls(self.tcx, did, None).is_some_and(|sites| {
                        sites.iter().all(|site| edits.stream_calls.contains(site))
                    })
                })
            {
                self.bytemuck = bytemuck;
                continue;
            }
            self.sockets.extend(edits.bindings);
            self.global_streams.extend(edits.global_streams);
            self.global_accesses.extend(edits.global_accesses);
            self.stream_params.extend(edits.stream_params);
            self.socket_returns.extend(edits.returns);
            self.unused_socket_stores.extend(edits.unused_stores);
            self.replacements.extend(edits.replacements);
            self.socket_constructors.insert(call.hir_id);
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

    fn socket_uses(
        &mut self,
        source: &hir::Expr<'_>,
        calls: &FxHashMap<HirId, &[P<Expr>]>,
        edits: &mut SocketEdits,
    ) -> Option<()> {
        let tcx = self.tcx;
        let (binding, assigned) = match tcx.parent_hir_node(source.hir_id) {
            hir::Node::LetStmt(stmt) => (stmt.pat.hir_id, None),
            hir::Node::Expr(expr) => {
                let hir::ExprKind::Assign(dst, _, _) = expr.kind else { return None };
                (local_id(dst)?, Some(dst.hir_id))
            }
            _ => return None,
        };
        let ty = tcx.typeck(binding.owner).node_type(binding);
        if edits.bindings.contains(&binding) || ty != tcx.types.i32 {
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
            let parent = parent_expr(tcx, id)?;
            if let hir::ExprKind::Ret(Some(value)) = parent.kind
                && value.hir_id == id
            {
                let did = id.owner.def_id;
                if !edits.returns.insert(did) {
                    return None;
                }
                for call in direct_calls(tcx, did, Some(parent.hir_id))? {
                    if let Some(store) = parent_expr(tcx, call)
                        && let hir::ExprKind::Assign(dst, _, _) = store.kind
                        && let hir::ExprKind::Path(hir::QPath::Resolved(_, path)) = dst.kind
                        && matches!(path.res, Res::Def(DefKind::Static { .. }, _))
                    {
                        if !uses.iter().any(|&u| {
                            parent_expr(tcx, u)
                                .and_then(|e| foreign_name(tcx, e))
                                .is_some_and(|s| s.as_str() == "connect")
                        }) {
                            return None;
                        }
                        self.global_stream(dst.hir_id, path.res, calls, edits)?;
                    } else {
                        self.socket_uses(tcx.hir_expect_expr(call), calls, edits)?;
                    }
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
            if discarded_close(tcx, parent) {
                let close = if mode.1 == Mutability::Mut {
                    expr!("drop({name}.take())")
                } else {
                    expr!("drop({name})")
                };
                edits.replacements.push((call_id, close));
                continue;
            }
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
            let operation = match (foreign_name(tcx, parent)?.as_str(), args) {
                ("accept", [addr, len]) => {
                    self.discard_output(self.socket_address(addr), edits)?;
                    self.discard_output(len, edits)?;
                    self.socket_uses(parent, calls, edits)?;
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
                    let address = self.socket_addresses.get(&call_id)?;
                    if let Some(e) = parent_expr(tcx, call_id)
                        && matches!(e.kind, hir::ExprKind::Assign(_, rhs, _) if rhs.hir_id == call_id)
                    {
                        edits.replacements.push((
                            call_id,
                            expr!("{socket}.connect(&{address}).map_or(-1, |()| 0)"),
                        ));
                        continue;
                    }
                    format!("connect(&{address})")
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

    // Require one store and account for every read of the global before
    // changing either the owner or any of the helpers that borrow it.
    fn global_stream(
        &mut self,
        dst: HirId,
        target: Res,
        calls: &FxHashMap<HirId, &[P<Expr>]>,
        edits: &mut SocketEdits,
    ) -> Option<()> {
        let tcx = self.tcx;
        let id = target.def_id().as_local()?;
        if tcx.is_foreign_item(id.to_def_id())
            || tcx.type_of(id).instantiate_identity() != tcx.types.i32
        {
            return None;
        }
        let init = tcx.hir_body_owned_by(id).value;
        if !negative_one(init)
            && !matches!(init.kind, hir::ExprKind::Lit(lit) if matches!(lit.node, LitKind::Int(n, _) if n.0 == 0))
        {
            return None;
        }
        for usage in utils::ir::path_uses(tcx, target) {
            let parent = parent_expr(tcx, usage)?;
            let access = if usage == dst {
                GlobalAccess::Store
            } else if let Some(failed) = error_test(parent, usage)
                && matches!(parent.kind, hir::ExprKind::Binary(_, lhs, _) if lhs.hir_id == usage)
            {
                GlobalAccess::Test(failed)
            } else if matches!(parent.kind, hir::ExprKind::Call(_, [arg, ..]) if arg.hir_id == usage)
            {
                if discarded_close(tcx, parent) {
                    GlobalAccess::Close
                } else {
                    self.stream_call(parent, false, calls, edits)?;
                    GlobalAccess::Borrow
                }
            } else {
                return None;
            };
            edits.global_accesses.insert(parent.hir_id, access);
        }
        edits.global_streams.insert(id);
        Some(())
    }

    // A worker can own an accepted stream. Helpers borrow the stream.
    fn stream_call(
        &mut self,
        call: &hir::Expr<'_>,
        owned: bool,
        calls: &FxHashMap<HirId, &[P<Expr>]>,
        edits: &mut SocketEdits,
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

    fn discard_output(&self, arg: &Expr, edits: &mut SocketEdits) -> Option<()> {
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

    // With GNU extensions, glibc accepts a transparent union constructed
    // from the address pointer at the call site.
    fn socket_address<'a>(&self, addr: &'a Expr) -> &'a Expr {
        let addr = unwrap_paren(addr);
        if let ExprKind::Struct(record) = &addr.kind
            && let [field] = record.fields.as_slice()
            && let Some(e) = self.ast_to_hir.get_expr(addr.id, self.tcx)
            && let TyKind::Adt(adt, _) = self.tcx.typeck(e.hir_id.owner).expr_ty(e).kind()
            && adt.is_union()
            && let Some(value) = self
                .ast_to_hir
                .get_expr(unwrap_paren(&field.expr).id, self.tcx)
            && self.tcx.typeck(e.hir_id.owner).expr_ty(value).is_raw_ptr()
        {
            return &field.expr;
        }
        addr
    }

    fn ipv4_record(&self, addr: &Expr, write: bool) -> Option<(HirId, rustc_middle::ty::Ty<'tcx>)> {
        let addr = self.socket_address(addr);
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
