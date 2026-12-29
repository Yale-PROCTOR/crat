//! Model one forward traversal of a getaddrinfo result. The iterator owns
//! the list, while the current entry is a value independent of its lifetime.
use rustc_hir::ExprKind as E;

use super::*;

fn peel<'a>(mut e: &'a hir::Expr<'a>) -> &'a hir::Expr<'a> {
    while let E::Cast(inner, _) = e.kind {
        e = inner;
    }
    e
}

// Only let the cursor start once per lookup, outside any nested retry loop.
fn statement_block(tcx: TyCtxt<'_>, id: HirId) -> Option<HirId> {
    for (id, node) in tcx.hir_parent_iter(id) {
        match node {
            hir::Node::LetStmt(_) | hir::Node::Stmt(_) => {}
            hir::Node::Expr(e) if matches!(e.kind, E::Assign(..)) => {}
            hir::Node::Block(_) => return Some(id),
            _ => break,
        }
    }
    None
}

fn entry_field(e: &hir::Expr<'_>, cursor: HirId, field: &str) -> bool {
    matches!(peel(e).kind, E::Field(base, ident) if ident.as_str() == field
        && matches!(base.kind, E::Unary(hir::UnOp::Deref, p) if local_id(p) == Some(cursor)))
}

// The pointer pass can turn an ai_next load into a conversion from
// Option<&mut addrinfo>. Only absorb the null fallback and identity cast.
fn is_next(tcx: TyCtxt<'_>, e: &hir::Expr<'_>, cursor: HirId) -> bool {
    let mut next = peel(e);
    if let E::MethodCall(map, recv, [fallback, convert], _) = next.kind {
        if map.ident.as_str() != "map_or" || !utils::hir::is_null_pointer(tcx, peel(fallback)) {
            return false;
        }
        let E::Closure(closure) = convert.kind else { return false };
        let body = tcx.hir_body(closure.body);
        let [param] = body.params else { return false };
        if local_id(peel(body.value)) != Some(param.pat.hir_id) {
            return false;
        }
        let E::MethodCall(method, field, [], _) = recv.kind else { return false };
        if !matches!(method.ident.as_str(), "as_deref_mut" | "as_deref") {
            return false;
        }
        next = field;
    }
    entry_field(next, cursor, "ai_next")
}

fn resolver_hints(tcx: TyCtxt<'_>, list: HirId, hints: &hir::Expr<'_>) -> Option<String> {
    let ty = tcx.typeck(list.owner).node_type(list);
    let TyKind::RawPtr(record, _) = ty.kind() else { return None };
    let TyKind::Adt(adt, fields) = record.kind() else { return None };
    if !adt.is_struct() || tcx.item_name(adt.did()).as_str() != "addrinfo" {
        return None;
    }
    // dns-lookup passes a zeroed record for None. A null hints pointer
    // can select different defaults (notably AI_ADDRCONFIG on glibc).
    let E::AddrOf(_, _, obj) = peel(hints).kind else { return None };
    let name = tcx.hir_name(local_id(obj)?);
    if !matches!(tcx.typeck(list.owner).expr_ty(obj).kind(), TyKind::Adt(h, _) if h == adt) {
        return None;
    }
    for key in ["ai_family", "ai_socktype", "ai_protocol", "ai_flags"] {
        let f = adt.all_fields().find(|f| f.name.as_str() == key)?;
        if f.ty(tcx, fields) != tcx.types.i32
            || !f.vis.is_accessible_from(list.owner.to_def_id(), tcx)
        {
            return None;
        }
    }
    Some(format!(
        "Some(::dns_lookup::AddrInfoHints {{
            address: {name}.ai_family, socktype: {name}.ai_socktype,
            protocol: {name}.ai_protocol, flags: {name}.ai_flags
        }})"
    ))
}

impl<'tcx> TransformVisitor<'tcx> {
    fn resolver_string(&mut self, arg: &Expr) -> Option<String> {
        if self.ast_to_hir.is_null(arg, self.tcx) {
            return Some("None".into());
        }
        // The pointer pass maps an empty slice back to null for the
        // native call. from_bytes_until_nul already rejects an empty slice.
        let arg = if let ExprKind::If(cond, yes, Some(no)) = &unwrap_paren(arg).kind
            && let ExprKind::MethodCall(test) = &cond.kind
            && test.seg.ident.as_str() == "is_empty"
            && test.args.is_empty()
            && let [yes] = yes.stmts.as_slice()
            && let StmtKind::Expr(null) = &yes.kind
            && self.ast_to_hir.is_null(null, self.tcx)
            && let ExprKind::Block(no, None) = &no.kind
            && let [no] = no.stmts.as_slice()
            && let StmtKind::Expr(ptr) = &no.kind
            && let Some((array, _)) = utils::ir::array_of_as_ptr(ptr, &self.ast_to_hir, self.tcx)
        {
            let binding =
                |e: &Expr| local_id(self.ast_to_hir.get_expr(unwrap_paren(e).id, self.tcx)?);
            if binding(&test.receiver)? != binding(array)? {
                return None;
            }
            ptr
        } else {
            arg
        };
        let bytes = self.c_byte_slice(arg)?;
        Some(format!(
            "::std::ffi::CStr::from_bytes_until_nul({bytes}).ok().map(|s| s.to_string_lossy()).as_deref()"
        ))
    }

    pub(super) fn collect_address_list(
        &mut self,
        call: &'tcx hir::Expr<'tcx>,
        args: &[P<Expr>],
    ) -> Option<()> {
        let tcx = self.tcx;
        let [host, service, _, _] = args else { return None };
        let E::Call(_, [_, _, hints, output]) = call.kind else { return None };
        let E::AddrOf(_, Mutability::Mut, head) = peel(output).kind else { return None };
        let list = local_id(head)?;
        let hints = resolver_hints(tcx, list, hints)?;
        let owner = tcx.hir_name(list);
        let mut edits = Vec::new();
        let mut addresses = Vec::new();
        let mut start = None;
        let block = statement_block(tcx, call.hir_id)?;
        for &id in self.uses.locals.get(&list)? {
            if id == head.hir_id {
                continue;
            }
            let target = match tcx.parent_hir_node(id) {
                hir::Node::Expr(e)
                    if foreign_name(tcx, e).is_some_and(|n| n.as_str() == "freeaddrinfo")
                        && matches!(e.kind, E::Call(_, [_])) =>
                {
                    edits.push((e.hir_id, expr!("drop({owner}.take())")));
                    continue;
                }
                hir::Node::Expr(hir::Expr {
                    kind: E::Assign(lhs, rhs, _),
                    ..
                }) if rhs.hir_id == id => local_id(lhs)?,
                hir::Node::LetStmt(stmt) => {
                    let hir::PatKind::Binding(_, binding, _, None) = stmt.pat.kind else {
                        return None;
                    };
                    binding
                }
                _ => return None,
            };
            if start.replace((id, target)).is_some()
                || statement_block(tcx, id)? != block
                || tcx.hir_expect_expr(id).span.lo() < call.span.hi()
            {
                return None;
            }
        }

        let (seed, cursor) = start?;
        let current = tcx.hir_name(cursor);
        if current == owner
            || !matches!(
                tcx.typeck(cursor.owner).node_type(cursor).kind(),
                TyKind::RawPtr(..)
            )
        {
            return None;
        }
        for binding in [list, cursor] {
            let hir::Node::LetStmt(stmt) = tcx.parent_hir_node(binding) else { return None };
            let hir::PatKind::Binding(mode, _, _, None) = stmt.pat.kind else { return None };
            if binding == list && !mode.1.is_mut() {
                return None;
            }
            if let Some(init) = stmt.init
                && init.hir_id != seed
            {
                if !utils::hir::is_null_pointer(tcx, peel(init)) {
                    return None;
                }
                edits.push((init.hir_id, expr!("None")));
            }
        }
        let advance = expr!("{owner}.as_mut().and_then(::std::iter::Iterator::next)");
        let mut next_reads = 0;
        let mut advances = 0;
        edits.push((seed, advance.clone()));
        for &id in self.uses.locals.get(&cursor)? {
            let parent = parent_expr(tcx, id)?;
            match parent.kind {
                E::Assign(dst, rhs, _) if dst.hir_id == id => {
                    if rhs.hir_id != seed {
                        if !is_next(tcx, rhs, cursor) {
                            return None;
                        }
                        advances += 1;
                        edits.push((rhs.hir_id, advance.clone()));
                    }
                }
                E::MethodCall(method, _, [], _) if method.ident.as_str() == "is_null" => {
                    if let Some(test) = parent_expr(tcx, parent.hir_id)
                        && matches!(test.kind, E::Unary(hir::UnOp::Not, _))
                    {
                        edits.push((test.hir_id, expr!("{current}.is_some()")));
                    } else {
                        edits.push((parent.hir_id, expr!("{current}.is_none()")));
                    }
                }
                E::Unary(hir::UnOp::Deref, _) => {
                    let field = parent_expr(tcx, parent.hir_id)?;
                    let E::Field(_, key) = field.kind else { return None };
                    let member = match key.as_str() {
                        "ai_next" => {
                            next_reads += 1;
                            continue;
                        }
                        "ai_family" => "address",
                        "ai_flags" => "flags",
                        "ai_socktype" => "socktype",
                        "ai_protocol" => "protocol",
                        "ai_addr" | "ai_addrlen" => {
                            let mut use_site = parent_expr(tcx, field.hir_id)?;
                            while matches!(use_site.kind, E::Cast(..)) {
                                use_site = parent_expr(tcx, use_site.hir_id)?;
                            }
                            let E::Call(_, [fd, addr, len]) = use_site.kind else { return None };
                            if !matches!(foreign_name(tcx, use_site)?.as_str(), "bind" | "connect")
                                || local_id(fd).is_none()
                                || !entry_field(addr, cursor, "ai_addr")
                                || !entry_field(len, cursor, "ai_addrlen")
                            {
                                return None;
                            }
                            if key.as_str() == "ai_addr" {
                                addresses.push((use_site.hir_id,
                                    format!("::socket2::SockAddr::from({current}.as_ref().unwrap().sockaddr)")));
                            }
                            continue;
                        }
                        _ => return None,
                    };
                    if let Some(e) = parent_expr(tcx, field.hir_id)
                        && (matches!(e.kind, E::AddrOf(..))
                            || matches!(e.kind, E::Assign(lhs, ..) | E::AssignOp(_, lhs, _) if lhs.hir_id == field.hir_id))
                    {
                        return None;
                    }
                    edits.push((field.hir_id, expr!("{current}.as_ref().unwrap().{member}")));
                }
                _ => return None,
            }
        }
        // Each recognized advance reads exactly one next link. Any extra
        // read would require a second cursor or observing the list itself.
        if next_reads != advances {
            return None;
        }
        let host = self.resolver_string(host)?;
        let service = self.resolver_string(service)?;
        if host == "None" && service == "None" {
            return None;
        }
        edits.push((
            call.hir_id,
            expr!(
                "match ::dns_lookup::getaddrinfo({host}, {service}, {hints}) {{
                Ok(___addresses) => {{ {owner} = Some(___addresses.flatten()); 0i32 }}
                Err(___error) => {{
                    {owner} = None;
                    match ___error.error_num() {{ 0 => -1i32, code => code }}
                }}
            }}"
            ),
        ));
        self.address_lists.insert(list);
        self.address_cursors.insert(cursor);
        self.socket_addresses.extend(addresses);
        self.replacements.extend(edits);
        Some(())
    }
}
