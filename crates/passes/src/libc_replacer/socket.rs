use utils::ast::unwrap_cast_and_paren;

use super::*;

#[derive(Default)]
struct SocketEdits {
    bindings: Vec<HirId>,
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

impl TransformVisitor<'_> {
    // A listener and the clients accepted from it must change together.
    // Keep file descriptors if any alias, operation or output escapes.
    pub(super) fn collect_sockets(&mut self, krate: &Crate) {
        let mut calls = Calls {
            map: &self.ast_to_hir,
            args: FxHashMap::default(),
        };
        calls.visit_crate(krate);
        let calls = calls.args;
        for (&id, &args) in &calls {
            let [domain, kind, protocol] = args else { continue };
            let call = self.tcx.hir_expect_expr(id);
            if foreign_name(self.tcx, call).is_none_or(|name| name.as_str() != "socket") {
                continue;
            }
            let mut edits = SocketEdits::default();
            let bytemuck = self.bytemuck;
            if self.socket_uses(call, &calls, &mut edits).is_none() {
                self.bytemuck = bytemuck;
                continue;
            }
            let domain = pprust::expr_to_string(domain);
            let kind = pprust::expr_to_string(kind);
            let protocol = pprust::expr_to_string(protocol);
            let open = expr!(
                "::socket2::Socket::new_raw(({domain}).into(), ({kind}).into(), Some(({protocol}).into())).ok()"
            );
            self.sockets.extend(edits.bindings);
            self.unused_socket_stores.extend(edits.unused_stores);
            self.replacements.extend(edits.replacements);
            self.replacements.insert(id, open);
        }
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
        if edits.bindings.contains(&binding)
            || tcx.typeck(binding.owner).node_type(binding) != tcx.types.i32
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
        for id in self.uses.get(&binding)?.clone() {
            if Some(id) == assigned {
                continue;
            }
            let parent = parent_expr(tcx, id)?;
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
            let [_, args @ ..] = *calls.get(&call_id)? else { return None };
            let socket = format!("{name}.as_ref().unwrap()");
            let operation = match (foreign_name(tcx, parent)?.as_str(), args) {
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
                ("accept", [addr, len]) => {
                    self.discard_output(addr, edits)?;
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
                ("bind", [addr, len]) => self.bind_address(addr, len)?,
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
            let test = if error_test(check, call_id)? {
                "is_err"
            } else {
                "is_ok"
            };
            edits
                .replacements
                .push((check.hir_id, expr!("{socket}.{operation}.{test}()")));
        }
        Some(())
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
        for &id in self.uses.get(&local_id(dst)?)? {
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

    fn bind_address(&self, addr: &Expr, len: &Expr) -> Option<String> {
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
        if ty != self.tcx.types.i32 || !self.size_matches_type(len, ty, arg.hir_id.owner.def_id) {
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

fn error_test(e: &hir::Expr<'_>, value: HirId) -> Option<bool> {
    let hir::ExprKind::Binary(op, lhs, rhs) = e.kind else { return None };
    if lhs.hir_id != value || !negative_one(rhs) {
        return None;
    }
    match op.node {
        hir::BinOpKind::Eq => Some(true),
        hir::BinOpKind::Ne => Some(false),
        _ => None,
    }
}
