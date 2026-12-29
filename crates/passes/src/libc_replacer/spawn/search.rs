//! A NULL pointer becomes an empty slice. A zero-length argument or search
//! path still contains its terminator. This also keeps the original counts
//! valid when a fallback argument vector includes the final NULL slot.
use super::*;

fn offset(e: &Expr) -> Option<(&Expr, &Expr)> {
    let ExprKind::MethodCall(c) = &utils::ast::unwrap_cast_and_paren(e).kind else { return None };
    let [n] = c.args.as_slice() else { return None };
    matches!(c.seg.ident.as_str(), "offset" | "add").then_some((&c.receiver, n))
}

fn writable_slice(e: &Expr) -> Option<&Expr> {
    let ExprKind::MethodCall(c) = &utils::ast::unwrap_cast_and_paren(e).kind else { return None };
    (c.seg.ident.as_str() == "as_mut_ptr" && c.args.is_empty()).then_some(&c.receiver)
}

fn indexed(e: &Expr) -> Option<String> {
    let ExprKind::Unary(UnOp::Deref, ptr) = &unwrap_paren(e).kind else { return None };
    let (root, n) = offset(ptr)?;
    Some(format!("{}[({}) as usize]", text(root), text(n)))
}

pub(in crate::libc_replacer) fn table_size(mut e: &Expr) -> Option<String> {
    loop {
        e = match &unwrap_paren(e).kind {
            ExprKind::Call(_, args) if args.len() == 1 => &args[0],
            ExprKind::MethodCall(c) if c.seg.ident.as_str() == "take" => {
                return Some(text(c.args.first()?));
            }
            ExprKind::MethodCall(c) => &c.receiver,
            _ => return None,
        }
    }
}

fn table(e: &Expr, optional: bool) -> Option<Expr> {
    let n = table_size(e)?;
    let v = format!(
        "::std::iter::repeat(&[][..]).take({n}).collect::<Vec<&[i8]>>().into_boxed_slice()"
    );
    Some(if optional {
        expr!("Some({v})")
    } else {
        expr!("{v}")
    })
}

impl Rewrite<'_, '_> {
    fn role(&self, h: &hir::Expr<'_>) -> Option<Role> {
        self.plan.roles.get(&base(h)?).copied()
    }

    pub(super) fn bytes(&self, e: &Expr) -> Option<String> {
        let e = unwrap_paren(receiver(e));
        if let ExprKind::MethodCall(c) = &e.kind
            && matches!(
                c.seg.ident.as_str(),
                "first" | "first_mut" | "as_ref" | "as_mut_ptr" | "cast_mut"
            )
            && c.args.is_empty()
        {
            return self.bytes(&c.receiver);
        }
        if let ExprKind::Lit(l) = &e.kind
            && l.kind == token::LitKind::ByteStr
        {
            return Some(format!("::bytemuck::cast_slice::<u8, i8>({})", text(e)));
        }
        if let Some(view) = indexed(e) {
            return Some(view);
        }
        if let Some((root, n)) = offset(e) {
            return Some(format!(
                "&({})[({}) as usize..]",
                self.bytes(root)?,
                text(n)
            ));
        }
        let h = self.map.get_expr(unwrap_paren(e).id, self.tcx)?;
        match self.role(h) {
            Some(Role::String) => Some(self.tcx.hir_name(base(h)?).to_string()),
            Some(Role::Alias(buffer)) => Some(format!(
                "{}.unwrap_or(&{}[..])",
                self.tcx.hir_name(base(h)?),
                self.tcx.hir_name(buffer)
            )),
            Some(Role::Buffer | Role::Cursor) => {
                Some(format!("&{}[..]", self.tcx.hir_name(base(h)?)))
            }
            _ if matches!(
                self.tcx.typeck(h.hir_id.owner).expr_ty(h).kind(),
                TyKind::Array(..) | TyKind::Slice(..)
            ) =>
            {
                Some(format!("&({})[..]", text(e)))
            }
            _ => Some(text(e)),
        }
    }

    pub(super) fn search_local(&mut self, l: &mut Local, id: HirId) {
        let tcx = self.tcx;
        let ty = tcx.typeck(id.owner).node_type(id);
        if self.plan.roles.get(&id) == Some(&Role::Shell) {
            if matches!(ty.kind(), TyKind::Adt(def, _) if utils::ir::is_option(def.did(), tcx)) {
                l.ty = Some(P(utils::ty!("Option<Box<[&[i8]]>>")));
            } else if matches!(ty.kind(), TyKind::Adt(def, _) if tcx.is_diagnostic_item(rustc_span::sym::Vec, def.did()))
                && let LocalKind::Init(value) = &mut l.kind
                && let ExprKind::Call(_, args) = &mut value.kind
            {
                l.ty = Some(P(utils::ty!("Vec<&[i8]>")));
                args[0] = P(expr!("&[]"));
            } else if let LocalKind::Init(value) = &l.kind
                && let Some(init) = table(value, false)
            {
                l.ty = Some(P(utils::ty!("Box<[&[i8]]>")));
                l.kind = LocalKind::Init(P(init));
            }
        } else if let TyKind::RawPtr(b, m) = ty.kind()
            && *b == tcx.types.i8
        {
            // A lookup can initialize the search cursor directly. Borrow
            // the vector in this let so that it lives until the block ends.
            if let LocalKind::Init(value) = &mut l.kind
                && let Some(storage) = self.environment_value(value)
            {
                let (role, ty, init) = if m.is_mut() {
                    (Role::Buffer, utils::ty!("Vec<i8>"), storage)
                } else {
                    (
                        Role::String,
                        utils::ty!("&[i8]"),
                        expr!("&{}", text(&storage)),
                    )
                };
                self.plan.roles.insert(id, role);
                l.ty = Some(P(ty));
                **value = init;
                return;
            }
            let init = match tcx.parent_hir_node(id) {
                hir::Node::LetStmt(decl) => decl.init,
                _ => None,
            };
            if let Some(buf) = init.and_then(local_id)
                && self.plan.roles.get(&buf) == Some(&Role::Buffer)
                && m.is_mut()
            {
                self.plan.roles.insert(id, Role::Cursor);
                l.ty = Some(P(utils::ty!("&mut [i8]")));
                l.kind = LocalKind::Init(P(expr!("&mut {}[..]", tcx.hir_name(buf))));
            } else if init.and_then(|e| self.role(e)) == Some(Role::Command) {
                // The command name can be redirected to a writable array before
                // it is filled. Borrow that array at each read, after the writes.
                let buffer = utils::ir::path_uses(tcx, Res::Local(id))
                    .into_iter()
                    .find_map(|use_id| {
                        let E::Assign(dst, src, _) = parent_expr(tcx, use_id)?.kind else {
                            return None;
                        };
                        let E::MethodCall(m, array, [], _) = src.kind else { return None };
                        (dst.hir_id == use_id && m.ident.as_str() == "as_mut_ptr")
                            .then_some(local_id(array)?)
                    });
                if let Some(buffer) = buffer
                    && let LocalKind::Init(value) = &l.kind
                    && let Some(bytes) = self.bytes(value)
                {
                    self.plan.roles.insert(id, Role::Alias(buffer));
                    l.ty = Some(P(utils::ty!("Option<&[i8]>")));
                    l.kind = LocalKind::Init(P(expr!("Some({bytes})")));
                } else {
                    self.plan.roles.insert(id, Role::String);
                    l.ty = Some(P(utils::ty!("&[i8]")));
                }
            } else if m.is_mut() {
                self.plan.roles.insert(id, Role::Buffer);
                l.ty = Some(P(utils::ty!("Vec<i8>")));
            } else {
                self.plan.roles.insert(id, Role::String);
                l.ty = Some(P(utils::ty!("&[i8]")));
            }
        }
    }

    // A promoted C pointer can be a direct call result or a checked
    // slice of that result. Only peel the pointer pass's two-statement
    // block when it checks and returns the very same temporary.
    fn search_result<'a>(&self, e: &'a Expr) -> Option<(&'a Expr, Option<i32>)> {
        let e = utils::ast::unwrap_cast_and_paren(e);
        let ExprKind::Block(block, _) = &e.kind else { return Some((e, None)) };
        let [decl, tail] = block.stmts.as_slice() else { return None };
        let StmtKind::Let(local) = &decl.kind else { return None };
        let LocalKind::Init(init) = &local.kind else { return None };
        let StmtKind::Expr(view) = &tail.kind else { return None };
        let binding = self.map.get_let_stmt(local.id, self.tcx)?.pat.hir_id;
        let (id, bound) = null_checked_slice(self.tcx, self.map.get_expr(view.id, self.tcx)?)?;
        (id == binding).then_some((init, (bound != 2_000_000).then_some(bound)))
    }

    fn environment_value(&mut self, e: &Expr) -> Option<Expr> {
        if let ExprKind::If(guard, yes, Some(no)) = &unwrap_paren(e).kind {
            // Keep the lookup conditional, even for a null alternative.
            let [
                Stmt {
                    kind: StmtKind::Expr(yes),
                    ..
                },
            ] = yes.stmts.as_slice()
            else {
                return None;
            };
            let a = self.environment_value(yes);
            let b = self.environment_value(no);
            if a.is_none() && b.is_none() {
                return None;
            }
            let mut guard = guard.clone();
            MutVisitor::visit_expr(self, &mut guard);
            let mut branch = |value: Option<Expr>, original: &P<Expr>| {
                if let Some(value) = value {
                    return text(&value);
                }
                let mut body = original.clone();
                MutVisitor::visit_expr(self, &mut body);
                format!("({}).to_vec()", text(&body))
            };
            return Some(expr!(
                "if {} {{ {} }} else {{ {} }}",
                text(&guard),
                branch(a, yes),
                branch(b, no)
            ));
        }
        if let ExprKind::Block(block, _) = &e.kind
            && let [
                Stmt {
                    kind: StmtKind::Expr(tail),
                    ..
                },
            ] = block.stmts.as_slice()
        {
            return self.environment_value(tail);
        }
        let (init, None) = self.search_result(e)? else { return None };
        let ExprKind::Call(_, args) = &init.kind else { return None };
        let call = self.map.get_expr(init.id, self.tcx)?;
        if foreign_name(self.tcx, call)?.as_str() != "getenv" {
            return None;
        }
        let key = text(utils::ast::unwrap_cast_and_paren(args.first()?));
        Some(expr!(
            "::std::env::var_os(
             <::std::ffi::OsStr as ::std::os::unix::ffi::OsStrExt>::from_bytes(
             ::std::ffi::CStr::from_bytes_until_nul({key}).unwrap().to_bytes()))
             .map(|s| ::std::os::unix::ffi::OsStringExt::into_vec(s).into_iter()
               .map(|b| b as i8).chain([0]).collect::<Vec<i8>>()).unwrap_or_default()"
        ))
    }

    // Keep the environment value alive while the search cursor advances.
    // An empty value contains a NUL, unlike the absent variable.
    pub(super) fn environment_assignment(&mut self, e: &Expr) -> Option<[Stmt; 2]> {
        let ExprKind::Assign(dst, src, _) = &e.kind else { return None };
        let h = self.map.get_expr(dst.id, self.tcx)?;
        let id = local_id(h)?;
        if !self.plan.helpers.contains_key(&id.owner.def_id) {
            return None;
        }
        let init = self.environment_value(src)?;
        let name = format!("___env_{}", self.tcx.hir_name(id));
        let view = match self.role(h) {
            Some(Role::Buffer) => name.clone(),
            _ => format!("&{name}"),
        };
        Some([
            utils::stmt!("let {name} = {};", text(&init)),
            utils::stmt!("{} = {view};", text(dst)),
        ])
    }

    pub(super) fn search_expr(&mut self, e: &Expr, h: &hir::Expr<'_>) -> Option<Expr> {
        let tcx = self.tcx;
        if let ExprKind::Assign(dst, src, _) = &e.kind
            && let E::Assign(lhs, rhs, _) = h.kind
        {
            let dst = text(dst);
            match self.role(lhs) {
                Some(Role::Shell) if local_id(lhs).is_some() => {
                    return Some(expr!("{dst} = {}", text(&table(src, true)?)));
                }
                Some(Role::Shell) if is_null_pointer(tcx, uncast(rhs)) => {
                    return Some(expr!("{dst} = &[]"));
                }
                Some(Role::Shell) => return Some(expr!("{dst} = {}", self.bytes(src)?)),
                Some(Role::Alias(buffer))
                    if matches!(rhs.kind, E::MethodCall(m, array, [], _)
                    if local_id(array) == Some(buffer) && m.ident.as_str() == "as_mut_ptr") =>
                {
                    return Some(expr!("{dst} = None"));
                }
                Some(Role::String) if self.role(rhs) == Some(Role::Buffer) => {
                    return Some(expr!("{dst} = {}", self.bytes(src)?));
                }
                Some(Role::String) if matches!(rhs.kind, E::MethodCall(m, _, [], _) if m.ident.as_str() == "as_ptr") =>
                {
                    return Some(expr!("{dst} = &({})[..]", self.bytes(src)?));
                }
                _ => {}
            }
        }
        if let ExprKind::Unary(UnOp::Deref, ptr) = &e.kind
            && matches!(
                self.role(h),
                Some(Role::Buffer | Role::Cursor | Role::String | Role::Command)
            )
        {
            let (root, n) =
                offset(ptr).map_or((&**ptr, String::from("0")), |(root, n)| (root, text(n)));
            let root = indexed(root).unwrap_or_else(|| text(root));
            return Some(expr!("({root})[({n}) as usize]"));
        }
        if let ExprKind::MethodCall(c) = &e.kind {
            let recv = &c.receiver;
            match (c.seg.ident.as_str(), c.args.as_slice()) {
                ("is_null", []) if self.role(h) == Some(Role::Buffer) => {
                    return Some(expr!("false"));
                }
                ("is_null", [])
                    if matches!(self.role(h), Some(Role::Command | Role::String))
                        || self
                            .map
                            .get_expr(unwrap_paren(recv).id, tcx)
                            .and_then(|v| foreign_name(tcx, v))
                            .is_some_and(|n| n.as_str() == "strchr") =>
                {
                    let mut value = recv.clone();
                    MutVisitor::visit_expr(self, &mut value);
                    return Some(expr!("({}).is_empty()", text(&value)));
                }
                ("addr", []) if self.role(h) == Some(Role::String) => {
                    return Some(expr!("({}).as_ptr().addr()", self.bytes(recv)?));
                }
                ("offset_from", [other]) if self.role(h) == Some(Role::String) => {
                    return Some(expr!(
                        "({}).len() - ({}).len()",
                        self.bytes(other)?,
                        self.bytes(recv)?
                    ));
                }
                ("offset" | "add", [index]) if self.role(h) == Some(Role::String) => {
                    return Some(expr!(
                        "&({})[({}) as usize..]",
                        self.bytes(recv)?,
                        text(index)
                    ));
                }
                ("offset" | "add", [index]) if self.role(h) == Some(Role::Cursor) => {
                    return Some(expr!("&mut ({})[({}) as usize..]", text(recv), text(index)));
                }
                _ => {}
            }
        }
        if self.role(h) == Some(Role::Command)
            && matches!(tcx.typeck(h.hir_id.owner).expr_ty(h).kind(), TyKind::RawPtr(b, _) if *b == tcx.types.i8)
            && parent_expr(tcx, h.hir_id)
                .and_then(|p| foreign_name(tcx, p))
                .is_some()
            && !self.views.contains_key(&h.hir_id)
        {
            self.views.insert(h.hir_id, self.bytes(e)?);
        }
        let (inner, explicit_bound) = self.search_result(e)?;
        // A caller-specified extent must not silently become a full C string.
        if explicit_bound.is_some() {
            return Some(e.clone());
        }
        let ExprKind::Call(_, args) = &inner.kind else { return None };
        let call = self.map.get_expr(inner.id, tcx)?;
        // Clearing the table frees its storage without extending the borrow
        // of a candidate path beyond the iteration in which it was used.
        if let E::Call(f, [take]) = call.kind
            && let E::MethodCall(m, table, [], _) = take.kind
            && m.ident.as_str() == "take"
            && let Some(id) = local_id(table)
            && self.plan.is_shell(table)
            && let TyKind::FnDef(def, _) = tcx.typeck(f.hir_id.owner).expr_ty(f).kind()
            && tcx.is_diagnostic_item(rustc_span::Symbol::intern("mem_drop"), *def)
        {
            return Some(expr!("{} = None", tcx.hir_name(id)));
        }
        if is_cstr_from_ptr(tcx, call) {
            let bytes = self.bytes(args.first()?)?;
            return Some(expr!(
                "::std::ffi::CStr::from_bytes_until_nul(::bytemuck::cast_slice({bytes})).unwrap()"
            ));
        }
        if is_null_pointer(tcx, call)
            && !matches!(tcx.parent_hir_node(h.hir_id), hir::Node::Expr(e) if matches!(e.kind, E::Call(..)))
            && let TyKind::RawPtr(b, m) = tcx.typeck(h.hir_id.owner).expr_ty(call).kind()
            && *b == tcx.types.i8
        {
            return Some(if m.is_mut() {
                expr!("Vec::new()")
            } else {
                expr!("&[]")
            });
        }
        let name = foreign_name(tcx, call)?;
        match (name.as_str(), args.as_slice()) {
            ("malloc", [n])
                if matches!(tcx.typeck(h.hir_id.owner).expr_ty(h).kind(),
                TyKind::RawPtr(b, _) if *b==tcx.types.i8) =>
            {
                let mut len = n.clone();
                MutVisitor::visit_expr(self, &mut len);
                Some(expr!(
                    "::std::iter::repeat(0i8).take({}).collect::<Vec<i8>>()",
                    text(&len)
                ))
            }
            ("free", [buf]) if self.role(call) == Some(Role::Buffer) => {
                Some(expr!("drop({})", text(receiver(buf))))
            }
            ("strdup", [s]) => Some(expr!("({}).to_vec()", self.bytes(s)?)),
            ("strlen", [s]) => Some(expr!(
                "({}).iter().take_while(|b| **b != 0).count()",
                self.bytes(s)?
            )),
            ("strnlen", [s, n]) => Some(expr!(
                "({}).iter().take({}).take_while(|b| **b != 0).count()",
                self.bytes(s)?,
                text(n)
            )),
            ("strchr", [s, needle]) => {
                let bytes = self.bytes(s)?;
                let needle = text(needle);
                Some(expr!(
                    "{{let ___s = {bytes}; let ___target = ({needle}) as i8;
                    ___s.iter().take_while(|b| **b != 0 || ___target == 0)
                        .position(|b| *b == ___target).map_or(&[][..], |i| &___s[i..])}}"
                ))
            }
            ("strcspn", [s, reject]) => Some(expr!(
                "({}).iter().take_while(|b| **b != 0 && !({}).contains(*b)).count()",
                self.bytes(s)?,
                self.bytes(reject)?
            )),
            ("memcpy", [to, from, _]) | ("strcpy", [to, from]) => {
                // Use the original slice when pointer already recovered the
                // destination, including offsets applied before as_mut_ptr.
                let E::Call(_, [dst, source, ..]) = call.kind else { return None };
                let src = self.bytes(from)?;
                if let Some((dst, n)) = self.plan.slot_copies.get(&call.hir_id) {
                    return Some(expr!(
                        "{{let ___src = {src}; let ___count = {n}; ({dst})[..___count].copy_from_slice(&___src[..___count])}}"
                    ));
                }
                let (dst, start) = if matches!(self.role(dst), Some(Role::Buffer | Role::Cursor)) {
                    offset(to).map_or_else(
                        || (text(receiver(to)), "0".to_owned()),
                        |(dst, i)| (text(dst), text(i)),
                    )
                } else if matches!(
                    self.role(source),
                    Some(Role::String | Role::Buffer | Role::Command)
                ) {
                    (text(writable_slice(to)?), "0".to_owned())
                } else {
                    return None;
                };
                let n = args.get(2).map_or_else(
                    || "___src.iter().position(|&b| b == 0).unwrap() + 1".to_owned(),
                    |count| text(count),
                );
                Some(expr!(
                    "{{let ___src = {src}; let ___count = {n}; {dst}[({start}) as usize..][..___count].copy_from_slice(&___src[..___count])}}"
                ))
            }
            // glibc's default executable search path, including its NUL.
            ("confstr", [key, buf, len]) if self.map.constant_int(key, tcx) == Some(0) => {
                let path = r#"b"/bin:/usr/bin\0""#;
                if self.map.is_null(buf, tcx) {
                    Some(expr!("{path}.len()"))
                } else {
                    let buf = text(writable_slice(buf).unwrap_or(buf));
                    let len = text(len);
                    Some(expr!(
                        "{{let ___path = ::bytemuck::cast_slice::<u8,i8>({path});
                        let ___n = ___path.len().min({len});
                        {buf}[..___n].copy_from_slice(&___path[..___n]);
                        if ___n > 0 {{ {buf}[___n-1] = 0; }}
                        ___path.len() }}"
                    ))
                }
            }
            _ => None,
        }
    }
}
