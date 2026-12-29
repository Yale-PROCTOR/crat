//! A NULL pointer becomes an empty slice. A zero-length argument or search
//! path still contains its terminator. This also keeps the original counts
//! valid when a fallback argument vector includes the final NULL slot.
use super::*;

fn offset(e: &Expr) -> Option<(&Expr, &Expr)> {
    let ExprKind::MethodCall(c) = &utils::ast::unwrap_cast_and_paren(e).kind else { return None };
    let [n] = c.args.as_slice() else { return None };
    matches!(c.seg.ident.as_str(), "offset" | "add").then_some((&c.receiver, n))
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
            Some(Role::Buffer) => Some(format!("&{}[..]", self.tcx.hir_name(base(h)?))),
            _ if matches!(
                self.tcx.typeck(h.hir_id.owner).expr_ty(h).kind(),
                TyKind::Array(..)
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
            } else if let LocalKind::Init(value) = &l.kind
                && let Some(init) = table(value, false)
            {
                l.ty = Some(P(utils::ty!("Box<[&[i8]]>")));
                l.kind = LocalKind::Init(P(init));
            }
        } else if let TyKind::RawPtr(b, m) = ty.kind()
            && *b == tcx.types.i8
        {
            if m.is_mut() {
                self.plan.roles.insert(id, Role::Buffer);
                l.ty = Some(P(utils::ty!("Vec<i8>")));
            } else {
                self.plan.roles.insert(id, Role::String);
                l.ty = Some(P(utils::ty!("&[i8]")));
            }
        } else if matches!(ty.peel_refs().kind(), TyKind::Slice(elem) if *elem == tcx.types.i8)
            && let LocalKind::Init(value) = &l.kind
            && let ExprKind::AddrOf(_, _, arr) = &value.kind
            && matches!(&arr.kind, ExprKind::Array(elems) if elems.is_empty())
        {
            l.ty = Some(P(utils::ty!("Vec<i8>")));
            l.kind = LocalKind::Init(P(expr!("Vec::new()")));
        }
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
                Some(Role::Shell) => return Some(expr!("{dst} = {}", self.bytes(src)?)),
                Some(Role::String) if self.role(rhs) == Some(Role::Buffer) => {
                    return Some(expr!("{dst} = {}", self.bytes(src)?));
                }
                _ => {}
            }
        }
        if let ExprKind::Unary(UnOp::Deref, ptr) = &e.kind
            && matches!(
                self.role(h),
                Some(Role::Buffer | Role::String | Role::Command)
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
                _ => {}
            }
        }
        if let ExprKind::Block(block, _) = &e.kind
            && let Some(Stmt {
                kind: StmtKind::Let(local),
                ..
            }) = block.stmts.first()
            && let LocalKind::Init(init) = &local.kind
            && let Some(call) = self.map.get_expr(init.id, tcx)
            && foreign_name(tcx, call).is_some_and(|n| n.as_str() == "getenv")
            && let ExprKind::Call(_, args) = &init.kind
        {
            let key = text(utils::ast::unwrap_cast_and_paren(args.first()?));
            return Some(expr!(
                "::std::env::var_os(
                <::std::ffi::OsStr as ::std::os::unix::ffi::OsStrExt>::from_bytes(
                ::std::ffi::CStr::from_bytes_until_nul({key}).unwrap().to_bytes()))
                .map(|s| ::std::os::unix::ffi::OsStringExt::into_vec(s).into_iter()
                  .map(|b| b as i8).chain([0]).collect::<Vec<i8>>()).unwrap_or_default()"
            ));
        }
        let inner = utils::ast::unwrap_cast_and_paren(e);
        let ExprKind::Call(_, args) = &inner.kind else { return None };
        let call = self.map.get_expr(inner.id, tcx)?;
        if is_cstr_from_ptr(tcx, call) {
            let bytes = self.bytes(args.first()?)?;
            return Some(expr!(
                "::std::ffi::CStr::from_bytes_until_nul(::bytemuck::cast_slice({bytes})).unwrap()"
            ));
        }
        if is_null_pointer(tcx, call)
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
            ("memcpy", [to, from, count]) => {
                // The ordinary memcpy rewrite already handles indexed typed slices.
                let E::Call(_, [dst, ..]) = call.kind else { return None };
                if self.role(dst) != Some(Role::Buffer) {
                    return None;
                }
                let (dst, start) = offset(to).map_or_else(
                    || (text(receiver(to)), "0".to_owned()),
                    |(dst, i)| (text(dst), text(i)),
                );
                let src = self.bytes(from)?;
                let n = text(count);
                Some(expr!(
                    "{{let ___count = {n}; {dst}[({start}) as usize..][..___count].copy_from_slice(&({src})[..___count])}}"
                ))
            }
            // glibc's default executable search path, including its NUL.
            ("confstr", [key, buf, len]) if self.map.constant_int(key, tcx) == Some(0) => {
                let path = r#"b"/bin:/usr/bin\0""#;
                if self.map.is_null(buf, tcx) {
                    Some(expr!("{path}.len()"))
                } else {
                    let buf = text(buf);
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
