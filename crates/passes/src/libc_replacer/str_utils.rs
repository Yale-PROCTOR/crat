use rustc_ast::{
    token,
    visit::{self, Visitor},
    *,
};
use rustc_ast_pretty::pprust;
use rustc_hir::{
    self as hir,
    def::{DefKind, Res},
};
use rustc_middle::ty;

fn byte_literal(expr: &Expr) -> Option<String> {
    let lit = utils::ast::unwrap_cast_and_paren(expr);
    matches!(&lit.kind, ExprKind::Lit(token) if token.kind == token::LitKind::ByteStr)
        .then(|| pprust::expr_to_string(lit))
}

fn literal_block(block: &Block) -> Option<String> {
    let [stmt] = block.stmts.as_slice() else { return None };
    let StmtKind::Expr(expr) = &stmt.kind else { return None };
    byte_literal(expr)
}

impl<'tcx> super::TransformVisitor<'tcx> {
    pub(super) fn environment_presence(&mut self, expr: &Expr) -> Option<Expr> {
        let (test, method) = match &expr.kind {
            ExprKind::Unary(UnOp::Not, test) => (utils::ast::unwrap_paren(test), "is_some"),
            ExprKind::MethodCall(_) => (expr, "is_none"),
            _ => return None,
        };
        let ExprKind::MethodCall(test) = &test.kind else {
            return None;
        };
        if test.seg.ident.as_str() != "is_null" || !test.args.is_empty() {
            return None;
        }
        let recv = utils::ast::unwrap_paren(&test.receiver);
        let ExprKind::Call(_, args) = &recv.kind else { return None };
        let [arg] = args.as_slice() else { return None };
        let call = self.ast_to_hir.get_expr(recv.id, self.tcx)?;
        if super::foreign_name(self.tcx, call)?.as_str() != "getenv" {
            return None;
        }
        // Empty and non-UTF-8 values are present.
        let key = self.environment_key(arg)?;
        Some(utils::expr!("::std::env::var_os({key}).{method}()"))
    }

    fn environment_key(&mut self, arg: &Expr) -> Option<String> {
        let value = utils::ast::unwrap_cast_and_paren(arg);
        if let Some(hir::Expr {
            kind: hir::ExprKind::Lit(lit),
            ..
        }) = self.ast_to_hir.get_expr(value.id, self.tcx)
            && let LitKind::ByteStr(bytes, _) = &lit.node
            && let Ok(s) = std::ffi::CStr::from_bytes_until_nul(bytes)
            && let Ok(name) = s.to_str()
        {
            return Some(format!("{name:?}"));
        }
        let arg = if let ExprKind::MethodCall(c) = &value.kind
            && c.seg.ident.as_str() == "cast"
            && c.args.is_empty()
            && let Some(receiver) = self.ast_to_hir.get_expr(c.receiver.id, self.tcx)
            && self
                .tcx
                .typeck(receiver.hir_id.owner)
                .expr_ty(receiver)
                .is_raw_ptr()
        {
            &c.receiver
        } else {
            arg
        };
        let bytes = self.c_byte_slice(arg)?;
        Some(format!(
            "<::std::ffi::OsStr as ::std::os::unix::ffi::OsStrExt>::from_bytes(
            ::std::ffi::CStr::from_bytes_until_nul({bytes}).unwrap().to_bytes())"
        ))
    }

    pub(super) fn c_byte_slice(&mut self, s: &Expr) -> Option<String> {
        self.byte_slice(s, false, false)
    }

    pub(super) fn c_char_slice(&mut self, s: &Expr) -> Option<String> {
        self.byte_slice(s, true, false)
    }

    pub(super) fn c_byte_slice_mut(&mut self, s: &Expr) -> Option<String> {
        self.byte_slice(s, false, true)
    }

    // A pointer conditional can instead select a view, preserving which
    // arm runs as well as its actual length. Coerce arrays of different
    // lengths to slices before joining the branches.
    pub(super) fn conditional_bytes(&mut self, s: &Expr, mutable: bool) -> Option<String> {
        let ExprKind::If(cond, yes, Some(no)) = &utils::ast::unwrap_cast_and_paren(s).kind else {
            return None;
        };
        let ExprKind::Block(no, None) = &no.kind else { return None };
        let mut arm = |block: &Block| {
            let [stmt] = block.stmts.as_slice() else { return None };
            let StmtKind::Expr(arg) = &stmt.kind else { return None };
            let ExprKind::MethodCall(method) = &utils::ast::unwrap_cast_and_paren(arg).kind else {
                return None;
            };
            if mutable && method.seg.ident.as_str() != "as_mut_ptr" {
                return None;
            }
            let view = self.byte_slice(arg, false, mutable)?;
            let borrow = if mutable { "&mut" } else { "&" };
            Some(format!("{borrow} ({view})[..]"))
        };
        let condition = pprust::expr_to_string(cond);
        Some(format!(
            "if {condition} {{ {} }} else {{ {} }}",
            arm(yes)?,
            arm(no)?
        ))
    }

    fn byte_slice(&mut self, s: &Expr, signed: bool, mutable: bool) -> Option<String> {
        if !mutable
            && let Some(id) = self
                .ast_to_hir
                .local_map
                .get(&utils::ast::unwrap_cast_and_paren(s).id)
            && let Some(view) = self.option_views.get(id)
        {
            if signed {
                return Some(view.clone());
            }
            self.bytemuck = true;
            return Some(format!("::bytemuck::cast_slice::<_, u8>({view})"));
        }
        // A const-to-mut pointer cast does not change a read-only byte view.
        let s = if !mutable
            && let ExprKind::MethodCall(call) = &utils::ast::unwrap_cast_and_paren(s).kind
            && call.seg.ident.as_str() == "cast_mut"
            && call.args.is_empty()
            && let Some(receiver) = self.ast_to_hir.get_expr(call.receiver.id, self.tcx)
            && self
                .tcx
                .typeck(receiver.hir_id.owner)
                .expr_ty(receiver)
                .is_raw_ptr()
        {
            &call.receiver
        } else {
            s
        };
        let (slice, ty) = if let Some((array, ty)) =
            utils::ir::array_of_as_ptr(s, &self.ast_to_hir, self.tcx)
        {
            if expr_has_with_borrow_call(array)
                || (mutable && expr_is_static_path(array, &self.ast_to_hir, self.tcx))
            {
                return None;
            }
            let code = pprust::expr_to_string(array);
            let borrow = if mutable { "&mut " } else { "&" };
            let deref = if self.expr_is_ref(array) { "*" } else { "" };
            let borrow = format!("{borrow}{deref}({code})");
            (borrow, ty)
        } else if let Some(cursor) = self.slice_cursor_of_as_ptr(s, mutable) {
            cursor
        } else if !mutable
            && let ExprKind::MethodCall(call) = &utils::ast::unwrap_cast_and_paren(s).kind
            && call.seg.ident.as_str() == "as_ptr"
            && let Some(receiver) = self.ast_to_hir.get_expr(call.receiver.id, self.tcx)
            && let ty = self.tcx.typeck(receiver.hir_id.owner).expr_ty(receiver)
            && let Some(method) = utils::ir::c_string_bytes_method(self.tcx, ty)
        {
            let code = pprust::expr_to_string(&call.receiver);
            (format!("({code}).{method}()"), self.tcx.types.u8)
        } else if !mutable && let Some(lit) = byte_literal(s) {
            (lit, self.tcx.types.u8)
        } else if !mutable
            && let ExprKind::If(cond, yes, Some(no)) = &utils::ast::unwrap_cast_and_paren(s).kind
            && let ExprKind::Block(no, None) = &no.kind
        {
            // The two byte strings can have different array lengths.
            let cond = pprust::expr_to_string(cond);
            let yes = literal_block(yes)?;
            let no = literal_block(no)?;
            (
                format!("(if {cond} {{ &{yes}[..] }} else {{ &{no}[..] }})"),
                self.tcx.types.u8,
            )
        } else {
            return None;
        };
        if ty != self.tcx.types.u8 && ty != self.tcx.types.i8 {
            return None;
        }
        if signed == (ty == self.tcx.types.i8) {
            return Some(slice);
        }
        self.bytemuck = true;
        let cast = if mutable {
            "cast_slice_mut"
        } else {
            "cast_slice"
        };
        let elem = if signed { "i8" } else { "u8" };
        Some(format!("bytemuck::{cast}::<_, {elem}>({slice})"))
    }

    fn expr_is_ref(&self, expr: &Expr) -> bool {
        self.ast_to_hir
            .get_expr(expr.id, self.tcx)
            .is_some_and(|hir_expr| {
                let typeck = self.tcx.typeck(hir_expr.hir_id.owner);
                matches!(typeck.expr_ty(hir_expr).kind(), ty::TyKind::Ref(..))
            })
    }

    pub(super) fn slice_cursor_of_as_ptr(
        &self,
        s: &Expr,
        mutable: bool,
    ) -> Option<(String, ty::Ty<'tcx>)> {
        let ExprKind::MethodCall(call) = &utils::ast::unwrap_cast_and_paren(s).kind else {
            return None;
        };
        let method_name = call.seg.ident.name.as_str();
        if mutable {
            if method_name != "as_mut_ptr" {
                return None;
            }
        } else if method_name != "as_ptr" && method_name != "as_mut_ptr" {
            return None;
        }
        let receiver = &call.receiver;
        if expr_has_with_borrow_call(receiver) {
            return None;
        }
        let (elem_ty, is_mut_cursor) = self.slice_cursor_elem_ty(receiver)?;
        let is_offset_by = is_offset_by_call(receiver);
        let receiver = pprust::expr_to_string(receiver);
        let slice = if mutable {
            format!("({receiver}).as_slice_mut()")
        } else if is_mut_cursor && is_offset_by {
            format!("({receiver}).as_deref().as_slice()")
        } else {
            format!("({receiver}).as_slice()")
        };
        Some((slice, elem_ty))
    }

    fn slice_cursor_elem_ty(&self, e: &Expr) -> Option<(ty::Ty<'tcx>, bool)> {
        let hir_e = self.ast_to_hir.get_expr(e.id, self.tcx)?;
        let typeck = self.tcx.typeck(hir_e.hir_id.owner);
        let ty = typeck.expr_ty(hir_e).peel_refs();
        let ty::TyKind::Adt(adt_def, generic_args) = ty.kind() else {
            return None;
        };
        let item_name = self.tcx.item_name(adt_def.did());
        let is_mut_cursor = item_name.as_str() == "SliceCursorMut";
        if item_name.as_str() != "SliceCursor" && !is_mut_cursor {
            return None;
        }
        generic_args.iter().find_map(|arg| {
            if let ty::GenericArgKind::Type(ty) = arg.kind() {
                Some((ty, is_mut_cursor))
            } else {
                None
            }
        })
    }

    pub fn transform_strlen(&mut self, s: &Expr) -> Expr {
        if let Some(s) = self.c_byte_slice(s) {
            return utils::expr!(
                "std::ffi::CStr::from_bytes_until_nul({s}).unwrap().count_bytes()"
            );
        }

        let s_str = pprust::expr_to_string(s);
        utils::expr!("std::ffi::CStr::from_ptr(({s_str}) as _).count_bytes()")
    }

    pub fn transform_strncpy(&mut self, s1: &Expr, s2: &Expr, n: &Expr) -> Option<Expr> {
        let n_str = pprust::expr_to_string(n);
        let (dst_array, _) = utils::ir::array_of_as_ptr(s1, &self.ast_to_hir, self.tcx)?;
        if self.expr_contains_static(dst_array) {
            return None;
        }
        let dst = self.c_byte_slice_mut(s1)?;
        let src = self.c_byte_slice(s2)?;
        Some(utils::expr!(
            "{{ let ___n = ({n_str}) as usize; let ___dst = &mut ({dst})[..___n]; let ___src = &({src})[..]; let ___len = ___src.iter().position(|&___c| ___c == 0).map_or(___src.len(), |___i| ___i + 1).min(___n); ___dst.fill(0); ___dst[..___len].copy_from_slice(&___src[..___len]); }}"
        ))
    }

    pub(super) fn transform_string(&mut self, name: &str, args: &[ptr::P<Expr>]) -> Option<Expr> {
        let [first, second, rest @ ..] = args else { return None };
        let n = rest.first().map(|e| pprust::expr_to_string(e));
        match name {
            "strcmp" | "strncmp" | "strcasecmp" | "strncasecmp" => {
                let left = self.c_char_slice(first)?;
                let right = self.c_char_slice(second)?;
                let count = n.map_or_else(String::new, |n| format!(", ({n}) as usize"));
                Some(utils::expr!(
                    "::proctor_libc::{name}({left}, {right}{count})"
                ))
            }
            "strcpy" | "strcat" | "strncat" => {
                if same_ptr_receiver_root(first, second) {
                    return None;
                }
                let dst = self.byte_slice(first, true, true)?;
                let src = self.c_char_slice(second)?;
                if let Some(n) = n {
                    Some(utils::expr!(
                        "{{ let ___n = ({n}) as usize; ::proctor_libc::strncat({dst}, {src}, ___n).as_mut_ptr() }}"
                    ))
                } else {
                    Some(utils::expr!(
                        "::proctor_libc::{name}({dst}, {src}).as_mut_ptr()"
                    ))
                }
            }
            "strchr" | "strrchr" | "strstr" => {
                let needle = if name == "strstr" {
                    self.c_char_slice(second)?
                } else {
                    format!("({}) as i32", pprust::expr_to_string(second))
                };
                let (slice, suffix, ptr) = self.search_input(first, true)?;
                Some(utils::expr!(
                    "::proctor_libc::{name}{suffix}({slice}, {needle}).map_or(std::ptr::null_mut(), |s| {ptr})"
                ))
            }
            _ => unreachable!(),
        }
    }

    // Preserve the ability to write through a pointer returned into a mutable buffer.
    pub(super) fn search_input(
        &mut self,
        e: &Expr,
        signed: bool,
    ) -> Option<(String, &'static str, &'static str)> {
        if let ExprKind::MethodCall(call) = &utils::ast::unwrap_cast_and_paren(e).kind
            && call.seg.ident.as_str() == "as_mut_ptr"
        {
            Some((self.byte_slice(e, signed, true)?, "_mut", "s.as_mut_ptr()"))
        } else {
            Some((
                self.byte_slice(e, signed, false)?,
                "",
                "s.as_ptr().cast_mut()",
            ))
        }
    }

    pub fn transform_strcspn(&mut self, s1: &Expr, s2: &Expr) -> Option<Expr> {
        let s1 = self.c_byte_slice(s1)?;
        let s2 = self.c_byte_slice(s2)?;
        Some(utils::expr!(
            "std::ffi::CStr::from_bytes_until_nul({s1}).unwrap().to_bytes().iter().take_while(
                |c| !std::ffi::CStr::from_bytes_until_nul({s2}).unwrap().to_bytes().contains(c)
            ).count()"
        ))
    }

    fn expr_contains_static(&self, expr: &Expr) -> bool {
        struct Finder<'a, 'tcx> {
            ast_to_hir: &'a utils::ir::AstToHir,
            tcx: ty::TyCtxt<'tcx>,
            found: bool,
        }

        impl<'ast, 'tcx> Visitor<'ast> for Finder<'_, 'tcx> {
            fn visit_expr(&mut self, expr: &'ast Expr) {
                if self.found {
                    return;
                }
                if expr_is_static_path(expr, self.ast_to_hir, self.tcx) {
                    self.found = true;
                    return;
                }
                visit::walk_expr(self, expr);
            }
        }

        let mut finder = Finder {
            ast_to_hir: &self.ast_to_hir,
            tcx: self.tcx,
            found: false,
        };
        finder.visit_expr(expr);
        finder.found
    }
}

fn expr_is_static_path(expr: &Expr, ast_to_hir: &utils::ir::AstToHir, tcx: ty::TyCtxt<'_>) -> bool {
    ast_to_hir.get_expr(expr.id, tcx).is_some_and(|hir_expr| {
        matches!(
            hir_expr.kind,
            hir::ExprKind::Path(hir::QPath::Resolved(
                _,
                hir::Path {
                    res: Res::Def(DefKind::Static { .. }, _),
                    ..
                }
            ))
        )
    })
}

fn is_offset_by_call(e: &Expr) -> bool {
    matches!(
        &utils::ast::unwrap_cast_and_paren(e).kind,
        ExprKind::MethodCall(call) if call.seg.ident.name.as_str() == "offset_by"
    )
}

fn expr_has_with_borrow_call(expr: &Expr) -> bool {
    struct Finder(bool);

    impl<'ast> Visitor<'ast> for Finder {
        fn visit_expr(&mut self, expr: &'ast Expr) {
            if self.0 {
                return;
            }
            if let ExprKind::MethodCall(call) = &expr.kind
                && matches!(call.seg.ident.as_str(), "with_borrow" | "with_borrow_mut")
            {
                self.0 = true;
                return;
            }
            visit::walk_expr(self, expr);
        }
    }

    let mut finder = Finder(false);
    finder.visit_expr(expr);
    finder.0
}

fn same_ptr_receiver_root(s1: &Expr, s2: &Expr) -> bool {
    ptr_receiver_root(s1)
        .zip(ptr_receiver_root(s2))
        .is_some_and(|(s1, s2)| s1 == s2)
}

fn ptr_receiver_root(s: &Expr) -> Option<String> {
    let ExprKind::MethodCall(call) = &utils::ast::unwrap_cast_and_paren(s).kind else {
        return None;
    };
    let name = call.seg.ident.name.as_str();
    if name != "as_mut_ptr" && name != "as_ptr" {
        return None;
    }

    let receiver = pprust::expr_to_string(&call.receiver);
    leading_ident(&receiver).map(str::to_string)
}

fn leading_ident(s: &str) -> Option<&str> {
    let s = s.trim_start().trim_start_matches('(').trim_start();
    let mut chars = s.char_indices();
    let (_, first) = chars.next()?;
    if !(first == '_' || first.is_ascii_alphabetic()) {
        return None;
    }
    let end = chars
        .find_map(|(i, c)| {
            if c == '_' || c.is_ascii_alphanumeric() {
                None
            } else {
                Some(i)
            }
        })
        .unwrap_or(s.len());
    Some(&s[..end])
}
