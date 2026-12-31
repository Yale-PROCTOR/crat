use rustc_ast::{
    visit::{self, Visitor},
    *,
};
use rustc_ast_pretty::pprust;
use rustc_hir::{self as hir};
use rustc_middle::ty;
use utils::ir::bytes::ByteAccess;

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
        self.byte_slice(s, false, ByteAccess::Read)
    }

    pub(super) fn c_char_slice(&mut self, s: &Expr) -> Option<String> {
        self.byte_slice(s, true, ByteAccess::Read)
    }

    pub(super) fn c_byte_slice_mut(&mut self, s: &Expr) -> Option<String> {
        self.byte_slice(s, false, ByteAccess::Write)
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
            let view = if mutable {
                self.c_byte_slice_mut(arg)?
            } else {
                self.c_byte_slice(arg)?
            };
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

    pub(super) fn borrowed_bytes(&self, expr: &Expr) -> Option<&str> {
        let source = utils::ast::unwrap_cast_and_paren(expr);
        let id = self.ast_to_hir.local_map.get(&source.id)?;
        self.option_views.get(id).map(String::as_str)
    }

    pub(super) fn byte_slice(
        &mut self,
        s: &Expr,
        signed: bool,
        access: ByteAccess,
    ) -> Option<String> {
        if access == ByteAccess::Read
            && let Some(view) = self.borrowed_bytes(s)
        {
            if signed {
                return Some(view.to_owned());
            }
            let cast = format!("::bytemuck::cast_slice::<_, u8>({view})");
            self.bytemuck = true;
            return Some(cast);
        }

        utils::ir::bytes::byte_slice(
            s,
            signed,
            access,
            &self.ast_to_hir,
            self.tcx,
            &mut self.bytemuck,
        )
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
                let dst = self.byte_slice(first, true, ByteAccess::WriteInPlace)?;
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

    // The pointer pass gives an immediate suffix a placeholder length. Keep
    // the actual remaining bytes instead of round-tripping through a pointer.
    pub(super) fn string_search_suffix(&mut self, expr: &Expr) -> Option<Expr> {
        use hir::ExprKind as E;
        let ExprKind::Call(_, args) = &expr.kind else { return None };
        let [ptr, _] = args.as_slice() else { return None };
        let ExprKind::MethodCall(step) = &utils::ast::unwrap_paren(ptr).kind else { return None };
        let ExprKind::Call(_, args) = &utils::ast::unwrap_paren(&step.receiver).kind else {
            return None;
        };
        let [input, needle] = args.as_slice() else { return None };
        let tcx = self.tcx;
        let call = self.ast_to_hir.get_expr(expr.id, tcx)?;
        let E::Call(f, [ptr, len]) = call.kind else { return None };
        let E::MethodCall(method, search, [n], _) = ptr.kind else { return None };
        let E::Lit(lit) = n.kind else { return None };
        let LitKind::Int(n, _) = lit.node else { return None };
        let types = tcx.typeck(call.hir_id.owner);
        let ty::FnDef(def, _) = types.expr_ty(f).kind() else { return None };
        let name = super::foreign_name(tcx, search)?;
        if !tcx.is_diagnostic_item(rustc_span::sym::slice_from_raw_parts, *def)
            || utils::hir::eval_to_int(len, tcx) != Some(super::ASSUMED_RAW_SLICE_LEN)
            || !matches!(method.ident.as_str(), "offset" | "add")
            || !matches!(types.expr_ty(search).kind(), ty::RawPtr(t, _) if *t == tcx.types.i8)
            || !matches!(name.as_str(), "strchr" | "strrchr")
        {
            return None;
        }
        let input = self.c_char_slice(input)?;
        let needle = pprust::expr_to_string(needle);
        let skip = n.0;
        self.proctor_libc = true;
        Some(utils::expr!(
            "&::proctor_libc::{name}({input}, ({needle}) as i32).unwrap()[{skip}..]"
        ))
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
            Some((
                self.byte_slice(e, signed, ByteAccess::Write)?,
                "_mut",
                "s.as_mut_ptr()",
            ))
        } else {
            Some((
                self.byte_slice(e, signed, ByteAccess::Read)?,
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
                if utils::ir::bytes::expr_is_static_path(expr, self.ast_to_hir, self.tcx) {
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
