use rustc_ast::*;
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

    pub(super) fn environment_key(&mut self, arg: &Expr) -> Option<String> {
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

    pub fn transform_strncpy(&mut self, s1: &ptr::P<Expr>, s2: &Expr, n: &Expr) -> Option<Expr> {
        let n_str = pprust::expr_to_string(n);
        if super::mem_utils::shared_address(s1) || self.aliased_copy(s1, s2) {
            return None;
        }
        let dst = self.byte_slice(s1, false, ByteAccess::WriteInPlace)?;
        let src = self.c_byte_slice(s2).or_else(|| {
            let input = self.ast_to_hir.get_expr(s2.id, self.tcx)?;
            if self.overlaps_mutable_input(input, std::slice::from_ref(s1)) {
                return None;
            }
            self.conditional_bytes(s2, false)
        })?;
        Some(utils::expr!(
            "{{
                let ___n = ({n_str}) as usize;
                match ({dst}, {src}) {{
                    (___dst, ___src) => {{
                        let ___dst = &mut ___dst[..___n];
                        let ___len = ___src.iter().take(___n).position(|&___c| ___c == 0)
                            .unwrap_or(___src.len().min(___n));
                        ___dst.fill(0);
                        ___dst[..___len].copy_from_slice(&___src[..___len]);
                    }}
                }}
            }}"
        ))
    }

    // A shared input cannot borrow the same owner as a mutable destination.
    // Resolve projections back to a binding or static, including the cursor
    // reborrows and sliced arrays emitted by the pointer pass.
    pub(super) fn aliased_copy(&self, dst: &Expr, src: &Expr) -> bool {
        use hir::ExprKind as E;
        let root = |arg: &Expr| {
            let mut current = self
                .ast_to_hir
                .get_expr(utils::ast::unwrap_paren(arg).id, self.tcx)?;
            loop {
                current = match utils::hir::lhs_base(current).kind {
                    E::Cast(inner, _)
                    | E::AddrOf(_, _, inner)
                    | E::Unary(hir::UnOp::Deref, inner)
                    | E::Call(_, [inner])
                    | E::MethodCall(_, inner, _, _) => inner,
                    E::Path(hir::QPath::Resolved(_, path)) => return Some(path.res),
                    _ => return None,
                };
            }
        };
        root(dst).zip(root(src)).is_some_and(|(a, b)| a == b)
    }

    pub(super) fn transform_string(&mut self, name: &str, args: &[ptr::P<Expr>]) -> Option<Expr> {
        let [first, second, rest @ ..] = args else { return None };
        let n = rest.first().map(|e| pprust::expr_to_string(e));
        match name {
            "strspn" | "strcspn" if !rest.is_empty() => None,
            "strcmp" | "strncmp" | "strcasecmp" | "strncasecmp" | "strspn" | "strcspn" => {
                let left = self.c_char_slice(first)?;
                let right = self.c_char_slice(second)?;
                let count = n.map_or_else(String::new, |n| format!(", ({n}) as usize"));
                Some(utils::expr!(
                    "::proctor_libc::{name}({left}, {right}{count})"
                ))
            }
            "strcpy" | "strcat" | "strncat" => {
                if self.aliased_copy(first, second) {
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
    pub(super) fn advanced_search_suffix(&mut self, expr: &Expr) -> Option<Expr> {
        use hir::ExprKind as E;
        let ExprKind::Call(_, args) = &expr.kind else { return None };
        let [ptr, _] = args.as_slice() else { return None };
        let ExprKind::MethodCall(step) = &utils::ast::unwrap_cast_and_paren(ptr).kind else {
            return None;
        };
        let ExprKind::Call(_, args) = &utils::ast::unwrap_cast_and_paren(&step.receiver).kind
        else {
            return None;
        };
        let [input, needle] = args.as_slice() else { return None };
        let tcx = self.tcx;
        let call = self.ast_to_hir.get_expr(expr.id, tcx)?;
        let E::Call(f, [ptr, len]) = call.kind else { return None };
        // GNU void-pointer arithmetic advances bytes. The cast to the slice
        // element type may occur on either side of the advance.
        let uncast = |e: &'tcx hir::Expr<'tcx>| match e.kind {
            E::Cast(inner, _) => inner,
            _ => e,
        };
        let E::MethodCall(method, search, [n], _) = uncast(ptr).kind else { return None };
        let E::Lit(lit) = n.kind else { return None };
        let LitKind::Int(n, _) = lit.node else { return None };
        let types = tcx.typeck(call.hir_id.owner);
        let ty::FnDef(def, _) = types.expr_ty(f).kind() else { return None };
        let ty::RawPtr(elem, _) = *types.expr_ty(ptr).kind() else { return None };
        let ty::RawPtr(unit, _) = *types.expr_ty(search).kind() else { return None };
        if !tcx.is_diagnostic_item(rustc_span::sym::slice_from_raw_parts, *def)
            || utils::hir::eval_to_int(len, tcx) != Some(super::ASSUMED_RAW_SLICE_LEN)
            || !matches!(method.ident.as_str(), "offset" | "add")
            || (elem != tcx.types.i8 && elem != tcx.types.u8)
            || (unit != tcx.types.i8 && unit != tcx.types.u8 && !unit.is_c_void(tcx))
        {
            return None;
        }
        let name = utils::hir::foreign_c_symbol(tcx, utils::hir::called_function(uncast(search))?)?;
        let needle = pprust::expr_to_string(needle);
        let skip = n.0;
        if name.as_str() == "rawmemchr" {
            // The caller guarantees a match. Include embedded NULs and keep
            // the actual end address even when skipping the final byte.
            let input = self.byte_slice(input, elem == tcx.types.i8, ByteAccess::Read)?;
            return Some(utils::expr!(
                "{{
                    let (__bytes, __byte) = ({input}, ({needle}) as i32 as u8);
                    let __pos = __bytes.iter().position(|&b| b as u8 == __byte).unwrap();
                    &__bytes[__pos + {skip}..]
                }}"
            ));
        }
        if !matches!(name.as_str(), "strchr" | "strrchr") || elem != tcx.types.i8 {
            return None;
        }
        let input = self.c_char_slice(input)?;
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
}

#[cfg(test)]
mod tests {
    use super::super::tests::run_test;

    #[test]
    fn string_span_views_borrow_the_input_and_set_once() {
        let result = run_test(
            r#"
extern "C" {
    fn strspn(s:*const i8, accept:*const i8) -> usize;
    fn strcspn(s:*const i8, reject:*const i8) -> usize;
}
fn input(n:i8) -> [i8;3] { [n, -1, 0] }
unsafe fn run(bytes:&[i8], start:usize, p:*const i8) {
    let _ = strspn(bytes[start..].as_ptr(), b"01\0" as *const u8 as *const i8);
    let _ = strcspn(input(3).as_ptr(), input(4).as_ptr());
    let _ = strspn(p, bytes.as_ptr());
    let _ = strcspn(bytes.as_ptr(), p);
}
"#,
            &[
                "::proctor_libc::strspn(",
                "::proctor_libc::strcspn(",
                "strspn(p,",
                "strcspn(bytes.as_ptr(), p)",
            ],
            &["from_bytes_until_nul", "take_while"],
        );
        for call in ["input(3)", "input(4)"] {
            assert_eq!(result.code.matches(call).count(), 1, "{}", result.code);
        }
    }

    #[test]
    fn bounded_copy_borrows_only_the_selected_nonoverlapping_source() {
        let result = run_test(
            r#"
extern "C" { fn strncpy(out: *mut i8, src: *const i8, n: usize) -> *mut i8; }
static mut CACHE: [i8; 16] = [0; 16];
unsafe fn update(alt: &[i8], owned: Option<Box<[i8]>>, buf: &mut [i8]) {
    strncpy(CACHE.as_mut_ptr(),
            if !alt.is_empty() { alt.as_ptr() } else { owned.as_deref().unwrap_or(&[]).as_ptr() },
            16);
    drop(owned);
    strncpy(CACHE.as_mut_ptr(),
            if !alt.is_empty() { alt.as_ptr() } else { CACHE[8..].as_ptr() }, 4);
    strncpy(buf.as_mut_ptr(),
            if !alt.is_empty() { alt.as_ptr() } else { buf[8..].as_ptr() }, 4);
}
"#,
            &["___dst.fill(0)", "strncpy(CACHE.", "strncpy(buf."],
            &[],
        );
        assert_eq!(result.code.matches("strncpy(CACHE.").count(), 1);
    }

    #[test]
    fn direct_static_copy_finishes_before_its_mutable_borrow_ends() {
        let result = run_test(
            r#"
extern "C" { fn strncpy(out:*mut i8, src:*const i8, n:usize) -> *mut i8; }
static mut CACHE: [i8;32] = [0;32];
fn value(v:i8)->[i8;2] { [v,0] }
fn limit(n:usize)->usize { n }
unsafe fn update() {
    strncpy(CACHE.as_mut_ptr(), value(4).as_ptr(), limit(12));
}
"#,
            &[
                "&mut (CACHE)",
                "___dst.fill(0)",
                "copy_from_slice",
                ".take(___n)",
            ],
            &["strncpy(CACHE."],
        );
        for arg in ["limit(12)", "value(4)"] {
            assert_eq!(result.code.matches(arg).count(), 1, "{}", result.code);
        }
    }

    #[test]
    fn result_users_and_shared_owners_keep_the_original_calls() {
        let result = run_test(
            r#"
extern "C" {
    fn strncpy(out:*mut i8, src:*const i8, n:usize)->*mut i8;
    fn strcpy(out:*mut i8, src:*const i8)->*mut i8;
}
static mut CACHE: [i8;32]=[0;32];
static mut TABLE: [[i8;16]; 2] = [[0;16]; 2];
fn suffix(s:&[i8])->&[i8]{ &s[8..] }
unsafe fn update(buf:&mut [i8], src:&[i8])->*mut i8 {
    strncpy(CACHE.as_mut_ptr(), (&CACHE)[8..].as_ptr(), 4);
    strncpy(TABLE[0].as_mut_ptr(), TABLE[1].as_ptr(), 4);
    strncpy(buf.as_mut_ptr(), (&*buf)[8..].as_ptr(), 4);
    strncpy(buf.as_mut_ptr(), suffix(buf).as_ptr(), 4);
    strcpy(buf.as_mut_ptr(), (&*buf)[8..].as_ptr());
    strncpy(CACHE.as_mut_ptr(), src.as_ptr(), 4)
}
"#,
            &["strncpy(buf.", "strcpy(buf.", "strncpy(TABLE[0]."],
            &["copy_from_slice", "::proctor_libc::strcpy"],
        );
        assert_eq!(
            result.code.matches("strncpy(CACHE.").count(),
            2,
            "{}",
            result.code
        );
    }
}
