//! A decoder and its callers have to agree on the representation of mbstate_t.
//! Leave the whole group native if a state has any unrecognized use.

use rustc_hir::ExprKind as E;
use utils::{
    ast::unwrap_cast_and_paren,
    hir::{
        block_result, called_function, eval_to_int, foreign_c_symbol, is_null_pointer,
        return_parts, tests_null,
    },
    ir::bytes::{self, ByteAccess},
};

use super::{super::*, Sites};

#[derive(Default)]
struct Plan {
    types: FxHashMap<HirId, Ty>,
    operands: FxHashSet<HirId>,
    replacements: FxHashMap<HirId, Expr>,
    bytemuck: bool,
    nix: bool,
    implicit: bool,
}

pub(super) fn rewrite(
    v: &mut TransformVisitor<'_>,
    items: &mut Vec<P<Item>>,
    mode: &str,
    exports: &[String],
    sites: &Sites<'_>,
) -> bool {
    let Some(plan) = Plan::collect(v, sites, mode, exports) else { return false };
    if plan.implicit {
        items.push(P(utils::item!(
            "::std::thread_local! {{ static __CRAT_MBSTATE: ::std::cell::RefCell<::proctor_libc::MbState> = ::std::cell::RefCell::default(); }}"
        )));
    }
    v.binding_types.extend(plan.types);
    v.replacements.extend(plan.replacements);
    v.bytemuck |= plan.bytemuck;
    v.nix |= plan.nix;
    v.proctor_libc = true;
    true
}

fn uncast<'a>(mut e: &'a hir::Expr<'a>) -> &'a hir::Expr<'a> {
    while let E::Cast(inner, _) = e.kind {
        e = inner;
    }
    e
}

fn zero_init(tcx: TyCtxt<'_>, e: &hir::Expr<'_>) -> bool {
    match e.kind {
        E::Struct(_, fields, hir::StructTailExpr::None) => {
            fields.iter().all(|f| zero_init(tcx, f.expr))
        }
        E::Call(_, []) => called_function(e).is_some_and(|id| {
            tcx.crate_name(id.krate).as_str() == "core" && tcx.item_name(id).as_str() == "zeroed"
        }),
        _ => eval_to_int(e, tcx) == Some(0),
    }
}

// A replacement for the entire decoder call also consumes any MB_CUR_MAX
// queries in its byte limit. Those must use the same mode as the decoder.
fn byte_limit(v: &TransformVisitor<'_>, limit: &Expr, mode: &str) -> String {
    struct Width<'v, 'tcx>(&'v TransformVisitor<'tcx>, &'v str);
    impl MutVisitor for Width<'_, '_> {
        fn visit_expr(&mut self, e: &mut Expr) {
            let tcx = self.0.tcx;
            if let Some(call) = self.0.ast_to_hir.get_expr(e.id, tcx)
                && let Some(id) = called_function(call)
                && foreign_c_symbol(tcx, id).is_some_and(|s| s.as_str() == "__ctype_get_mb_cur_max")
            {
                *e = expr!("({}).mb_cur_max()", self.1);
            } else {
                mut_visit::walk_expr(self, e);
            }
        }
    }
    let mut limit = limit.clone();
    Width(v, mode).visit_expr(&mut limit);
    pprust::expr_to_string(&limit)
}

impl Plan {
    fn collect(
        v: &TransformVisitor<'_>,
        sites: &Sites<'_>,
        mode: &str,
        exports: &[String],
    ) -> Option<Self> {
        let tcx = v.tcx;
        let mut plan = Self::default();
        for &def in sites.paths.keys() {
            let Some(symbol) = foreign_c_symbol(tcx, def) else { continue };
            if !matches!(symbol.as_str(), "mbrtoc32" | "mbsinit") {
                continue;
            }
            for call in sites.calls(tcx, def)? {
                let E::Call(_, operands) = call.kind else { return None };
                let args = sites.args(call)?;
                let state = uncast(operands.last()?);
                let implicit = is_null_pointer(tcx, state);
                let replacement = match (symbol.as_str(), args) {
                    ("mbsinit", [_]) if implicit => expr!("1i32"),
                    ("mbsinit", [_]) => {
                        let ps = plan.state(tcx, sites, state, exports, false)?;
                        expr!("({ps}).mbsinit()")
                    }
                    ("mbrtoc32", [out, input, n, _]) => {
                        let ps = if implicit {
                            plan.implicit = true;
                            "__state".to_owned()
                        } else {
                            plan.state(tcx, sites, state, exports, true)?
                        };
                        let out = output(v, out)?;
                        let n = byte_limit(v, n, mode);
                        let body = if v.ast_to_hir.is_null(input, tcx) {
                            format!(
                                "{{ let _: Option<&mut u32> = {out}; let _: usize = {n}; ({mode}).mbrtoc32(None, &[0], {ps}) }}"
                            )
                        } else {
                            // C can pass SIZE_MAX when a NUL occurs sooner.
                            // Limit conversion to bytes in the original view.
                            let bytes = bytes::byte_slice(
                                input,
                                true,
                                ByteAccess::Read,
                                &v.ast_to_hir,
                                tcx,
                                &mut plan.bytemuck,
                            )?;
                            format!(
                                "{{ let __bytes: &[i8] = {bytes}; ({mode}).mbrtoc32({out}, &__bytes[..__bytes.len().min({n})], {ps}) }}"
                            )
                        };
                        let call = if implicit {
                            format!("crate::__CRAT_MBSTATE.with_borrow_mut(|__state| {body})")
                        } else {
                            body
                        };
                        if v.errno_calls.reads.is_empty() {
                            expr!("{call}")
                        } else {
                            plan.nix = true;
                            expr!(
                                "{{
                                let __result = {call};
                                if __result == usize::MAX {{ ::nix::errno::Errno::EILSEQ.set(); }}
                                __result
                            }}"
                            )
                        }
                    }
                    _ => return None,
                };
                plan.replacements.insert(call.hir_id, replacement);
            }
        }

        // In addition to the decoder calls, admit only proven zeroing operations
        // and the unreachable null-state fallback of a non-null wrapper parameter.
        for &binding in plan.types.keys() {
            let mut ty = tcx.typeck(binding.owner).node_type(binding);
            let borrowed = ty.is_raw_ptr() || ty.is_ref();
            if borrowed {
                ty = ty.builtin_deref(true)?;
            }
            if !ty.is_adt() {
                return None;
            }
            for &occurrence in v.uses.locals.get(&binding)? {
                if plan.operands.contains(&occurrence) {
                    continue;
                }
                let mut parents = tcx.hir_parent_iter(occurrence);
                parents.find_map(|(id, parent)| {
                    let hir::Node::Expr(e) = parent else { return None };
                    let replacement = match e.kind {
                        E::If(test, _, None) if borrowed && tests_null(test, binding) => {
                            expr!("{{}}")
                        }
                        E::Assign(lhs, rhs, _)
                            if matches!(lhs.kind, E::Field(base, field)
                            if field.as_str() == "__count" && local_id(base) == Some(binding))
                                && eval_to_int(rhs, tcx) == Some(0) =>
                        {
                            reset(tcx, binding, borrowed)
                        }
                        E::Call(..) if zero_call(v, sites, e, binding, ty) => {
                            reset(tcx, binding, borrowed)
                        }
                        _ => return None,
                    };
                    plan.replacements.insert(id, replacement);
                    Some(())
                })?;
            }
        }
        Some(plan)
    }

    // Follow the state parameter through direct calls. Changing an exposed
    // signature or one used as a function pointer would change its ABI.
    fn state(
        &mut self,
        tcx: TyCtxt<'_>,
        sites: &Sites<'_>,
        operand: &hir::Expr<'_>,
        exports: &[String],
        mutable: bool,
    ) -> Option<String> {
        if let E::AddrOf(_, mutability, place) = operand.kind {
            if mutable && !mutability.is_mut() {
                return None;
            }
            self.operands.insert(place.hir_id);
            let binding = local_id(place)?;
            let hir::Node::LetStmt(stmt) = tcx.parent_hir_node(binding) else { return None };
            let init = stmt.init?;
            if !zero_init(tcx, init) {
                return None;
            }
            self.types
                .insert(binding, utils::ty!("::proctor_libc::MbState"));
            self.replacements
                .insert(init.hir_id, expr!("::proctor_libc::MbState::default()"));
            let name = tcx.hir_name(binding);
            return Some(if mutable {
                format!("&mut {name}")
            } else {
                format!("&{name}")
            });
        }
        self.operands.insert(operand.hir_id);
        let binding = local_id(operand)?;
        let f = binding.owner.def_id;
        let body = tcx.hir_maybe_body_owned_by(f)?;
        let index = body.params.iter().position(|p| p.pat.hir_id == binding)?;
        if crate::exposed(tcx, f, exports) {
            return None;
        }
        let ty = tcx.typeck(binding.owner).node_type(binding);
        let (TyKind::RawPtr(_, m) | TyKind::Ref(_, _, m)) = *ty.kind() else { return None };
        let ty = if m.is_mut() {
            utils::ty!("&mut ::proctor_libc::MbState")
        } else if mutable {
            return None;
        } else {
            utils::ty!("&::proctor_libc::MbState")
        };
        if self.types.insert(binding, ty).is_none() {
            for call in sites.calls(tcx, f.to_def_id())? {
                let E::Call(_, args) = call.kind else { return None };
                let arg = args.get(index)?;
                let borrow = self.state(tcx, sites, uncast(arg), exports, m.is_mut())?;
                self.replacements.insert(arg.hir_id, expr!("{borrow}"));
            }
        }
        Some(tcx.hir_name(binding).to_string())
    }
}

fn reset(tcx: TyCtxt<'_>, binding: HirId, borrowed: bool) -> Expr {
    let name = tcx.hir_name(binding);
    let deref = if borrowed { "*" } else { "" };
    expr!("{deref}{name} = ::proctor_libc::MbState::default()")
}

// Recover a reborrow of an optional output without consuming it. In particular,
// a decoder can still use it to report one byte after a failed conversion.
fn output(v: &TransformVisitor<'_>, out: &Expr) -> Option<String> {
    if v.ast_to_hir.is_null(out, v.tcx) {
        return Some("None".to_owned());
    }
    let out = unwrap_cast_and_paren(out);
    match &out.kind {
        ExprKind::AddrOf(_, Mutability::Mut, place) => {
            let value = v.ast_to_hir.get_expr(unwrap_paren(place).id, v.tcx)?;
            (v.tcx.typeck(value.hir_id.owner).expr_ty(value) == v.tcx.types.u32)
                .then(|| format!("Some(&mut ({}))", pprust::expr_to_string(place)))
        }
        ExprKind::MethodCall(method) if method.seg.ident.as_str() == "map_or" => {
            let [null, closure] = method.args.as_slice() else { return None };
            let E::Closure(c) = v.ast_to_hir.get_expr(closure.id, v.tcx)?.kind else { return None };
            let body = v.tcx.hir_body(c.body);
            let param = body.params.first()?.pat.hir_id;
            let ty = v.tcx.typeck(param.owner).node_type(param);
            (matches!(ty.kind(), TyKind::Ref(_, t, Mutability::Mut) if *t == v.tcx.types.u32)
                && v.ast_to_hir.is_null(null, v.tcx)
                && local_id(uncast(body.value)) == Some(param))
            .then(|| pprust::expr_to_string(&method.receiver))
        }
        _ => None,
    }
}

fn zero_call<'tcx>(
    v: &TransformVisitor<'tcx>,
    sites: &Sites<'_>,
    call: &hir::Expr<'tcx>,
    binding: HirId,
    ty: rustc_middle::ty::Ty<'tcx>,
) -> bool {
    let tcx = v.tcx;
    let E::Call(_, [dst, ..]) = call.kind else { return false };
    if !discards_call_result(tcx, call.hir_id) || !destination(tcx, dst, binding) {
        return false;
    }
    let Some(def) = called_function(call) else { return false };
    // A single-argument helper may wrap memset on a slice of state objects.
    let memset = if tcx.is_foreign_item(def) {
        call
    } else {
        let Some(body) = def.as_local().and_then(|f| tcx.hir_maybe_body_owned_by(f)) else {
            return false;
        };
        let [p] = body.params else { return false };
        let Some(([], inner)) = return_parts(body) else { return false };
        let E::Call(_, [dst, ..]) = inner.kind else { return false };
        if !destination(tcx, dst, p.pat.hir_id) {
            return false;
        }
        inner
    };
    let Some([_, value, size]) = sites.args(memset) else { return false };
    foreign_name(tcx, memset).is_some_and(|s| s.as_str() == "memset")
        && v.ast_to_hir.constant_int(value, tcx) == Some(0)
        && bytes::size_matches_type(&v.ast_to_hir, tcx, size, ty, binding.owner.def_id)
}

fn destination(tcx: TyCtxt<'_>, e: &hir::Expr<'_>, binding: HirId) -> bool {
    let e = uncast(e);
    match e.kind {
        E::AddrOf(_, _, p) => local_id(p) == Some(binding),
        E::MethodCall(m, p, [], _) if m.ident.as_str() == "as_mut_ptr" => {
            local_id(p) == Some(binding)
        }
        E::Call(_, [p, ..])
            if called_function(e).is_some_and(|def| {
                tcx.crate_name(def.krate).as_str() == "core"
                    && matches!(
                        tcx.item_name(def).as_str(),
                        "from_mut" | "from_raw_parts_mut"
                    )
            }) =>
        {
            destination(tcx, p, binding)
        }
        E::If(test, _, Some(other)) if tests_null(test, binding) => {
            matches!(block_result(other), Some(([], tail)) if destination(tcx, tail, binding))
        }
        _ => local_id(e) == Some(binding),
    }
}

#[cfg(test)]
mod tests {
    use super::super::super::tests::run_test;

    const API: &str = r#"
        #[repr(C)]
        struct State { __count: i32, __value: Word }
        #[repr(C)]
        union Word { scalar: u32, bytes: [u8; 4] }
        extern "C" {
            fn mbrtoc32(out: *mut u32, bytes: *const i8, len: usize, ps: *mut State) -> usize;
            fn mbsinit(ps: *const State) -> i32;
            fn memset(dst: *mut core::ffi::c_void, byte: i32, n: usize) -> *mut core::ffi::c_void;
            fn setlocale(category: i32, name: *const i8) -> *mut i8;
        }
    "#;

    #[test]
    fn a_single_state_is_reused_across_bounded_chunks() {
        let input = r#"
            unsafe fn scan(p: &[i8], n: usize, m: usize) -> (usize, usize, u32) {
                let mut s = State { __count: 0, __value: Word { scalar: 0 } };
                s.__count = 0;
                let mut ch = 0;
                let a = mbrtoc32(std::ptr::null_mut(), p.as_ptr(), n, &raw mut s);
                let b = mbrtoc32(&raw mut ch, p[n..].as_ptr(), m, &mut s);
                (a, b, ch)
            }
        "#;
        let result = run_test(
            &format!("{API}{input}"),
            &[
                "::proctor_libc::CharacterMode::C",
                "MbState::default()",
                ".min(n)",
                ".min(m)",
                ".mbrtoc32(Some",
            ],
            &["s.__count", "from_raw_parts"],
        );
        assert_eq!(result.code.matches(".mbrtoc32(").count(), 2);
    }

    #[test]
    fn decoder_and_nested_byte_limit_use_the_same_character_mode() {
        let input = r#"
            extern "C" { fn __ctype_get_mb_cur_max() -> usize; }
            unsafe fn scan(p: &[i8]) -> usize {
                setlocale(6, b"\0".as_ptr() as *const i8);
                let mut state = State { __count: 0, __value: Word { scalar: 0 } };
                let mut ch = 0;
                mbrtoc32(&mut ch, p.as_ptr(), __ctype_get_mb_cur_max().min(p.len()), &mut state)
            }
        "#;
        let result = run_test(
            &format!("{API}{input}"),
            &[".mb_cur_max()", ".mbrtoc32(", "CharacterMode::from_env"],
            &["setlocale(6,", "__ctype_get_mb_cur_max().min"],
        );
        assert_eq!(result.code.matches("crate::__CRAT_CTYPE.get()").count(), 2);
    }

    #[test]
    fn only_invalid_characters_set_the_observed_errno() {
        let input = r#"
            extern "C" { fn __errno_location() -> *mut i32; }
            unsafe fn scan(p: &[i8]) -> (usize, i32) {
                let mut s = State { __count: 0, __value: Word { scalar: 0 } };
                let n = mbrtoc32(std::ptr::null_mut(), p.as_ptr(), p.len(), &mut s);
                (n, *__errno_location())
            }
        "#;
        let result = run_test(
            &format!("{API}{input}"),
            &[
                ".mbrtoc32(",
                "== usize::MAX",
                "Errno::EILSEQ.set()",
                "Errno::last_raw()",
            ],
            &["*__errno_location()"],
        );
        assert!(result.nix);
    }

    #[test]
    fn private_wrapper_keeps_one_byte_fallback_and_state_checks() {
        let input = r#"
            #[repr(C)] struct Other { count: i32, pending: u32 }
            const WIDTH: usize = std::mem::size_of::<State>();
            unsafe fn clear(states: &mut [State]) {
                memset(states.as_mut_ptr() as *mut _, 0, WIDTH);
            }
            static mut SHARED: State = State { __count: 0, __value: Word { scalar: 0 } };
            unsafe fn decode(mut out: Option<&mut u32>, s: &[i8], n: usize, mut state: *mut State) -> usize {
                if state.is_null() { state = &raw mut SHARED; }
                let used = mbrtoc32(out.as_deref_mut().map_or(std::ptr::null_mut::<u32>(), |p| p),
                    s.as_ptr(), n, state);
                if used < usize::MAX - 2 && mbsinit(state) == 0 {
                    clear(if state.is_null() { &mut [] } else { std::slice::from_raw_parts_mut(state, 99) });
                }
                if used >= usize::MAX - 1 && n != 0 {
                    if let Some(p) = out { *p = s[0] as u8 as u32; }
                    return 1;
                }
                used
            }
            unsafe fn scan(p: &[i8]) -> usize {
                setlocale(6, b"\0".as_ptr() as *const i8);
                let mut s = Other { count: 0, pending: 0 };
                memset(&raw mut s as *mut _, 0, std::mem::size_of::<Other>());
                let mut ch = 0;
                decode(Some(&mut ch), p, p.len(), &raw mut s as *mut State)
            }
        "#;
        run_test(
            &format!("{API}{input}"),
            &[
                "CharacterMode::from_env",
                "&mut ::proctor_libc::MbState",
                ".mbsinit()",
                ".mbrtoc32(",
                "out.as_deref_mut()",
                "return 1;",
                "*state =",
            ],
            &["state.is_null()", "from_raw_parts", "s as *mut State"],
        );
    }

    #[test]
    fn null_inputs_and_implicit_state() {
        let input = r#"
            unsafe fn scan(s: &[i8]) -> (usize, usize, i32) {
                let a = mbrtoc32(std::ptr::null_mut(), s.as_ptr(), s.len(), std::ptr::null_mut());
                let b = mbrtoc32(std::ptr::null_mut(), std::ptr::null(), 0, std::ptr::null_mut());
                (a, b, mbsinit(std::ptr::null()))
            }
        "#;
        let result = run_test(
            &format!("{API}{input}"),
            &["thread_local!", "&[0]", "1i32"],
            &["mbsinit(std::ptr::null())"],
        );
        assert_eq!(result.code.matches(".with_borrow_mut(").count(), 2);
    }

    #[test]
    fn readonly_state_queries_do_not_require_mutable_callers() {
        let input = r#"
            unsafe fn ready(state: *const State) -> i32 { mbsinit(state) }
            unsafe fn scan() -> i32 {
                let s: State = std::mem::zeroed();
                ready(&s)
            }
        "#;
        run_test(
            &format!("{API}{input}"),
            &["state: &::proctor_libc::MbState", ".mbsinit()", "ready(&s)"],
            &["&mut ::proctor_libc::MbState"],
        );
    }

    #[test]
    fn a_byte_limit_does_not_make_a_raw_pointer_a_known_allocation() {
        let input = r#"
            unsafe fn scan(p: *const i8) -> usize {
                let mut s: State = std::mem::zeroed();
                mbrtoc32(std::ptr::null_mut(), p, usize::MAX, &mut s)
            }
        "#;
        run_test(
            &format!("{API}{input}"),
            &["mbrtoc32(std::ptr::null_mut()"],
            &["from_raw_parts", "::proctor_libc::"],
        );
    }

    #[test]
    fn opaque_state_uses_retain_the_native_locale() {
        let input = r#"
            unsafe fn scan(p: &[i8]) -> i32 {
                setlocale(6, b"\0".as_ptr() as *const i8);
                let mut s: State = std::mem::zeroed();
                mbrtoc32(std::ptr::null_mut(), p.as_ptr(), p.len(), &mut s);
                s.__count + mbsinit(&s)
            }
        "#;
        run_test(
            &format!("{API}{input}"),
            &["setlocale(6,", "mbsinit(&s)", "s.__count"],
            &["::proctor_libc::"],
        );
    }
}
