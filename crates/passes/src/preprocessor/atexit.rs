use hir::ExprKind as E;
use rustc_span::def_id::{CRATE_DEF_ID, DefId};
use utils::hir::{eval_to_int, parent_expr};

use super::*;

pub(super) struct Plan {
    handler: String,
    calls: FxHashMap<HirId, Action>,
}

#[derive(Clone, Copy)]
pub(super) enum Action {
    Register,
    Exit,
    Error,
}

pub(super) fn action(tcx: TyCtxt<'_>, def: DefId) -> Option<Action> {
    if tcx.is_foreign_item(def) {
        let symbol = tcx
            .codegen_fn_attrs(def)
            .link_name
            .unwrap_or_else(|| tcx.item_name(def));
        match symbol.as_str() {
            "atexit" => Some(Action::Register),
            "exit" => Some(Action::Exit),
            "error" | "error_at_line" => Some(Action::Error),
            _ => None,
        }
    } else if !def.is_local()
        && tcx.item_name(def).as_str() == "exit"
        && tcx.def_path_str(def) == "std::process::exit"
    {
        Some(Action::Exit)
    } else {
        None
    }
}

// A C2Rust executable registers one fixed function, at most once. Preserve
// the actual registration point since an earlier exit must bypass cleanup.
pub(super) fn plan(tcx: TyCtxt<'_>, ctx: &HirCtx) -> Option<Plan> {
    let mut registration = None;
    let mut calls = FxHashMap::default();
    for &(id, action) in &ctx.exit_uses {
        // An escaping function address could bypass all instrumented exits.
        let call = direct_call(tcx, id)?;
        let E::Call(_, args) = call.kind else { return None };
        match (action, args) {
            (Action::Register, [callback]) if registration.is_none() => {
                let hir::Node::Stmt(stmt) = tcx.parent_hir_node(call.hir_id) else { return None };
                if !matches!(stmt.kind, hir::StmtKind::Semi(_)) {
                    return None;
                }
                registration = Some((call.hir_id, callback));
            }
            (Action::Exit, [status])
                if tcx.typeck(id.owner).expr_ty_adjusted(status) == tcx.types.i32 => {}
            (Action::Error, [status, _, _, ..]) => {
                let types = tcx.typeck(id.owner);
                if types.expr_ty_adjusted(status) != tcx.types.i32 || !types.expr_ty(call).is_unit()
                {
                    return None;
                }
                if eval_to_int(status, tcx) == Some(0) {
                    continue;
                }
            }
            _ => return None,
        }
        calls.insert(call.hir_id, action);
    }
    let (registration, callback) = registration?;
    let handler = handler_path(tcx, callback)?;
    // C2Rust funnels normal returns (including early returns) through
    // std::process::exit(main_0(...) as i32). Require that unique entry.
    let [entry] = ctx
        .function_uses
        .get(&registration.owner.def_id)?
        .as_slice()
    else {
        return None;
    };
    let entry = direct_call(tcx, *entry)?;
    let wrapper = entry.hir_id.owner.def_id;
    if tcx.def_kind(wrapper) != DefKind::Fn
        || tcx.item_name(wrapper.to_def_id()).as_str() != "main"
        || ctx.function_uses.contains_key(&wrapper)
        || [registration, entry.hir_id].iter().any(|&id| {
            tcx.hir_parent_iter(id).any(
                |(_, node)| matches!(node, hir::Node::Expr(e) if matches!(e.kind, E::Loop(..))),
            )
        })
    {
        return None;
    }
    let mut outer = parent_expr(tcx, entry.hir_id)?;
    while let E::Cast(..) = outer.kind {
        outer = parent_expr(tcx, outer.hir_id)?;
    }
    if !matches!(calls.get(&outer.hir_id), Some(Action::Exit))
        || tcx.hir_free_items().any(|id| {
            let item = tcx.hir_item(id);
            item.kind.ident().is_some_and(|ident| {
                matches!(ident.as_str(), "__CRAT_ATEXIT" | "__crat_before_exit")
                    || ident.as_str() == "main" && item.owner_id.def_id != wrapper
            })
        })
    {
        return None;
    }
    Some(Plan { handler, calls })
}

fn direct_call(tcx: TyCtxt<'_>, id: HirId) -> Option<&hir::Expr<'_>> {
    let call = parent_expr(tcx, id)?;
    matches!(call.kind, E::Call(f, _) if f.hir_id == id).then_some(call)
}

fn handler_path(tcx: TyCtxt<'_>, callback: &hir::Expr<'_>) -> Option<String> {
    let E::Call(some, [value]) = callback.kind else { return None };
    let E::Path(QPath::Resolved(_, path)) = some.kind else { return None };
    let Res::Def(DefKind::Ctor(..), ctor) = path.res else { return None };
    let value = if let E::Cast(inner, _) = value.kind {
        inner
    } else {
        value
    };
    let E::Path(QPath::Resolved(_, path)) = value.kind else { return None };
    let Res::Def(DefKind::Fn, handler) = path.res else { return None };
    if !tcx.is_lang_item(tcx.parent(ctor), hir::LangItem::OptionSome)
        || !handler.is_local()
        || tcx.is_foreign_item(handler)
        || tcx.generics_of(handler).count() != 0
    {
        return None;
    }
    let signature = tcx.fn_sig(handler).instantiate_identity().skip_binder();
    if !signature.inputs().is_empty() || !signature.output().is_unit() {
        return None;
    }
    // The helper lives in the crate root. Check the whole path, including
    // intermediate modules that might hide a public function.
    let root = CRATE_DEF_ID.to_def_id();
    let mut item = handler;
    while item != root {
        if !tcx.visibility(item).is_accessible_from(root, tcx) {
            return None;
        }
        item = tcx.parent(item);
        if tcx.def_kind(item) != DefKind::Mod {
            return None;
        }
    }
    Some(tcx.def_path_str(handler))
}

impl Plan {
    pub(super) fn helpers(self) -> ThinVec<P<Item>> {
        let handler = self.handler;
        // Disarm before invoking the handler, which can itself exit. Flush
        // writes converted by io before the handler can close descriptor 1.
        utils::items!(
            "static __CRAT_ATEXIT: ::std::sync::atomic::AtomicBool =
                ::std::sync::atomic::AtomicBool::new(false);
             fn __crat_before_exit(status: i32) -> i32 {{
                if __CRAT_ATEXIT.swap(false, ::std::sync::atomic::Ordering::Relaxed) {{
                    let _ = ::std::io::Write::flush(&mut ::std::io::stdout());
                    unsafe {{ crate::{handler}() }};
                }}
                status
             }}"
        )
    }

    pub(super) fn rewrite(&self, id: HirId, expr: &mut Expr) -> bool {
        let Some(action) = self.calls.get(&id) else { return false };
        let ExprKind::Call(_, args) = &mut expr.kind else { return false };
        match action {
            Action::Register => {
                *expr = expr!(
                    "crate::__CRAT_ATEXIT.store(true, ::std::sync::atomic::Ordering::Relaxed)"
                )
            }
            Action::Exit => {
                let status = pprust::expr_to_string(&args[0]);
                args[0] = P(expr!("crate::__crat_before_exit({status})"));
            }
            Action::Error => {
                // GNU error prints before exiting. Keep the diagnostic,
                // evaluating its status first and exactly once.
                let status = pprust::expr_to_string(&args[0]);
                args[0] = P(expr!("0"));
                let call = pprust::expr_to_string(expr);
                let mut binding = String::from("__crat_status");
                while call.contains(&binding) {
                    binding.push('_');
                }
                *expr = expr!(
                    "{{
                        let {binding}: i32 = {status};
                        {call};
                        if {binding} != 0 {{
                            ::std::process::exit(crate::__crat_before_exit({binding}));
                        }}
                    }}"
                );
            }
        }
        true
    }
}

#[cfg(test)]
mod tests {
    use utils::compilation::run_compiler_on_str;

    const PROGRAM: &str = r#"
        extern "C" {
            fn atexit(cb: Option<unsafe extern "C" fn()>) -> i32;
            fn exit(code: i32) -> !;
            fn _exit(code: i32) -> !;
            fn _Exit(code: i32) -> !;
            fn abort() -> !;
            fn error(status: i32, err: i32, msg: *const i8, ...);
        }
        unsafe extern "C" fn finish() { if status() == 1 { exit(7); } }
        fn status() -> i32 { 0 }
        unsafe fn entry() -> i32 {
            if status() < 0 { exit(1); }
            atexit(Some(finish as unsafe extern "C" fn()));
            match status() {
                1 => _exit(2),
                2 => _Exit(3),
                3 => abort(),
                4 => exit(status()),
                _ => return 5,
            }
        }
        fn main() { unsafe { ::std::process::exit(entry() as i32) } }
    "#;

    fn transform(code: &str, executable: bool) -> String {
        let out = run_compiler_on_str(code, |tcx| {
            super::super::preprocess_with_executable_scope(tcx, executable)
        })
        .unwrap();
        run_compiler_on_str(&out, utils::type_check).expect(&out);
        out
    }

    fn contains(output: &str, snippet: &str) {
        let compact = |s: &str| s.split_whitespace().collect::<String>();
        assert!(
            compact(output).contains(&compact(snippet)),
            "Expected {snippet} in {output}"
        );
    }

    #[test]
    fn handles_direct_and_entry_exits_once_and_preserves_immediate_termination() {
        let out = transform(PROGRAM, true);
        for pass in [&out, &transform(&out, true)] {
            assert!(!pass.contains("atexit(Some"), "{pass}");
            assert_eq!(pass.matches("fn __crat_before_exit(").count(), 1);
            assert_eq!(pass.matches("crate::__crat_before_exit(").count(), 4);
            assert_eq!(pass.matches("crate::finish()").count(), 1);
            contains(
                pass,
                "exit(crate::__crat_before_exit(1)); } crate::__CRAT_ATEXIT.store(true,",
            );
            contains(pass, "exit(crate::__crat_before_exit(status()))");
            contains(
                pass,
                "process::exit(crate::__crat_before_exit(entry() as i32))",
            );
            contains(pass, "exit(crate::__crat_before_exit(7))");
            contains(pass, "1 => _exit(2), 2 => _Exit(3), 3 => abort()");
            contains(
                pass,
                "if __CRAT_ATEXIT.swap(false, ::std::sync::atomic::Ordering::Relaxed) {
                let _ = ::std::io::Write::flush(&mut ::std::io::stdout());
                unsafe { crate::finish() }",
            );
        }
    }

    #[test]
    fn reports_gnu_error_before_a_conditional_exit_without_repeating_arguments() {
        let code = PROGRAM.replace(
            "match status()",
            r#"
            let __crat_status = 9;
            error(0 as i32, 0, 0 as *const i8);
            error(status(), __crat_status, 0 as *const i8, status());
            match status()"#,
        );
        let out = transform(&code, true);
        contains(&out, "error(0 as i32, 0, 0 as *const i8)");
        contains(
            &out,
            "let __crat_status_: i32 = status();
            error(0, __crat_status, 0 as *const i8, status());
            if __crat_status_ != 0 {
                ::std::process::exit(crate::__crat_before_exit(__crat_status_))",
        );
    }

    #[test]
    fn resolves_foreign_symbols_and_ignores_local_namesakes() {
        let code = PROGRAM
            .replace("fn exit(", r#"#[link_name = "exit"] fn quit("#)
            .replace(" exit(", " quit(")
            .replace(
                "match status()",
                "fn exit(_: i32) {} exit(123); match status()",
            );
        let out = transform(&code, true);
        assert!(out.contains("exit(123)"), "{out}");
        assert!(out.contains("quit(crate::__crat_before_exit(1))"), "{out}");
    }

    #[test]
    fn handles_foreign_calls_from_an_external_crate() {
        let code = PROGRAM.replace("exit(1)", "::libc::exit(1)");
        let out = transform(&code, true);
        contains(&out, "::libc::exit(crate::__crat_before_exit(1))");
    }

    #[test]
    fn keeps_native_registration_when_cleanup_cannot_be_inlined() {
        let register = r#"atexit(Some(finish as unsafe extern "C" fn()));"#;
        assert!(!transform(PROGRAM, false).contains("__CRAT_ATEXIT"));
        for code in [
            PROGRAM.replace(register, &format!("{register}{register}")),
            PROGRAM.replace(register, &format!("while status() == 1 {{ {register} }}")),
            PROGRAM.replace(register, &format!("let _ = {register}")),
            PROGRAM.replace(
                register,
                "let cb = Some(finish as unsafe extern \"C\" fn()); atexit(cb);",
            ),
            PROGRAM.replace("exit(1)", "{ let f = exit; f(1) }"),
            PROGRAM.replace("entry() as i32", "entry() + entry()"),
            PROGRAM.replace("fn main()", "mod other { pub fn main() {} } fn main()"),
            PROGRAM.replace("fn main()", "fn not_main()"),
            PROGRAM.replace("::std::process::exit(entry() as i32)", "let _ = entry();"),
            PROGRAM.replace(
                "fn status()",
                "static __CRAT_ATEXIT: bool = false; fn status()",
            ),
        ] {
            let out = transform(&code, true);
            assert!(!out.contains("__crat_before_exit"), "{out}");
        }
    }
}
