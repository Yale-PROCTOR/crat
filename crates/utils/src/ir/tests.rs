use rustc_ast::{visit::Visitor, *};
use rustc_hir::{self as hir, def_id::LocalModDefId};
use rustc_span::FileName;

use super::*;
use crate::{ast, compilation};

fn run_test(code: &str) {
    let code = format!(
        "
        #![feature(associated_type_defaults)]
        #![feature(extern_types)]
        #![feature(trait_alias)]
        #![feature(c_variadic)]
        #![feature(default_field_values)]
        #![feature(closure_lifetime_binder)]
        #![feature(more_qualified_paths)]
        #![feature(box_patterns)]
        #![feature(unsafe_binders)]
        mod a {{ {code} }}"
    );
    compilation::run_compiler_on_str(&code, |tcx| {
        let borrowed = tcx.resolver_for_lowering().borrow();
        let mut expanded_crate = borrowed.1.as_ref().clone();
        drop(borrowed);

        let parse_sess = ast::new_parse_sess();
        let mut parser = rustc_parse::new_parser_from_source_str(
            &parse_sess,
            FileName::Custom("test.rs".to_string()),
            code.clone(),
        )
        .unwrap();
        let mut krate = parser.parse_crate_mod().unwrap();
        let items = krate
            .items
            .iter_mut()
            .find_map(|item| {
                if let ItemKind::Mod(_, ident, ModKind::Loaded(items, _, _, _)) = &mut item.kind
                    && ident.as_str() == "a"
                {
                    Some(items)
                } else {
                    None
                }
            })
            .unwrap();
        let (module, _, _) = tcx.hir_get_module(LocalModDefId::CRATE_DEF_ID);
        let hitems = module
            .item_ids
            .iter()
            .find_map(|item_id| {
                let item = tcx.hir_item(*item_id);
                if let hir::ItemKind::Mod(ident, module) = &item.kind
                    && ident.as_str() == "a"
                {
                    Some(module.item_ids)
                } else {
                    None
                }
            })
            .unwrap();
        let mut mapper = AstToHirMapper::new(tcx);
        mapper.map_items_to_items(items, hitems, false);
        let mut checker = AstToHirChecker {
            tcx,
            ast_to_hir: mapper.ast_to_hir,
        };
        for item in items {
            checker.visit_item(item);
        }

        let mut mapper = AstToHirMapper::new(tcx);
        let module = tcx.hir_root_module();
        mapper.map_crate_to_mod(&mut expanded_crate, module, true);
        let mut checker = AstToHirChecker {
            tcx,
            ast_to_hir: mapper.ast_to_hir,
        };
        for item in &expanded_crate.items {
            checker.visit_item(item);
        }

        let hir_to_thir = map_hir_to_thir(tcx);
        let mut checker = HirToThirChecker { tcx, hir_to_thir };
        tcx.hir_visit_all_item_likes_in_crate(&mut checker);
    })
    .unwrap();
}

#[test]
fn test_function_local_grouped_imports_and_const_arguments() {
    run_test(
        r#"
        fn f() -> usize {
            use core::{mem::{self, size_of, align_of}, hint::black_box};
            use core::mem::{};
            const N: usize = 3;
            let array = core::array::from_fn::<u8, N, _>(|_| 0);
            black_box(array).len() + size_of::<u8>() + align_of::<u8>()
        }
    "#,
    );
}

#[test]
fn test_source_valid_trailing_generic_defaults() {
    let definitions = r#"
        pub struct Pair<T, U = T>(T, U);
        pub struct Defaults<T = i32, U = T>(T, U);
        pub struct Count<T, const N: usize = 3>([T; N]);
        pub struct Required<T, const N: usize>([T; N]);
        pub struct Borrowed<'a, T = &'static i32>(&'a i32, T);
        pub struct Nested<T, U = (T, [u8; 3])>(T, U);
        pub struct ConstDefault<const N: usize = { 1 + 2 }>([u8; N]);
        pub struct DependentConst<const N: usize, const M: usize = N>([[u8; N]; M]);
    "#;
    let originals = [
        "Pair<i32>",
        "Pair<i32, u64>",
        "Defaults",
        "Defaults<u8>",
        "Defaults<i32, u8>",
        "Count<u8>",
        "Count<u8, 5>",
        "Required<u8, 3>",
        "Borrowed<'static>",
        "Borrowed<'static, &'static mut i32>",
        "Nested<i32>",
        "ConstDefault",
        "DependentConst<3>",
        "DependentConst<3, 5>",
        "Borrowed<'a, &'a i32>",
        "Borrowed<'a>",
    ];
    let legacy = [
        "Pair<i32, i32>",
        "Pair<i32, u64>",
        "Defaults<i32, i32>",
        "Defaults<u8, u8>",
        "Defaults<i32, u8>",
        "Count<u8, 3>",
        "Count<u8, 5>",
        "Required<u8, 3>",
        "Borrowed<'_, &i32>",
        "Borrowed<'_, &mut i32>",
        "Nested<i32, (i32, [u8; 3])>",
        "ConstDefault<{ 1 + 2 }>",
        "DependentConst<3, 3>",
        "DependentConst<3, 5>",
        "Borrowed<'_, &i32>",
        "Borrowed<'_, &i32>",
    ];
    let source = format!(
        "{definitions} fn cases<'a>({}) {{}}",
        originals
            .iter()
            .enumerate()
            .map(|(i, ty)| format!("arg{i}: {ty}"))
            .collect::<Vec<_>>()
            .join(", ")
    );
    let rendered = compilation::run_compiler_on_str(&source, |tcx| {
        let function = tcx
            .hir_free_items()
            .find_map(|item_id| {
                matches!(tcx.hir_item(item_id).kind, hir::ItemKind::Fn { ident, .. }
                if ident.as_str() == "cases")
                .then_some(item_id.owner_id.def_id)
            })
            .unwrap();
        let signature =
            tcx.instantiate_bound_regions_with_erased(tcx.fn_sig(function).instantiate_identity());
        signature
            .inputs()
            .iter()
            .zip(legacy)
            .map(|(ty, expected_legacy)| {
                let mut rendered = String::new();
                let mut nominal = |def_id| Ok(tcx.item_name(def_id).to_string());
                let mut legacy = String::new();
                format_mir_ty_with_policy(
                    &mut legacy,
                    *ty,
                    tcx,
                    &mut nominal,
                    MirTypeFormatPolicy::Legacy,
                )
                .unwrap();
                assert_eq!(legacy, expected_legacy);
                format_mir_ty_with_policy(
                    &mut rendered,
                    *ty,
                    tcx,
                    &mut nominal,
                    MirTypeFormatPolicy::SourceValid,
                )
                .unwrap();
                rendered
            })
            .collect::<Vec<_>>()
    })
    .unwrap();
    let expected = originals
        .iter()
        .map(|original| match *original {
            "Borrowed<'a, &'a i32>" => "Borrowed<'_, &i32>",
            "Borrowed<'a>" => "Borrowed<'_>",
            other => other,
        })
        .collect::<Vec<_>>();
    assert_eq!(rendered, expected);
    for (original, rendered) in originals.iter().zip(&rendered) {
        let source = format!(
            "{definitions} fn check<'a>(value: {original}) -> {original} {{ let restored: {rendered} = value; restored }}"
        );
        compilation::run_compiler_on_str(&source, crate::type_check).unwrap();
    }
}

#[test]
fn test_item_use() {
    run_test("use std::path::Path;")
}

#[test]
fn test_item_static() {
    run_test("static X: i32 = 0;")
}

#[test]
fn test_item_const() {
    run_test("const X: i32 = 0;")
}

#[test]
fn test_item_fn() {
    run_test("fn f<T>(x: T) -> T { x }")
}

#[test]
fn test_item_fn_variadic() {
    run_test("unsafe extern \"C\" fn f(x: i32, ...) -> i32 { x }")
}

#[test]
fn test_item_thread_local_macro_expansions() {
    run_test(
        r#"
        static BEFORE: usize = 1;
        std::thread_local! {
            static SCOPES: std::cell::RefCell<Vec<usize>> = std::cell::RefCell::new(vec![1]);
            static COUNT: std::cell::Cell<usize> = const { std::cell::Cell::new(2) };
        }
        std::thread_local! {
            static OTHER: std::cell::Cell<usize> = std::cell::Cell::new(3);
        }
        static AFTER: usize = 4;
        fn read() -> usize {
            BEFORE + AFTER + SCOPES.with(|scopes| scopes.borrow().len())
                + COUNT.with(|count| count.get()) + OTHER.with(|other| other.get())
        }
    "#,
    )
}

#[test]
fn test_item_macro_expansion_cardinality_and_forwarded_items() {
    run_test(
        r#"
        macro_rules! empty { () => {} }
        macro_rules! one { ($name:ident) => { const $name: usize = 1; } }
        macro_rules! many { () => { const FIRST: usize = 2; const SECOND: usize = 3; } }
        macro_rules! forward { ($item:item) => { $item } }
        macro_rules! nested { () => { one!(NESTED); } }
        empty!();
        const BEFORE: usize = 0;
        #[derive(Clone, Copy)]
        struct Source(usize);
        one!(SINGLE);
        many!();
        empty!();
        forward! { fn generated() -> usize { FIRST + SECOND } }
        forward! { #[derive(Clone, Copy)] struct Generated(usize); }
        nested!();
        use core::{mem::{size_of, align_of}, hint::black_box};
        fn after() -> usize { black_box(BEFORE + SINGLE + NESTED + generated() + size_of::<u8>() + align_of::<u8>()) }
        mod inner {
            empty!();
            one!(VALUE);
            pub fn after() -> usize { VALUE }
        }
        empty!();
    "#,
    )
}

#[test]
fn test_item_foreign_mod_static() {
    run_test("extern \"C\" { static mut X: i32; }")
}

#[test]
fn test_item_foreign_fn() {
    run_test("extern \"C\" { fn f() -> i32; }")
}

#[test]
fn test_item_foreign_fn_vararg() {
    run_test("extern \"C\" { fn f(...) -> i32; }")
}

#[test]
fn test_item_foreign_mod_ty_alias() {
    run_test("extern \"C\" { type T; }")
}

#[test]
fn test_item_ty_alias() {
    run_test("type X<T> = T;")
}

#[test]
fn test_item_enum() {
    run_test("enum X<T: Clone> { A = 0, B(T), C { x: T } }")
}

#[test]
fn test_item_struct() {
    run_test("struct X<T: Clone> { x: T, y: i32, z: i32 = 0 }")
}

#[test]
fn test_item_struct_tuple() {
    run_test("struct X<T: Clone>(T, i32);")
}

#[test]
fn test_item_union() {
    run_test("union X<T: Clone> { x: T, y: i32 }")
}

#[test]
fn test_item_trait() {
    run_test(
        "
        trait X<T: Clone>: Clone {
            type Y: Clone;
            type Z = i32;
            const N: i32;
            fn new() -> Self;
            fn f<A>(self, x: A) -> A { x }
        }",
    )
}

#[test]
fn test_item_trait_alias() {
    run_test("trait X<T: Clone> = Clone + Send;")
}

#[test]
fn test_item_impl() {
    run_test(
        "
        struct S<T>;
        trait X<T: Clone>: Clone {
            type Y: Clone;
            type Z = i32;
            const N: i32;
            fn new() -> Self;
            fn f<A>(self, x: A) -> A { x }
        }
        impl<T: Clone> X<T> for S<T> {
            type Y = i32;
            const N: i32 = 0;
            fn new() -> Self { Self }
            fn f<A>(self, x: A) -> A { x }
        }",
    )
}

#[test]
fn test_expr_array() {
    run_test(
        "
        fn f() {
            [1, 2, 3][0];
        }",
    )
}

#[test]
fn test_expr_const_block() {
    run_test(
        "
        fn f() {
            const { 1 + 2 };
        }",
    )
}

#[test]
fn test_expr_call() {
    run_test(
        "
        fn g(x: i32, y: i32) -> i32 {
            x + y
        }
        fn f() {
            g(1, 2);
        }",
    )
}

#[test]
fn test_expr_method_call() {
    run_test(
        "
        struct A;
        impl A {
            fn f(self, x: i32) -> i32 {
                -x + 1
            }
        }
        fn f() {
            A.f(1);
        }",
    )
}

#[test]
fn test_expr_tup() {
    run_test(
        "
        fn f() {
            (1, 2, 3);
        }",
    )
}

#[test]
fn test_expr_cast() {
    run_test(
        "
        fn f() {
            1.0 as i32;
        }",
    )
}

#[test]
fn test_expr_let() {
    run_test(
        "
        fn f() {
            if let 0 = 0 {}
        }",
    )
}

#[test]
fn test_expr_if() {
    run_test(
        "
        fn f() {
            if true {
                1;
            } else if true {
                2;
            } else {
                3;
            }
        }",
    )
}

#[test]
fn test_expr_while() {
    run_test(
        "
        fn f() {
            'l: while true {
                1;
            }
        }",
    )
}

#[test]
fn test_expr_for_loop() {
    run_test(
        "
        fn f() {
            'l: for x in 0..10 {
                x;
            }
        }",
    )
}

#[test]
fn test_expr_loop() {
    run_test(
        "
        fn f() {
            'l: loop {
                1;
                break 'l 1;
                continue 'l;
            };
        }",
    )
}

#[test]
fn test_thir_to_mir_valued_break() {
    compilation::run_compiler_on_str(
        "fn f(flag: bool) -> i32 { loop { break if flag { 1 } else { 2 }; } }",
        |tcx| {
            let def_id = tcx
                .hir_free_items()
                .find_map(|item_id| {
                    let item = tcx.hir_item(item_id);
                    matches!(item.kind, hir::ItemKind::Fn { ident, .. } if ident.as_str() == "f")
                        .then_some(item.owner_id.def_id)
                })
                .unwrap();
            let mapping = map_thir_to_mir(def_id, false, tcx);
            let (thir, _) = tcx.thir_body(def_id).unwrap();
            let thir = thir.borrow();
            let valued_breaks = thir
                .exprs
                .iter_enumerated()
                .filter(|(_, expr)| {
                    matches!(
                        expr.kind,
                        rustc_middle::thir::ExprKind::Break { value: Some(_), .. }
                    )
                })
                .map(|(expr_id, _)| expr_id)
                .collect::<Vec<_>>();
            assert_eq!(valued_breaks.len(), 1);
            assert_eq!(mapping.expr_to_locs[&valued_breaks[0]].len(), 2);
        },
    )
    .unwrap();
}

#[test]
fn test_thir_to_mir_repeated_assertions() {
    for assertion in [
        "::core::assert_eq!(x, y)",
        "::core::assert_ne!(x, y)",
        "::core::assert_eq!(x, y, \"values: {x} and {y}\")",
    ] {
        let code = format!("fn f(x: i32, y: i32) {{ {assertion}; {assertion}; }}");
        compilation::run_compiler_on_str(&code, |tcx| {
            let def_id = tcx
                .hir_body_owners()
                .find(|def_id| tcx.item_name(def_id.to_def_id()).as_str() == "f")
                .unwrap();
            let (thir, _) = tcx.thir_body(def_id).unwrap();
            let thir = thir.borrow();
            let spans = thir
                .exprs
                .iter()
                .filter(|expr| matches!(expr.kind, rustc_middle::thir::ExprKind::If { .. }))
                .map(|expr| expr.span)
                .collect::<Vec<_>>();
            assert_eq!(spans.len(), 2);
            assert_eq!(
                (spans[0].lo(), spans[0].hi()),
                (spans[1].lo(), spans[1].hi())
            );
            assert_ne!(spans[0].ctxt(), spans[1].ctxt());
            let mapping = map_thir_to_mir(def_id, false, tcx);
            let branches = mapping.if_to_bbs.values().collect::<Vec<_>>();
            assert_eq!(branches.len(), 2);
            assert_ne!(branches[0].true_entry, branches[1].true_entry);
            assert_ne!(branches[0].false_entry, branches[1].false_entry);
            let body = tcx.mir_drops_elaborated_and_const_checked(def_id).borrow();
            for branch in branches {
                assert!(branch.true_blocks.iter().any(|bb| {
                    let terminator = body.basic_blocks[*bb].terminator();
                    let rustc_middle::mir::TerminatorKind::Call { func, .. } = &terminator.kind
                    else {
                        return false;
                    };
                    let rustc_middle::ty::FnDef(callee, _) = func.ty(&body.local_decls, tcx).kind()
                    else {
                        return false;
                    };
                    tcx.item_name(*callee).as_str() == "assert_failed"
                }));
            }
        })
        .unwrap();
    }
}

#[test]
fn slice_pattern_success_follows_the_true_length_test() {
    for pattern in ["[x]", "[x, ..]"] {
        let code = format!(
            "fn f(items: &[i32]) -> i32 {{
                if let {pattern} = items {{ x.abs() }} else {{ items.len() as i32 }}
            }}"
        );
        compilation::run_compiler_on_str(&code, |tcx| {
            let def_id = tcx
                .hir_body_owners()
                .find(|id| tcx.item_name(id.to_def_id()).as_str() == "f")
                .unwrap();
            let mapping = map_thir_to_mir(def_id, false, tcx);
            let branch = mapping.if_to_bbs.values().next().unwrap();
            assert!(branch.true_blocks.is_disjoint(&branch.false_blocks));
            let body = tcx.mir_drops_elaborated_and_const_checked(def_id).borrow();
            let rustc_middle::mir::TerminatorKind::SwitchInt { targets, .. } = &body.basic_blocks
                [rustc_middle::mir::START_BLOCK]
                .terminator()
                .kind
            else {
                panic!("expected a length test")
            };
            assert_eq!(branch.true_entry, targets.target_for_value(1));
            assert_eq!(branch.false_entry, targets.target_for_value(0));
        })
        .unwrap();
    }
}

#[test]
fn test_thir_to_mir_repeated_macro_branches() {
    for code in [
        r#"
        macro_rules! choose {
            ($x:expr, $y:expr, $z:expr) => {{
                let (x, y, z) = ($x, $y, $z);
                if !x && (y || z) { 1 } else { 2 }
            }};
        }
        fn f(x: bool, y: bool, z: bool) -> i32 { choose!(x, y, z) + choose!(x, y, z) }
        "#,
        r#"
        macro_rules! choose {
            ($x:expr, $y:expr) => {{
                let (x, y) = ($x, $y);
                if x && y { 1 } else { loop {} }
            }};
        }
        fn f(x: bool, y: bool) -> i32 { choose!(x, y) + choose!(x, y) }
        "#,
        r#"
        macro_rules! choose {
            ($value:expr) => {{
                if let Some(value) = $value { value } else { 0 }
            }};
        }
        fn f(value: Option<i32>) -> i32 { choose!(value) + choose!(value) }
        "#,
        r#"
        #![feature(let_chains)]
        macro_rules! choose {
            ($value:expr) => {{
                if let Some(value) = $value && !value.is_empty() { value.len() } else { 0 }
            }};
        }
        fn f(value: Option<String>) -> usize { choose!(value.clone()) + choose!(value) }
        "#,
        r#"
        #![feature(let_chains)]
        macro_rules! choose {
            ($first:expr, $second:expr) => {{
                if let Some(first) = $first && let Some(second) = $second {
                    first.len() + second.len()
                } else { 0 }
            }};
        }
        fn f(first: Option<String>, second: Option<String>) -> usize {
            choose!(first.clone(), second.clone()) + choose!(first, second)
        }
        "#,
        r#"
        macro_rules! choose {
            ($value:expr) => {{
                if let Some((true, value)) = $value { value } else { 0 }
            }};
        }
        fn f(value: Option<(bool, i32)>) -> i32 { choose!(value) + choose!(value) }
        "#,
        r#"
        #![feature(let_chains)]
        macro_rules! choose {
            ($value:expr) => {{
                if let Some(value) = $value && value > 0 { value } else { 0 }
            }};
        }
        fn f(value: Option<i32>) -> i32 { choose!(value) + choose!(value) }
        "#,
    ] {
        compilation::run_compiler_on_str(code, |tcx| {
            let def_id = tcx
                .hir_body_owners()
                .find(|def_id| tcx.item_name(def_id.to_def_id()).as_str() == "f")
                .unwrap();
            let mapping = map_thir_to_mir(def_id, false, tcx);
            let branches = mapping.if_to_bbs.values().collect::<Vec<_>>();
            assert_eq!(branches.len(), 2);
            assert_ne!(branches[0].true_entry, branches[1].true_entry);
            assert_ne!(branches[0].false_entry, branches[1].false_entry);
            for branch in branches {
                assert_ne!(branch.true_entry, branch.false_entry);
                assert!(branch.true_blocks.is_disjoint(&branch.false_blocks));
            }
        })
        .unwrap();
    }
}

#[test]
fn test_thir_to_mir_unresolved_condition_is_compiler_error() {
    for (code, expected_switches) in [
        (
            r#"
        macro_rules! twice {
            ($flag:expr) => {{ if $flag { 1 } else { 2 }; if $flag { 3 } else { 4 }; }};
        }
        fn f(flag: bool) { twice!(flag); }
        "#,
            2,
        ),
        ("fn f() -> i32 { if { return 1; } { 2 } else { 3 } }", 0),
    ] {
        let result = compilation::run_compiler_on_str(code, |tcx| {
            let def_id = tcx
                .hir_body_owners()
                .find(|def_id| tcx.item_name(def_id.to_def_id()).as_str() == "f")
                .unwrap();
            let body = tcx.mir_drops_elaborated_and_const_checked(def_id).borrow();
            let switches = body
                .basic_blocks
                .iter()
                .filter(|data| {
                    matches!(
                        data.terminator().kind,
                        rustc_middle::mir::TerminatorKind::SwitchInt { .. }
                    )
                })
                .map(|data| data.terminator().source_info.span)
                .collect::<Vec<_>>();
            assert_eq!(switches.len(), expected_switches);
            if let [first, second] = &switches[..] {
                assert_eq!(first, second);
            }
            map_thir_to_mir(def_id, false, tcx);
        });
        assert!(result.is_err());
    }
}

#[test]
fn test_expr_match() {
    run_test(
        "
        fn f() {
            match true {
                true if true => 1,
                true => 2,
                false => 3,
            };
        }",
    )
}

#[test]
fn test_expr_closure() {
    run_test(
        "
        fn f() {
            |x: i32| x;
            for<'a> |_: &'a (), x: i32| -> i32 {
                x
            };
        }",
    )
}

#[test]
fn test_expr_async_block() {
    run_test(
        "
        fn f() {
            let _future = async { 1 };
        }",
    )
}

#[test]
fn test_expr_await() {
    run_test(
        "
        fn f() {
            let _future = async { core::future::ready(1).await };
        }",
    )
}

#[test]
fn test_expr_assign() {
    run_test(
        "
        fn f() {
            let x;
            x = 0;
        }",
    )
}

#[test]
fn test_expr_destructuring_assign() {
    run_test(
        "
        fn parse(text: &[i8]) -> ((i64, &[i8]), Result<(), ()>) {
            ((0, text), Ok(()))
        }
        fn f(text: &[i8]) {
            let parsed;
            let end;
            ((parsed, end), _) = parse(text);
        }",
    )
}

#[test]
fn test_expr_destructuring_assign_bindings() {
    let code = "
        fn f(mut left: i64, mut right: i32, result: ((i32, i64), bool)) {
            ((right, left), _) = result;
        }";
    compilation::run_compiler_on_str(code, |tcx| {
        for expanded in [true, false] {
            let mut krate = if expanded {
                ast::expanded_ast(tcx)
            } else {
                ast::parse_crate(code.to_owned())
            };
            let mut mapper = AstToHirMapper::new(tcx);
            mapper.map_crate_to_mod(&mut krate, tcx.hir_root_module(), expanded);
            let item = krate
                .items
                .iter()
                .find(|item| matches!(item.kind, ItemKind::Fn(_)))
                .unwrap();
            let ItemKind::Fn(function) = &item.kind else { unreachable!() };
            let StmtKind::Semi(assignment) = &function.body.as_ref().unwrap().stmts[0].kind else {
                unreachable!()
            };
            let ExprKind::Assign(lhs, rhs, _) = &assignment.kind else { unreachable!() };
            let ExprKind::Tup(outer) = &lhs.kind else { unreachable!() };
            let ExprKind::Tup(inner) = &outer[0].kind else { unreachable!() };
            let mapping = mapper.ast_to_hir;
            assert!(matches!(
                mapping.get_expr(assignment.id, tcx).unwrap().kind,
                hir::ExprKind::Block(..)
            ));
            assert!(matches!(
                mapping.get_pat(lhs.id, tcx).unwrap().kind,
                hir::PatKind::Tuple(..)
            ));
            assert!(matches!(
                mapping.get_pat(outer[1].id, tcx).unwrap().kind,
                hir::PatKind::Wild
            ));
            assert!(mapping.get_expr(lhs.id, tcx).is_none());
            let body = tcx.hir_body_owned_by(mapping.global_map[&item.id]);
            for (expression, parameter) in [(&inner[0], 1), (&inner[1], 0), (rhs, 2)] {
                let expression = mapping.get_expr(expression.id, tcx).unwrap();
                let hir::ExprKind::Path(path) = expression.kind else { unreachable!() };
                let typeck = tcx.typeck(expression.hir_id.owner);
                assert_eq!(
                    typeck.qpath_res(&path, expression.hir_id),
                    hir::def::Res::Local(body.params[parameter].pat.hir_id)
                );
                assert_eq!(
                    typeck.expr_ty(expression),
                    typeck.node_type(body.params[parameter].pat.hir_id)
                );
            }
        }
    })
    .unwrap();
}

#[test]
fn test_expr_destructuring_assign_patterns() {
    run_test(
        "
        struct Pair { left: i32, right: i32 }
        struct Tuple(i32, i32);
        struct Unit;
        fn f() {
            let mut left = 0;
            let mut right = 0;
            let mut values = [0, 0];
            let mut pair = Pair { left, right };
            (right, left, ..) = (1, 2, 3);
            [values[1], _, values[0], ..] = [1, 2, 3, 4];
            Pair { left: pair.right, right: pair.left } = Pair { left, right };
            Pair { left, .. } = pair;
            Tuple(left, right) = Tuple(1, 2);
            Unit = Unit;
            _ = (left, right);
            (..) = (left, right);
        }",
    )
}

#[test]
fn test_expr_assign_op() {
    run_test(
        "
        fn f() {
            let mut x = 0;
            x += 1;
        }",
    )
}

#[test]
fn test_expr_field() {
    run_test(
        "
        struct S { x: i32 }
        fn f() {
            S { x: 1 }.x;
        }",
    )
}

#[test]
fn test_expr_range() {
    run_test(
        "
        fn f() {
            0..10;
            0..=10;
            ..10;
            ..=10;
            0..;
            ..;
        }",
    )
}

#[test]
fn test_expr_addr_of() {
    run_test(
        "
        fn f() {
            let x = 0;
            &x;
        }",
    )
}

#[test]
fn test_expr_return() {
    run_test(
        "
        fn f() -> i32 {
            return 0;
        }",
    )
}

#[test]
fn test_expr_struct() {
    run_test(
        "
        struct S { x: i32, y: i32 }
        fn f() {
            let s = S { x: 1, y: 2 };
            S { x: 3, ..s };
        }",
    )
}

#[test]
fn test_expr_repeat() {
    run_test(
        "
        fn f() {
            [1; 10];
        }",
    )
}

#[test]
fn test_expr_paren() {
    run_test(
        "
        fn f() {
            (1);
        }",
    )
}

#[test]
fn test_expr_binary() {
    run_test(
        "
        fn f() {
            ((1 + 2) < (3 - 4)) && ((5 * 6) < (7 / 8)) ||
                ((1 << 2) < (3 >> 4)) && ((5 | 6) < (7 & 8));
        }",
    )
}

#[test]
fn test_stmt_let() {
    run_test(
        "
        fn f() {
            let Some(x) = Some(0) else { return };
        }",
    )
}

#[test]
fn test_stmt_item() {
    run_test(
        "
        fn f() {
            static mut X: i32 = 0;
        }",
    )
}

#[test]
fn test_stmt_expr() {
    run_test(
        "
        fn f() {
            if true {} else {}
            0;
        }",
    )
}

#[test]
fn test_qpath() {
    run_test(
        "
        trait T<V> {
            type A;
        }
        struct S;
        impl<V> T<V> for S {
            type A = X<V>;
        }
        struct X<V> { x: V }
        fn f() {
            <S as T<i32>>::A { x: 0 };
            X::<i32> { x: 0 };
        }",
    )
}

#[test]
fn test_qpath_explicit_self_types() {
    run_test(
        "
        fn f(values: &[i32]) {
            <[i32]>::len(values);
            <[_]>::into_vec(Box::new([1i32, 2]));
            <&[i32]>::clone(&values);
            <[i32; 2]>::map([1, 2], |value| value + 1);
            <i32>::abs(-1);
            <Vec<i32>>::new();
            Vec::<i32>::new();
        }",
    )
}

#[test]
fn test_qpath_associated_type_prefixes() {
    run_test(
        "
        trait Outer { type Inner: Default; }
        fn f<T: Outer>() {
            <T as Outer>::Inner::default();
            T::Inner::default();
            <T::Inner>::default();
            <<T as Outer>::Inner>::default();
        }",
    )
}

#[test]
fn test_qpath_vec_macro_expansion() {
    run_test("fn f() -> Box<[i32]> { vec![0i32].into_boxed_slice() }")
}

#[test]
fn qualified_paths_keep_self_type_and_associated_segment_identities() {
    let source = "
        trait Outer { type Inner: Default; }
        fn f(values: &[i32]) {
            <[i32]>::len(values);
            <[_]>::into_vec(Box::new([0i32]));
            <&[i32]>::clone(&values);
            <i32>::abs(-1);
            <Vec<i32>>::new();
            Vec::<i32>::new();
            <i32 as Default>::default();
            vec![0i32].into_boxed_slice();
        }
        fn g<T: Outer>() {
            <T as Outer>::Inner::default();
            T::Inner::default();
            <T::Inner>::default();
        }";
    compilation::run_compiler_on_str(source, |tcx| {
        let expanded_crate = ast::expanded_ast(tcx);
        for expanded in [false, true] {
            let mut krate = if expanded {
                expanded_crate.clone()
            } else {
                ast::parse_crate(source.to_owned())
            };
            let mut mapper = AstToHirMapper::new(tcx);
            mapper.map_crate_to_mod(&mut krate, tcx.hir_root_module(), expanded);
            struct Check<'a, 'tcx> {
                mapping: &'a AstToHir,
                tcx: rustc_middle::ty::TyCtxt<'tcx>,
                explicit: usize,
                implicit: usize,
                projected: usize,
                resolved: usize,
            }
            impl<'ast> Visitor<'ast> for Check<'_, '_> {
                fn visit_expr(&mut self, expression: &'ast Expr) {
                    if let ExprKind::Path(qself, path) = &expression.kind {
                        let mapped = self.mapping.get_expr(expression.id, self.tcx).unwrap();
                        let hir::ExprKind::Path(hqpath) = mapped.kind else { panic!() };
                        let associated = match hqpath {
                            hir::QPath::TypeRelative(ty, segment) => {
                                assert!(!self.mapping.path_span_to_res.contains_key(&path.span));
                                if let Some(qself) = qself {
                                    let self_ty = if qself.position == 0 {
                                        assert_eq!(path.segments.len(), 1);
                                        self.explicit += 1;
                                        ty
                                    } else {
                                        let hir::TyKind::Path(hir::QPath::Resolved(
                                            Some(self_ty),
                                            prefix,
                                        )) = ty.kind
                                        else {
                                            panic!()
                                        };
                                        assert_eq!(path.segments.len(), prefix.segments.len() + 1);
                                        self.projected += 1;
                                        self_ty
                                    };
                                    assert_eq!(
                                        self.mapping.local_map[&qself.ty.id],
                                        self_ty.hir_id
                                    );
                                } else {
                                    self.implicit += 1;
                                }
                                Some(segment)
                            }
                            hir::QPath::Resolved(Some(self_ty), hpath) => {
                                let qself = qself.as_ref().unwrap();
                                assert_eq!(self.mapping.local_map[&qself.ty.id], self_ty.hir_id);
                                assert_eq!(self.mapping.path_span_to_res[&path.span], hpath.res);
                                self.resolved += 1;
                                hpath.segments.last()
                            }
                            _ => None,
                        };
                        if let Some(associated) = associated {
                            let last = path.segments.last().unwrap();
                            assert_eq!(self.mapping.local_map[&last.id], associated.hir_id);
                            let rustc_hir::def::Res::Def(_, did) = self
                                .tcx
                                .typeck(mapped.hir_id.owner)
                                .qpath_res(&hqpath, mapped.hir_id)
                            else {
                                panic!()
                            };
                            assert_eq!(last.ident.name, self.tcx.item_name(did));
                        }
                    }
                    visit::walk_expr(self, expression);
                }
            }
            let mut check = Check {
                mapping: &mapper.ast_to_hir,
                tcx,
                explicit: 0,
                implicit: 0,
                projected: 0,
                resolved: 0,
            };
            check.visit_crate(&krate);
            assert!(check.explicit >= 6);
            assert!(check.implicit >= 2);
            assert!(check.projected >= 1);
            assert!(check.resolved >= 1);
        }
    })
    .unwrap();
}

#[test]
fn test_pat_binding() {
    run_test(
        "
        fn f() {
            match Some(0) {
                x @ Some(y) => {}
                _ => {}
            }
        }",
    )
}

#[test]
fn test_pat_binding_expr() {
    run_test(
        "
        struct S;
        fn f() {
            match S {
                S => {}
            }
        }",
    )
}

#[test]
fn test_pat_struct() {
    run_test(
        "
        fn f() {
            struct S { x: i32, y: i32, z: i32 }
            match (S { x: 0, y: 1, z: 2 }) {
                S { x, y: yy, .. } => {}
            }
        }",
    )
}

#[test]
fn test_pat_tuple_struct() {
    run_test(
        "
        fn f() {
            struct S(i32, i32, i32);
            match S(0, 1, 2) {
                S(0, 0, 0) => {}
                S(0, .., 1) => {}
                S(.., 0, 2) => {}
                S(.., 3) => {}
                S(1, 0, ..) => {}
                S(2, ..) => {}
                S(..) => {}
            }
        }",
    )
}

#[test]
fn test_pat_or() {
    run_test(
        "
        fn f() {
            match 0 {
                -1 | 0 | 1 => {}
                _ => {}
            }
        }",
    )
}

#[test]
fn test_pat_path() {
    run_test(
        "
        trait T<V> {
            type A;
        }
        struct S;
        impl<V> T<V> for S {
            type A = X<V>;
        }
        struct X<V> { x: V }
        fn f() {
            match (X::<i32> { x: 0 }) {
                <S as T<i32>>::A { x: 0 } => {}
            }
        }",
    )
}

#[test]
fn test_pat_tuple() {
    run_test(
        "
        fn f() {
            match (0, 1, 2) {
                (0, 0, 0) => {}
                (0, .., 1) => {}
                (.., 0, 2) => {}
                (.., 3) => {}
                (1, 0, ..) => {}
                (2, ..) => {}
                (..) => {}
            }
        }",
    )
}

#[test]
fn test_pat_box() {
    run_test(
        "
        fn f() {
            match Box::new(0) {
                box x => {}
            }
        }",
    )
}

#[test]
fn test_pat_ref() {
    run_test(
        "
        fn f() {
            match 0 {
                ref x => {}
            }
        }",
    )
}

#[test]
fn test_pat_range() {
    run_test(
        "
        fn f() {
            match 0 {
                0..10 => {}
                10.. => {}
                ..0 => {}
            }
        }",
    )
}

#[test]
fn test_pat_slice() {
    run_test(
        "
        fn f() {
            match [1, 2, 3].as_slice() {
                [0, 0, 0] => {}
                [0, .., 1] => {}
                [0, x @ .., 2] => {}
                [.., 3] => {}
                [x @ .., 4] => {}
                [1, ..] => {}
                [2, x @ ..] => {}
                [..] => {}
                [x @ ..] => {}
            }
        }",
    )
}

#[test]
fn test_pat_paren() {
    run_test(
        "
        fn f() {
            match 0 {
                (x) => {}
            }
        }",
    )
}

#[test]
fn test_ty_slice() {
    run_test(
        "
        fn f<'a>(x: &'a [i32]) {}
        ",
    )
}

#[test]
fn test_ty_array() {
    run_test(
        "
        fn f(x: [i32; 3]) {}
        ",
    )
}

#[test]
fn test_type_and_const_generic_array_paths() {
    run_test("fn identity<T, const N: usize>(values: [T; N]) -> [T; N] { values }");
}

#[test]
fn test_ty_ptr() {
    run_test(
        "
        fn f(x: *mut i32, y: *const i32) {}
        ",
    )
}

#[test]
fn test_ty_ref() {
    run_test(
        "
        fn f<'a>(x: &'a mut i32, y: &'a i32) {}
        ",
    )
}

#[test]
fn test_ty_bare_fn() {
    run_test(
        "
        struct S<'a>(&'a i32);
        fn f(x: fn (i32, i32, S) -> i32) {}
        ",
    )
}

#[test]
fn test_ty_unsafe_binder() {
    run_test(
        "
        fn f(x: unsafe<'a> &'a ()) {}
        ",
    )
}

#[test]
fn test_ty_never() {
    run_test(
        "
        fn f() -> ! { loop {} }
        ",
    )
}

#[test]
fn test_ty_tup() {
    run_test(
        "
        fn f(x: (i32, i32, i32)) {}
        ",
    )
}

#[test]
fn test_ty_path() {
    run_test(
        "
        struct S<T>(T);
        fn f(x: S<i32>) {}
        ",
    )
}

#[test]
fn test_ty_trait_object() {
    run_test(
        "
        trait A {}
        fn f(x: Box<dyn A + Send + 'static>) {}
        ",
    )
}

#[test]
fn test_ty_impl_trait() {
    run_test(
        "
        fn f() -> impl Send + 'static { 1 }
        ",
    )
}

#[test]
fn test_ty_impl_trait_param() {
    run_test(
        "
        trait A {}
        fn f(x: impl A + Send + 'static) {}
        ",
    )
}

#[test]
fn test_ty_impl_trait_in_inherent_methods() {
    run_test(
        r#"
        struct Rgb<T> { red: T, green: T, blue: T }
        impl<T> Rgb<T> {
            fn map<U>(self, mut f: impl FnMut(T) -> U) -> Rgb<U> {
                Rgb { red: f(self.red), green: f(self.green), blue: f(self.blue) }
            }
            fn visit(&self, visitor: &mut impl FnMut(&T, i32)) {
                visitor(&self.red, 0);
            }
        }
    "#,
    );
}

#[test]
fn test_ty_impl_trait_in_trait_methods() {
    run_test(
        r#"
        trait Reader {
            fn required<'a>(&self, value: impl AsRef<[u8]> + 'a) -> usize;
            fn provided(&self, value: impl AsRef<[u8]>) -> usize {
                value.as_ref().len()
            }
        }
        struct Buffer;
        impl Reader for Buffer {
            fn required<'a>(&self, value: impl AsRef<[u8]> + 'a) -> usize {
                value.as_ref().len()
            }
        }
    "#,
    );
}

#[test]
fn test_generics() {
    run_test(
        "
        fn f<'a, 'b: 'a, T: Copy, const A: bool>(x: &'a &'b T) where T: Send, 'b: 'static {}
        ",
    )
}

#[test]
fn test_generic_args_parenthesized() {
    run_test(
        "
        fn f<F: Fn(), G: Fn(u32), H: Fn(u32) -> u32>(f: F, g: G, h: H) {}
        ",
    )
}

#[test]
fn test_assoc_item_constraint_kind_equality() {
    run_test(
        "
        trait T<A> {
            type X;
        }
        fn f<A: T<i32, X = i32>>(a: A) {}
        ",
    )
}

#[test]
fn test_stmt_mac_call_asm() {
    run_test(
        r#"
        fn f(a: i32, b: i32) -> i32 {
            let mut sum = a;
            unsafe {
                std::arch::asm!(
                    "add {sum}, {b}",
                    sum = inout(reg) sum,
                    b   = in(reg) b,
                    options(pure, nomem, nostack),
                );
            }
            sum
        }"#,
    )
}

#[test]
fn test_expr_mac_call_format_0() {
    run_test(
        r#"
        fn f(x: i32) {
            format!("");
        }"#,
    )
}

#[test]
fn test_expr_mac_call_format_0_lit() {
    run_test(
        r#"
        fn f(x: i32) {
            format!("{}", 1);
        }"#,
    )
}

#[test]
fn test_expr_mac_call_format_1() {
    run_test(
        r#"
        fn f(x: i32) {
            format!("{}", x);
        }"#,
    )
}

#[test]
fn test_expr_mac_call_format_1_lit() {
    run_test(
        r#"
        fn f(x: i32) {
            format!("{} {}", x + x, 1);
        }"#,
    )
}

#[test]
fn test_expr_mac_call_format_2() {
    run_test(
        r#"
        fn f(x: i32) {
            format!("{} {}", x + x, x);
        }"#,
    )
}

#[test]
fn test_expr_mac_call_format_2_lit() {
    run_test(
        r#"
        fn f(x: i32) {
            format!("{} {} {} {}", x + x, 1, x, 1);
        }"#,
    )
}

#[test]
fn test_expr_mac_call_format_3() {
    run_test(
        r#"
        fn f(x: i32) {
            format!("{} {} {}", x + x, x, x);
        }"#,
    )
}

#[test]
fn test_expr_mac_call_format_3_lit() {
    run_test(
        r#"
        fn f(x: i32) {
            format!("{} {} {} {} {} {}", x, 1, x, 1, x, 1);
        }"#,
    )
}

#[test]
fn test_format_args_map_each_operand() {
    let source = r#"
        fn f(pointer: *const i32, value: i32, width: usize) {
            if value < 0 {
                unreachable!("a full simplex cannot grow");
            }
            format!("{}", format_args!("{:p}", pointer));
            format!("{2:width$} {1} {0:x}", 42, "literal", value, width = width);
            format!("{0:x} {0}", 7);
        }"#;

    struct Operands<'ast>(Vec<&'ast Expr>);
    impl<'ast> Visitor<'ast> for Operands<'ast> {
        fn visit_expr(&mut self, expr: &'ast Expr) {
            if let ExprKind::FormatArgs(format_args) = &expr.kind {
                self.0.extend(
                    format_args
                        .arguments
                        .all_args()
                        .iter()
                        .map(|argument| &*argument.expr),
                );
            }
            visit::walk_expr(self, expr);
        }
    }

    compilation::run_compiler_on_str(source, |tcx| {
        let mut krate = ast::expanded_ast(tcx);
        let mapping = ast::make_ast_to_hir(&mut krate, tcx);
        let mut operands = Operands(Vec::new());
        operands.visit_crate(&krate);
        assert_eq!(operands.0.len(), 8);
        for operand in operands.0 {
            let mapped = mapping.get_expr(operand.id, tcx).unwrap();
            assert!(
                operand.span.source_equal(mapped.span),
                "{operand:?} mapped to {mapped:?}"
            );
            if matches!(operand.kind, ExprKind::Lit(_)) {
                assert!(matches!(mapped.kind, hir::ExprKind::Lit(_)));
            }
        }
    })
    .unwrap();
}

#[test]
fn test_expr_mac_call() {
    run_test(
        r#"
        fn f() {
            let _ = panic!();
            let _ = unreachable!();
        }
        "#,
    )
}

#[test]
fn test_stmt_mac_call() {
    run_test(
        r#"
        fn f() {
            1;
            panic!();
            1;
            unreachable!();
            1;
        }
        "#,
    )
}

#[test]
fn test_generic_arg_infer() {
    run_test(
        "
        fn g<T>(x: T) {}
        fn f() {
            g::<_>(0);
        }
        ",
    )
}

#[test]
fn test_adjustment_deref_some() {
    run_test(
        "
        struct S(i32);
        impl std::ops::Deref for S {
            type Target = i32;
            fn deref(&self) -> &Self::Target {
                &self.0
            }
        }
        fn f() {
            S(0).overflowing_add(1);
        }
        ",
    )
}

#[test]
fn test_adjustment_borrow_raw_ptr() {
    run_test(
        "
        fn f() {
            let p: *mut i32 = &mut 0;
        }
        ",
    )
}

#[test]
fn test_adjustment_pointer() {
    run_test(
        "
        trait T {}
        struct S;
        impl T for S {}
        fn f() {
            let x: &dyn T = &S;
        }
        ",
    )
}
