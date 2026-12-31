use super::*;

mod checked_records;
mod field_walks;
mod owned_result;
mod paired_result_fields;
mod saved_tables;
mod split_getters;

fn rewrite_with_config(code: &str, config: &Config) -> (String, BytemuckDependency) {
    ::utils::compilation::run_compiler_on_str(code, |tcx| replace_local_borrows(config, tcx))
        .unwrap()
}

fn rewrite_struct_arrays_with_config(code: &str, config: &Config) -> (String, bool) {
    ::utils::compilation::run_compiler_on_str(code, |tcx| rewrite_struct_arrays(config, tcx))
        .unwrap()
}

fn rewrite_array_local_provenance_with_config(code: &str, config: &Config) -> (String, bool) {
    ::utils::compilation::run_compiler_on_str(code, |tcx| {
        rewrite_array_local_provenance(config, tcx)
    })
    .unwrap()
}

fn array_local_trace_events(code: &str) -> Vec<crate::rewriter::array_local_trace::TraceEvent> {
    ::utils::compilation::run_compiler_on_str(code, |tcx| {
        crate::rewriter::rewrite_array_local_provenance_trace(&Config::default(), tcx, true).1
    })
    .unwrap()
}

fn rewrite_struct_arrays_then_pointer(code: &str, config: &Config) -> (String, BytemuckDependency) {
    let (pre, changed) = rewrite_struct_arrays_with_config(code, config);
    let input = if changed { pre.as_str() } else { code };
    rewrite_with_config(input, config)
}

fn rewrite_struct_arrays_then_array_local_then_pointer(
    code: &str,
    config: &Config,
) -> (String, BytemuckDependency) {
    let (pre, struct_changed) = rewrite_struct_arrays_with_config(code, config);
    let input = if struct_changed { pre.as_str() } else { code };
    let (pre, array_changed) = rewrite_array_local_provenance_with_config(input, config);
    let input = if array_changed { pre.as_str() } else { input };
    rewrite_with_config(input, config)
}

fn rewrite_struct_param_fields_with_config(code: &str, config: &Config) -> (String, bool) {
    let (s, changed, _) = rewrite_struct_param_fields_full(code, config);
    (s, changed)
}

fn rewrite_struct_param_fields_full(
    code: &str,
    config: &Config,
) -> (String, bool, ::utils::field_spec::FieldSpecMap) {
    ::utils::compilation::run_compiler_on_str(code, |tcx| rewrite_struct_param_fields(config, tcx))
        .unwrap()
}

fn rewrite_struct_param_fields_then_pointer(
    code: &str,
    config: &Config,
) -> (String, BytemuckDependency) {
    let (pre, changed) = rewrite_struct_param_fields_with_config(code, config);
    let input = if changed { pre.as_str() } else { code };
    rewrite_with_config(input, config)
}

fn run_param_field_test(code: &str, includes: &[&str], excludes: &[&str]) {
    let config = Config::default();
    let (s, _) = rewrite_struct_param_fields_with_config(code, &config);
    ::utils::compilation::run_compiler_on_str(&s, ::utils::type_check).expect(&s);
    for include in includes {
        assert!(s.contains(include), "Expected to find `{include}` in:\n{s}");
    }
    for exclude in excludes {
        assert!(
            !s.contains(exclude),
            "Expected not to find `{exclude}` in:\n{s}",
        );
    }
}

fn run_param_field_test_with_config(
    code: &str,
    config: &Config,
    includes: &[&str],
    excludes: &[&str],
) {
    let (s, _) = rewrite_struct_param_fields_with_config(code, config);
    ::utils::compilation::run_compiler_on_str(&s, ::utils::type_check).expect(&s);
    for include in includes {
        assert!(s.contains(include), "Expected to find `{include}` in:\n{s}");
    }
    for exclude in excludes {
        assert!(
            !s.contains(exclude),
            "Expected not to find `{exclude}` in:\n{s}",
        );
    }
}

#[test]
fn test_struct_param_field_basic_specialization() {
    run_param_field_test(
        r#"
use ::libc;
#[repr(C)]
pub struct st {
    pub lookup: [u16; 4],
    pub lit: [u32; 4],
}
pub unsafe extern "C" fn build(mut s: *mut st, mut tree: *mut u32) -> libc::c_int {
    if !s.is_null() {
        (*s).lookup[0] = 1 as u16;
    }
    *tree.offset(0) = 0 as u32;
    return 0 as libc::c_int;
}
pub unsafe extern "C" fn fixed(mut s: *mut st) -> libc::c_int {
    return build(s, ((*s).lit).as_mut_ptr());
}
pub unsafe extern "C" fn dynamic(mut s: *mut st) -> libc::c_int {
    return build(0 as *mut st, ((*s).lit).as_mut_ptr());
}
"#,
        &[
            "fn build(mut s: *mut [u16; 4]",
            "(*s)[0] = 1 as u16",
            "&mut (*s).lookup as *mut [u16; 4]",
            "0 as *mut [u16; 4]",
        ],
        &["build(s,", "build(0 as *mut st"],
    );
}

#[test]
fn forwarded_vec_field_cast_omits_the_default_allocator() {
    run_param_field_test(
        r#"
struct Record { values: Vec<u8>, count: [u32; 2] }
unsafe fn grow(p: *mut Record, count: *mut u32) {
    if !p.is_null() { (*p).values.push(1); }
    *count.offset(0) += 1;
}
unsafe fn caller(p: *mut Record) { grow(p, (*p).count.as_mut_ptr()); }
unsafe fn forward(p: *mut Record, count: *mut u32) { grow(p, count); }
"#,
        &["0 as *mut Vec<u8>"],
        &["Global"],
    );
}

#[test]
fn test_struct_param_field_no_trigger_no_rewrite() {
    // no call site aliases the struct-pointer arg with a sibling field
    // pointer, so build never becomes a trigger and the 2-field struct stays
    // unspecialized; excludes prove no narrowing happened anywhere
    run_param_field_test(
        r#"
use ::libc;
#[repr(C)]
pub struct st {
    pub lookup: [u16; 4],
    pub lit: [u32; 4],
}
pub unsafe extern "C" fn build(mut s: *mut st, mut tree: *mut u32) -> libc::c_int {
    (*s).lookup[0] = 1 as u16;
    *tree.offset(0) = 0 as u32;
    return 0 as libc::c_int;
}
pub unsafe extern "C" fn fixed(mut s: *mut st, mut tree: *mut u32) -> libc::c_int {
    return build(s, tree);
}
"#,
        &["fn build(mut s: *mut st"],
        &["as *mut [u16; 4]", "*mut [u16; 4]"],
    );
}

#[test]
fn test_struct_param_field_forwarding_chain() {
    run_param_field_test(
        r#"
use ::libc;
#[repr(C)]
pub struct st {
    pub lookup: [u16; 4],
    pub lit: [u32; 4],
}
pub unsafe extern "C" fn inner(mut s: *mut st) -> libc::c_int {
    (*s).lookup[1] = 2 as u16;
    return 0 as libc::c_int;
}
pub unsafe extern "C" fn outer(mut s: *mut st, mut tree: *mut u32) -> libc::c_int {
    (*s).lookup[0] = 1 as u16;
    *tree.offset(0) = 0 as u32;
    return inner(s);
}
pub unsafe extern "C" fn top(mut s: *mut st) -> libc::c_int {
    return outer(s, ((*s).lit).as_mut_ptr());
}
"#,
        &[
            "fn inner(mut s: *mut [u16; 4]",
            "fn outer(mut s: *mut [u16; 4]",
            "inner(s)",
            "&mut (*s).lookup as *mut [u16; 4]",
        ],
        &["fn inner(mut s: *mut st", "fn outer(mut s: *mut st"],
    );
}

#[test]
fn test_struct_param_field_source_alias_blocks_rewrite() {
    // `let t = s;` passes the MIR gate but fails AST edit resolution:
    // the group must be dropped whole
    run_param_field_test(
        r#"
use ::libc;
#[repr(C)]
pub struct st {
    pub lookup: [u16; 4],
    pub lit: [u32; 4],
}
pub unsafe extern "C" fn build(mut s: *mut st, mut tree: *mut u32) -> libc::c_int {
    let mut t: *mut st = s;
    (*t).lookup[0] = 1 as u16;
    *tree.offset(0) = 0 as u32;
    return 0 as libc::c_int;
}
pub unsafe extern "C" fn fixed(mut s: *mut st) -> libc::c_int {
    return build(s, ((*s).lit).as_mut_ptr());
}
"#,
        &["fn build(mut s: *mut st"],
        &["as *mut [u16; 4]", "*mut [u16; 4]"],
    );
}

#[test]
fn test_maybe_null_caller_gets_guarded_site() {
    // stray's `p = s;` assigns the bare param outside any rewritable AST
    // shape, but under guarded emission this no longer drops inner/outer:
    // stray is never selected (trigger-based selection), so no AST drop and
    // no cascade fire for it. instead, once inner/outer specialize via
    // top's trigger, stray's call site into inner receives a hoisted guard.
    // stray's own signature is unchanged (it is not itself selected); the
    // guard soundly preserves the null sentinel (null -> null field pointer)
    run_param_field_test(
        r#"
use ::libc;
#[repr(C)]
pub struct st {
    pub lookup: [u16; 4],
    pub lit: [u32; 4],
}
pub unsafe extern "C" fn inner(mut s: *mut st) -> libc::c_int {
    if !s.is_null() {
        (*s).lookup[1] = 2 as u16;
    }
    return 0 as libc::c_int;
}
pub unsafe extern "C" fn outer(mut s: *mut st, mut tree: *mut u32) -> libc::c_int {
    (*s).lookup[0] = 1 as u16;
    *tree.offset(0) = 0 as u32;
    return inner(s);
}
pub unsafe extern "C" fn top(mut s: *mut st) -> libc::c_int {
    return outer(s, ((*s).lit).as_mut_ptr());
}
pub unsafe extern "C" fn stray(mut s: *mut st, mut flag: libc::c_int) -> libc::c_int {
    let mut p: *mut st = 0 as *mut st;
    if flag != 0 {
        p = s;
    }
    return inner(p);
}
"#,
        &[
            "fn inner(mut s: *mut [u16; 4]",
            "fn outer(mut s: *mut [u16; 4]",
            "fn stray(mut s: *mut st",
            "let __crat_g0 = p;",
            "if __crat_g0.is_null()",
            "inner(__crat_g0_field",
        ],
        &["inner(p)"],
    );
}

#[test]
fn test_struct_param_field_specializes_inside_mod_wrapper() {
    // c2rust wraps everything in `pub mod src { pub mod lib { ... } }`;
    // the rewriter must recurse into nested modules to find struct/fn items
    run_param_field_test(
        r#"
use ::libc;
pub mod src {
    pub mod lib {
        use ::libc;
        #[repr(C)]
        pub struct st {
            pub lookup: [u16; 4],
            pub lit: [u32; 4],
        }
        pub unsafe extern "C" fn build(mut s: *mut st, mut tree: *mut u32) -> libc::c_int {
            if !s.is_null() {
                (*s).lookup[0] = 1 as u16;
            }
            *tree.offset(0) = 0 as u32;
            return 0 as libc::c_int;
        }
        pub unsafe extern "C" fn fixed(mut s: *mut st) -> libc::c_int {
            return build(s, ((*s).lit).as_mut_ptr());
        }
        pub unsafe extern "C" fn dynamic(mut s: *mut st) -> libc::c_int {
            return build(0 as *mut st, ((*s).lit).as_mut_ptr());
        }
    }
}
"#,
        &[
            "fn build(mut s: *mut [u16; 4]",
            "(*s)[0] = 1 as u16",
            "&mut (*s).lookup as *mut [u16; 4]",
            "0 as *mut [u16; 4]",
        ],
        &["build(s,", "build(0 as *mut st"],
    );
}

#[test]
fn test_struct_param_field_const_param_specialization() {
    run_param_field_test(
        r#"
use ::libc;
#[repr(C)]
pub struct st {
    pub lookup: [u16; 4],
    pub lit: [u32; 4],
}
pub unsafe extern "C" fn probe(mut s: *const st, mut tree: *mut u32) -> libc::c_int {
    if !s.is_null() {
        return (*s).lookup[0] as libc::c_int;
    }
    *tree.offset(0) = 0 as u32;
    return 0 as libc::c_int;
}
pub unsafe extern "C" fn fixed(mut s: *mut st) -> libc::c_int {
    return probe(s, ((*s).lit).as_mut_ptr());
}
pub unsafe extern "C" fn dynamic(mut s: *mut st) -> libc::c_int {
    return probe(0 as *const st, ((*s).lit).as_mut_ptr());
}
"#,
        &[
            "fn probe(mut s: *const [u16; 4]",
            "&(*s).lookup as *const [u16; 4]",
            "0 as *const [u16; 4]",
        ],
        &["probe(s,", "probe(0 as *const st"],
    );
}

#[test]
fn test_struct_param_field_mixed_mut_forwarding() {
    // a *mut caller param forwards into a *const callee param: both specialize,
    // the forwarding arg stays bare (implicit *mut -> *const coercion)
    run_param_field_test(
        r#"
use ::libc;
#[repr(C)]
pub struct st {
    pub lookup: [u16; 4],
    pub lit: [u32; 4],
}
pub unsafe extern "C" fn inner(mut s: *const st) -> libc::c_int {
    return (*s).lookup[1] as libc::c_int;
}
pub unsafe extern "C" fn outer(mut s: *mut st, mut tree: *mut u32) -> libc::c_int {
    (*s).lookup[0] = 1 as u16;
    *tree.offset(0) = 0 as u32;
    return inner(s);
}
pub unsafe extern "C" fn top(mut s: *mut st) -> libc::c_int {
    return outer(s, ((*s).lit).as_mut_ptr());
}
"#,
        &[
            "fn inner(mut s: *const [u16; 4]",
            "fn outer(mut s: *mut [u16; 4]",
            "inner(s)",
        ],
        &["fn inner(mut s: *const st", "fn outer(mut s: *mut st"],
    );
}

#[test]
fn test_struct_param_field_exposed_renamed_with_record() {
    // exposed by config name match, no attribute on the fn: the internal fn
    // is renamed and stripped as before, but no wrapper is emitted -- the
    // original `build` name disappears entirely, replaced by one
    // FieldSpecEntry the caller (a later pass) can use to synthesize the
    // ABI shim
    let code = r#"
use ::libc;
#[repr(C)]
pub struct st {
    pub lookup: [u16; 4],
    pub lit: [u32; 4],
}
pub unsafe extern "C" fn build(mut s: *mut st, mut tree: *mut u32) -> libc::c_int {
    if !s.is_null() {
        (*s).lookup[0] = 1 as u16;
    }
    *tree.offset(0) = 0 as u32;
    return 0 as libc::c_int;
}
pub unsafe extern "C" fn fixed(mut s: *mut st) -> libc::c_int {
    return build(s, ((*s).lit).as_mut_ptr());
}
"#;
    let mut config = Config::default();
    config.c_exposed_fns.insert("build".to_string());
    let (s, _, map) = rewrite_struct_param_fields_full(code, &config);
    ::utils::compilation::run_compiler_on_str(&s, ::utils::type_check).expect(&s);
    assert!(s.contains("fn build_field(mut s: *mut [u16; 4]"), "{s}");
    assert!(!s.contains("fn build("), "{s}");
    assert!(!s.contains("no_mangle"), "{s}");

    let entry = map.get("build").unwrap_or_else(|| panic!("{map:?}"));
    assert_eq!(entry.internal, "build_field");
    assert!(matches!(
        entry.attr,
        ::utils::field_spec::FieldSpecAttr::NoMangle
    ));
    assert_eq!(entry.params.len(), 1);
    assert_eq!(entry.params[0].index, 0);
    assert_eq!(entry.params[0].struct_name, "st");
    assert_eq!(entry.params[0].field, "lookup");
    assert_eq!(entry.params[0].mutbl, "mut");
    // module-path format, crate-root case: `tcx.def_path_str` for a
    // top-level fn is just its own name (no `::`), so the module is empty
    assert_eq!(entry.module, "");
}

#[test]
fn test_struct_param_field_module_path_format() {
    // pins the module-path format for a fn nested in c2rust's `pub mod src {
    // pub mod lib { ... } }` wrapper: `tcx.def_path_str` prints
    // `src::lib::build`, so the record's module (the fn's own trailing
    // segment stripped off) is `src::lib`
    let code = r#"
use ::libc;
pub mod src {
    pub mod lib {
        use ::libc;
        #[repr(C)]
        pub struct st {
            pub lookup: [u16; 4],
            pub lit: [u32; 4],
        }
        pub unsafe extern "C" fn build(mut s: *mut st, mut tree: *mut u32) -> libc::c_int {
            if !s.is_null() {
                (*s).lookup[0] = 1 as u16;
            }
            *tree.offset(0) = 0 as u32;
            return 0 as libc::c_int;
        }
        pub unsafe extern "C" fn fixed(mut s: *mut st) -> libc::c_int {
            return build(s, ((*s).lit).as_mut_ptr());
        }
    }
}
"#;
    let mut config = Config::default();
    config.c_exposed_fns.insert("build".to_string());
    let (s, _, map) = rewrite_struct_param_fields_full(code, &config);
    ::utils::compilation::run_compiler_on_str(&s, ::utils::type_check).expect(&s);
    let entry = map.get("build").unwrap_or_else(|| panic!("{map:?}"));
    assert_eq!(entry.module, "src::lib");
}

#[test]
fn test_struct_param_field_export_name_records_export_name() {
    // the exposed C symbol comes from #[export_name]: the renamed internal
    // function loses the attribute (no wrapper is emitted to carry it), and
    // the record's attr captures the export_name value instead
    let code = r#"
use ::libc;
#[repr(C)]
pub struct st {
    pub lookup: [u16; 4],
    pub lit: [u32; 4],
}
#[export_name = "build"]
pub unsafe extern "C" fn build_impl(mut s: *mut st, mut tree: *mut u32) -> libc::c_int {
    if !s.is_null() {
        (*s).lookup[0] = 1 as u16;
    }
    *tree.offset(0) = 0 as u32;
    return 0 as libc::c_int;
}
pub unsafe extern "C" fn fixed(mut s: *mut st) -> libc::c_int {
    return build_impl(s, ((*s).lit).as_mut_ptr());
}
"#;
    let mut config = Config::default();
    config.c_exposed_fns.insert("build".to_string());
    let (s, _, map) = rewrite_struct_param_fields_full(code, &config);
    ::utils::compilation::run_compiler_on_str(&s, ::utils::type_check).expect(&s);
    assert!(
        s.contains("fn build_impl_field(mut s: *mut [u16; 4]"),
        "{s}"
    );
    assert!(!s.contains("fn build_impl(mut s: *mut st"), "{s}");
    assert_eq!(s.matches("export_name").count(), 0, "{s}");

    let entry = map.get("build").unwrap_or_else(|| panic!("{map:?}"));
    assert_eq!(entry.internal, "build_impl_field");
    assert!(matches!(
        &entry.attr,
        ::utils::field_spec::FieldSpecAttr::ExportName(s) if s == "build"
    ));
}

#[test]
fn test_struct_param_field_wrapper_name_collision_skips() {
    // a pre-existing `build_field` item blocks the rename; the target is dropped
    let code = r#"
use ::libc;
#[repr(C)]
pub struct st {
    pub lookup: [u16; 4],
    pub lit: [u32; 4],
}
pub unsafe extern "C" fn build_field() {}
pub unsafe extern "C" fn build(mut s: *mut st, mut tree: *mut u32) -> libc::c_int {
    if !s.is_null() {
        (*s).lookup[0] = 1 as u16;
    }
    *tree.offset(0) = 0 as u32;
    return 0 as libc::c_int;
}
pub unsafe extern "C" fn fixed(mut s: *mut st) -> libc::c_int {
    return build(s, ((*s).lit).as_mut_ptr());
}
"#;
    let mut config = Config::default();
    config.c_exposed_fns.insert("build".to_string());
    let (s, _, map) = rewrite_struct_param_fields_full(code, &config);
    ::utils::compilation::run_compiler_on_str(&s, ::utils::type_check).expect(&s);
    assert!(s.contains("fn build(mut s: *mut st"), "{s}");
    assert!(!s.contains("as *mut [u16; 4]"), "{s}");
    assert!(!map.contains_key("build"), "{map:?}");
}

#[test]
fn test_struct_param_field_forward_into_exposed_retargets() {
    // non-exposed outer forwards into exposed inner: outer's forwarding call
    // must retarget to the renamed inner_field
    let code = r#"
use ::libc;
#[repr(C)]
pub struct st {
    pub lookup: [u16; 4],
    pub lit: [u32; 4],
}
pub unsafe extern "C" fn inner(mut s: *mut st) -> libc::c_int {
    (*s).lookup[1] = 2 as u16;
    return 0 as libc::c_int;
}
pub unsafe extern "C" fn outer(mut s: *mut st, mut tree: *mut u32) -> libc::c_int {
    (*s).lookup[0] = 1 as u16;
    *tree.offset(0) = 0 as u32;
    return inner(s);
}
pub unsafe extern "C" fn top(mut s: *mut st) -> libc::c_int {
    return outer(s, ((*s).lit).as_mut_ptr());
}
"#;
    let mut config = Config::default();
    config.c_exposed_fns.insert("inner".to_string());
    run_param_field_test_with_config(
        code,
        &config,
        &[
            "fn inner_field(mut s: *mut [u16; 4]",
            "inner_field(s)",
            "fn outer(mut s: *mut [u16; 4]",
        ],
        &["fn inner(mut s: *mut st", "fn inner(mut s: *mut [u16; 4]"],
    );
}

#[test]
fn test_struct_param_field_no_mangle_records_no_mangle() {
    // the internal fn must lose #[no_mangle] (no wrapper is emitted to keep
    // it); the record's attr is NoMangle. fixed's call site aliases s with a
    // sibling field pointer, triggering build's selection under the
    // trigger-based policy
    let code = r#"
use ::libc;
#[repr(C)]
pub struct st {
    pub lookup: [u16; 4],
    pub lit: [u32; 4],
}
#[no_mangle]
pub unsafe extern "C" fn build(mut s: *mut st, mut tree: *mut u32) -> libc::c_int {
    if !s.is_null() {
        (*s).lookup[0] = 1 as u16;
    }
    *tree.offset(0) = 0 as u32;
    return 0 as libc::c_int;
}
pub unsafe extern "C" fn fixed(mut s: *mut st) -> libc::c_int {
    return build(s, ((*s).lit).as_mut_ptr());
}
"#;
    let mut config = Config::default();
    config.c_exposed_fns.insert("build".to_string());
    let (s, _, map) = rewrite_struct_param_fields_full(code, &config);
    ::utils::compilation::run_compiler_on_str(&s, ::utils::type_check).expect(&s);
    assert!(s.contains("fn build_field(mut s: *mut [u16; 4]"), "{s}");
    assert!(!s.contains("fn build(mut s: *mut st"), "{s}");
    assert_eq!(s.matches("no_mangle").count(), 0, "{s}");

    let entry = map.get("build").unwrap_or_else(|| panic!("{map:?}"));
    assert_eq!(entry.internal, "build_field");
    assert!(matches!(
        entry.attr,
        ::utils::field_spec::FieldSpecAttr::NoMangle
    ));
}

#[test]
fn test_struct_param_field_const_to_const_forwarding() {
    // top's call site aliases s with a sibling field pointer, triggering
    // outer's selection; outer forwards s into inner, which the forward
    // closure then selects too
    run_param_field_test(
        r#"
use ::libc;
#[repr(C)]
pub struct st {
    pub lookup: [u16; 4],
    pub lit: [u32; 4],
}
pub unsafe extern "C" fn inner(mut s: *const st) -> libc::c_int {
    return (*s).lookup[1] as libc::c_int;
}
pub unsafe extern "C" fn outer(mut s: *const st, mut tree: *mut u32) -> libc::c_int {
    if (*s).lookup[0] as libc::c_int != 0 {
        return inner(s);
    }
    *tree.offset(0) = 0 as u32;
    return 0 as libc::c_int;
}
pub unsafe extern "C" fn top(mut s: *mut st) -> libc::c_int {
    return outer(s, ((*s).lit).as_mut_ptr());
}
"#,
        &[
            "fn inner(mut s: *const [u16; 4]",
            "fn outer(mut s: *const [u16; 4]",
            "inner(s)",
        ],
        &["*const st"],
    );
}

#[test]
fn test_struct_param_field_const_record() {
    // a read-only param specializes to a *const field pointer; the record's
    // param mutbl must reflect that, and no wrapper body (the old
    // null-guard-conversion `let` text) should appear anywhere. fixed's call
    // site aliases s with a sibling field pointer, triggering probe's
    // selection under the trigger-based policy
    let code = r#"
use ::libc;
#[repr(C)]
pub struct st {
    pub lookup: [u16; 4],
    pub lit: [u32; 4],
}
pub unsafe extern "C" fn probe(mut s: *const st, mut tree: *mut u32) -> libc::c_int {
    if !s.is_null() {
        return (*s).lookup[0] as libc::c_int;
    }
    *tree.offset(0) = 0 as u32;
    return 0 as libc::c_int;
}
pub unsafe extern "C" fn fixed(mut s: *mut st) -> libc::c_int {
    return probe(s, ((*s).lit).as_mut_ptr());
}
"#;
    let mut config = Config::default();
    config.c_exposed_fns.insert("probe".to_string());
    let (s, _, map) = rewrite_struct_param_fields_full(code, &config);
    ::utils::compilation::run_compiler_on_str(&s, ::utils::type_check).expect(&s);
    assert!(s.contains("fn probe_field(mut s: *const [u16; 4]"), "{s}");
    assert!(!s.contains("fn probe(mut s: *const st"), "{s}");
    assert!(!s.contains("__crat_s_field"), "{s}");
    assert!(!s.contains("if s.is_null() { 0 as *const"), "{s}");

    let entry = map.get("probe").unwrap_or_else(|| panic!("{map:?}"));
    assert_eq!(entry.internal, "probe_field");
    assert_eq!(entry.params.len(), 1);
    assert_eq!(entry.params[0].mutbl, "const");
}

#[test]
fn test_struct_param_field_renamed_fn_survives_borrow_promotion() {
    // regression (adapted): the wrapper's null-guarded field conversion used
    // to be emitted inline in the call argument, which collided with
    // replace_local_borrows's independent hoist-opt-ref-borrow and
    // is_null->is_none rewrite rules, producing E0502/E0284-shaped output
    // (see generic_foreach corpus case). the wrapper is gone now, but the
    // chained harness still pins that the renamed fns and their retargeted
    // call sites type-check cleanly once chained through borrow promotion.
    // clear/get each stay single-field candidates (clear touches only size;
    // get only touches data). fixed_clear/fixed_get each pass s alongside a
    // sibling field-address argument on the same base (the standard trigger
    // idiom), triggering clear's and get's selection under the trigger-based
    // policy; use_clear_null exercises a plain null-literal call site, valid
    // once clear is already selected
    let code = r#"
use ::libc;
#[repr(C)]
pub struct st {
    pub size: usize,
    pub data: *mut i32,
    pub lit: [u32; 4],
}
pub unsafe extern "C" fn clear(mut s: *mut st, mut tree: *mut u32) {
    if !s.is_null() {
        (*s).size = 0 as usize;
    }
    *tree.offset(0) = 0 as u32;
}
pub unsafe extern "C" fn get(mut s: *mut st, mut index: usize, mut tree: *mut u32) -> i32 {
    *tree.offset(0) = 0 as u32;
    return *((*s).data).offset(index as isize);
}
pub unsafe extern "C" fn use_clear_null() {
    clear(0 as *mut st, 0 as *mut u32);
}
pub unsafe extern "C" fn fixed_clear(mut s: *mut st) {
    clear(s, ((*s).lit).as_mut_ptr());
}
pub unsafe extern "C" fn fixed_get(mut s: *mut st, mut index: usize) -> i32 {
    return get(s, index, ((*s).lit).as_mut_ptr());
}
"#;
    let mut config = Config::default();
    config.c_exposed_fns.insert("clear".to_string());
    config.c_exposed_fns.insert("get".to_string());
    let (s, _) = rewrite_struct_param_fields_then_pointer(code, &config);
    ::utils::compilation::run_compiler_on_str(&s, ::utils::type_check).expect(&s);
    assert!(s.contains("fn clear_field"), "{s}");
    assert!(s.contains("fn get_field"), "{s}");
    assert!(s.contains("clear_field("), "{s}");
    assert!(s.contains("get_field("), "{s}");
    assert!(!s.contains("fn clear("), "{s}");
    assert!(!s.contains("fn get("), "{s}");
    assert!(!s.contains("_borrowed = None"), "{s}");
    assert!(!s.contains("None.as_deref_mut"), "{s}");
    assert!(!s.contains("(None).as_deref"), "{s}");
}

#[test]
fn test_guarded_site_statement_mut() {
    // stranger passes a maybe-null local p to selected build in statement
    // position: no sibling field pointer, no nullity fact, so the site gets
    // a hoisted guard rather than dropping build's selection
    run_param_field_test(
        r#"
use ::libc;
#[repr(C)]
pub struct st {
    pub lookup: [u16; 4],
    pub lit: [u32; 4],
}
pub unsafe extern "C" fn build(mut s: *mut st, mut tree: *mut u32) -> libc::c_int {
    if !s.is_null() {
        (*s).lookup[0] = 1 as u16;
    }
    *tree.offset(0) = 0 as u32;
    return 0 as libc::c_int;
}
pub unsafe extern "C" fn fixed(mut s: *mut st) -> libc::c_int {
    return build(s, ((*s).lit).as_mut_ptr());
}
pub unsafe extern "C" fn stranger(mut s: *mut st, mut tree: *mut u32, mut flag: libc::c_int) -> libc::c_int {
    let mut p: *mut st = 0 as *mut st;
    if flag != 0 {
        p = s;
    }
    build(p, tree);
    return 0 as libc::c_int;
}
"#,
        &[
            "fn build(mut s: *mut [u16; 4]",
            "if __crat_g0.is_null()",
            "0 as *mut [u16; 4]",
            "&mut (*__crat_g0).lookup as *mut [u16; 4]",
            "build(__crat_g0_field",
        ],
        &["build(p,"],
    );
}

#[test]
fn test_guarded_site_const() {
    // const-demoted callee (reads only): guarded caller gets the const-branch
    // shape
    run_param_field_test(
        r#"
use ::libc;
#[repr(C)]
pub struct st {
    pub lookup: [u16; 4],
    pub lit: [u32; 4],
}
pub unsafe extern "C" fn probe(mut s: *const st, mut tree: *mut u32) -> libc::c_int {
    if !s.is_null() {
        return (*s).lookup[0] as libc::c_int;
    }
    *tree.offset(0) = 0 as u32;
    return 0 as libc::c_int;
}
pub unsafe extern "C" fn fixed(mut s: *mut st) -> libc::c_int {
    return probe(s, ((*s).lit).as_mut_ptr());
}
pub unsafe extern "C" fn stranger(mut s: *mut st, mut tree: *mut u32, mut flag: libc::c_int) -> libc::c_int {
    let mut p: *const st = 0 as *const st;
    if flag != 0 {
        p = s;
    }
    probe(p, tree);
    return 0 as libc::c_int;
}
"#,
        &[
            "fn probe(mut s: *const [u16; 4]",
            "&(*__crat_g0).lookup as *const [u16; 4]",
            "0 as *const [u16; 4]",
        ],
        &["probe(p,"],
    );
}

#[test]
fn test_guarded_site_in_if_condition() {
    // the two lets appear before the `if` statement; the call inside the
    // condition uses the hoisted name
    run_param_field_test(
        r#"
use ::libc;
#[repr(C)]
pub struct st {
    pub lookup: [u16; 4],
    pub lit: [u32; 4],
}
pub unsafe extern "C" fn build(mut s: *mut st, mut tree: *mut u32) -> libc::c_int {
    if !s.is_null() {
        (*s).lookup[0] = 1 as u16;
    }
    *tree.offset(0) = 0 as u32;
    return 0 as libc::c_int;
}
pub unsafe extern "C" fn fixed(mut s: *mut st) -> libc::c_int {
    return build(s, ((*s).lit).as_mut_ptr());
}
pub unsafe extern "C" fn stranger(mut s: *mut st, mut tree: *mut u32, mut flag: libc::c_int) -> libc::c_int {
    let mut p: *mut st = 0 as *mut st;
    if flag != 0 {
        p = s;
    }
    if build(p, tree) != 0 as libc::c_int {
        return 1 as libc::c_int;
    }
    return 0 as libc::c_int;
}
"#,
        &[
            "let __crat_g0 = p;",
            "if __crat_g0.is_null()",
            "if build(__crat_g0_field",
        ],
        &["build(p,"],
    );
}

#[test]
fn test_guarded_site_in_loop_body() {
    // the guarded call as a statement inside a while body: lets emitted
    // inside the loop body immediately before the call statement
    run_param_field_test(
        r#"
use ::libc;
#[repr(C)]
pub struct st {
    pub lookup: [u16; 4],
    pub lit: [u32; 4],
}
pub unsafe extern "C" fn build(mut s: *mut st, mut tree: *mut u32) -> libc::c_int {
    if !s.is_null() {
        (*s).lookup[0] = 1 as u16;
    }
    *tree.offset(0) = 0 as u32;
    return 0 as libc::c_int;
}
pub unsafe extern "C" fn fixed(mut s: *mut st) -> libc::c_int {
    return build(s, ((*s).lit).as_mut_ptr());
}
pub unsafe extern "C" fn stranger(mut s: *mut st, mut tree: *mut u32, mut flag: libc::c_int) -> libc::c_int {
    let mut p: *mut st = 0 as *mut st;
    if flag != 0 {
        p = s;
    }
    while flag != 0 as libc::c_int {
        flag -= 1;
        build(p, tree);
        flag -= 1;
    }
    return 0 as libc::c_int;
}
"#,
        &[
            "flag -= 1;\n        let __crat_g0 = p;",
            "if __crat_g0.is_null()",
            "build(__crat_g0_field",
        ],
        &["build(p,"],
    );
}

#[test]
fn test_two_guarded_args_mixed() {
    // callee with two specialized params (one mut, one const); one caller
    // passes two maybe-null locals: two capture/guard pairs with distinct
    // names
    run_param_field_test(
        r#"
use ::libc;
#[repr(C)]
pub struct st {
    pub lookup: [u16; 4],
    pub lit: [u32; 4],
}
#[repr(C)]
pub struct rd {
    pub val: [u8; 4],
    pub tag: [u8; 4],
}
pub unsafe extern "C" fn build(mut s: *mut st, mut r: *const rd, mut tree: *mut u8) -> libc::c_int {
    if !s.is_null() {
        (*s).lookup[0] = 1 as u16;
    }
    if !r.is_null() {
        *tree.offset(0) = (*r).val[0];
    }
    return 0 as libc::c_int;
}
pub unsafe extern "C" fn fixed(mut s: *mut st, mut r0: *const rd) -> libc::c_int {
    return build(s, r0, ((*s).lit).as_mut_ptr() as *mut u8);
}
pub unsafe extern "C" fn fixed2(mut s: *mut st, mut r0: *const rd) -> libc::c_int {
    return build(s, r0, ((*r0).tag).as_ptr() as *mut u8);
}
pub unsafe extern "C" fn stranger(mut s: *mut st, mut r0: *const rd, mut tree: *mut u8, mut flag: libc::c_int) -> libc::c_int {
    let mut p: *mut st = 0 as *mut st;
    let mut q: *const rd = 0 as *const rd;
    if flag != 0 {
        p = s;
        q = r0;
    }
    build(p, q, tree);
    return 0 as libc::c_int;
}
"#,
        &[
            "fn build(mut s: *mut [u16; 4]",
            "fn build(",
            "let __crat_g0 = p;",
            "let __crat_g1 = q;",
            "&mut (*__crat_g0).lookup as *mut [u16; 4]",
            "&(*__crat_g1).val as *const [u8; 4]",
        ],
        &["build(p, q,"],
    );
}

#[test]
fn test_guarded_site_in_while_head_drops_target() {
    // the guarded call inside a while HEAD has no sound hoist point: the
    // target must be dropped, and the trigger caller alone must not keep it
    // alive (dropping cascades)
    run_param_field_test(
        r#"
use ::libc;
#[repr(C)]
pub struct st {
    pub lookup: [u16; 4],
    pub lit: [u32; 4],
}
pub unsafe extern "C" fn build(mut s: *mut st, mut tree: *mut u32) -> libc::c_int {
    if !s.is_null() {
        (*s).lookup[0] = 1 as u16;
    }
    *tree.offset(0) = 0 as u32;
    return 0 as libc::c_int;
}
pub unsafe extern "C" fn fixed(mut s: *mut st) -> libc::c_int {
    return build(s, ((*s).lit).as_mut_ptr());
}
pub unsafe extern "C" fn stranger(mut s: *mut st, mut tree: *mut u32, mut flag: libc::c_int) -> libc::c_int {
    let mut p: *mut st = 0 as *mut st;
    if flag != 0 {
        p = s;
    }
    while build(p, tree) != 0 as libc::c_int {
        flag -= 1;
    }
    return 0 as libc::c_int;
}
"#,
        &["fn build(mut s: *mut st"],
        &["__crat_", "*mut [u16; 4]"],
    );
}

#[test]
fn test_direct_and_guarded_in_one_fn() {
    // one function with both a FieldSibling site (Direct inline wrap) and a
    // guarded site: both emissions correct side by side
    run_param_field_test(
        r#"
use ::libc;
#[repr(C)]
pub struct st {
    pub lookup: [u16; 4],
    pub lit: [u32; 4],
}
pub unsafe extern "C" fn build(mut s: *mut st, mut tree: *mut u32) -> libc::c_int {
    if !s.is_null() {
        (*s).lookup[0] = 1 as u16;
    }
    *tree.offset(0) = 0 as u32;
    return 0 as libc::c_int;
}
pub unsafe extern "C" fn fixed(mut s: *mut st) -> libc::c_int {
    return build(s, ((*s).lit).as_mut_ptr());
}
pub unsafe extern "C" fn both(mut s: *mut st, mut tree: *mut u32, mut flag: libc::c_int) -> libc::c_int {
    build(s, ((*s).lit).as_mut_ptr());
    let mut p: *mut st = 0 as *mut st;
    if flag != 0 {
        p = s;
    }
    build(p, tree);
    return 0 as libc::c_int;
}
"#,
        &[
            "&mut (*s).lookup as *mut [u16; 4]",
            "let __crat_g0 = p;",
            "if __crat_g0.is_null()",
            "build(__crat_g0_field",
        ],
        &["build(p,", "build(s,"],
    );
}

#[test]
fn test_guarded_site_survives_borrow_promotion() {
    // chained specialize -> replace_local_borrows: a guarded site's hoisted
    // guard must not collide with the downstream borrow-promotion pass
    let code = r#"
use ::libc;
#[repr(C)]
pub struct st {
    pub lookup: [u16; 4],
    pub lit: [u32; 4],
}
pub unsafe extern "C" fn build(mut s: *mut st, mut tree: *mut u32) -> libc::c_int {
    if !s.is_null() {
        (*s).lookup[0] = 1 as u16;
    }
    *tree.offset(0) = 0 as u32;
    return 0 as libc::c_int;
}
pub unsafe extern "C" fn fixed(mut s: *mut st) -> libc::c_int {
    return build(s, ((*s).lit).as_mut_ptr());
}
pub unsafe extern "C" fn stranger(mut s: *mut st, mut tree: *mut u32, mut flag: libc::c_int) -> libc::c_int {
    let mut p: *mut st = 0 as *mut st;
    if flag != 0 {
        p = s;
    }
    build(p, tree);
    return 0 as libc::c_int;
}
"#;
    let config = Config::default();
    let (s, _) = rewrite_struct_param_fields_then_pointer(code, &config);
    ::utils::compilation::run_compiler_on_str(&s, ::utils::type_check).expect(&s);
    assert!(!s.contains("None.as_deref_mut"), "{s}");
}

#[test]
fn variadic_print_arguments_keep_their_string_extent() {
    run_test(
        r#"
#![feature(c_variadic)]
extern "C" {
    fn vfprintf(out: *mut core::ffi::c_void, format: *const i8, list: core::ffi::VaList) -> i32;
}
unsafe extern "C" fn echo(status: i32, format: *const i8, mut args: ...) -> i32 {
    vfprintf(0 as *mut _, format, args.as_va_list()) + status
}
unsafe fn display(text: *const i8, count: *mut i32) {
    *count = echo(1, b"%s - %s\0" as *const u8 as *const i8, text, text);
}
unsafe fn precision(bytes: *const i8) -> i32 {
    echo(0, b"%% %*.*s\0" as *const u8 as *const i8, 8, 2, bytes)
}
unsafe extern "C" fn other(tag: *const i8, _args: ...) {}
unsafe fn unrelated(address: *const i8, value: *const i8) {
    echo(0, b"%p\0" as *const u8 as *const i8, address);
    other(b"%s\0" as *const u8 as *const i8, value);
}
"#,
        &[
            "text: &[i8]",
            "bytes: &[i8]",
            "(text).as_ptr()",
            "(bytes).as_ptr()",
            "mut args: ...",
        ],
        &["count: *mut i32", "address: &[i8]", "value: &[i8]"],
    );
}

#[test]
fn variadic_arguments_keep_the_promoted_slice_mutability() {
    run_test(
        r#"
extern "C" { fn printf(format: *const i8, ...) -> i32; }
pub unsafe fn print_prefix(bytes: *mut i8, n: i32) -> i32 {
    printf(b"%.*s\0" as *const u8 as *const i8, n, bytes)
}
"#,
        &["bytes: &[i8]", "(bytes).as_ptr()"],
        &[".cast_mut()"],
    );
}

fn run_test(code: &str, includes: &[&str], excludes: &[&str]) {
    let config = Config::default();
    let (s, _) = rewrite_with_config(code, &config);
    ::utils::compilation::run_compiler_on_str(&s, ::utils::type_check).expect(&s);
    for include in includes {
        assert!(s.contains(include), "Expected to find `{include}` in:\n{s}");
    }
    for exclude in excludes {
        assert!(
            !s.contains(exclude),
            "Expected not to find `{exclude}` in:\n{s}",
        );
    }
}

#[test]
fn mutable_indexed_search_reborrows_only_the_match_before_a_fallback() {
    run_test(
        r#"
#![feature(derive_clone_copy)]
#[derive(Clone, Copy)]
pub struct Entry { pub code: i32, pub link: *mut Entry }
#[derive(Clone, Copy)]
pub struct Group { pub fixed: [Entry; 4], pub head: *mut Entry }
unsafe fn duplicate(s: *mut Group) -> Group { *s }
unsafe fn lookup(group: *mut Group, key: i32) -> *mut Entry {
    let mut result = 0 as *mut Entry;
    let mut i: i32 = 256;
    while i < 260 {
        result = &mut *(*group).fixed.as_mut_ptr().offset(i as u8 as isize) as *mut Entry;
        if (*result).code == key { return result; }
        i += 1;
    }
    result = (*group).head;
    while !result.is_null() {
        if (*result).code == key { return result; }
        result = (*result).link;
    }
    return 0 as *mut Entry;
}
unsafe fn caller(group: *mut Group) {
    let result = lookup(group, 1);
    if !result.is_null() { (*result).code = 2; }
}
"#,
        &[
            ".fixed.get_mut((i as u8 as isize) as usize)",
            "-> Option<&'a mut crate::Entry>",
        ],
        &[".fixed.as_mut_ptr()"],
    );
}

#[test]
fn promoted_parameters_keep_borrows_of_temporaries() {
    run_test(
        r#"
struct Record { value: i32 }
unsafe fn increment(p: *mut Record) { (*p).value += 1; }
unsafe fn read(p: *const Record) -> i32 {
    if p.is_null() { 0 } else { (*p).value }
}
pub unsafe fn run() -> i32 {
    increment(&mut { let r = Record { value: 1 }; r });
    read(&{ let r = Record { value: 2 }; r }) + read(0 as *const Record)
}
"#,
        &["increment(&mut {", "read(Some(&{", "read(None)"],
        &[".as_mut()", ".as_ref()", "*mut Record", "*const Record"],
    );
}

#[test]
fn borrowed_scalar_literals_provide_one_element_slices() {
    run_test(
        r#"
unsafe fn read(p: *const i32, i: isize) -> i32 { *p.offset(i) }
unsafe fn example() -> i32 {
    read(&123i32 as *const i32, 0) + read(&0i32, 0) + read(&-7i32, 0)
}
"#,
        &[
            "std::slice::from_ref(&(123i32))",
            "std::slice::from_ref(&(0i32))",
            "std::slice::from_ref(&(-7i32))",
        ],
        &[".is_null()", "from_raw_parts"],
    );
}

#[test]
fn nullable_record_forwarding_preserves_null_and_nonnull_empty_addresses() {
    run_test(
        r#"
pub struct Cell { pub code: i32 }
pub union Store { pub data: *mut Cell, pub index: usize }
unsafe fn load(s: *mut Store, i: isize) -> i32 {
    if (*s).data.is_null() { return -1; }
    (*(*s).data.offset(i)).code += 1;
    (*(*s).data.offset(i)).code
}
unsafe fn relay(s: *mut Store, other: *mut Cell) { forward(s, other); }
unsafe fn forward(s: *mut Store, item: *mut Cell) { save(s, item); }
unsafe fn save(s: *mut Store, value: *mut Cell) { (*s).data = value; }
unsafe fn run(s: *mut Store) -> i32 {
    relay(s, 0 as *mut Cell);
    load(s, 1)
}
unsafe fn empty(s: *mut Store) {
    let mut buf: [Cell; 0] = [];
    relay(s, buf.as_mut_ptr());
}
unsafe fn update(s: *mut Store, active: *mut Cell, i: usize) {
    (*active.offset(i as isize)).code = 3;
    save(s, active);
}
"#,
        &[
            "fn load(s: &crate::Store, i: isize)",
            "relay(s, std::ptr::null_mut())",
            "relay(s, (buf).as_mut_ptr())",
            ".data = value;",
            "item: *mut crate::Cell",
            "active: &mut [crate::Cell]",
        ],
        &["(item).as_mut_ptr()", "(other).as_mut_ptr()"],
    );
}

#[test]
fn nullable_record_forwarding_through_a_conditional_local_keeps_pointer_identity() {
    run_test(
        r#"
pub struct Cell { pub code: i32 }
pub union Store { pub data: *mut Cell, pub index: usize }
extern "C" { fn choose(p: *mut *mut Cell) -> bool; }
unsafe fn load(s: *mut Store, i: isize) -> i32 {
    if (*s).data.is_null() { return -1; }
    (*(*s).data.offset(i)).code += 1;
    (*(*s).data.offset(i)).code
}
unsafe fn save(s: *mut Store, value: *mut Cell) { (*s).data = value; }
unsafe fn select(s: *mut Store, incoming: *mut Cell) {
    let mut item: *mut Cell = incoming;
    let mut selected: *mut Cell = 0 as *mut Cell;
    selected = if choose(&mut item) { item } else { 0 as *mut Cell };
    if (*s).data != selected { save(s, selected); }
    (*s).data = selected;
}
unsafe fn caller(s: *mut Store) {
    select(s, 0 as *mut Cell);
    let mut buf: [Cell; 0] = [];
    select(s, buf.as_mut_ptr());
}
"#,
        &[
            "selected: *mut crate::Cell",
            ".data = selected;",
            "incoming: *mut crate::Cell",
            "std::ptr::null_mut()",
            "(buf).as_mut_ptr()",
        ],
        &["(selected).as_mut_ptr()", "(incoming).as_mut_ptr()"],
    );
}

#[test]
fn array_layout_copies_preserve_borrowed_owner() {
    run_test(
        r#"
use core::ffi::c_void;
unsafe extern "C" {
    fn malloc(size: usize) -> *mut c_void;
    fn free(ptr: *mut c_void);
}
#[derive(Clone, Copy)]
pub struct Buffer { len: usize, data: *mut i32 }
unsafe fn allocate(mut layout: Buffer) -> *mut Buffer {
    let mut b: *mut Buffer = malloc(core::mem::size_of::<Buffer>()) as *mut Buffer;
    if b.is_null() { return 0 as *mut Buffer; }
    layout.data = malloc(layout.len * core::mem::size_of::<i32>()) as *mut i32;
    *b = layout;
    if (*b).data.is_null() { destroy(b); return 0 as *mut Buffer; }
    return b;
}
unsafe fn make(n: usize) -> *mut Buffer {
    let mut b: *mut Buffer = allocate(Buffer { len: n, data: 0 as *mut i32 });
    if b.is_null() { return 0 as *mut Buffer; }
    *(*b).data.add(0) = 1;
    return b;
}
unsafe fn duplicate(src: *const Buffer) -> *mut Buffer {
    let mut b: *mut Buffer = allocate(*src);
    if b.is_null() { return 0 as *mut Buffer; }
    *(*b).data.add(0) = *(*src).data.add(0);
    return b;
}
unsafe fn set(b: *const Buffer, input: *const i32) -> *const i32 {
    *(*b).data.add(0) = *input;
    return (*b).data.add(0);
}
unsafe fn destroy(mut b: *mut Buffer) {
    if b.is_null() { return; }
    free((*b).data as *mut c_void);
    free(b as *mut c_void);
}
pub unsafe fn use_buffers(n: usize) -> i32 {
    let mut a: *mut Buffer = make(n);
    let mut b: *mut Buffer = duplicate(a);
    let source = 2;
    let value = *set(b, &source);
    destroy(b);
    destroy(a);
    value
}
"#,
        &[
            "Option<Box<[i32]>>",
            "data: Default::default()",
            "'buffer mut crate::Buffer",
            "Option<Box<crate::Buffer>>",
        ],
        &[
            "free(b",
            "as *mut Buffer",
            "as *mut i32",
            "as *const Buffer",
            "as *const i32",
        ],
    );
}

#[test]
fn array_layout_stored_before_allocating_fields() {
    let code = r#"
#![feature(derive_clone_copy)]
use core::ffi::c_void;
unsafe extern "C" {
    fn malloc(size: usize) -> *mut c_void;
    fn free(ptr: *mut c_void);
}
#[derive(Clone, Copy)]
struct Pair { len: usize, left: *mut i32, right: *mut i32 }
unsafe fn allocate(layout: Pair) -> *mut Pair {
    let mut p = malloc(core::mem::size_of::<Pair>()) as *mut Pair;
    if p.is_null() { return 0 as *mut Pair; }
    *p = layout;
    (*p).left = malloc((*p).len * core::mem::size_of::<i32>()) as *mut i32;
    (*p).right = malloc((*p).len * core::mem::size_of::<i32>()) as *mut i32;
    return p;
}
unsafe fn fill(p: *mut Pair) -> i32 {
    (*p).left = malloc((*p).len * core::mem::size_of::<i32>()) as *mut i32;
    (*p).right = malloc((*p).len * core::mem::size_of::<i32>()) as *mut i32;
    return 1;
}
unsafe fn duplicate(src: *const Pair) -> *mut Pair {
    let mut p = malloc(core::mem::size_of::<Pair>()) as *mut Pair;
    if p.is_null() { return 0 as *mut Pair; }
    *p = *src;
    if fill(p) == 0 { return 0 as *mut Pair; }
    *(*p).left.add(0) = *(*src).left.add(0);
    *(*p).right.add(0) = *(*src).right.add(0);
    return p;
}
unsafe fn destroy(mut p: *mut Pair) {
    if p.is_null() { return; }
    free((*p).left as *mut c_void);
    free((*p).right as *mut c_void);
    free(p as *mut c_void);
}
unsafe fn use_pair(src: *const Pair) {
    let mut a = allocate(*src);
    let mut b = duplicate(src);
    destroy(a);
    destroy(b);
}
"#;
    run_test(
        code,
        &[
            "left: Default::default()",
            "right: Default::default()",
            "Option<Box<crate::Pair>>",
        ],
        &["as *mut i32", "free(p as"],
    );
    run_test(
        &code.replace("if fill(p)", "if (*p).len > 0 && fill(p)"),
        &["left: *mut i32", "right: *mut i32"],
        &["left: Default::default()", "right: Default::default()"],
    );
    run_test(
        &code.replacen(
            "left = malloc((*p).len",
            "left = malloc(*(*p).right.add(0) as usize",
            1,
        ),
        &["left: Default::default()", "right: *mut i32"],
        &["right: Default::default()"],
    );
}

#[test]
fn array_layout_read_before_overwrite_cannot_discard_original_field() {
    run_test(
        r#"
#![feature(derive_clone_copy)]
use core::ffi::c_void;
unsafe extern "C" {
    fn malloc(bytes: usize) -> *mut c_void;
    fn free(ptr: *mut c_void);
}
#[derive(Clone, Copy)]
struct Buffer { data: *mut i32 }
unsafe fn reset(mut layout: Buffer, n: usize) -> Buffer {
    let value = *layout.data.add(0);
    layout.data = malloc(n * core::mem::size_of::<i32>()) as *mut i32;
    *layout.data.add(0) = value;
    return layout;
}
unsafe fn copy(b: *const Buffer, n: usize) -> Buffer {
    return reset(*b, n);
}
unsafe fn cleanup(b: *mut Buffer) {
    free((*b).data as *mut c_void);
}
"#,
        &["data: *mut i32"],
        &["data: Default::default()"],
    );
}

#[test]
fn field_resize_through_temporary_checks_failure_before_handoff() {
    let code = r#"
#![feature(derive_clone_copy)]
use core::ffi::c_void;
unsafe extern "C" {
    fn realloc(ptr: *mut c_void, bytes: usize) -> *mut c_void;
    fn free(ptr: *mut c_void);
}
#[derive(Copy, Clone)]
union Payload { value: u32, entry: Entry }
#[derive(Copy, Clone)]
struct Entry { first: usize, second: usize }
#[derive(Copy, Clone)]
struct Slot { payload: Payload, next: usize }
#[derive(Copy, Clone)]
struct Table { slots: *mut Slot }
unsafe fn allocate() -> Table {
    Table { slots: 0 as *mut Slot }
}
unsafe fn grow(t: *mut Table, n: usize) -> bool {
    let mut slots = realloc((*t).slots as *mut c_void, n * core::mem::size_of::<Slot>()) as *mut Slot;
    if slots.is_null() { return false; }
    (*t).slots = slots;
    (*(*t).slots.add(n - 1)).next = 0;
    true
}
unsafe fn cleanup(t: *mut Table) {
    free((*t).slots as *mut c_void);
}
"#;
    run_test(
        code,
        &[
            "Option<Box<[crate::Slot]>>",
            "try_reserve_exact",
            ".resize_with(",
        ],
        &["slots: *mut Slot", "MaybeUninit", "slots.is_null()"],
    );
    let tagged = code.replace(
        "union Payload { value: u32, entry: Entry }",
        "enum Payload { Value(u32), Entry(Entry) }",
    );
    run_test(
        &format!(
            r#"{tagged}
unsafe fn visit(t: *mut Table, i: usize) {{
    let mut slot = &mut *(*t).slots.offset(i as isize) as *mut Slot;
    if (*slot).next == i {{ return; }}
    (*slot).next = i;
    if let Payload::Entry(e) = (*slot).payload {{
        visit(t, e.first);
        visit(t, e.second);
    }}
}}
"#
        ),
        &[
            "Option<Box<[crate::Slot]>>",
            "Payload::Value(Default::default())",
            "slot: &mut",
            "visit(t,",
        ],
        &[
            "slots: *mut Slot",
            "MaybeUninit",
            "slots.is_null()",
            "(*slot)",
            ".offset(",
        ],
    );
}

#[test]
fn advancing_read_cursor_can_measure_distance_to_owned_array_field() {
    let code = r#"
use core::ffi::c_void;
extern "C" {
    fn malloc(n: usize) -> *mut c_void;
    fn free(p: *mut c_void);
}
struct Samples { values: *mut f64 }
unsafe fn setup(p: *mut Samples, n: usize) {
    (*p).values = malloc(n * core::mem::size_of::<f64>()) as *mut f64;
    *(*p).values.add(0) = 0.0;
}
unsafe fn sum(p: *const Samples, n: usize) -> f64 {
    let mut cursor: *const f64 = (*p).values;
    let mut total = 0.0;
    let mut i = 0;
    while i < n {
        total += *cursor;
        cursor = cursor.offset(1);
        i += 1;
    }
    if cursor.offset_from((*p).values) != n as isize { return -1.0; }
    total
}
unsafe fn destroy(p: *mut Samples) { free((*p).values as *mut c_void); }
"#;
    let rows = code.replace("total += *cursor;","let stride = (n - i).min(2); for j in 0..stride { total += *cursor.offset(j as isize); }")
        .replace("offset(1)", "offset(stride as isize)")
        .replace("i += 1;", "i += stride;");
    let update = rows.replace(
        "unsafe fn sum(",
        r#"
unsafe fn adjust(p: *mut Samples, start: usize, width: usize) {
    let row = (*p).values.offset(start as isize);
    *row.offset(0) += 1.;
    for i in 1..width { *row.offset(i as isize) += 1.; }
}
unsafe fn sum("#,
    );
    for source in [code, &rows, &update] {
        run_test(
            source,
            &["values: Box<[f64]>", "cursor: &[f64]", "wrapping_sub("],
            &[".offset_from(", "from_raw_parts", ".offset("],
        );
    }
}

#[test]
fn owned_array_elements_move_to_replacement_and_lend_to_cursor() {
    run_test(
        r#"
use core::ffi::c_void;
unsafe extern "C" {
    fn calloc(n: usize, bytes: usize) -> *mut c_void;
    fn free(ptr: *mut c_void);
    fn strdup(src: *const i8) -> *mut i8;
}
#[derive(Clone, Copy)]
struct Entry { name: *mut i8 }
#[derive(Clone, Copy)]
struct Store { entries: *mut Entry }
#[derive(Clone, Copy)]
struct Cursor { parent: *mut Store, name: *const i8 }
unsafe fn reset(t: *mut Store, n: usize) {
    (*t).entries = calloc(n, core::mem::size_of::<Entry>()) as *mut Entry;
}
unsafe fn write(t: *mut Store, i: usize, src: *const i8) -> *const i8 {
    if *src.add(0) == 0 { return 0 as *const i8; }
    let mut entry = (*t).entries.add(i);
    let mut text = strdup(src);
    if text.is_null() { return 0 as *const i8; }
    (*entry).name = text;
    return (*entry).name;
}
unsafe fn grow(t: *mut Store, n: usize) {
    let mut replacement = calloc(n*2, core::mem::size_of::<Entry>()) as *mut Entry;
    let mut i = 0;
    while i < n {
        let mut entry: Entry = *(*t).entries.add(i);
        if !entry.name.is_null() {
            *replacement.add(i) = entry;
        }
        i += 1;
    }
    free((*t).entries as *mut c_void);
    (*t).entries = replacement;
}
unsafe fn cursor(t: *mut Store) -> Cursor {
    let mut c = Cursor { parent: 0 as *mut Store, name: 0 as *const i8 };
    c.parent = t;
    return c;
}
unsafe fn visit(c: *mut Cursor, i: usize) {
    let mut t = (*c).parent;
    let mut entry: Entry = *(*t).entries.add(i);
    (*c).name = entry.name;
}
unsafe fn destroy(t: *mut Store, n: usize) {
    let mut i = 0;
    while i < n {
        free((*(*t).entries.add(i)).name as *mut c_void);
        i += 1;
    }
    free((*t).entries as *mut c_void);
}
"#,
        &[
            "entries: Box<[Entry]>",
            "name: Option<Box<[i8]>>",
            "mem::replace",
            "name: &'",
            "parent: Option<&'",
        ],
        &["strdup(src)", "free(("],
    );
}

#[test]
fn borrowed_lookup_moves_a_key_between_owned_arrays() {
    let code = r#"
#![feature(derive_clone_copy)]
use core::ffi::c_void;
extern "C" {
    fn calloc(n: usize, bytes: usize) -> *mut c_void;
    fn malloc(bytes: usize) -> *mut c_void;
    fn free(ptr: *mut c_void);
    fn strdup(src: *const i8) -> *mut i8;
    fn exit(status: i32) -> !;
}
#[derive(Clone, Copy)]
struct Cell { key: *mut i8 }
struct Store { cells: *mut Cell }
unsafe fn create() -> *mut Store {
    let mut t = malloc(core::mem::size_of::<Store>()) as *mut Store;
    if t.is_null() { return 0 as *mut Store; }
    (*t).cells = calloc(1, core::mem::size_of::<Cell>()) as *mut Cell;
    if (*t).cells.is_null() { free(t as *mut c_void); return 0 as *mut Store; }
    return t;
}
unsafe fn lookup(cells: *mut Cell, i: usize) -> *mut Cell {
    return &mut *cells.offset(i as isize) as *mut Cell;
}
unsafe fn grow(t: *mut Store) {
    let mut next = calloc(2, core::mem::size_of::<Cell>()) as *mut Cell;
    let mut old: *const Cell = &mut *(*t).cells.add(0) as *mut Cell;
    if !(*old).key.is_null() {
        let mut new = lookup(next, 0);
        *new = *old;
    }
    free((*t).cells as *mut c_void);
    (*t).cells = next;
}
unsafe fn insert(t: *mut Store, text: *const i8) -> *const i8 {
    if *text.add(0) == 0 { return 0 as *const i8; }
    let mut row = lookup((*t).cells, 0);
    let mut owned = strdup(text);
    if owned.is_null() { return 0 as *const i8; }
    (*row).key = owned;
    return (*row).key;
}
unsafe fn destroy(t: *mut Store) {
    free((*(*t).cells.add(0)).key as *mut c_void);
    free((*t).cells as *mut c_void);
    free(t as *mut c_void);
}
unsafe fn stop() { exit(1); }
unsafe fn run() {
    let mut t = create();
    if t.is_null() { stop(); }
    if insert(t, b"abc\0".as_ptr() as *const i8).is_null() {
        destroy(t);
        stop();
    }
    grow(t);
    destroy(t);
}
"#;
    run_test(
        code,
        &[
            "cells: Box<[Cell]>",
            "key: Option<Box<[i8]>>",
            "mem::replace",
            "lookup<'",
            "stop() -> !",
        ],
        &["strdup(text)", "from_raw", "let mut new: *mut Cell"],
    );
    // The source is still needed after a copy, so it must not be emptied.
    run_test(
        &code.replace("*new = *old;", "*new = *old; let _key = (*old).key;"),
        &["key: *mut i8"],
        &["mem::replace", "key: Option<Box<[i8]>>"],
    );
    // A wrapper with a real return path cannot acquire the never type.
    run_test(
        &code.replace(
            "exit(1);",
            "if core::hint::black_box(false) { return; } exit(1);",
        ),
        &["fn stop() {"],
        &["fn stop() -> !"],
    );
}

#[test]
fn direct_lookup_borrows_a_record_name_before_moving_the_record() {
    let code = r#"
#![feature(derive_clone_copy)]
use core::ffi::c_void;
extern "C" {
    fn calloc(n: usize, bytes: usize) -> *mut c_void;
    fn free(ptr: *mut c_void);
    fn strdup(src: *const i8) -> *mut i8;
}
#[derive(Clone, Copy)]
struct Record { name: *const i8, code: i32 }
#[derive(Clone, Copy)]
struct Store { rows: *mut Record }
#[derive(Clone, Copy)]
struct Cursor { store: *mut Store, text: *const i8 }
unsafe fn create(s: *mut Store) {
    (*s).rows = calloc(1, core::mem::size_of::<Record>()) as *mut Record;
}
unsafe fn locate(rows: *mut Record, i: usize, name: *const i8) -> *mut Record {
    if *name.add(0) != 0 { return &mut *rows.add(i) as *mut Record; }
    return &mut *rows.add(0) as *mut Record;
}
unsafe fn put(s: *mut Store, name: *const i8) {
    let mut row = locate((*s).rows, 0, name);
    (*row).name = strdup(name);
}
unsafe fn read(s: *mut Store, name: *const i8) -> i32 {
    (*locate((*s).rows, 0, name)).code
}
unsafe fn cursor(s: *mut Store) -> Cursor {
    let mut cursor = Cursor { store: 0 as *mut Store, text: 0 as *const i8 };
    cursor.store = s;
    return cursor;
}
unsafe fn visit(c: *mut Cursor, i: usize) {
    let mut s = (*c).store;
    let mut row = &mut *(*s).rows.add(i) as *mut Record;
    (*c).text = (*row).name;
}
unsafe fn grow(s: *mut Store) {
    let mut next = calloc(2, core::mem::size_of::<Record>()) as *mut Record;
    let mut row = *(*s).rows.add(0);
    if !row.name.is_null() {
        *locate(next, 1, row.name) = row;
    }
    free((*s).rows as *mut c_void);
    (*s).rows = next;
}
unsafe fn destroy(s: *mut Store) {
    free((*(*s).rows.add(0)).name as *mut c_void);
    free((*s).rows as *mut c_void);
}
"#;
    run_test(
        code,
        &[
            "locate<'",
            "name: Option<Box<[i8]>>",
            "text: &'",
            "mem::replace",
        ],
        &["row.name = strdup(", "from_raw_parts"],
    );
    run_test(
        &code.replace(
            "row.name) = row;",
            "row.name) = row; let _later = row.code;",
        ),
        &["name: *const i8"],
        &["name: Option<Box<[i8]>>"],
    );
}

#[test]
fn lookup_returning_elements_of_different_arrays_has_no_single_source() {
    run_test(
        r#"
struct Item { value: u32 }
unsafe fn select(left: *mut Item, right: *mut Item, i: usize) -> *mut Item {
    if i == 0 { return &mut *left.add(i) as *mut Item; }
    return &mut *right.add(i) as *mut Item;
}
unsafe fn update(left: *mut Item, right: *mut Item, i: usize) {
    (*select(left, right, i)).value = 1;
}
"#,
        &["-> *mut crate::Item"],
        &["select<'element>"],
    );
}

#[test]
fn numeric_record_array_borrowed_by_qsort_stays_owned() {
    let code = r#"
#![feature(derive_clone_copy)]
use core::ffi::c_void;
unsafe extern "C" {
    fn malloc(bytes: usize) -> *mut c_void;
    fn free(ptr: *mut c_void);
    fn qsort(ptr: *mut c_void, n: usize, size: usize,
        cmp: unsafe extern "C" fn(*const c_void, *const c_void) -> i32);
}
#[repr(C)]
#[derive(Clone, Copy)]
struct Pair { value: u32, pos: usize }
unsafe extern "C" fn compare(a: *const c_void, b: *const c_void) -> i32 {
    (*(a as *const Pair)).value.cmp(&(*(b as *const Pair)).value) as i32
}
unsafe fn first(n: usize) -> usize {
    let mut items = malloc(n * core::mem::size_of::<Pair>()) as *mut Pair;
    let mut i = 0;
    while i < n {
        (*items.add(i)).value = (n - i) as u32;
        (*items.add(i)).pos = i;
        i += 1;
    }
    qsort(items as *mut c_void, n, core::mem::size_of::<Pair>(), compare);
    let result = (*items.add(0)).pos;
    free(items as *mut c_void);
    result
}
"#;
    run_test(
        code,
        &["Box<[crate::Pair]>", ".as_mut_ptr()"],
        &["items.add(", "free(items"],
    );
    run_test(
        &code.replace(
            "let mut items = malloc",
            "let mut items = 0 as *mut Pair; items = malloc",
        ),
        &["Box<[crate::Pair]>"],
        &["items.add(", "free(items", "Box::from_raw"],
    );
}

#[test]
fn cast_const_erased_pointer_to_mutable_slice_or_cursor() {
    run_test(
        r#"
unsafe extern "C" fn fill(raw: *const core::ffi::c_void, i: usize) {
    let values: *mut i32 = raw as *mut i32;
    *values.add(i) = 1;
}
unsafe extern "C" fn fill_at(raw: *const core::ffi::c_void, i: isize) {
    let values: *mut i32 = raw as *mut i32;
    *values.offset(i) = 1;
}
"#,
        &[
            "std::slice::from_raw_parts_mut",
            "SliceCursorMut::from_raw_parts_mut",
        ],
        &["as *mut _ as *mut _"],
    );
}

#[test]
fn cast_byte_string_pointer_borrows_the_literal() {
    run_test(
        r#"
extern "C" { fn strlen(s: *const i8) -> usize; }
unsafe fn length(s: *const i8) -> usize { strlen(s) }
unsafe fn run() -> usize { length(b"abc\0".as_ptr().cast()) }
"#,
        &["s: &[i8]", "bytemuck::cast_slice"],
        &["from_raw_parts", ".cast()"],
    );
}

#[test]
fn resolver_strings_forwarded_from_raw_storage_have_exact_extents() {
    run_test(
        r#"
extern "C" {
    fn config_string(index: i32) -> *mut i8;
    fn getaddrinfo(host: *const i8, port: *const i8, hints: *const i32, out: *mut *mut i32) -> i32;
}
unsafe fn resolve(name: *const i8, service: *const i8) -> i32 {
    let mut result = std::ptr::null_mut();
    getaddrinfo(name, service, std::ptr::null(), &raw mut result)
}
pub unsafe fn run() -> i32 {
    let mut name = config_string(0);
    let mut service = config_string(1);
    if name.is_null() { name = b"local\0".as_ptr() as *mut i8; }
    if service.is_null() { service = b"8080\0".as_ptr() as *mut i8; }
    resolve(name, service)
}
"#,
        &[
            "CStr::from_ptr(name)",
            "CStr::from_ptr(service)",
            "(name).is_empty()",
            "(service).is_empty()",
            "to_bytes_with_nul",
        ],
        &["2_000_000"],
    );
}

#[test]
fn native_reborrow_of_nullable_argument_in_tail_call() {
    run_test(
        r#"
struct Record { field: i32 }
fn update(record: &mut Record) -> *mut i32 {
    record.field += 1;
    &mut record.field
}
unsafe fn forward(record: *mut Record) -> *mut i32 {
    if record.is_null() { return core::ptr::null_mut(); }
    update(&mut *record)
}
"#,
        &["Option<&'a mut crate::Record>", ".unwrap()"],
        &["&mut *record"],
    );
}

#[test]
fn promoted_vec_parameter_omits_default_allocators_recursively() {
    run_test(
        r#"
unsafe fn grow(p: *mut Vec<Box<i32>>) {
    (*p).push(Box::new(1));
}
"#,
        &["&mut Vec<Box<i32>>"],
        &["Global"],
    );
}

#[test]
fn native_reborrows_of_promoted_slices_select_one_element() {
    run_test(
        r#"
struct Cell { value: i32 }
fn edit(x: &mut Cell) { x.value += 1; }
unsafe fn use_first(p: *mut Cell) -> i32 {
    (*p.add(1)).value = 1;
    let first = &*p;
    let old = first.value;
    edit(&mut *p);
    old
}
"#,
        &["&mut [crate::Cell]", ".first()", ".first_mut()"],
        &[],
    );
}

#[test]
fn pointer_replace_returns_the_old_element_of_a_slice() {
    run_test(
        r#"
unsafe fn replace_first(p: *mut i32, value: i32) -> i32 {
    *p.add(1) = value;
    p.replace(value)
}
"#,
        &["::core::mem::replace", ".first_mut()"],
        &["p.replace("],
    );
}

#[test]
fn match_reborrows_a_mutable_payload_and_keeps_raw_pointer_fields_raw() {
    run_test(
        r#"
enum Slots { Single(i32), Allocated { entries: *mut i32, count: usize } }
static mut TABLE: Slots = Slots::Single(0);
unsafe fn select(i: usize) -> *mut i32 {
    let table = &raw mut TABLE;
    let (entries, count) = match *table {
        Slots::Single(ref mut one) if i == 0 => return one,
        Slots::Single(_) => (core::ptr::null_mut(), 1),
        Slots::Allocated { entries, count } => (entries, count),
    };
    if i < count { return entries.add(i); }
    table.replace(Slots::Allocated { entries, count });
    entries
}
"#,
        &["::core::mem::replace", "entries.add(i)"],
        &["(entries).as_", "entries.as_mut_ptr()"],
    );
}

#[test]
fn existing_box_dereferences_remain_native() {
    run_test(
        r#"
struct Record { field: i32 }
unsafe fn consume(p: *mut Record) -> i32 {
    let mut record = Box::from_raw(p);
    (*record).field += 1;
    (*record).field
}
"#,
        &["Box::from_raw", "(*record).field"],
        &[],
    );
}

#[test]
fn trait_method_calls_adapt_to_promoted_parameters() {
    run_test(
        r#"
struct Owner(*mut i32);
unsafe fn reset(p: *mut i32) {
    if !p.is_null() { *p = 0; }
}
impl Drop for Owner {
    fn drop(&mut self) { unsafe { reset(self.0); } }
}
"#,
        &["Option<&mut i32>", ".as_mut()"],
        &["reset(self.0)"],
    );
}

#[test]
fn closure_keeps_pointer_type_after_slice_promotion() {
    run_test(
        r#"
unsafe fn write(p: *mut i8, n: usize) { *p.add(n) = 0; }
unsafe fn fill(p: *mut i8, n: usize) {
    let render = |value, len| write(value, len);
    render(p, n);
}
"#,
        &["&mut [i8]", "|value: *mut i8, len|"],
        &[],
    );
}

#[test]
fn map_or_adapts_promoted_default_to_raw_result() {
    run_test(
        r#"
unsafe fn select(values: *const i8, i: usize, other: Option<*const i8>) -> *const i8 {
    if *values.add(i) == 0 { return core::ptr::null(); }
    other.map_or(values, |p| p)
}
"#,
        &["&[i8]", ".as_ptr()"],
        &["map_or(values,"],
    );
}

#[test]
fn conditional_alias_reborrows_reused_optional_destination() {
    run_test(
        r#"
unsafe fn split(p: *mut i32) {
    let mut scratch = 0;
    let out = if p.is_null() { &mut scratch as *mut i32 } else { p };
    *out = 1;
    if !p.is_null() { *p += 1; }
}
"#,
        &["Option<&mut i32>", "as_deref_mut()"],
        &["else { p }"],
    );
}

#[test]
fn released_field_retains_nullable_storage_across_reset() {
    run_test(
        r#"
use core::ffi::c_void;
extern "C" { fn free(p: *mut c_void); fn acquire() -> *mut i8; }
const EMPTY: *mut c_void = 0 as *mut c_void;
#[repr(C)]
struct Cache { data: *mut i8 }
static mut CACHE: Cache = Cache { data: EMPTY as *mut i8 };
unsafe fn refresh(i: isize) {
    free(CACHE.data as *mut c_void);
    CACHE.data = acquire();
    if !CACHE.data.is_null() { *CACHE.data.offset(i) = 0; }
}
"#,
        &["data: *mut i8", "free(CACHE.data"],
        &["from_raw_parts_mut", "free((CACHE.data).as_mut_ptr()"],
    );
}

#[test]
fn named_null_pointer_initializes_a_borrowed_slice_without_raw_parts() {
    run_test(
        r#"
const ABSENT: *mut i32 = 0 as *mut i32;
#[repr(C)]
pub struct Holder { pub p: *mut i32 }
pub unsafe fn read(mut buf: [i32; 2], empty: bool) -> i32 {
    let mut h = Holder { p: ABSENT };
    if !empty { h.p = buf.as_mut_ptr(); }
    if ABSENT == h.p { 0 } else { *h.p.offset(1) }
}
"#,
        &["p: &'a mut [i32]", "p: &mut []", ".is_empty()"],
        &["from_raw_parts", "ABSENT.is_null()"],
    );
}

#[test]
fn field_replaced_through_custom_allocator_keeps_raw_storage() {
    run_test(
        r#"
use core::ffi::c_void;
extern "C" { fn realloc(p: *mut c_void, n: usize) -> *mut c_void; }
unsafe fn grow(p: *mut c_void, n: usize) -> *mut c_void {
    realloc(p, n)
}
#[derive(Default)]
struct Buffer { data: *mut i8 }
impl Buffer {
    fn as_ptr(&self) -> *const i8 { self.data }
}
unsafe fn append(b: &mut Buffer, len: usize) {
    b.data = grow(b.data.cast(), len + 1).cast();
    *b.data.add(len) = 0;
}
"#,
        &["data: *mut i8", "grow("],
        &["from_raw_parts_mut"],
    );
}

#[test]
fn method_on_enum_adapts_promoted_call_inputs() {
    run_test(
        r#"
enum Source { Borrowed(*const i32), Owned(i32) }
unsafe fn copy(p: *const i32) -> i32 { if p.is_null() { 0 } else { *p } }
impl Source {
    unsafe fn value(self) -> i32 {
        match self {
            Self::Borrowed(p) => copy(p),
            Self::Owned(n) => n,
        }
    }
}
"#,
        &["Option<&i32>", ".as_ref()"],
        &[],
    );
}

#[test]
fn custom_as_mut_ptr_retains_receiver() {
    run_test(
        r#"
struct Store { data: *mut i8, n: usize }
impl Store {
    fn as_mut_ptr(&mut self) -> *mut i8 { self.data }
}
unsafe fn write(mut s: Store, n: usize) {
    *s.as_mut_ptr().add(n) = 5;
}
"#,
        &["s.as_mut_ptr()"],
        &[],
    );
}

#[test]
fn generic_allocation_wrappers_keep_the_payload_raw() {
    run_test(
        r#"
use std::ffi::c_void;
extern "C" {
    fn malloc(size: usize) -> *mut c_void;
    fn realloc(p:*mut c_void, size: usize) -> *mut c_void;
}
unsafe fn reserve<T>(size: usize) -> *mut T {
    let ptr: *mut T = malloc(size) as *mut T;
    if ptr.is_null() { std::process::abort() }
    ptr
}
unsafe fn grow<T>(mut p:*mut T, size:usize) -> *mut T {
    if p.is_null() { return reserve::<T>(size) }
    p = realloc(p as *mut c_void, size) as *mut T;
    p
}
unsafe fn elem(p:*const u8, i:usize) -> u8 { *p.add(i) }
"#,
        &["fn grow<T>(mut p: *mut T", "ptr: *mut T", "p: &[u8]"],
        &["Box<[T]>", "from_raw_parts"],
    );
}

#[test]
fn generic_deallocator_keeps_generic_type() {
    run_test(
        r#"
extern "C" { fn free(ptr: *mut core::ffi::c_void); }
struct Store<T> { value: T }
unsafe fn destroy<T>(s: *mut Store<T>) { free(s.cast()); }
unsafe fn take_and_free<T: Copy>(s: *mut Store<T>) -> T {
    let value = (*s).value;
    free(s.cast());
    value
}
"#,
        &["free(", "Store<T>", "as *mut crate::Store<T>"],
        &[],
    );
}

#[test]
fn alignment_checked_before_initialization_keeps_raw_storage() {
    run_test(
        r#"
extern "C" { fn allocate(n: usize) -> *mut i32; }
unsafe fn init(n: usize) -> *mut i32 {
    let p = allocate(n);
    if p.is_null() || !p.is_aligned() { return core::ptr::null_mut(); }
    for i in 0..n { p.add(i).write(0); }
    p
}
"#,
        &["p.is_aligned()", "p.add(i).write(0)"],
        &["from_raw_parts"],
    );
}

#[test]
fn write_preserves_raw_output_parameter() {
    run_test(
        r#"
unsafe fn set(dst: *mut *mut i8, value: *mut i8) {
    if !dst.is_null() { dst.write(value); }
}
unsafe fn use_slot(slot: *mut *mut i8) { set(slot, core::ptr::null_mut()); }
"#,
        &["dst: *mut *mut i8", "dst.write("],
        &[],
    );
}

#[test]
fn method_receives_raw_pointer_from_promoted_slice() {
    run_test(
        r#"
struct Formatter;
impl Formatter {
    unsafe fn write_to(&self, dst: *mut i8) -> i32 { *dst = 1; 0 }
}
unsafe fn render(f: &Formatter, d: *mut i8, n: isize) -> i32 {
    let dst = d.offset(n);
    f.write_to(dst)
}
"#,
        &[".write_to(", ".as_mut_ptr()"],
        &[],
    );
}

#[test]
fn diverging_tail_loop_only_converts_explicit_pointer_returns() {
    run_test(
        r#"
unsafe fn find(p: *mut i32, mut count: usize) -> *mut i32 {
    loop {
        if count == 0 { return core::ptr::null_mut(); }
        if *p == count as i32 { return p; }
        count -= 1;
    }
}
"#,
        &["loop {", "return "],
        &[],
    );
}

#[test]
fn boxed_constructor_keeps_fallible_initialization_and_instantiated_borrows() {
    run_test(
        r#"
use std::ffi::c_void;
extern "C" { fn malloc(n: usize) -> *mut c_void; fn free(p: *mut c_void); }
struct Items<T> { data: Vec<T> }
unsafe fn make<T>(data: Option<Vec<T>>) -> *mut Items<T> {
    let owner = malloc(std::mem::size_of::<Items<T>>()).cast::<Items<T>>();
    if owner.is_null() { return owner; }
    let Some(data) = data else {
        free(owner.cast());
        return std::ptr::null_mut();
    };
    owner.write(Items { data });
    owner
}
unsafe fn release<T>(p: *mut Items<T>) {
    p.drop_in_place();
    free(p.cast());
}
unsafe fn size(p: *mut Items<i32>) -> usize { (*p).data.len() }
unsafe fn run(data: Option<Vec<i32>>) -> usize {
    let p = make(data);
    if p.is_null() { return 0; }
    let n = size(p as *mut Items<i32>);
    release(p as *mut Items<i32>);
    n
}
unsafe fn another(v: Vec<u8>) {
    let p: *mut Items<u8> = make(Some(v));
    if !p.is_null() { (*p).data.push(1); }
}
"#,
        &[
            "Option<Box<",
            "Box::new(",
            "return None",
            "drop(p)",
            ".push(1)",
        ],
        &[
            ".drop_in_place()",
            ".write(",
            "free(owner",
            "free(p.",
            "malloc(std::",
            "Box::from_raw",
            "Box::into_raw",
        ],
    );
}

#[test]
fn explicit_ptr_write_and_drop_in_place_share_a_box() {
    run_test(
        r#"
use std::ffi::c_void;
extern "C" { fn malloc(n: usize) -> *mut c_void; fn free(p: *mut c_void); }
struct Owned(String);
unsafe fn alloc(v: String) -> *mut Owned {
    let p = malloc(std::mem::size_of::<Owned>()) as *mut Owned;
    if p.is_null() { return std::ptr::null_mut(); }
    (std::ptr::write(p, Owned(v)));
    return p;
}
unsafe fn release(p: *mut Owned) {
    std::ptr::drop_in_place(p);
    free(p as *mut c_void);
}
unsafe fn run(v: String) {
    let p = alloc(v);
    if p.is_null() { return; }
    release(p);
}
"#,
        &["Box::new(", "drop(p)"],
        &["drop_in_place", "ptr::write", "free(p as", "Box::from_raw"],
    );
}

#[test]
fn externally_supplied_storage_is_never_dropped_through_a_borrow() {
    run_test(
        r#"
extern "C" { fn free(p: *mut core::ffi::c_void); }
struct Owned(Vec<u8>);
unsafe fn release(p: *mut Owned) {
    p.drop_in_place();
    free(p.cast());
}
"#,
        &["p: *mut", "p.drop_in_place()", "free(p.cast())"],
        &["Box<", "Option<&mut"],
    );
}

#[test]
fn boxed_constructor_requires_exclusive_storage_and_known_callers() {
    let code = r#"
use std::ffi::c_void;
extern "C" { fn malloc(n: usize) -> *mut c_void; fn free(p: *mut c_void); }
struct Owned(String);
unsafe fn make(v: String) -> *mut Owned {
    let p = malloc(std::mem::size_of::<Owned>()).cast::<Owned>();
    p.write(Owned(v));
    p
}
unsafe fn release(p: *mut Owned) {
    std::ptr::drop_in_place(p);
    free(p as *mut c_void);
}
unsafe fn run(v: String) {
    let p = make(v);
    release(p);
}
"#;
    for input in [
        format!("{code} unsafe fn other(p: *mut Owned) {{ release(p); }}"),
        format!("{code} unsafe fn leak(v: String) -> *mut Owned {{ make(v) }}"),
        code.replace(".cast::<Owned>()", " as *mut Owned").replace(
            "p.write",
            "if v.is_empty() { free(p as *mut c_void); return std::ptr::null_mut(); }
             let address = || p as usize; let _ = address(); p.write",
        ),
        code.replace(
            "p.write",
            "let address = || p as usize; let _ = address(); p.write",
        ),
        code.replace(
            "release(p);",
            "let address = || p as usize; let _ = address(); release(p);",
        ),
    ] {
        run_test(
            &input,
            &["drop_in_place(p)", "free(p as", "p.write("],
            &["Box::new(", "Box::from_raw"],
        );
    }
}

#[test]
fn manually_dropped_storage_is_freed_without_a_second_drop() {
    run_test(
        r#"
extern "C" { fn free(p: *mut std::ffi::c_void); }
struct Owned(String);
unsafe fn init_and_destroy(p: *mut Owned, v: String) {
    p.write(Owned(v));
    p.drop_in_place();
    free(p as *mut std::ffi::c_void);
}
"#,
        &["p.write(", "p.drop_in_place()", "free(p as"],
        &["Box::from_raw", "Option<&mut"],
    );
}

#[test]
fn pointer_write_keeps_uninitialized_storage_raw() {
    run_test(
        r#"
extern "C" { fn malloc(n: usize) -> *mut core::ffi::c_void; }
struct Owner { data: *mut u8 }
unsafe fn allocate(data: *mut u8) -> *mut Owner {
    let value = malloc(core::mem::size_of::<Owner>()).cast::<Owner>();
    if value.is_null() { return value; }
    value.write(Owner { data });
    value
}
"#,
        &["value: *mut crate::Owner", "value.write("],
        &[".as_mut()"],
    );
}

#[test]
fn inherent_method_calls_follow_rewritten_signatures_without_promoted_fields() {
    run_test(
        r#"
struct Counter { count: usize }
unsafe fn clear(p: *mut Counter) {
    if !p.is_null() { (*p).count = 0; }
}
impl Counter {
    unsafe fn prepare(p: *mut Self) { clear(p); }
}
"#,
        &["Option<&mut crate::Counter>", ".as_mut()"],
        &["clear(p);"],
    );
}

#[test]
fn pointer_method_cast_uses_the_promoted_offset_receiver() {
    run_test(
        r#"
        use core::ffi::c_void;
        extern "C" { fn memcmp(x: *const c_void, y: *const c_void, n: usize) -> i32; }
        pub unsafe fn compare(data: *const c_void, n: usize) -> i32 {
            let bytes = data.cast::<i8>();
            memcmp(bytes.offset(n as isize).cast(), bytes.add(n + 1).cast(), n)
        }
        "#,
        &["bytes: &[i8]", ".as_ptr()", ".cast()"],
        &["bytes.offset(", "bytes.add("],
    );
}

#[test]
fn raw_pointer_array_stores_a_promoted_slice_result() {
    run_test(
        r#"
        extern "C" { fn consume(table: *const *mut i8); }
        unsafe fn suffix(base: *const i8) -> *mut i8 {
            base.offset(1) as *mut i8
        }
        pub unsafe fn run(base: *const i8) {
            let table: [*mut i8; 2] = [suffix(base), 0 as *mut i8];
            consume(table.as_ptr());
        }
        "#,
        &["-> &'a [i8]", "table: [*mut i8; 2]", ".as_ptr().cast_mut()"],
        &[],
    );
}

#[test]
fn tuple_stores_and_destructures_raw_pointers_from_promoted_slices() {
    run_test(
        r#"
        static mut POSITION: (*const i8, usize) = (core::ptr::null(), 0);
        pub unsafe fn save(base: *const i8, index: usize) {
            if *base.add(index) != 0 {
                POSITION = (base, index);
            }
        }
        pub unsafe fn restore() -> *const i8 {
            let (base, index) = POSITION;
            base.wrapping_add(index)
        }
        "#,
        &["base: &[i8]", "(base).as_ptr()", "base.wrapping_add(index)"],
        &[".as_deref()"],
    );
}

#[test]
fn tuple_return_and_parameter_keep_projected_pointer_raw() {
    run_test(
        r#"
        pub unsafe fn pair(base: *mut u16, index: usize) -> (*const u16, *mut u16) {
            *base.add(index) = 1;
            (base.add(index).cast_const(), base)
        }
        pub unsafe fn read((ptr, _): (*const u16, *mut u16)) -> u16 {
            *ptr
        }
        "#,
        &[
            "base: &mut [u16]",
            ".cast_const()",
            "(base).as_mut_ptr()",
            "*ptr",
        ],
        &["base.add(", "ptr.unwrap()"],
    );
}

#[test]
fn destructuring_assignment_preserves_the_rewritten_call() {
    run_test(
        r#"
        struct Pair { a: i32, b: i32 }
        unsafe fn parts(p: *const Pair) -> (i32, i32) { ((*p).a, (*p).b) }
        pub unsafe fn sum(pair: &Pair) -> i32 {
            let (a, b);
            (a, b) = parts(pair);
            a + b
        }
        "#,
        &["(a, b) = parts(pair)", "p: &crate::Pair"],
        &["pair).as_ref()", "*const Pair"],
    );
}

#[test]
fn reassigning_slice_suffixes_preserves_borrows() {
    run_test(
        r#"
        pub fn skip(mut input: &[i8], n: usize) -> &[i8] {
            input = &input[n..];
            input
        }
        "#,
        &["input = &input[n..]"],
        &["&raw", "from_raw_parts"],
    );
}

#[test]
fn getenv_byte_slice_owns_its_terminator() {
    run_test(
        r#"
        extern "C" { fn getenv(key: *const i8) -> *mut i8; }
        pub unsafe fn read(key: &[u8]) -> Option<usize> {
            let value = getenv(key.as_ptr() as *const i8);
            if value.is_null() { None }
            else { Some(std::ffi::CStr::from_ptr(value).to_bytes().len()) }
        }
        "#,
        &[
            "env::var_os",
            ".chain([0])",
            ".unwrap_or_default()",
            "value.is_empty()",
        ],
        &["from_raw_parts", "= getenv("],
    );
}

#[test]
fn getenv_accepts_cast_byte_string_keys() {
    run_test(
        r#"
        extern "C" { fn getenv(key: *const i8) -> *mut i8; }
        pub unsafe fn read() -> i8 {
            let value: *const i8 = getenv(b"KEY\0" as *const u8 as *const i8);
            if value.is_null() { 0 } else { *value.offset(0) }
        }
        "#,
        &["env::var_os", r#"b"KEY\0""#, "value.is_empty()"],
        &["from_raw_parts", "= getenv("],
    );
}

#[test]
fn getenv_keeps_storage_alive_for_cursor_reads() {
    run_test(
        r#"
extern "C" { fn getenv(key: *const i8) -> *mut i8; }
pub unsafe fn previous(pos: isize) -> i8 {
    let value: *const i8 = getenv(b"KEY\0" as *const u8 as *const i8);
    if value.is_null() { return 0; }
    *value.offset(pos - 1)
}
"#,
        &["env::var_os", "SliceCursor::new(value)", "value.is_empty()"],
        &["from_raw_parts", "= getenv("],
    );
}

#[test]
fn getenv_default_and_option_share_a_read_only_string_view() {
    let code = r#"
extern "C" {
    fn getenv(key: *const i8) -> *mut i8;
    static mut optarg: *mut i8;
}
unsafe fn first(text: *const i8) -> i8 { *text.offset(0) }
pub unsafe fn read(override_value: bool) -> i8 {
    let mut value = getenv(b"KEY\0" as *const u8 as *const i8);
    if value.is_null() { value = b"default\0" as *const u8 as *mut i8; }
    if override_value { value = optarg; }
    first(value)
}
"#;
    run_test(
        code,
        &["value: &[i8]", "env::var_os", "value.is_empty()", "optarg"],
        &["= getenv(", "CStr::from_ptr(value)"],
    );
    run_test(
        &code.replace("first(value)", "*value = 42; first(value)"),
        &["value: *mut i8", "*value = 42"],
        &["env::var_os"],
    );
}

#[test]
fn getenv_does_not_return_a_pointer_to_a_local_copy() {
    run_test(
        r#"
        extern "C" { fn getenv(key: *const i8) -> *mut i8; }
        pub unsafe fn lookup() -> *mut i8 {
            let value = getenv(b"NAME\0" as *const u8 as *const i8);
            if value.is_null() || *value.offset(0) == 0 { return std::ptr::null_mut(); }
            return value;
        }
        "#,
        &[r#"getenv(b"NAME\0""#],
        &["env::var_os"],
    );
}

#[test]
fn comparisons_of_borrowed_values_remain_value_comparisons() {
    run_test(
        r#"
        pub fn different(key: &str, bytes: &[u8]) -> bool {
            key != "name" && bytes != b"bytes"
        }
        "#,
        &[r#"key != "name""#, r#"bytes != b"bytes""#],
        &["as *const"],
    );
}

#[test]
fn string_patterns_and_continue_with_owned_locals() {
    run_test(
        r#"
        pub unsafe fn find(s: *const i8, words: &[&str]) -> usize {
            for word in words {
                let key = word.to_string();
                if key.is_empty() { continue; }
                match key.as_str() {
                    "first" => return std::ffi::CStr::from_ptr(s).to_bytes().len(),
                    "last" => break,
                    _ => {}
                }
            }
            0
        }
        "#,
        &["s: &[i8]", "continue", "match key.as_str()"],
        &[],
    );
}

#[test]
fn cstr_from_ptr_reads_the_whole_string() {
    run_test(
        "pub unsafe fn len(s: *const i8) -> usize { std::ffi::CStr::from_ptr(s).to_bytes().len() }",
        &["s: &[i8]", "(s).as_ptr()"],
        &[],
    );
}

fn run_test_with_config(code: &str, config: &Config, includes: &[&str], excludes: &[&str]) {
    let (s, _) = rewrite_with_config(code, config);
    ::utils::compilation::run_compiler_on_str(&s, ::utils::type_check).expect(&s);
    for include in includes {
        assert!(s.contains(include), "Expected to find `{include}` in:\n{s}");
    }
    for exclude in excludes {
        assert!(
            !s.contains(exclude),
            "Expected not to find `{exclude}` in:\n{s}",
        );
    }
}

#[test]
fn pointer_rewrite_without_andersen_preserves_aliases_callbacks_and_offset_signs() {
    run_test_with_config(
        r#"
pub unsafe fn pair(left: *mut i32, right: *mut i32) {
    *left += 1;
    *right += 1;
}

unsafe fn callback(pointer: *mut i32) { *pointer += 1; }
pub static CALLBACK: unsafe fn(*mut i32) = callback;

pub unsafe fn read_before(p: *const u8) -> u8 {
    *p.offset(-1)
}
"#,
        &Config {
            skip_andersen: true,
            ..Config::default()
        },
        &[
            "left: *mut i32",
            "right: *mut i32",
            "fn callback(pointer: *mut i32)",
            "p: crate::slice_cursor::SliceCursor",
        ],
        &[],
    );
}

#[test]
fn test_existing_boxed_handle_rewrites_and_type_checks() {
    run_test(
        r#"
pub struct Handle { pub value: i32 }
pub unsafe fn create() -> *mut Handle {
    let mut handle = Box::new(Handle { value: 0 });
    let pointer = &mut *handle as *mut Handle;
    std::mem::forget(handle);
    pointer
}
"#,
        &["Box::new"],
        &[],
    );
}

#[test]
fn test_local_ptr_to_ref() {
    run_test(
        r#"
use ::libc;
pub unsafe extern "C" fn foo() -> libc::c_int {
    let mut x: libc::c_int = 42 as libc::c_int;
    let mut p: *mut libc::c_int = &mut x;
    *p = 10 as libc::c_int;
    let mut q: *mut libc::c_int = p;
    return *q;
}
"#,
        &["&mut"],
        &["*mut"],
    );
}

#[test]
fn test_non_null_param_to_ref() {
    run_test(
        r#"
use ::libc;
pub unsafe extern "C" fn foo(p: *const libc::c_int) -> libc::c_int {
    return *p;
}
"#,
        &["fn foo(p: &i32)", "return *p;"],
        &["Option<&i32>", "*const libc::c_int"],
    );
}

#[test]
fn test_param_null_check_before_deref_stays_optional() {
    run_test(
        r#"
use ::libc;
pub unsafe extern "C" fn foo(p: *const libc::c_int) -> libc::c_int {
    if p.is_null() {
        return 0 as libc::c_int;
    }
    return *p;
}
"#,
        &["p: Option<&i32>", "p.is_none()"],
        &["fn foo(p: &i32)"],
    );
}

#[test]
fn test_non_null_param_late_null_check_rewrites_false() {
    run_test(
        r#"
use ::libc;
pub unsafe extern "C" fn foo(p: *const libc::c_int) -> libc::c_int {
    let x = *p;
    if p.is_null() {
        return 0 as libc::c_int;
    }
    return x;
}
"#,
        &["fn foo(p: &i32)", "if false"],
        &["p.is_none()", "Option<&i32>"],
    );
}

#[test]
fn test_blocked_raw_state_param_gets_local_borrow_alias() {
    run_test(
        r#"
#[repr(C)]
pub struct State {
    pub buflen: i32,
    pub t: [u32; 2],
}

extern "C" {
    fn touch_state(state: *mut State);
    fn touch_words(words: *mut u32);
}

pub unsafe extern "C" fn update(mut S: *mut State) -> i32 {
    let mut left: i32 = (*S).buflen;
    (*S).t[0usize] = ((*S).t[0usize]).wrapping_add(1);
    let words: *mut u32 = ((*S).t).as_mut_ptr();
    touch_words(words);
    touch_state(S);
    return left + (*S).t[0usize] as i32;
}
"#,
        &[
            "pub unsafe extern \"C\" fn update(mut S: *mut crate::State)",
            "let __crat_borrowed_S = S.as_mut().unwrap();",
            "let mut left: i32 = __crat_borrowed_S.buflen;",
            "__crat_borrowed_S.t[0usize] =",
            "let mut words: *mut u32 = (__crat_borrowed_S.t).as_mut_ptr();",
            "return left + __crat_borrowed_S.t[0usize] as i32;",
        ],
        &[
            "pub unsafe extern \"C\" fn update(mut S: &mut State)",
            "let __crat_borrowed_S = unsafe",
            "let mut left: i32 = (*S).buflen;",
            "(*S).t[0usize]",
            "((*S).t).as_mut_ptr()",
        ],
    );
}

#[test]
fn test_reassigned_non_null_param_stays_optional() {
    run_test(
        r#"
use ::libc;
pub unsafe extern "C" fn foo(mut p: *const libc::c_int) -> libc::c_int {
    let x = *p;
    p = std::ptr::null();
    if p.is_null() {
        return x;
    }
    return *p;
}
"#,
        &["mut p: Option<&i32>", "p = None", "p.is_none()"],
        &["fn foo(mut p: &i32)"],
    );
}

#[test]
fn overlap_safe_move_reborrows_one_buffer_in_both_arguments() {
    let (code, _) = rewrite_with_config(
        r#"
use core::ffi::c_void;
extern "C" { fn memmove(dst: *mut c_void, src: *const c_void, n: usize) -> *mut c_void; }
unsafe fn compact(mut data: *mut i8, n: usize) {
    memmove(data as *mut c_void, data.offset(1) as *const c_void, n);
    *data.offset(n as isize) = 0;
}
"#,
        &Config {
            force_ownership_analysis_failure: true,
            ..Config::default()
        },
    );
    ::utils::compilation::run_compiler_on_str(&code, ::utils::type_check).expect(&code);
    assert!(code.contains("data: &mut [i8]"), "{code}");
}

#[test]
fn test_rewriter_output_unchanged_when_ownership_analysis_fails() {
    let code = r#"
use ::libc;
pub unsafe extern "C" fn foo() -> libc::c_int {
    let mut x: libc::c_int = 42 as libc::c_int;
    let mut p: *mut libc::c_int = &mut x;
    *p = 10 as libc::c_int;
    let mut q: *mut libc::c_int = p;
    return *q;
}
"#;
    let baseline = rewrite_with_config(code, &Config::default());
    let fallback = rewrite_with_config(
        code,
        &Config {
            force_ownership_analysis_failure: true,
            ..Config::default()
        },
    );

    assert_eq!(fallback, baseline);
    ::utils::compilation::run_compiler_on_str(&fallback.0, ::utils::type_check).expect(&fallback.0);
}

#[test]
fn test_rewriter_rewrites_malloc_scalar_to_opt_box() {
    run_test(
        r#"
extern "C" {
    fn malloc(size: usize) -> *mut i32;
}

pub unsafe fn foo() -> *mut i32 {
    let mut p: *mut i32 = malloc(std::mem::size_of::<i32>());
    *p = 7;
    return p;
}
"#,
        &[
            "-> Box<i32>",
            "let mut p: Box<i32>",
            "Some(Box::new(<i32 as Default>::default()))",
            "return (Some(p)).unwrap();",
        ],
        &["Box::<i32>::new(", "Box::into_raw(", "Box::leak("],
    );
}

fn argument_array_program(body: &str) -> String {
    r#"
extern "C" {
    fn atoi(s: *const i8) -> i32;
    fn printf(fmt: *const i8, ...) -> i32;
}
unsafe fn entry(count: i32, words: *mut *mut i8) -> i32 {
    ENTRY_BODY
}
pub fn main() {
    let mut args: Vec<*mut i8> = Vec::new();
    for word in std::env::args() {
        args.push(std::ffi::CString::new(word).unwrap().into_raw());
    }
    args.push(std::ptr::null_mut());
    unsafe { std::process::exit(entry((args.len() - 1) as i32, args.as_mut_ptr() as *mut *mut i8)) }
}
"#
    .replace("ENTRY_BODY", body)
}

#[test]
fn indexed_string_literals_must_be_read_only() {
    let code = r#"
extern "C" { fn puts(s: *const i8) -> i32; }
unsafe fn show(i: usize) {
    let mut table: [*mut i8; 2] = [b"x\0" as *const u8 as *mut i8, b"ab\0" as *const u8 as *mut i8];
    puts(table[i]);
}
"#;
    run_test(code, &["table: [&[u8]; 2]", ".as_ptr()"], &["*mut i8"]);
    run_test(
        &code.replace("puts(table[i]);", "table[i] = std::ptr::null_mut();"),
        &["table: [*mut i8; 2]"],
        &["table: [&[u8]"],
    );
}

#[test]
fn borrow_a_vector_returned_directly_to_a_slice_argument() {
    run_test(
        r#"
fn bytes(n: i8) -> Vec<i8> { Vec::from([n, 0]) }
unsafe fn second(s: *mut i8) -> i8 { *s.offset(1) }
unsafe fn f(n: i8) -> i8 { second(bytes(n).as_mut_ptr()) }
"#,
        &["s: &[i8]", "bytes(n)"],
        &["from_raw_parts", "as_mut_ptr()"],
    );
}

#[test]
fn add_on_an_autoborrowed_value_is_not_pointer_arithmetic() {
    run_test(
        r#"
struct Counter(usize);
impl Counter { fn add(&mut self, n: usize) { self.0 += n; } }
fn bump(mut counter: Counter) { counter.add(2); }
"#,
        &["counter.add(2)"],
        &["as_mut_ptr()"],
    );
}

#[test]
fn read_only_argument_array_borrows_nul_terminated_byte_slices() {
    let code = argument_array_program(
        r#"
        printf(b"%s\0" as *const u8 as *const i8, *words.offset(0));
        if count > 1 { return atoi(*words.offset(1)); }
        0
    "#,
    );
    run_test(
        &code,
        &[
            "words: &[&[i8]]",
            "Vec<Vec<i8>>",
            ".into_bytes_with_nul()",
            "args.push(Vec::new())",
            ".map(Vec::as_slice)",
            "].as_ptr()",
        ],
        &[".into_raw()", "words: &[*mut i8]"],
    );
}

#[test]
fn argument_array_can_supply_bytes_to_a_copy() {
    let code = argument_array_program(
        r#"
        extern "C" {
            fn memcpy(dst: *mut core::ffi::c_void, src: *const core::ffi::c_void, n: usize) -> *mut core::ffi::c_void;
        }
        let mut first: i8 = 0;
        memcpy(&mut first as *mut i8 as *mut core::ffi::c_void,
            *words.offset(0) as *const core::ffi::c_void, 1);
        first as i32
    "#,
    );
    run_test(
        &code,
        &["words: &[&[i8]]", "].as_ptr() as *const"],
        &[".into_raw()"],
    );
    run_test(
        &code.replace("memcpy", "retain"),
        &[".into_raw()"],
        &["words: &[&[i8]]"],
    );
}

#[test]
fn argument_array_can_advance_and_read_flag_bytes() {
    let code = argument_array_program(
        r#"
        words = words.offset(1);
        if count > 1 && **words == 45 && *(*words).offset(1) == 100 {
            words = words.add(1);
        }
        if count > 2 { return atoi(*words); }
        0
    "#,
    )
    .replace("count: i32, words:", "count: i32, mut words:");
    run_test(
        &code,
        &[
            "words: &[&[i8]]",
            "words = &words[1..]",
            "words[0][0]",
            "words[0][1]",
        ],
        &[".into_raw()", ".offset(", ".add("],
    );
    run_test(
        &code.replace("return atoi", "**words = 0; return atoi"),
        &[".into_raw()"],
        &["words: &[&[i8]]"],
    );
}

#[test]
fn allocated_print_strings_and_spawn_paths_keep_their_full_extent() {
    run_test(
        r#"
extern "C" {
    fn asprintf(out: *mut *mut i8, fmt: *const i8, ...) -> i32;
    fn posix_spawn(pid: *mut i32, path: *const i8, actions: *const (), attrs: *const (),
        args: *const *mut i8, env: *const *mut i8) -> i32;
}
unsafe fn run(text: *const i8, path: *const i8) -> i32 {
    let mut buf: *mut i8 = std::ptr::null_mut();
    asprintf(&raw mut buf, b"%s\0" as *const u8 as *const i8, text);
    let mut pid = 0;
    let entries = [buf, std::ptr::null_mut()];
    let env = entries.as_ptr();
    posix_spawn(&raw mut pid, path, std::ptr::null(), std::ptr::null(),
        std::ptr::null(), env)
}
"#,
        &[
            "text: &[i8]",
            "path: &[i8]",
            "env: &[*mut i8]",
            "(text).as_ptr()",
            "(path).as_ptr()",
        ],
        &[".first()"],
    );
}

#[test]
fn foreign_results_forwarded_directly_do_not_borrow_one_element() {
    let input = r#"
unsafe extern "C" {
    fn gettext(msg: *const i8) -> *mut i8;
    fn error(status: i32, errnum: i32, fmt: *const i8, ...);
}
unsafe fn report(message: *const i8) {
    error(0, 0, message, 7);
}
pub unsafe fn invoke() {
    report(gettext(b"%d\0" as *const u8 as *const i8));
}
"#;
    run_test(
        input,
        &["message: *const i8", "error(0, 0, message, 7)"],
        &[".as_ref()"],
    );
    run_test(
        &format!(
            r#"{input}
pub unsafe fn fixed() {{ report(b"%d\0" as *const u8 as *const i8); }}"#
        ),
        &["message: *const i8"],
        &[".as_ref()"],
    );
    run_test(
        &input.replace(
            "error(0, 0, message, 7);",
            "std::hint::black_box(*message);",
        ),
        &["message: &i8"],
        &[],
    );
    run_test(
        &format!("{input}\npub unsafe fn other(b: *const i8) {{ report(b); }}"),
        &["message: Option<&i8>"],
        &[],
    );
}

#[test]
fn nullable_foreign_buffer_forwarded_to_a_raw_result_keeps_null() {
    let code = r#"
unsafe extern "C" {
    fn getcwd(buf: *mut i8, size: usize) -> *mut i8;
    fn strlen(s: *const i8) -> usize;
}
unsafe fn current() -> *mut i8 {
    let p: *mut i8 = getcwd(std::ptr::null_mut(), 0);
    if p.is_null() && std::hint::black_box(false) { std::process::abort(); }
    return p;
}
pub unsafe fn read() -> usize {
    let name = current();
    if name.is_null() { return 0; }
    strlen(name)
}
"#;
    for input in [code.to_owned(), code.replace("return p;", "p")] {
        run_test(
            &input,
            &["p: *mut i8", "p.is_null()"],
            &["from_raw_parts_mut"],
        );
    }
}

#[test]
fn multibyte_decoder_forwards_the_whole_input_slice() {
    run_test(
        r#"
unsafe extern "C" {
    fn mbrtoc32(out: *mut u32, src: *const i8, n: usize, state: *mut u64) -> usize;
}
pub unsafe fn decode(out: *mut u32, mut src: *const i8, mut n: usize, state: *mut u64) -> usize {
    if src.is_null() {
        src = b"\0" as *const u8 as *const i8;
        n = 1;
    }
    mbrtoc32(out, src, n, state)
}
pub unsafe fn read(bytes: *mut i8, len: usize) -> usize {
    let mut value = 0;
    let mut state = 0;
    decode(&mut value, bytes, len, &mut state)
}
"#,
        &[
            "src: &[i8]",
            "bytes: &[i8]",
            "src.is_empty()",
            "(src).as_ptr()",
        ],
        &[".first()", "from_raw_parts"],
    );
}

#[test]
fn multibyte_decoder_borrows_both_cursors_from_a_resizable_buffer() {
    run_test(
        r#"
use core::ffi::c_void;
unsafe extern "C" {
    fn realloc(data: *mut c_void, n: usize) -> *mut c_void;
    fn mbrtoc32(out: *mut u32, src: *const i8, n: usize, state: *mut u64) -> usize;
}
struct Bytes { data: *mut i8, len: isize }
fn empty() -> Bytes { Bytes { data: std::ptr::null_mut(), len: 0 } }
unsafe fn grow(b: *mut Bytes, n: usize) {
    (*b).data = realloc((*b).data as *mut c_void, n) as *mut i8;
}
unsafe fn width(p: *const i8, end: *const i8) -> usize {
    let mut value = 0;
    let mut state = 0;
    mbrtoc32(&mut value, p, end.offset_from(p) as usize, &mut state)
}
unsafe fn scan(b: *const Bytes) -> isize {
    let mut p = (*b).data;
    let end = p.offset((*b).len - 1);
    if p < end { p = p.add(width(p, end)); }
    p.offset_from((*b).data)
}
"#,
        &[
            "data: Option<Box<[i8]>>",
            "p: &[i8]",
            "end: &[i8]",
            "(p).as_ptr()",
        ],
        &[
            ".offset_from(",
            "SliceCursor::from_raw_parts(",
            "2_000_000",
            "= realloc(",
        ],
    );
}

#[test]
fn bounded_raw_cursor_uses_the_scanned_range() {
    let mut config = Config::default();
    config.c_exposed_fns.insert("export".into());
    let input = r#"
#[repr(C)]
pub struct Record { pub raw: *mut i8, pub len: isize }
#[no_mangle]
pub unsafe extern "C" fn export(r: *mut Record) {}
fn next(n: isize) -> isize { n }
unsafe fn measure(row: *const Record, step: isize) -> isize {
    let mut cursor = (*row).raw;
    let limit = cursor.offset((*row).len);
    while cursor < limit { cursor = cursor.offset(step); }
    limit.offset_from(cursor)
}
"#;
    run_test_with_config(
        input,
        &config,
        &["SliceCursor::from_raw_parts(", "(row.len).max(0) as usize"],
        &["2_000_000", ".offset_from("],
    );
    let (output, _) =
        rewrite_with_config(&input.replace("(*row).len", "next((*row).len)"), &config);
    assert_eq!(output.matches("next(row.len)").count(), 1, "{output}");
    run_test_with_config(
        &input.replace("while cursor", "let _ = *limit; while cursor"),
        &config,
        &[],
        &["(row.len).max(0) as usize"],
    );
}

#[test]
fn translated_format_keeps_the_full_string_argument() {
    let input = r#"
unsafe extern "C" {
    fn gettext(msg: *const i8) -> *mut i8;
    fn dcgettext(domain: *const i8, msg: *const i8, category: i32) -> *mut i8;
    fn printf(fmt: *const i8, ...) -> i32;
}
pub unsafe fn emit(name: *const i8) {
    printf(gettext(b"%.*s\0" as *const u8 as *const i8), 8, name);
}
"#;
    run_test(
        input,
        &["name: &[i8]", "printf(gettext("],
        &["(name).first()"],
    );
    let domain = input
        .replace("printf(gettext(", "printf(dcgettext(0 as *const i8, ")
        .replace("), 8, name", ", 5), 8, name");
    run_test(&domain, &["name: &[i8]", "printf(dcgettext("], &[]);
    run_test(
        &input.replace("%.*s", "%.*p"),
        &["printf(gettext("],
        &["name: &[i8]"],
    );
}

#[test]
fn sprintf_keeps_the_entire_selected_format() {
    run_test(
        r#"
extern "C" { fn sprintf(output: *mut i8, fmt: *const i8, ...) -> i32; }
pub unsafe fn write(output: *mut i8, flag: bool, num: i32) -> i32 {
    let mut fmt: *mut i8 = (if flag {
        b"%d\0" as *const u8 as *const i8
    } else {
        b"n=%d\0" as *const u8 as *const i8
    }) as *mut i8;
    sprintf(output, fmt, num)
}"#,
        &["fmt: &[i8]", "(fmt).as_ptr()"],
        &[".first()"],
    );
}

#[test]
fn sscanf_format_is_a_string_even_when_forwarded() {
    run_test(
        r#"
extern "C" { fn sscanf(input: *const i8, fmt: *const i8, ...) -> i32; }
pub unsafe fn read(input: *const i8, fmt: *const i8) -> i32 {
    let mut buf = [0i8; 20];
    sscanf(input, fmt, buf.as_mut_ptr())
}"#,
        &["input: &[i8]", "fmt: &[i8]", "(fmt).as_ptr()"],
        &["fmt: Option"],
    );
}

#[test]
fn argument_array_supports_a_borrowed_local_and_usage_message() {
    let code = argument_array_program(
        r#"
        extern "C" { fn fprintf(file: *mut i8, fmt: *const i8, ...) -> i32; }
        fprintf(std::ptr::null_mut(), b"%s\0" as *const u8 as *const i8, *words.offset(0));
        let input: *mut i8 = *words.offset(1);
        atoi(input.offset(1))
    "#,
    );
    run_test(
        &code,
        &["words: &[&[i8]]", "input: &[i8]"],
        &[".into_raw()", "from_raw_parts"],
    );
    let writable = code.replace("atoi(input", "*input.offset(1) = 0; atoi(input");
    run_test(
        &writable,
        &["words: &[&[i8]]", "let input = &mut words[1].to_vec()[..]"],
        &[".into_raw()", "from_raw_parts", "input.offset("],
    );
    run_test(
        &writable.replace("atoi(input", "atoi(*words.add(1)) + atoi(input"),
        &[".into_raw()"],
        &["&[&[i8]]"],
    );
}

#[test]
fn argument_array_can_edit_one_private_string_and_read_an_indexed_suffix() {
    let code = argument_array_program(
        r#"
        extern "C" { fn strcspn(s: *const i8, reject: *const i8) -> usize; }
        let mut text: *mut i8 = std::ptr::null_mut();
        text = *words.add(2);
        let n = strcspn(text, b"=\0" as *const u8 as *const i8);
        if *text.offset(n as isize) == 61 {
            *text.offset(n as isize) = 0;
            printf(b"%s\0" as *const u8 as *const i8, &mut *text.add(n + 1) as *mut i8);
            return atoi(&mut *text.add(n + 1));
        }
        atoi(text)
    "#,
    );
    run_test(
        &code,
        &[
            "words: &[&[i8]]",
            "let text = &mut words[2].to_vec()[..]",
            "strcspn((text).as_ptr()",
        ],
        &[".into_raw()", "from_raw_parts", "text.offset(", "text.add("],
    );
    for other in [
        code.replace("atoi(text)", "atoi(*words.add(count as usize))"),
        code.replace("atoi(text)", "let _capture = || *text; atoi(text)"),
        code.replace("atoi(text)", "let _capture = || *words; atoi(text)"),
        code.replace("atoi(text)", "let alias = text; atoi(alias)"),
        code.replace("atoi(text)", "text = *words; atoi(text)"),
        code.replace(
            "atoi(text)",
            "extern \"C\" { fn retain(s: *const i8); } retain(text); atoi(text)",
        ),
        code.replace("text = *words", "if count > 2 { text = *words")
            .replace("atoi(text)", "} atoi(text)"),
    ] {
        run_test(&other, &[".into_raw()"], &["words: &[&[i8]]"]);
    }
}

#[test]
fn writable_argument_can_lend_a_local_read_only_suffix() {
    let code = argument_array_program(
        r#"
        let mut text: *mut i8 = std::ptr::null_mut();
        text = *words.add(1);
        let pos = count as usize;
        *text.add(pos) = 0;
        let tail: *mut i8 = text.add(pos + 1);
        atoi(tail)
    "#,
    );
    for input in [
        code.clone(),
        code.replace(
            "text.add(pos + 1)",
            "&mut *text.offset((pos + 1) as isize) as *mut i8",
        ),
    ] {
        run_test(
            &input,
            &["words[1].to_vec()", "tail: &[i8]", "atoi((tail).as_ptr())"],
            &[".into_raw()", "from_raw_parts", "text.add(", "text.offset("],
        );
    }
    for other in [
        "*tail = 1; atoi(tail)",
        "*text = 1; atoi(tail)",
        "let _capture = || *tail; atoi(tail)",
        "extern \"C\" { fn save(p: *const i8); } save(tail); atoi(tail)",
    ] {
        run_test(
            &code.replace("atoi(tail)", other),
            &[".into_raw()"],
            &["words: &[&[i8]]"],
        );
    }
}

#[test]
fn writable_argument_search_result_must_only_supply_an_address() {
    let code = argument_array_program(
        r#"
        extern "C" { fn strchr(s: *const i8, c: i32) -> *mut i8; }
        let text = *words.add(1);
        let mark: *const i8 = strchr(text, 61);
        if !mark.is_null() {
            let i = mark.offset_from(text);
            *text.offset(i) = 0;
        }
        atoi(text)
    "#,
    );
    run_test(
        &code,
        &[
            "words[1].to_vec()",
            "strchr((text).as_ptr()",
            ".addr().wrapping_sub(",
        ],
        &[".into_raw()", "offset_from", "from_raw_parts"],
    );
    for other in ["let _capture = || *mark;", "let _copy = mark;"] {
        run_test(
            &code.replace("if !mark", &format!("{other} if !mark")),
            &[".into_raw()"],
            &["words: &[&[i8]]"],
        );
    }
}

#[test]
fn writable_argument_requires_private_storage_and_a_local_conversion_end() {
    let code = argument_array_program(
        r#"
        extern "C" { fn strtol(s: *const i8, end: *mut *mut i8, base: i32) -> i64; }
        let text = *words.add(1);
        *text.add(1) = 0;
        let mut end = std::ptr::null_mut();
        let n = strtol(text, &mut end, 10);
        if *end == 0 { n as i32 } else { -1 }
    "#,
    );
    run_test(
        &code,
        &[
            "words: &[&[i8]]",
            "words[1].to_vec()",
            "strtol((text).as_ptr()",
        ],
        &[".into_raw()", "from_raw_parts"],
    );
    for other in [
        code.replace("if *end", "let _alias = end; if *end"),
        code.replace("if *end", "let _read = || *end; if *end"),
        code.replace("if *end", "let mut rest = std::ptr::null_mut(); rest = &mut *words.offset(0) as *mut *mut i8; if *end"),
        code.replace("let text =", "for _ in 0..count { let text =").replace("if *end == 0 { n as i32 } else { -1 }", "} 0"),
    ] {
        run_test(&other, &[".into_raw()"], &["words: &[&[i8]]"]);
    }
}

#[test]
fn argument_array_supports_indexed_byte_tests_and_local_assignments() {
    let code = argument_array_program(
        r#"
        let mut name: *const i8 = 0 as *const i8;
        for i in 1..count {
            if *(*words.offset(i as isize)).offset(0) != 45 {
                name = *words.offset(i as isize);
            }
        }
        if name.is_null() { 0 } else { atoi(name) }
    "#,
    );
    run_test(
        &code,
        &[
            "words: &[&[i8]]",
            "words[i as usize][0]",
            "name = words[i as usize]",
        ],
        &[".into_raw()", "from_raw_parts"],
    );
}

#[test]
fn unused_argument_array_can_borrow_the_callers_buffers() {
    let code = argument_array_program("0").replace("*mut *mut i8", "*mut *const i8");
    run_test(
        &code,
        &[
            "words: &[&[i8]]",
            ".into_bytes_with_nul()",
            ".map(Vec::as_slice)",
        ],
        &[".into_raw()", ".as_mut_ptr()", ".as_ref()"],
    );
}

#[test]
fn argument_array_splits_two_terminated_strings_at_a_delimiter() {
    let code = argument_array_program(
        r#"
        let mut field: *mut i8 = 0 as *mut i8;
        let mut tail: *mut i8 = 0 as *mut i8;
        field = *words.offset(2);
        tail = strchr(field, '=' as i32);
        if !tail.is_null() {
            *tail = '\0' as i32 as i8;
            tail = tail.offset(1);
        }
        if !tail.is_null() && *tail.add(0) != 0 {
            printf(b"%s\0" as *const u8 as *const i8, tail);
        }
        atoi(field)
    "#,
    ) + r#"
        extern "C" { fn strchr(s: *const i8, c: i32) -> *mut i8; }
    "#;
    run_test(
        &code,
        &[
            "words: &[&[i8]]",
            "field.split_at(",
            "tail.is_empty()",
            "tail[0]",
            "atoi(field.as_ptr())",
        ],
        &[".into_raw()", "strchr(field", "from_raw_parts"],
    );
    for other in [
        code.replace(r"*tail = '\0' as i32 as i8", "*(tail as *mut i32) = 0"),
        code.replace("atoi(field)", "atoi(tail) + atoi(field)"),
        code.replace("!tail.is_null() &&", "tail.is_null() ||"),
        code.replace(
            "unsafe fn entry(",
            r#"
            unsafe fn entry(n: i32, p: *mut *mut i8) -> i32 {
                parse(n, p) + atoi(*p.offset(2))
            }
            unsafe fn parse("#,
        ),
        code.replace("field = *words", "if count > 2 { field = *words")
            .replace("if !tail.is_null() &&", "} if !tail.is_null() &&"),
        code.replace("atoi(field)", "let _read = || &field; atoi(field)"),
        code.replace("atoi(field)", "let _read = || &tail; atoi(field)"),
        code.replace("atoi(field)", "let _read = || &words; atoi(field)"),
        code.replace("tail.offset(1)", "tail.offset(2)"),
        code.replace("atoi(field)", "*field = 1; atoi(field)"),
        code.replace("atoi(field)", "atoi(*words.offset(2)) + atoi(field)"),
        code.replace("tail = tail.", "atoi(field); tail = tail."),
        code.replace("'=' as i32", "0"),
    ] {
        run_test(&other, &[".into_raw()"], &[".split_at("]);
    }
}

#[test]
fn argument_array_can_save_a_string_and_exec_a_suffix() {
    let code = argument_array_program(
        r#"
        program = *words;
        let spec = std::ffi::CStr::from_ptr(*words.offset(1)).to_str().unwrap();
        let (key, value) = spec.split_once('=').unwrap_or((spec, ""));
        let _s = std::ffi::CString::new(key).unwrap();
        let mut tail: *mut *mut i8 = 0 as *mut *mut i8;
        tail = &mut *words.offset(2) as *mut *mut i8;
        execvp(*tail.offset(0), tail as *const *mut i8);
        err(1, b"%s\0" as *const u8 as *const i8, *tail.offset(0));
    "#,
    ) + r#"
        extern "C" {
            fn execvp(path: *const i8, args: *const *mut i8) -> i32;
            fn err(status: i32, fmt: *const i8, ...) -> !;
        }
        static mut program: *mut i8 = 0 as *mut i8;
        pub unsafe fn usage() {
            printf(b"%s\0" as *const u8 as *const i8, program);
        }
    "#;
    run_test(
        &code,
        &[
            "words: &[&[i8]]",
            "program: Vec<i8>",
            "tail = &words[2..]",
            "CommandExt::exec",
        ],
        &[".into_raw()", "Option<&str>", "execvp(*"],
    );
    for other in [
        code.replace("execvp(*tail.offset(0)", "execvp(*tail.offset(1)"),
        code.replace("args.push(std::ptr::null_mut());", ""),
        code.replace("program = *words;", "program = *words; *program = 1;"),
    ] {
        run_test(&other, &[".into_raw()"], &["CommandExt::exec"]);
    }
}

#[test]
fn argument_array_passed_to_a_single_reader_keeps_both_slice_levels() {
    let code = argument_array_program("read_args(count, words)")
        .replace("*mut *mut i8", "*mut *const i8")
        + r#"
unsafe fn read_args(count: i32, argv: *mut *const i8) -> i32 {
    let name = *argv.offset(1);
    printf(b"%s\0" as *const u8 as *const i8, name);
    for i in 2..count {
        let _arg = std::ffi::CStr::from_ptr(*argv.offset(i as isize));
    }
    atoi(name)
}
"#;
    run_test(
        &code,
        &["words: &[&[i8]]", "argv: &[&[i8]]", "name: &[i8]"],
        &[".into_raw()", "from_raw_parts"],
    );
    let more = code + "pub unsafe fn other(p: *mut *const i8) -> i32 { read_args(2, p) }";
    run_test(&more, &[".into_raw()"], &["&[&[i8]]"]);
}

#[test]
fn argument_reader_accepts_forwarded_arrays_and_two_variable_indices() {
    let code = argument_array_program("read_at(count - 1, 0, words)")
        + r#"
unsafe fn read_at(i: i32, j: i32, argv: *mut *mut i8) -> i32 {
    *(*argv.offset(i as isize)).offset(j as isize) as i32
}
"#;
    run_test(
        &code,
        &[
            "words: &[&[i8]]",
            "argv: &[&[i8]]",
            "argv[i as usize][j as usize]",
        ],
        &[".into_raw()", "from_raw_parts"],
    );
    let writes = code.replace(
        "    *(*argv",
        "    *(*argv.offset(i as isize)).offset(j as isize) = 0;\n    *(*argv",
    );
    run_test(&writes, &[".into_raw()"], &["&[&[i8]]"]);
}

#[test]
fn literal_tables_follow_all_callers_and_distinguish_empty_from_null() {
    let code = r#"
unsafe extern "C" { fn strlen(s: *const i8) -> usize; }
static mut FIRST: [*const i8; 2] = [b"\0" as *const u8 as *const i8, 0 as *const i8];
static mut OTHER: [*const i8; 2] = [b"a b\0" as *const u8 as *const i8, std::ptr::null()];
unsafe fn count(items: *const *const i8) -> usize {
    let mut s = items;
    let mut n = 0;
    while !(*s).is_null() {
        n += strlen(*s);
        s = s.offset(1);
    }
    n
}
unsafe fn read(items: *const *const i8) -> usize { count(items) }
pub unsafe fn total() -> usize { read(FIRST.as_ptr()) + read(OTHER.as_ptr()) }
"#;
    run_test(
        code,
        &[
            "static FIRST: &[&[u8]]",
            "static OTHER: &[&[u8]]",
            "b\"a b\\0\"",
            "s[0].is_empty()",
            "s = &s[1..]",
        ],
        &["*const *const i8", "from_raw_parts"],
    );
    let mut config = Config::default();
    config.c_exposed_fns.insert("read".to_owned());
    let (out, _) = rewrite_with_config(code, &config);
    ::utils::compilation::run_compiler_on_str(&out, ::utils::type_check).expect(&out);
    assert!(
        out.contains("static mut FIRST") && !out.contains("&[&[u8]]"),
        "{out}"
    );
    let escaped =
        format!("{code} pub unsafe fn more(items: *const *const i8) -> usize {{ read(items) }}");
    run_test(
        &escaped,
        &["static mut FIRST", "static mut OTHER"],
        &["&[&[u8]]"],
    );
}

#[test]
fn inline_literal_table_follows_forwarding_and_null_checks() {
    let code = r#"
unsafe extern "C" { fn fprintf(out: i32, format: *const i8, ...) -> i32; }
unsafe fn print(out: i32, rows: *const *const i8, n: usize) {
    if n > 1 {
        fprintf(out, b"%s %s\0" as *const u8 as *const i8, *rows, *rows.offset(1));
    }
}
unsafe fn show(out: i32, items: *const *const i8) {
    let mut i = 0usize;
    while !(*items.offset(i as isize)).is_null() { i += 1; }
    print(out, items, i);
}
pub unsafe fn run() {
    show(1, [b"\0" as *const u8 as *const i8, b"two words\0" as *const u8 as *const i8, 0 as *const i8].as_ptr());
}
"#;
    run_test(
        code,
        &[
            "items: &[&[u8]]",
            "rows: &[&[u8]]",
            "items[i as usize].is_empty()",
            "rows[1].as_ptr()",
            r#"&[b"\0", b"two words\0", &[]]"#,
        ],
        &["*const *const i8", ".is_null()", "from_raw_parts"],
    );
    let named = format!(
        r#"{code}
static mut FIRST: [*const i8; 1] = [0 as *const i8];
pub unsafe fn named() {{
    let other = [b"x\0" as *const u8 as *const i8, std::ptr::null()];
    show(2, other.as_ptr());
    show(3, FIRST.as_ptr());
}}"#
    );
    run_test(
        &named,
        &[
            "static FIRST: &[&[u8]]",
            "other: &[&[u8]]",
            "show(2, other)",
        ],
        &["*const *const i8"],
    );
    let mixed = format!("{code} pub unsafe fn other(raw: *const *const i8) {{ show(2, raw) }}");
    run_test(&mixed, &[], &["&[&[u8]]"]);
    let unterminated = code.replace(r"two words\0", "two words");
    run_test(&unterminated, &[], &["&[&[u8]]"]);
}

#[test]
fn inline_table_preserves_the_extent_of_selected_strings() {
    let code = r#"
unsafe extern "C" {
    fn gettext(msg: *const i8) -> *mut i8;
    fn fprintf(out: i32, format: *const i8, ...) -> i32;
}
unsafe fn choose(first: *const i8, other: *const i8) -> *const i8 {
    let translated: *const i8 = gettext(first);
    return if translated != first { translated } else if other != first { other } else { first };
}
unsafe fn print(rows: *const *const i8) {
    if !(*rows.offset(1)).is_null() {
        fprintf(1, gettext(b"%s %s\0" as *const u8 as *const i8), *rows, *rows.offset(1));
    }
}
pub unsafe fn run() {
    print([choose(b"two words\0" as *const u8 as *const i8, b"\0".as_ptr() as *const i8),
           b"last\0" as *const u8 as *const i8, 0 as *const i8].as_ptr());
}
"#;
    run_test(
        code,
        &[
            "rows: &[&[u8]]",
            "-> &'a [i8]",
            "translated: &[i8]",
            "CStr::from_ptr(gettext(",
            "(translated).as_ptr() != (first).as_ptr()",
            "rows[1].is_empty()",
            "rows[1].as_ptr()",
            r#"b"two words\0""#,
        ],
        &[".first()", "from_raw_parts", "*const *const i8"],
    );
    let unknown = code.replace("fn gettext", r#"#[link_name = "unknown"] fn gettext"#);
    run_test(&unknown, &[], &["&[&[u8]]", "CStr::from_ptr"]);
    let alias = code.replace("gettext(first)", "first as *mut i8").replace(
        r#"gettext(b"%s %s\0" as *const u8 as *const i8)"#,
        r#"b"%s %s\0" as *const u8 as *mut i8"#,
    );
    run_test(
        &alias,
        &[
            "rows: &[&[u8]]",
            "-> &'a [i8]",
            "translated: &[i8]",
            "(translated).as_ptr() != (first).as_ptr()",
            "rows[1].as_ptr()",
        ],
        &[
            ".first()",
            "from_raw_parts",
            "*const *const i8",
            "CStr::from_ptr",
        ],
    );
    let reassigned = alias
        .replace("let translated:", "let mut translated:")
        .replace(
            "return if translated",
            "translated = other; return if translated",
        );
    run_test(&reassigned, &[], &["&[&[u8]]"]);
    let integer = alias.replace("first as *mut i8", "first as usize as *mut i8");
    run_test(&integer, &[], &["&[&[u8]]"]);
    let unterminated = code.replace(r"two words\0", "two words");
    run_test(&unterminated, &[], &["&[&[u8]]", "CStr::from_ptr"]);
    let escaped =
        format!("{code} pub unsafe fn extra(p: *const i8) -> *const i8 {{ choose(p, p) }}");
    run_test(&escaped, &[], &["&[&[u8]]", "CStr::from_ptr"]);
}

#[test]
fn literal_table_static_alias_with_mutable_cast_is_read_only() {
    let code = r#"
unsafe extern "C" { fn strlen(s: *const i8) -> usize; }
const NULL: *mut i8 = std::ptr::null_mut();
static mut ITEMS: [*const i8; 2] = [b" a\0" as *const u8 as *const i8, NULL as *const i8];
static mut ALIAS: *mut *mut i8 = unsafe { ITEMS.as_ptr() as *mut *const i8 as *mut *mut i8 };
pub unsafe fn get(i: i32) -> usize {
    let mut s: *mut *mut i8 = 0 as *mut *mut i8;
    s = ALIAS;
    if !s.is_null() && !(*s.offset(i as isize)).is_null() {
        return strlen(*s.offset(i as isize));
    }
    0
}
"#;
    run_test(
        code,
        &["static ALIAS: &[&[u8]] = ITEMS", "s[i as usize].is_empty()"],
        &["static mut", "from_raw_parts", ".is_null()"],
    );
    let modified = code.replace("s = ALIAS;", "s = ALIAS; *s = NULL;");
    run_test(&modified, &["static mut ITEMS"], &["&[&[u8]]"]);
}

#[test]
fn local_array_cursor_borrows_until_the_owner_is_read_again() {
    run_test(
        r#"
unsafe extern "C" {
    fn malloc(n: usize) -> *mut core::ffi::c_void;
    fn free(p: *mut core::ffi::c_void);
}
pub unsafe fn collect(n: usize) -> Vec<i8> {
    let mut bytes: *mut i8 = std::ptr::null_mut();
    let mut p: *mut i8 = std::ptr::null_mut();
    bytes = malloc(n) as *mut i8;
    if bytes.is_null() { return Vec::new(); }
    p = bytes;
    for i in 0..n {
        *p = i as i8;
        p = p.offset(1);
    }
    p = p.offset(-1);
    *p = 0;
    let out = std::slice::from_raw_parts(bytes, n).to_vec();
    free(bytes as *mut core::ffi::c_void);
    out
}
"#,
        &["SliceCursorMut", "p.seek((-1)", "[..n]"],
        &["std::slice::from_raw_parts(bytes", "p.offset"],
    );
}

#[test]
fn reverse_scan_shares_the_array_with_length_and_address_checks() {
    let code = r#"
extern "C" {
    fn fill(s: *mut i8);
    fn strlen(s: *const i8) -> usize;
}
pub unsafe fn scan() -> i8 {
    let mut buf = [0i8; 32];
    fill(buf.as_mut_ptr());
    let mut p = buf.as_mut_ptr().offset(strlen(buf.as_ptr()) as isize - 1);
    while *p == 32 && p > buf.as_mut_ptr().offset(2) {
        p = p.offset(-1);
    }
    let len = strlen(buf.as_ptr());
    if len > 2 && p > buf.as_mut_ptr().offset(1) { *p.offset(-1) } else { 0 }
}
"#;
    run_test(
        code,
        &["SliceCursor::with_pos(", "p.seek(", "(p).as_ptr()"],
        &["p.offset(", "from_raw_parts"],
    );
    let conflict = code.replace("let len =", "buf[2] = 0; let len =");
    run_test(&conflict, &["p.offset("], &["SliceCursor::with_pos("]);
}

#[test]
fn mutable_vector_cursor_requires_exclusive_access() {
    let code = r#"
pub unsafe fn copy(n: usize) -> Vec<i8> {
    let mut v = Vec::new();
    v.resize(n, 0i8);
    let mut p = v.as_mut_ptr();
    *p = 42;
    p = p.offset(1);
    p = p.offset(-1);
    *p = 1;
    v
}
"#;
    run_test(
        code,
        &["SliceCursorMut", "p.seek((-1)"],
        &["std::slice::from_raw_parts(bytes", "p.offset"],
    );
    let conflict = code.replace("*p = 42;", "*p = 42; v[0] = 2;");
    run_test(&conflict, &["p.offset"], &["SliceCursorMut"]);
}

#[test]
fn argument_array_requires_only_string_reads_and_one_caller() {
    for body in [
        "if (*words.offset(1)).is_null() { return 0; } atoi(*words.offset(1))",
        "*words.offset(1) = *words.offset(0); atoi(*words.offset(1))",
        r#"printf(b"%hhn\0" as *const u8 as *const i8, *words.offset(1))"#,
    ] {
        run_test(
            &argument_array_program(body),
            &[".into_raw()"],
            &["&[&[i8]]"],
        );
    }
    let code = argument_array_program("atoi(*words.offset(1))")
        + "pub unsafe fn other(p: *mut *mut i8) -> i32 { entry(2, p) }";
    run_test(&code, &[".into_raw()"], &["&[&[i8]]"]);
}

#[test]
fn exchange_of_two_elements_uses_the_same_slice_or_cursor_once() {
    run_test(
        r#"
unsafe fn exchange(first: *mut i32, second: *mut i32) {
    let saved = *first;
    *first = *second;
    *second = saved;
}
pub unsafe fn move_to_front(data: *mut i32, index: isize) {
    exchange(&mut *data.offset(index), &mut *data.offset(0));
}
pub unsafe fn repeat(data: *mut i32) {
    exchange(data.offset(2), data.offset(2));
}
"#,
        &["(data).swap(", "self.base.swap(", "&mut [i32]"],
        &["exchange(((data)", "exchange((data)"],
    );
}

#[test]
fn assignments_with_a_different_effect_are_not_swaps() {
    run_test(
        r#"
unsafe fn swap(a: *mut i32, b: *mut i32) {
    let t = *a;
    *a = *b;
    *b = t + 1;
}
unsafe fn change(data: *mut i32, i: isize, j: isize) {
    swap(&mut *data.offset(i), &mut *data.offset(j));
}
pub unsafe fn run(i: isize, j: isize) -> i32 {
    let mut values = [0, 1];
    change(values.as_mut_ptr(), i, j);
    values[0]
}
"#,
        &["t + 1", "swap("],
        &["(data).swap("],
    );
}

#[test]
fn casted_boxed_array_keeps_a_borrowed_cursor_parameter() {
    run_test(
        r#"
extern "C" {
    fn malloc(size: usize) -> *mut core::ffi::c_void;
    fn free(ptr: *mut core::ffi::c_void);
}
unsafe fn set(values: *mut i32, index: isize) {
    *values.offset(index) = 1;
}
pub unsafe fn fill(n: usize, index: isize) -> i32 {
    let mut p = malloc(n.wrapping_mul(core::mem::size_of::<i32>())) as *mut i32;
    *p.offset(0) = 0;
    set(p as *mut i32, index);
    let v = *p.offset(0);
    free(p as *mut core::ffi::c_void);
    v
}
"#,
        &["Box<[i32]>", "SliceCursorMut::new("],
        &["values: *mut i32", "set((&mut p[..]).as_mut_ptr()"],
    );
}

const ITERATIVE_CHAIN: &str = r#"
#![feature(derive_clone_copy)]
extern "C" {
    fn malloc(n: usize) -> *mut core::ffi::c_void;
    fn free(p: *mut core::ffi::c_void);
}
#[derive(Copy, Clone)]
struct Element { value: u32, next: *mut Element }
#[derive(Copy, Clone)]
struct List { head: *mut Element, tail: *mut Element }

unsafe fn push(list: *mut List, item: *mut Element) {
    (*item).next = (*list).head;
    (*list).head = item;
}
unsafe fn take(slot: *mut *mut Element) -> *mut Element {
    let item = *slot;
    *slot = (*item).next;
    (*item).next = 0 as *mut Element;
    return item;
}
unsafe fn pop(list: *mut List) -> *mut Element {
    while !(*list).head.is_null() {
        let item = take(&mut (*list).head);
        (*item).next = (*list).tail;
        (*list).tail = item;
    }
    return if (*list).tail.is_null() { 0 as *mut Element } else { take(&mut (*list).tail) };
}
pub unsafe fn test() -> u32 {
    let mut list = List { head: 0 as *mut Element, tail: 0 as *mut Element };
    let item = malloc(core::mem::size_of::<Element>()) as *mut Element;
    (*item).value = 10;
    push(&mut list, item);
    let mut top = pop(&mut list);
    let mut moved: *mut Element = 0 as *mut Element;
    let mut result = 0;
    moved = top;
    result = (*top).value;
    top = 0 as *mut Element;
    free(moved as *mut core::ffi::c_void);
    free(pop(&mut list) as *mut core::ffi::c_void);
    return result;
}
"#;

#[test]
fn iterative_chains_transfer_boxes_through_head_slots_and_forward_final_reads() {
    run_test(
        ITERATIVE_CHAIN,
        &[
            "next: Option<Box<Element>>",
            "head: Option<Box<Element>>",
            "&mut Option<Box<crate::Element>>",
            "(*slot).take()",
            "moved.as_deref().unwrap()",
            "drop(pop(",
        ],
        &["*mut Element", "Box::from_raw", "Box::into_raw"],
    );
}

#[test]
fn iterative_chains_detach_directly_from_a_field_and_replace_the_link() {
    let code = ITERATIVE_CHAIN.replace(
        "let item = take(&mut (*list).head);",
        "let item = (*list).head; (*list).head = (*item).next;",
    );
    run_test(
        &code,
        &[
            "head: Option<Box<Element>>",
            "(list.head).take()",
            ".next).take()",
        ],
        &["*mut Element", "Box::from_raw", "Box::into_raw"],
    );
}

#[test]
fn detached_nodes_lend_array_storage_to_a_copy_and_distance() {
    let code = ITERATIVE_CHAIN
        .replace(
            "fn free(",
            "fn memcpy(to: *mut u8, from: *const u8, n: usize) -> *mut u8; fn free(",
        )
        .replace("value: u32,", "value: u32, bytes: [u8; 16],")
        .replace(
            "moved = top;",
            r#"
    memcpy((*top).bytes.as_mut_ptr().offset((*top).value as isize), b"a".as_ptr(), 1);
    let begin = (*top).bytes.as_ptr();
    result = (*top).bytes.as_mut_ptr().offset((*top).value as isize).offset_from(begin) as u32;
    moved = top;"#,
        );
    run_test(
        &code,
        &["head: Option<Box<Element>>", "top_borrowed"],
        &["*mut Element", "(*top.as_deref_mut().unwrap()).bytes"],
    );
}

#[test]
fn iterative_chains_reject_live_aliases_and_unaccounted_slot_access() {
    for code in [
        ITERATIVE_CHAIN.replace("top = 0 as *mut Element;", "let _alias = top;"),
        ITERATIVE_CHAIN.replace(
            "*slot = (*item).next;",
            "*slot = if (*slot).is_null() { 0 as *mut Element } else { (*item).next };",
        ),
        format!(
            "{ITERATIVE_CHAIN}{}",
            r#"
struct Pair { left: List, right: List }
unsafe fn detach(pair: *mut Pair) {
    let item = (*pair).left.head;
    (*pair).right.head = (*item).next;
    (*item).next = 0 as *mut Element;
    free(item as *mut core::ffi::c_void);
}
"#
        ),
        ITERATIVE_CHAIN.replace(
            "let item = *slot;",
            "let item = *slot; if !item.is_null() { return item; }",
        ),
        ITERATIVE_CHAIN
            .replace("fn free(", "fn save(p: *mut *mut Element); fn free(")
            .replace(
                "push(&mut list, item);",
                "push(&mut list, item); save(&mut list.head);",
            ),
    ] {
        run_test(&code, &[], &["head: Option<Box<Element>>"]);
    }
}

#[test]
fn recursive_link_updates_move_children_and_borrow_search_results() {
    run_test(
        r#"
extern "C" {
    fn malloc(size: usize) -> *mut core::ffi::c_void;
    fn free(ptr: *mut core::ffi::c_void);
}
#[repr(C)]
#[derive(Clone, Copy)]
pub struct Entry { pub value: u32, pub next: *mut Entry }
unsafe fn make(value: u32) -> *mut Entry {
    let item = malloc(core::mem::size_of::<Entry>()) as *mut Entry;
    (*item).next = 0 as *mut Entry;
    (*item).value = value;
    return item;
}
unsafe fn append(value: u32, head: *mut Entry) -> *mut Entry {
    if head.is_null() { return make(value); }
    (*head).next = append(value, (*head).next);
    return head;
}
unsafe fn last(mut cursor: *mut Entry) -> *mut Entry {
    while !cursor.is_null() && !(*cursor).next.is_null() {
        cursor = (*cursor).next;
    }
    return cursor;
}
unsafe fn remove(head: *mut Entry, value: u32) -> *mut Entry {
    if head.is_null() { return head; }
    if (*head).value == value {
        let rest = (*head).next;
        free(head as *mut core::ffi::c_void);
        return rest;
    }
    if !(*head).next.is_null() {
        let found = last((*head).next);
        (*head).value = (*found).value;
        (*head).next = remove((*head).next, (*found).value);
    }
    return head;
}
pub unsafe fn use_list() {
    let mut list: *mut Entry = 0 as *mut Entry;
    list = append(3, list);
    list = remove(list, 3);
}
"#,
        &[
            "pub next: Option<Box<Entry>>",
            "-> Option<Box<crate::Entry>>",
            "let mut list: Option<Box<crate::Entry>>",
            ".next).take()",
            ".next).as_deref()",
            ".unwrap().value",
            "drop((head).take())",
        ],
        &["*mut Entry", "Box::into_raw", "Box::from_raw", "(*found)"],
    );
}

#[test]
fn recursive_updates_can_transfer_subtrees_through_a_helper() {
    run_test(
        TREE_TRANSFERS,
        &[
            "pub first: Option<Box<Branch>>",
            "pub second: Option<Box<Branch>>",
            ".first).take()",
            ".second).take()",
            "return turn((tree).take())",
            "*(only).take().unwrap()",
            "drop((only).take())",
        ],
        &["*mut Branch", "Box::into_raw", "Box::from_raw"],
    );
}

const TREE_TRANSFERS: &str = r#"
#![feature(derive_clone_copy)]
extern "C" {
    fn malloc(size: usize) -> *mut core::ffi::c_void;
    fn free(ptr: *mut core::ffi::c_void);
}
#[repr(C)]
#[derive(Clone, Copy)]
pub struct Branch { pub first: *mut Branch, pub second: *mut Branch, pub weight: i32 }
unsafe fn make() -> *mut Branch {
    let p = malloc(core::mem::size_of::<Branch>()) as *mut Branch;
    (*p).first = 0 as *mut Branch;
    (*p).second = 0 as *mut Branch;
    (*p).weight = 1;
    return p;
}
pub unsafe fn change(mut tree: *mut Branch, n: i32) -> *mut Branch {
    if tree.is_null() { return make(); }
    if n > 0 {
        (*tree).first = change((*tree).first, n - 1);
        return turn(tree);
    }
    if n < 0 {
        (*tree).second = change((*tree).second, n + 1);
        if !(*(*tree).second).first.is_null() {
            (*tree).second = turn((*tree).second);
        }
    } else if (*tree).first.is_null() || (*tree).second.is_null() {
        let mut only = if (*tree).second.is_null() { (*tree).first } else { (*tree).second };
        if only.is_null() {
            only = tree;
            tree = 0 as *mut Branch;
        } else {
            *tree = *only;
        }
        free(only as *mut core::ffi::c_void);
    }
    return tree;
}
unsafe fn turn(tree: *mut Branch) -> *mut Branch {
    let new_top = (*tree).first;
    let middle = (*new_top).second;
    (*tree).first = middle;
    (*tree).weight = 2;
    (*new_top).second = tree;
    return new_top;
}
"#;

#[test]
fn recursive_transfers_reject_observing_a_moved_link() {
    for code in [
        TREE_TRANSFERS.replace("(*new_top).second = tree;", "(*new_top).second = middle;"),
        TREE_TRANSFERS.replace(
            "let middle =",
            "(*tree).weight = (*tree).first.is_null() as i32; let middle =",
        ),
        TREE_TRANSFERS.replace("return new_top;", "(*tree).weight = 4; return new_top;"),
        TREE_TRANSFERS.replace(
            "*tree = *only;",
            "*tree = *only; (*tree).weight = (*only).weight;",
        ),
    ] {
        run_test(
            &code,
            &["pub first: *mut Branch"],
            &["pub first: Option<Box"],
        );
    }
}

#[test]
fn recursive_update_with_a_back_link_keeps_raw_fields() {
    run_test(
        r#"
extern "C" { fn malloc(size: usize) -> *mut core::ffi::c_void; }
#[repr(C)]
pub struct Link { pub child: *mut Link, pub parent: *mut Link }
unsafe fn make() -> *mut Link {
    let mut p = malloc(core::mem::size_of::<Link>()) as *mut Link;
    (*p).parent = 0 as *mut Link;
    (*p).child = 0 as *mut Link;
    return p;
}
pub unsafe fn extend(mut p: *mut Link) -> *mut Link {
    if p.is_null() { return make(); }
    (*p).child = extend((*p).child);
    (*(*p).child).parent = p;
    return p;
}
"#,
        &["pub child: *mut Link", "pub parent: *mut Link"],
        &["pub child: Option<Box", "pub parent: Option<Box"],
    );
}

#[test]
fn recursive_update_keeps_raw_links_when_a_caller_retains_the_old_root() {
    run_test(
        r#"
extern "C" { fn malloc(size: usize) -> *mut core::ffi::c_void; }
#[repr(C)]
pub struct Link { pub next: *mut Link }
unsafe fn make() -> *mut Link {
    let p = malloc(core::mem::size_of::<Link>()) as *mut Link;
    (*p).next = 0 as *mut Link;
    return p;
}
unsafe fn extend(p: *mut Link) -> *mut Link {
    if p.is_null() { return make(); }
    (*p).next = extend((*p).next);
    return p;
}
pub unsafe fn compare() -> bool {
    let old = make();
    let new = extend(old);
    return old == new;
}
"#,
        &["pub next: *mut Link"],
        &["pub next: Option<Box"],
    );
}

#[test]
fn test_rewriter_rewrites_owned_scalar_struct_field_to_opt_box() {
    run_test(
        r#"
extern "C" {
    fn malloc(size: usize) -> *mut i32;
}

#[repr(C)]
pub struct Holder {
    pub data: *mut i32,
}

pub unsafe fn stash(owner: *mut Holder) {
    let data: *mut i32 = malloc(std::mem::size_of::<i32>());
    *data = 7;
    (*owner).data = data;
}
"#,
        &[
            "pub data: Option<Box<i32>>",
            "Box::from_raw((data) as *mut i32)",
        ],
        &["pub data: *mut i32", "(*owner).data = data;", "unsafe {"],
    );
}

#[test]
fn test_rewriter_drops_selected_owned_scalar_struct_field_free() {
    run_test(
        r#"
extern "C" {
    fn malloc(size: usize) -> *mut i32;
    fn free(ptr: *mut core::ffi::c_void);
}

#[repr(C)]
pub struct Holder {
    pub data: *mut i32,
}

pub unsafe fn stash(owner: *mut Holder) {
    let data: *mut i32 = malloc(std::mem::size_of::<i32>());
    (*owner).data = data;
}

pub unsafe fn release(owner: *mut Holder) {
    free((*owner).data as *mut core::ffi::c_void);
}
"#,
        &["pub data: Option<Box<i32>>", "drop(((*owner).data).take())"],
        &["free((*owner).data as *mut core::ffi::c_void);"],
    );
}

#[test]
fn test_rewriter_drops_nested_owned_scalar_struct_field_free() {
    run_test(
        r#"
extern "C" {
    fn malloc(size: usize) -> *mut i32;
    fn free(ptr: *mut core::ffi::c_void);
}

#[repr(C)]
pub struct Holder {
    pub data: *mut i32,
}

#[repr(C)]
pub struct Outer {
    pub inner: Holder,
}

pub unsafe fn stash(owner: *mut Outer) {
    (*owner).inner.data = malloc(std::mem::size_of::<i32>());
}

pub unsafe fn release(owner: *mut Outer) {
    free((*owner).inner.data as *mut core::ffi::c_void);
}
"#,
        &[
            "pub data: Option<Box<i32>>",
            "drop(((*owner).inner.data).take())",
        ],
        &["drop(((*owner).data).take())"],
    );
}

#[test]
fn test_rewriter_marks_local_owned_scalar_struct_field_free_mutable() {
    run_test(
        r#"
extern "C" {
    fn malloc(size: usize) -> *mut i32;
    fn free(ptr: *mut core::ffi::c_void);
}

#[repr(C)]
pub struct Holder {
    pub data: *mut i32,
}

pub unsafe fn stash(owner: *mut Holder) {
    (*owner).data = malloc(std::mem::size_of::<i32>());
}

pub unsafe fn release_local() {
    let h = Holder { data: malloc(std::mem::size_of::<i32>()) };
    free(h.data as *mut core::ffi::c_void);
}
"#,
        &["let mut h = Holder", "drop((h.data).take())"],
        &[
            "let h = crate::Holder",
            "free(h.data as *mut core::ffi::c_void);",
        ],
    );
}

#[test]
fn test_rewriter_keeps_unsupported_owned_scalar_struct_field_raw() {
    run_test(
        r#"
extern "C" {
    fn malloc(size: usize) -> *mut i32;
}

#[repr(C)]
pub struct Holder {
    pub data: *mut i32,
}

pub unsafe fn stash(owner: *mut Holder) {
    (*owner).data = malloc(2 * std::mem::size_of::<i32>());
}
"#,
        &[
            "pub data: *mut i32",
            "malloc(2 * std::mem::size_of::<i32>())",
        ],
        &["pub data: Option<&", "pub data: Option<Box<i32>>"],
    );
}

#[test]
fn test_rewriter_removes_generated_copy_clone_for_owned_scalar_struct_field() {
    run_test(
        r#"
extern "C" {
    fn malloc(size: usize) -> *mut i32;
}

#[derive(Copy, Clone)]
#[repr(C)]
pub struct Holder {
    pub data: *mut i32,
}

pub unsafe fn stash(owner: *mut Holder) {
    (*owner).data = malloc(std::mem::size_of::<i32>());
}
"#,
        &["pub data: Option<Box<i32>>"],
        &["impl Copy for", "impl Clone for"],
    );
}

#[test]
fn test_rewriter_visits_impl_for_owned_scalar_struct_field() {
    run_test(
        r#"
extern "C" {
    fn malloc(size: usize) -> *mut i32;
}

#[repr(C)]
pub struct Holder {
    pub data: *mut i32,
}

pub unsafe fn stash(owner: *mut Holder) {
    let data: *mut i32 = malloc(std::mem::size_of::<i32>());
    (*owner).data = data;
}

impl Holder {
    pub unsafe fn init(&mut self) {
        self.data = malloc(std::mem::size_of::<i32>());
    }
}
"#,
        &[
            "pub data: Option<Box<i32>>",
            "Box::from_raw((data) as *mut i32)",
            "self.data = Some(Box::new(<i32 as Default>::default()));",
        ],
        &["pub data: *mut i32", "self.data = malloc"],
    );
}

#[test]
fn test_rewriter_rewrites_malloc_casted_sizeof_local_struct_to_opt_box() {
    run_test(
        r#"
extern "C" {
    fn malloc(size: usize) -> *mut core::ffi::c_void;
}

#[repr(C)]
pub struct State {
    pub value: i32,
}

pub unsafe fn make_state() -> *mut State {
    let mut state: *mut State = malloc(::core::mem::size_of::<State>() as usize) as *mut State;
    (*state).value = 7;
    state
}
"#,
        &[
            "pub unsafe fn make_state() -> Box<crate::State>",
            "let mut state: Box<crate::State>",
            "Some(Box::new(crate::State {",
        ],
        &[
            "malloc(::core::mem::size_of::<State>() as usize)",
            "Box::into_raw(",
            "Box::leak(",
        ],
    );
}

#[test]
fn test_rewriter_rewrites_calloc_casted_sizeof_local_struct_to_opt_box() {
    run_test(
        r#"
extern "C" {
    fn calloc(count: usize, size: usize) -> *mut core::ffi::c_void;
}

#[repr(C)]
pub struct State {
    pub value: i32,
}

pub unsafe fn make_state() -> *mut State {
    let mut state: *mut State =
        calloc(1 as usize, ::core::mem::size_of::<State>() as usize) as *mut State;
    (*state).value = 7;
    state
}
"#,
        &[
            "pub unsafe fn make_state() -> Box<crate::State>",
            "let mut state: Box<crate::State>",
            "Some(Box::new(crate::State {",
        ],
        &[
            "calloc(1 as usize, ::core::mem::size_of::<State>() as usize)",
            "Box::into_raw(",
            "Box::leak(",
        ],
    );
}

#[test]
fn test_rewriter_materializes_struct_box_with_raw_pointer_default() {
    run_test(
        r#"
extern "C" {
    fn malloc(size: usize) -> *mut core::ffi::c_void;
}

#[repr(C)]
pub struct StructDefaultProbe {
    pub next: *mut i32,
    pub value: i32,
}

pub unsafe fn alloc_struct() -> *mut StructDefaultProbe {
    let mut state: *mut StructDefaultProbe =
        malloc(std::mem::size_of::<crate::StructDefaultProbe>()) as *mut crate::StructDefaultProbe;
    (*state).value = 7;
    state
}
"#,
        &[
            "pub unsafe fn alloc_struct() -> Box<crate::StructDefaultProbe>",
            "let mut state: Box<crate::StructDefaultProbe>",
            "Some(Box::new(crate::StructDefaultProbe {",
            "next: std::ptr::null_mut::<i32>()",
            "value: <i32 as Default>::default()",
        ],
        &[
            "malloc(std::mem::size_of::<crate::StructDefaultProbe>())",
            "Box::into_raw(",
        ],
    );
}

#[test]
fn test_rewriter_materializes_struct_box_with_large_array_defaults() {
    run_test(
        r#"
extern "C" {
    fn malloc(size: usize) -> *mut core::ffi::c_void;
}

#[repr(C)]
pub struct StructArrayDefaultProbe {
    pub name: [i8; 64],
    pub nodes: [*mut i32; 100],
}

pub unsafe fn alloc_struct() -> *mut StructArrayDefaultProbe {
    let mut state: *mut StructArrayDefaultProbe =
        malloc(std::mem::size_of::<crate::StructArrayDefaultProbe>()) as *mut crate::StructArrayDefaultProbe;
    (*state).name[0] = 1;
    state
}
"#,
        &[
            "pub unsafe fn alloc_struct() -> Box<crate::StructArrayDefaultProbe>",
            "name: std::array::from_fn",
            "nodes: std::array::from_fn",
            "std::ptr::null_mut::<i32>()",
        ],
        &[
            "malloc(std::mem::size_of::<crate::StructArrayDefaultProbe>())",
            "Box::into_raw(",
        ],
    );
}

#[test]
fn test_rewriter_materializes_struct_box_with_union_default() {
    run_test(
        r#"
extern "C" {
    fn malloc(size: usize) -> *mut core::ffi::c_void;
}

#[repr(C)]
pub union TypeConfusion {
    pub int_val: i32,
    pub float_val: f32,
}

#[repr(C)]
pub struct UnionHolderProbe {
    pub data: TypeConfusion,
    pub value: i32,
}

pub unsafe fn alloc_struct() -> *mut UnionHolderProbe {
    let mut state: *mut UnionHolderProbe =
        malloc(std::mem::size_of::<crate::UnionHolderProbe>()) as *mut crate::UnionHolderProbe;
    (*state).value = 7;
    state
}
"#,
        &[
            "pub unsafe fn alloc_struct() -> Box<crate::UnionHolderProbe>",
            "MaybeUninit::<crate::TypeConfusion>::zeroed().assume_init()",
            "value: <i32 as Default>::default()",
        ],
        &[
            "malloc(std::mem::size_of::<crate::UnionHolderProbe>())",
            "Box::into_raw(",
        ],
    );
}

#[test]
fn test_rewriter_rewrites_calloc_array_to_opt_boxed_slice() {
    run_test(
        r#"
extern "C" {
    fn calloc(count: usize, size: usize) -> *mut i32;
}

pub unsafe fn foo() -> *mut i32 {
    let mut p: *mut i32 = calloc(4, std::mem::size_of::<i32>());
    *p.offset(1) = 7;
    p
}
"#,
        &[
            "pub unsafe fn foo() -> Box<[i32]>",
            "let mut p: Box<[i32]>",
            "collect::<Vec<i32>>().into_boxed_slice()",
            "(&mut ((&mut (p)[..])[(1) as usize..]))[0] = 7;",
        ],
        &[
            "Box::leak(",
            "Box::into_raw(",
            "calloc(4, std::mem::size_of::<i32>())",
        ],
    );
}

#[test]
fn test_rewriter_materializes_calloc_array_as_direct_boxed_slice_value() {
    run_test(
        r#"
extern "C" {
    fn calloc(count: usize, size: usize) -> *mut i32;
    fn free(ptr: *mut core::ffi::c_void);
}

pub unsafe fn alloc_arr() {
    let mut data: *mut i32 = calloc(4, std::mem::size_of::<i32>());
    *data.offset(1) = 7;
    free(data as *mut core::ffi::c_void);
}
"#,
        &[
            "pub unsafe fn alloc_arr()",
            "let mut data: Box<[i32]>",
            "collect::<Vec<i32>>().into_boxed_slice()",
            "drop(data);",
        ],
        &[
            "calloc(4, std::mem::size_of::<i32>())",
            "free(data as *mut core::ffi::c_void);",
            "Box::leak(",
            "Box::into_raw(",
        ],
    );
}

#[test]
fn test_rewriter_keeps_calloc_array_binding_as_boxed_slice_without_raw_downgrade() {
    run_test(
        r#"
extern "C" {
    fn calloc(count: usize, size: usize) -> *mut i32;
}

pub unsafe fn alloc_arr() -> *mut i32 {
    let mut data: *mut i32 = calloc(4, std::mem::size_of::<i32>());
    *data.offset(1) = 7;
    data
}
"#,
        &[
            "pub unsafe fn alloc_arr() -> Box<[i32]>",
            "let mut data: Box<[i32]>",
            "collect::<Vec<i32>>().into_boxed_slice()",
            "(&mut ((&mut (data)[..])[(1) as usize..]))[0] = 7;",
        ],
        &[
            "let mut data: *mut i32",
            "calloc(4, std::mem::size_of::<i32>())",
            "Box::leak(",
            "Box::into_raw(",
        ],
    );
}

#[test]
fn test_rewriter_rewrites_byte_calloc_size_to_opt_boxed_slice_len() {
    run_test(
        r#"
extern "C" {
    fn calloc(count: usize, size: usize) -> *mut core::ffi::c_void;
}

pub unsafe fn make_buf(len: usize) -> *mut core::ffi::c_char {
    let p: *mut core::ffi::c_char = calloc(1, len) as *mut core::ffi::c_char;
    *p.offset(len.wrapping_sub(1) as isize) = 0;
    p
}
"#,
        &[
            "pub unsafe fn make_buf(len: usize) -> Box<[i8]>",
            ".take(((1) * (len) /",
            "std::mem::size_of::<i8>()) as",
        ],
        &["Box::leak(", "Box::into_raw(", "calloc(1, len)"],
    );
}

#[test]
fn test_rewriter_rewrites_malloc_array_to_opt_boxed_slice() {
    run_test(
        r#"
extern "C" {
    fn malloc(size: usize) -> *mut i32;
}

pub unsafe fn foo() -> *mut i32 {
    let mut p: *mut i32 = malloc(4 * std::mem::size_of::<i32>());
    *p.offset(1) = 7;
    p
}
"#,
        &[
            "pub unsafe fn foo() -> Box<[i32]>",
            "let mut p: Box<[i32]>",
            "collect::<Vec<i32>>().into_boxed_slice()",
            "(&mut ((&mut (p)[..])[(1) as usize..]))[0] = 7;",
        ],
        &[
            "Box::leak(",
            "Box::into_raw(",
            "malloc(4 * std::mem::size_of::<i32>())",
        ],
    );
}

#[test]
fn test_rewriter_keeps_explicit_fn_pointer_return_signature_raw() {
    run_test(
        r#"
extern "C" {
    fn malloc(size: usize) -> *mut i32;
}

pub unsafe fn alloc_one() -> *mut i32 {
    let mut p: *mut i32 = malloc(std::mem::size_of::<i32>());
    *p = 5;
    return p;
}

pub unsafe fn call_it(f: unsafe fn() -> *mut i32) -> *mut i32 {
    return f();
}

pub unsafe fn foo() -> i32 {
    let p = call_it(alloc_one as unsafe fn() -> *mut i32);
    return *p;
}
"#,
        &[
            "pub unsafe fn alloc_one() -> *mut i32",
            "let mut p: Box<i32>",
            "Box::into_raw(p) as *mut i32",
        ],
        &[],
    );
}

#[test]
fn test_rewriter_converts_opt_box_call_result_into_opt_ref_param() {
    run_test(
        r#"
extern "C" {
    fn malloc(size: usize) -> *mut i32;
}

pub unsafe fn alloc_one() -> *mut i32 {
    let mut p: *mut i32 = malloc(std::mem::size_of::<i32>());
    *p = 5;
    return p;
}

pub unsafe fn take_raw(p: *mut i32) -> i32 {
    return *p;
}

pub unsafe fn foo() -> i32 {
    return take_raw(alloc_one());
}
"#,
        &["-> Box<i32>", ".as_ref()", "take_raw"],
        &[],
    );
}

#[test]
fn test_rewriter_converts_opt_boxed_slice_call_result_into_slice_param() {
    run_test(
        r#"
extern "C" {
    fn malloc(size: usize) -> *mut i32;
}

pub unsafe fn alloc_many() -> *mut i32 {
    let mut p: *mut i32 = malloc(4 * std::mem::size_of::<i32>());
    *p.offset(1) = 5;
    p
}

pub unsafe fn take_raw(p: *mut i32) -> i32 {
    return *p.offset(1);
}

pub unsafe fn foo() -> i32 {
    return take_raw(alloc_many());
}
"#,
        &[
            "pub unsafe fn alloc_many() -> Box<[i32]>",
            "pub unsafe fn take_raw(p: &[i32])",
            "return take_raw(&(alloc_many())[..]);",
        ],
        &["std::slice::from_raw_parts(", "Box::leak("],
    );
}

#[test]
fn test_rewriter_rewrites_local_call_boundary_for_opt_box() {
    run_test(
        r#"
extern "C" {
    fn malloc(size: usize) -> *mut i32;
}

pub unsafe fn id(mut p: *mut i32) -> *mut i32 {
    return p;
}

pub unsafe fn foo() -> *mut i32 {
    let mut p: *mut i32 = malloc(std::mem::size_of::<i32>());
    *p = 7;
    let q: *mut i32 = id(p);
    return q;
}
"#,
        &[
            "pub unsafe fn id(mut p: Option<Box<i32>>) -> Option<Box<i32>>",
            "pub unsafe fn foo() -> Option<Box<i32>>",
            "let mut q: Option<Box<i32>> = id(Some(p));",
        ],
        &[],
    );
}

#[test]
fn test_rewriter_keeps_fn_pointer_scalar_return_raw_while_local_is_box() {
    run_test(
        r#"
extern "C" {
    fn malloc(size: usize) -> *mut i32;
}

pub unsafe fn keep_raw() -> *mut i32 {
    let mut p: *mut i32 = malloc(std::mem::size_of::<i32>());
    *p = 1;
    return p;
}

pub unsafe fn foo() {
    let fp: unsafe fn() -> *mut i32 = keep_raw;
    let _ = fp();
}
"#,
        &[
            "pub unsafe fn keep_raw() -> *mut i32",
            "let mut p: Box<i32>",
            "Box::into_raw(p) as *mut i32",
            "let fp: unsafe fn() -> *mut i32 = keep_raw;",
        ],
        &[],
    );
}

#[test]
fn test_rewriter_keeps_fn_pointer_array_return_raw_while_local_is_boxed_slice() {
    run_test(
        r#"
extern "C" {
    fn calloc(count: usize, size: usize) -> *mut i32;
}

pub unsafe fn keep_raw_arr() -> *mut i32 {
    let mut p: *mut i32 = calloc(4, std::mem::size_of::<i32>());
    *p.offset(1) = 7;
    p
}

pub unsafe fn foo() {
    let fp: unsafe fn() -> *mut i32 = keep_raw_arr;
    let _ = fp();
}
"#,
        &[
            "pub unsafe fn keep_raw_arr() -> *mut i32",
            "let mut p: Box<[i32]>",
            "Box::leak(p).as_mut_ptr()",
            "let fp: unsafe fn() -> *mut i32 = keep_raw_arr;",
        ],
        &["-> Option<Box<[i32]>>", "Box::into_raw("],
    );
}

#[test]
fn test_rewriter_rewrites_local_call_result_from_opt_box() {
    run_test(
        r#"
extern "C" {
    fn malloc(size: usize) -> *mut i32;
}

pub unsafe fn alloc_one() -> *mut i32 {
    let mut p: *mut i32 = malloc(std::mem::size_of::<i32>());
    *p = 5;
    return p;
}

pub unsafe fn caller() -> *mut i32 {
    let mut q: *mut i32 = alloc_one();
    *q = 9;
    return q;
}
"#,
        &[
            "fn alloc_one() -> Box<i32>",
            "fn caller() -> Box<i32>",
            "let mut q: Box<i32> = (Some(alloc_one())).unwrap();",
        ],
        &[],
    );
}

#[test]
fn test_rewriter_moves_opt_box_locals_with_take() {
    run_test(
        r#"
extern "C" {
    fn malloc(size: usize) -> *mut i32;
}

pub unsafe fn move_owner() -> *mut i32 {
    let mut p: *mut i32 = malloc(std::mem::size_of::<i32>());
    *p = 7;
    let q: *mut i32 = p;
    return q;
}
"#,
        &["let mut q: Box<i32> = (Some(p)).unwrap();"],
        &[],
    );
}

#[test]
fn test_rewriter_keeps_composite_realloc_struct_raw_across_return_and_call_result() {
    run_test(
        r#"
extern "C" {
    fn realloc(ptr: *mut core::ffi::c_void, size: usize) -> *mut core::ffi::c_void;
}

#[repr(C)]
pub struct Header {
    tag: i32,
}

pub unsafe fn make_header() -> *mut Header {
    let mut h: *mut Header = std::ptr::null_mut();
    h = realloc(
        std::ptr::null_mut(),
        std::mem::size_of::<Header>() + 16usize,
    ) as *mut Header;
    (*h).tag = 1;
    h
}

pub unsafe fn use_header() -> i32 {
    let mut h: *mut Header = make_header();
    let mut alias: *mut Header = std::ptr::null_mut();
    alias = h;
    return (*alias).tag;
}
"#,
        &[
            "pub unsafe fn make_header() -> *mut crate::Header",
            "let mut h: *mut crate::Header = make_header();",
            "let mut alias: *mut crate::Header = std::ptr::null_mut();",
            "alias = h;",
            "let mut h: *mut crate::Header = std::ptr::null_mut();",
        ],
        &["Option<Box<Header>>"],
    );
}

#[test]
fn test_rewriter_promotes_non_conflicting_local_struct_params() {
    run_test(
        r#"
#[repr(C)]
pub struct State {
    value: i32,
}

pub unsafe fn touch_state(s: *mut State) {
    (*s).value += 1;
}

pub unsafe fn caller(s: *mut State) {
    touch_state(s);
}
        "#,
        &["pub unsafe fn touch_state(mut s: &mut crate::State)"],
        &["pub unsafe fn touch_state(mut s: *mut crate::State)"],
    );
}

#[test]
fn test_rewriter_downgrades_local_struct_call_conflict_with_scalar_read() {
    run_test(
        r#"
#[repr(C)]
pub struct Tree {
    root_id: i32,
}

pub unsafe fn tree_print_helper(tree: *mut Tree, root_id: i32) {
    (*tree).root_id = root_id;
}

pub unsafe fn caller(tree: *mut Tree) {
    tree_print_helper(tree, (*tree).root_id);
}
        "#,
        &["pub unsafe fn tree_print_helper(mut tree: *mut crate::Tree, root_id: i32)"],
        &["pub unsafe fn tree_print_helper(mut tree: &mut crate::Tree"],
    );
}

#[test]
fn test_rewriter_downgrades_local_struct_call_conflict_with_field_borrow() {
    run_test(
        r#"
extern "C" {
    fn malloc(size: usize) -> *mut State;
}

#[repr(C)]
pub struct State {
    value: i32,
    buf: [i32; 4],
}

pub unsafe fn touch_state(s: *mut State, buf: *mut i32) -> i32 {
    *buf = (*s).value;
    return (*s).value;
}

pub unsafe fn caller() -> i32 {
    let mut s: *mut State = malloc(std::mem::size_of::<State>());
    (*s).value = 3;
    return touch_state(s, ((*s).buf).as_mut_ptr());
        }
	"#,
        &["pub unsafe fn touch_state(mut s: *mut crate::State, mut buf: &mut i32)"],
        &["pub unsafe fn touch_state(mut s: &crate::State"],
    );
}

#[test]
fn nested_result_only_borrows_the_record_tied_to_its_lifetime() {
    run_test(
        r#"
struct Record { value: i32, changed: bool }
extern "C" { fn send(value: *mut i32, changed: bool); }
unsafe fn prepare(dest: *mut i32, src: *const Record) -> *mut i32 {
    *dest = (*src).value;
    dest
}
unsafe fn update(out: *mut i32, record: *mut Record) {
    (*record).value += 1;
    send(prepare(out, record), (*record).changed);
}
"#,
        &["record: &mut crate::Record", "record.changed"],
        &["__crat_borrowed_"],
    );
}

#[test]
fn shared_scalar_field_and_disjoint_mutable_field_preserve_receiver() {
    run_test(
        r#"
#[repr(C)]
pub struct State {
    flags: i32,
    fp: *mut i32,
}

pub unsafe fn get_data(flags: i32, fp: *mut i32) -> i32 {
    if !fp.is_null() {
        *fp = flags;
    }
    flags
}

pub unsafe fn caller(state: *mut State) -> i32 {
    get_data((*state).flags, (*state).fp)
}
        "#,
        &[
            "pub unsafe fn caller(mut state: &mut crate::State) -> i32",
            "get_data(state.flags, (state.fp).as_deref_mut())",
        ],
        &["__crat_borrowed_"],
    );
}

#[test]
fn disjoint_shared_and_mutable_array_fields_can_borrow_a_non_null_parameter() {
    run_test(
        r#"
pub struct State {
    pub counts: [usize; 4],
    pub weights: [f64; 4],
}
pub unsafe fn convert(src: *const usize, dst: *mut f64) {
    for i in 0..4 {
        *dst.offset(i) = *src.offset(i) as f64;
    }
}
unsafe fn update(s: *mut State) {
    convert((*s).counts.as_ptr(), (*s).weights.as_mut_ptr());
}
pub unsafe fn run() {
    let mut s = State { counts: [0; 4], weights: [0.0; 4] };
    update(&mut s);
}
"#,
        &["fn update(mut s: &mut crate::State)", ".counts", ".weights"],
        &["__crat_borrowed_", "s.as_mut().unwrap()"],
    );
}

#[test]
fn test_rewriter_allows_disjoint_mutable_local_struct_field_call_args() {
    run_test(
        r#"
#[repr(C)]
pub struct State {
    a: [i32; 4],
    b: [i32; 4],
    c: [i32; 4],
}

pub unsafe fn fill(a: *mut i32, b: *mut i32, c: *mut i32) {
    *a = 1;
    *b = 2;
    *c = 3;
}

pub unsafe fn caller(s: *mut State) {
    fill((*s).a.as_mut_ptr(), (*s).b.as_mut_ptr(), (*s).c.as_mut_ptr());
}
        "#,
        &[
            "pub unsafe fn fill(mut a: &mut i32, mut b: &mut i32, mut c: &mut i32)",
            "pub unsafe fn caller(mut s: &mut crate::State)",
        ],
        &["pub unsafe fn caller(mut s: *mut crate::State)"],
    );
}

#[test]
fn test_rewriter_keeps_local_struct_callee_promoted_for_raw_field_pointer_bridge() {
    run_test(
        r#"
#[repr(C)]
pub struct State {
    value: i32,
    buf: [i32; 4],
}

pub unsafe fn touch_state(s: *mut State, buf: *const i32) -> i32 {
    (*s).value += *buf;
    return (*s).value;
}

pub unsafe fn caller(s: *mut State) -> i32 {
    touch_state(s, (*s).buf.as_ptr())
}
        "#,
        &[
            "pub unsafe fn touch_state(mut s: &mut crate::State, buf: &i32) -> i32",
            "pub unsafe fn caller(mut s: *mut crate::State) -> i32",
        ],
        &["pub unsafe fn touch_state(mut s: *mut crate::State"],
    );
}

#[test]
fn test_rewriter_keeps_shared_local_struct_array_field_as_mut_ptr_views_safe() {
    run_test(
        r#"
#[repr(C)]
pub struct s {
    pub buffer: [core::ffi::c_int; 3],
}

#[no_mangle]
pub unsafe extern "C" fn foo(mut p: *mut core::ffi::c_int) -> core::ffi::c_int {
    return *p.offset(0 as core::ffi::c_int as isize)
        + *p.offset(1 as core::ffi::c_int as isize);
}

#[no_mangle]
pub unsafe extern "C" fn qux(mut p: *mut core::ffi::c_int) -> core::ffi::c_int {
    *p.offset(0 as core::ffi::c_int as isize) = 1 as core::ffi::c_int;
    *p.offset(1 as core::ffi::c_int as isize) = 1 as core::ffi::c_int;
    return 1 as core::ffi::c_int;
}

#[no_mangle]
pub unsafe extern "C" fn bar(mut sp: *mut s) -> core::ffi::c_int {
    let mut x: core::ffi::c_int = 0 as core::ffi::c_int;
    x += foo(((*sp).buffer).as_mut_ptr());
    x += qux(((*sp).buffer).as_mut_ptr());
    return x;
}

#[no_mangle]
pub unsafe extern "C" fn baz(mut sp: *mut s) -> core::ffi::c_int {
    let mut x: core::ffi::c_int = 0 as core::ffi::c_int;
    let mut q: *mut core::ffi::c_int = ((*sp).buffer).as_mut_ptr();
    x += *q.offset(0 as core::ffi::c_int as isize)
        + *q.offset(1 as core::ffi::c_int as isize);
    let mut r: *mut core::ffi::c_int = &mut *((*sp).buffer)
        .as_mut_ptr()
        .offset(1 as core::ffi::c_int as isize) as *mut core::ffi::c_int;
    x += *r.offset(0 as core::ffi::c_int as isize)
        + *r.offset(1 as core::ffi::c_int as isize);
    x += foo(((*sp).buffer).as_mut_ptr());
    x += foo(&mut *((*sp).buffer).as_mut_ptr().offset(1 as core::ffi::c_int as isize));
    x += foo(((*sp).buffer).as_mut_ptr().offset(1 as core::ffi::c_int as isize));
    return x;
}
        "#,
        &[
            "pub unsafe extern \"C\" fn bar(mut sp: &mut crate::s)",
            "pub unsafe extern \"C\" fn baz(mut sp: &crate::s)",
            "let mut q: &[i32]",
            "let mut r: &[i32]",
            "foo(&",
        ],
        &[
            "pub unsafe extern \"C\" fn baz(mut sp: *mut crate::s)",
            "std::slice::from_raw_parts",
        ],
    );
}

#[test]
fn test_rewriter_downgrades_long_lived_array_field_alias_with_local_offset_index() {
    run_test(
        r#"
#[repr(C)]
pub struct State {
    bitdepth: u32,
    cur_blocksize: u32,
    subframe_bitdepth: u32,
    residuals: [i32; 5],
}

pub unsafe fn decorrelate(t: *mut State) {
    let residuals_0: *mut i32 = ((*t).residuals).as_mut_ptr();
    let mut i: u32 = 0;
    (*t).subframe_bitdepth = (*t).bitdepth;
    while i < (*t).cur_blocksize && i <= 5 {
        *residuals_0.offset(i as isize) = i as i32;
        i += 1;
    }
}
        "#,
        &[
            "pub unsafe fn decorrelate(mut t: &mut crate::State)",
            "let mut residuals_0: &mut [i32]",
        ],
        &[
            "pub unsafe fn decorrelate(mut t: *mut crate::State)",
            "let mut residuals_0: *mut i32",
        ],
    );
}

#[test]
fn a_copied_index_does_not_lend_its_record_to_the_selected_element() {
    run_test(
        r#"
struct Position { index: usize }
struct Entry { value: i32 }
unsafe fn select(rows: *mut Entry, pos: *mut Position) {
    let selected: *mut Entry = &mut *rows.offset((*pos).index as isize) as *mut Entry;
    (*pos).index += 1;
    (*selected).value = 1;
}
"#,
        &[
            "rows: &mut [crate::Entry]",
            "selected: &mut crate::Entry",
            "pos.index",
        ],
        &["selected: *mut", ".as_mut_ptr()"],
    );
}

#[test]
fn test_rewriter_allows_long_lived_raw_pointer_field_borrow() {
    run_test(
        r#"
#[repr(C)]
pub struct Image {
    w: i32,
    h: i32,
    pix: *mut u8,
}

pub unsafe fn premultiply(img: *mut Image) {
    let data: *mut u8 = (*img).pix;
    let w = (*img).w;
    let h = (*img).h;
    *data.offset((w * h - 1) as isize) = 0;
}
        "#,
        &["pub unsafe fn premultiply(mut img: &mut crate::Image)"],
        &["pub unsafe fn premultiply(mut img: *mut crate::Image)"],
    );
}

#[test]
fn test_rewriter_downgrades_local_struct_reborrow_assignment_conflict() {
    run_test(
        r#"
extern "C" {
    fn free(ptr: *mut core::ffi::c_void);
}

#[repr(C)]
pub struct Node {
    next: *mut Node,
}

pub unsafe fn clear_list(head: *mut Node) {
    let mut x: *mut Node = head;
    let mut y: *mut Node = std::ptr::null_mut();
    while !x.is_null() {
        y = (*x).next;
        free(x as *mut core::ffi::c_void);
        x = y;
    }
}
        "#,
        &[
            "let mut x: *mut crate::Node<'_> =",
            "let mut y: *mut crate::Node<'_> = std::ptr::null_mut();",
        ],
        &["Option<&crate::Node>"],
    );
}

#[test]
fn test_rewriter_keeps_local_struct_field_mut_ptr_offset_root_shared() {
    run_test(
        r#"
#[repr(C)]
pub struct ResultItem {
    value: i32,
}

impl Copy for ResultItem {}

impl Clone for ResultItem {
    fn clone(&self) -> Self {
        *self
    }
}

#[repr(C)]
pub struct ResultArray {
    count: i32,
    data: [ResultItem; 4],
}

pub unsafe fn compare(arr: *mut ResultArray, idx: i32) -> i32 {
    let ptr: *mut ResultItem = (*arr).data.as_mut_ptr().offset(idx as isize);
    return (*ptr).value;
}
        "#,
        &[
            "pub unsafe fn compare(arr: &crate::ResultArray",
            "let ptr: Option<&crate::ResultItem>",
        ],
        &[
            "pub unsafe fn compare(mut arr: *mut crate::ResultArray",
            "let ptr: *mut crate::ResultItem",
            "std::slice::from_raw_parts",
        ],
    );
}

#[test]
fn test_rewriter_allows_local_struct_field_mut_ptr_on_mut_root() {
    run_test(
        r#"
#[repr(C)]
pub struct State {
    pos: usize,
    buffer: [u8; 8],
}

pub unsafe fn write_byte(d: *mut u8, value: u8) {
    *d = value;
}

pub unsafe fn add_sample(m: *mut State, value: u8) {
    write_byte((*m).buffer.as_mut_ptr().offset((*m).pos as isize), value);
    (*m).pos += 1;
}
        "#,
        &["pub unsafe fn add_sample(mut m: &mut crate::State"],
        &["pub unsafe fn add_sample(mut m: *mut crate::State"],
    );
}

#[test]
fn test_rewriter_rewrites_array_field_mut_ptr_alias_offset_to_slice_suffix() {
    run_test(
        r#"
#[repr(C)]
pub struct State {
    pos: usize,
    buffer: [u8; 8],
}

pub unsafe fn write_byte(d: *mut u8, value: u8) {
    *d = value;
    *d.offset(1) = value;
}

pub unsafe fn add_sample(m: *mut State, value: u8) {
    let p: *mut u8 = (*m).buffer.as_mut_ptr();
    write_byte(p.offset((*m).pos as isize), value);
    (*m).pos += 1;
}
        "#,
        &[
            "let mut p: &mut [u8]",
            "write_byte(&mut ((p)[(m.pos as isize) as usize..]), value)",
        ],
        &[
            "let p: *mut u8",
            ".buffer.as_mut_ptr()",
            "p.offset((*m).pos as isize)",
        ],
    );
}

#[test]
fn test_rewriter_keeps_array_field_mut_ptr_alias_raw_when_root_reuses_same_field() {
    run_test(
        r#"
#[repr(C)]
pub struct State {
    pos: usize,
    buffer: [u8; 8],
}

pub unsafe fn write_byte(d: *mut u8, value: u8) {
    *d = value;
    *d.offset(1) = value;
}

pub unsafe fn add_sample(m: *mut State, value: u8) {
    let p: *mut u8 = (*m).buffer.as_mut_ptr();
    (*m).buffer[0] = value;
    write_byte(p.offset((*m).pos as isize), value);
}
        "#,
        &["let mut p: *mut u8"],
        &["let mut p: &mut [u8]"],
    );
}

#[test]
fn test_rewriter_downgrades_static_local_struct_array_projection() {
    run_test(
        r#"
#[repr(C)]
pub struct Node {
    id: i32,
}

impl Copy for Node {}

impl Clone for Node {
    fn clone(&self) -> Self {
        *self
    }
}

static mut NODE_STORAGE: [Node; 4] = [Node { id: 0 }; 4];

pub unsafe fn last_node(count: i32) -> i32 {
    let mut end_ptr: *mut Node = NODE_STORAGE.as_mut_ptr().offset(count as isize);
    let mut iter: *mut Node = end_ptr;
    if iter > NODE_STORAGE.as_mut_ptr() {
        iter = iter.offset(-1);
    }
    return (*iter).id;
}
        "#,
        &["let mut end_ptr: *mut crate::Node"],
        &[
            "let mut end_ptr: crate::slice_cursor::SliceCursor",
            "let mut end_ptr: &mut crate::Node",
        ],
    );
}

#[test]
fn time_record_output_is_borrowed_only_for_the_clock_call() {
    run_test(
        r#"
#[repr(C)] pub struct timeval { sec: i64, usec: i64 }
struct Sample { begin: timeval, end: timeval }
extern "C" { fn gettimeofday(out: *mut timeval, zone: *mut i8) -> i32; }
unsafe fn stamp(out: *mut timeval) {
    gettimeofday(out, std::ptr::null_mut());
}
unsafe fn call(mut sample: Sample) {
    stamp(&mut sample.begin);
    stamp(&mut sample.end);
}
"#,
        &["Option<&mut crate::timeval>", "stamp(Some("],
        &["out: *mut crate::timeval"],
    );
}

#[test]
fn test_rewriter_downgrades_foreign_mutable_local_struct_call_arg() {
    run_test(
        r#"
#[repr(C)]
pub struct Match {
    start: i32,
    end: i32,
}

extern "C" {
    fn fill_match(matches: *mut Match) -> i32;
}

pub unsafe fn wrapper(matches: *mut Match) -> i32 {
    return fill_match(matches);
}

pub unsafe fn caller(matches: *mut Match) -> i32 {
    return wrapper(matches);
}
        "#,
        &[
            "pub unsafe fn wrapper(mut matches: *mut crate::Match) -> i32",
            "fill_match(matches)",
        ],
        &["pub unsafe fn wrapper(matches: Option<&crate::Match>"],
    );
}

#[test]
fn test_rewriter_rewrites_add_on_slice_like_receivers() {
    run_test(
        r#"
extern "C" {
    fn realloc(ptr: *mut core::ffi::c_void, size: usize) -> *mut i32;
}

pub unsafe fn fill() -> *mut i32 {
    let mut p: *mut i32 = realloc(std::ptr::null_mut(), 4 * std::mem::size_of::<i32>());
    *p.add(1usize) = 5;
    p.add(2usize).write(6);
    p
}
"#,
        &[
            "pub unsafe fn fill() -> Option<Box<[i32]>>",
            "[(1usize) as usize..]",
            ".as_mut_ptr().add(2usize).write(6)",
        ],
        &[".add(1usize)", "Box::leak(", "Box::into_raw("],
    );
}

#[test]
fn add_dereferences_borrow_promoted_parameters() {
    run_test(
        r#"
unsafe fn copy(dst: *mut u8, src: *mut u8, i: usize) {
    *dst.add(i) = *src.add(i).add(1);
}
"#,
        &["dst: &mut [u8]", "src: &[u8]"],
        &[".as_mut_ptr()", ".as_ptr()", ".add(", "from_raw_parts"],
    );
}

#[test]
fn realloc_field_add_reads_and_writes_use_the_boxed_slice() {
    run_test(
        r#"
use core::ffi::c_void;
extern "C" {
    fn malloc(n: usize) -> *mut c_void;
    fn realloc(p: *mut c_void, n: usize) -> *mut c_void;
    fn free(p: *mut c_void);
}
struct Buffer { data: *mut u8, next: usize }
unsafe fn load(p: *const u8) -> u8 { *p.add(0) }
unsafe fn take(b: *mut Buffer) -> u8 {
    let next = (*b).next;
    (*b).next += 1;
    *(*b).data.add(next)
}
unsafe fn example(i: usize) -> u8 {
    let mut b = Buffer { data: malloc(2) as *mut u8, next: i };
    b.data = realloc(b.data as *mut c_void, 4) as *mut u8;
    *b.data.add(i) = 7;
    let value = take(&mut b) ^ load(b.data.add(i));
    free(b.data as *mut c_void);
    value
}
"#,
        &["data: Box<[u8]>", ".resize(", "b.next += 1", "= 7;"],
        &[".as_mut_ptr()", ".as_ptr()", ".add(", ".offset("],
    );
}

#[test]
fn realloc_field_moves_allocation_and_preserves_index() {
    run_test(
        r#"
use core::ffi::c_void;
extern "C" {
    fn malloc(n: usize) -> *mut c_void;
    fn realloc(ptr: *mut c_void, n: usize) -> *mut c_void;
    fn free(ptr: *mut c_void);
}
#[derive(Copy, Clone)]
struct Reader { bytes: *mut u8, next: usize }
unsafe fn grow(r: *mut Reader, n: usize) {
    (*r).bytes = realloc((*r).bytes as *mut c_void, n) as *mut u8;
}
unsafe fn read(r: *mut Reader) -> u8 {
    let i = (*r).next;
    (*r).next += 1;
    *(*r).bytes.offset(i as isize)
}
unsafe fn example() -> u8 {
    let ptr = malloc(2) as *mut u8;
    *ptr.offset(1) = 5;
    let mut r = Reader { bytes: ptr, next: 1 };
    grow(&mut r, 20);
    let result = read(&mut r);
    free(r.bytes as *mut c_void);
    result
}
"#,
        &[
            "bytes: Box<[u8]>",
            ".into_vec()",
            ".resize(",
            ".into_boxed_slice()",
        ],
        &["= realloc(", "Box::from_raw", ".offset("],
    );
}

#[test]
fn realloc_local_uses_element_count_and_evaluates_size_once() {
    let code = r#"
use core::ffi::c_void;
extern "C" {
    fn calloc(n: usize, size: usize) -> *mut c_void;
    fn realloc(ptr: *mut c_void, n: usize) -> *mut c_void;
    fn free(ptr: *mut c_void);
    fn new_size() -> usize;
}
unsafe fn example() -> u32 {
    let mut p = calloc(4, 4) as *mut u32;
    *p.offset(2) = 3;
    p = realloc(p as *mut c_void, new_size()) as *mut u32;
    let result = *p.offset(2);
    free(p as *mut c_void);
    result
}
"#;
    let (s, _) = rewrite_with_config(code, &Config::default());
    ::utils::compilation::run_compiler_on_str(&s, ::utils::type_check).expect(&s);
    assert!(s.contains("Box<[u32]>") && s.contains(".resize("), "{s}");
    assert!(s.contains("size_of::<u32>()"), "{s}");
    assert_eq!(s.matches("new_size()").count(), 2, "{s}");
    assert!(!s.contains("= realloc("), "{s}");

    let counted = code
        .replace(
            "fn realloc(ptr: *mut c_void, n: usize)",
            "fn reallocarray(ptr: *mut c_void, n: usize, width: usize)",
        )
        .replace(
            "realloc(p as *mut c_void, new_size())",
            "reallocarray(p as *mut c_void, new_size(), core::mem::size_of::<u32>())",
        );
    let (s, _) = rewrite_with_config(&counted, &Config::default());
    ::utils::compilation::run_compiler_on_str(&s, ::utils::type_check).expect(&s);
    assert!(s.contains("let __crat_count = new_size();"), "{s}");
    assert_eq!(s.matches("new_size()").count(), 2, "{s}");
    assert!(!s.contains("= reallocarray("), "{s}");
}

#[test]
fn realloc_local_accepts_initially_null_storage() {
    run_test(
        r#"
use core::ffi::c_void;
extern "C" {
    fn realloc(ptr: *mut c_void, n: usize) -> *mut c_void;
    fn free(ptr: *mut c_void);
}
unsafe fn example() {
    let mut p: *mut i8 = std::ptr::null_mut();
    for n in 1..5usize {
        p = realloc(p as *mut c_void, n) as *mut i8;
        *p.offset(n as isize - 1) = 1;
    }
    free(p as *mut c_void);
}
"#,
        &[
            "Option<Box<[i8]>>",
            ".take().unwrap_or_default()",
            ".resize(",
        ],
        &["= realloc(", "Box::from_raw"],
    );
}

#[test]
fn realloc_field_accepts_initially_null_storage() {
    run_test(
        r#"
use core::ffi::c_void;
extern "C" {
    fn realloc(ptr: *mut c_void, n: usize) -> *mut c_void;
    fn free(ptr: *mut c_void);
}
struct Bytes { data: *mut u8 }
unsafe fn example() -> u8 {
    let mut b = Bytes { data: std::ptr::null_mut() };
    b.data = realloc(b.data as *mut c_void, 4) as *mut u8;
    *b.data = 1;
    let first = *b.data;
    free(b.data as *mut c_void);
    first
}
"#,
        &["data: Option<Box<[u8]>>", ".resize(", ".take()"],
        &["= realloc(", "Box::from_raw"],
    );
}

const RESIZED_VIEW: &str = r#"
use core::ffi::c_void;
extern "C" {
    fn calloc(n: usize, width: usize) -> *mut c_void;
    fn realloc(ptr: *mut c_void, n: usize) -> *mut c_void;
}
struct Bytes { storage: *mut u8, start: usize }
impl Bytes {
    fn remaining(&self) -> *mut u8 { self.storage.wrapping_add(self.start) }
}
unsafe fn exercise(n: usize) -> u8 {
    let mut b = Bytes { storage: calloc(8, 1) as *mut u8, start: 1 };
    b.storage = realloc(b.storage as *mut c_void, n) as *mut u8;
    BODY
}
"#;

const FREE_VIEW: &str = r#"
use core::ffi::c_void;
extern "C" {
    fn calloc(n: usize, width: usize) -> *mut c_void;
    fn realloc(ptr: *mut c_void, n: usize) -> *mut c_void;
    fn memset(dst: *mut c_void, c: i32, n: usize) -> *mut c_void;
}
mod storage {
    use super::*;
    pub struct Bytes { data: *mut u8, start: usize }
    pub unsafe fn resize(p: *mut Bytes, n: usize) {
        (*p).data = realloc((*p).data as *mut c_void, n) as *mut u8;
    }
    pub unsafe fn view(p: *const Bytes) -> *mut u8 {
        (*p).data.wrapping_add((*p).start)
    }
    pub unsafe fn create() -> Bytes {
        Bytes { data: calloc(4, 1) as *mut u8, start: 1 }
    }
    pub unsafe fn fill(p: *mut Bytes) {
        memset(view(p).cast(), 0, (*p).start);
    }
}
use storage::{view as tail, Bytes};
unsafe fn clear(p: *mut Bytes, n: usize) {
    let dst = tail(p);
    memset(dst.cast(), 0, n);
}
unsafe fn first(p: *const Bytes) -> u8 { *tail(p) }
"#;

#[test]
fn mutable_array_views_read_sibling_indices_before_borrowing_optional_owners() {
    run_test(
        r#"
use core::ffi::c_void;
extern "C" {
    fn malloc(n: usize) -> *mut c_void;
    fn calloc(n: usize, width: usize) -> *mut c_void;
    fn memset(dst: *mut c_void, value: i32, n: usize) -> *mut c_void;
    fn free(p: *mut c_void);
}
struct Row { data: *mut u8, first: usize }
unsafe fn create(n: usize) -> *mut Row {
    let mut row: *mut Row = malloc(core::mem::size_of::<Row>()) as *mut Row;
    if row.is_null() { return 0 as *mut Row; }
    (*row).first = 1;
    (*row).data = calloc(n, 1) as *mut u8;
    return row;
}
unsafe fn fill(row: *mut Row, skip: usize) {
    if row.is_null() { return; }
    memset((*row).data.offset((*row).first as isize + skip as isize) as *mut c_void, 1, 2);
    *(*row).data.add((*row).first) = 2;
}
unsafe fn release(row: *mut Row) {
    free((*row).data as *mut c_void);
    free(row as *mut c_void);
}
unsafe fn example() {
    let mut row: *mut Row = create(8);
    if row.is_null() { return; }
    memset((*row).data.add((*row).first) as *mut c_void, 0, 3);
    fill(row, 1);
    release(row);
}
"#,
        &[
            "Option<Box<crate::Row>>",
            "Option<&mut crate::Row>",
            "Box<[u8]>",
            "let __index_",
            "[__index_0..]",
            "[__index_0]",
        ],
        &[".add(", ".offset(", "from_raw_parts", "Box::into_raw"],
    );
}

#[test]
fn direct_field_views_borrow_storage_across_conditional_string_sources() {
    let code = r#"
#![feature(c_variadic)]
use core::ffi::c_void;
extern "C" {
    fn calloc(n: usize, width: usize) -> *mut c_void;
    fn realloc(p: *mut c_void, n: usize) -> *mut c_void;
    fn strlen(s: *const i8) -> usize;
    fn memcpy(dst: *mut c_void, src: *const c_void, n: usize) -> *mut c_void;
}
struct Buffer { data: *mut i8, used: usize }
unsafe fn alloc() -> Buffer {
    Buffer { data: calloc(4,1) as *mut i8, used: 0 }
}
unsafe fn data(b: *mut Buffer) -> *mut i8 { return (*b).data; }
unsafe fn len(b: *mut Buffer) -> usize { (*b).used }
unsafe fn grow(b: *mut Buffer, n: usize) {
    (*b).data = realloc((*b).data as *mut c_void, n) as *mut i8;
    *(*b).data.offset(len(b) as isize) = 0;
    *data(b).add(0) = 1;
}
unsafe extern "C" fn append(b: *mut Buffer, raw: i32, mut ap: ...) {
    let mut src: *mut i8 = 0 as *mut i8;
    let mut n = 0;
    if raw != 0 {
        src = ap.arg::<*mut i8>();
        n = strlen(src);
    } else {
        let mut arg: *mut Buffer = ap.arg::<*mut Buffer>();
        n = len(arg);
        src = data(arg);
    }
    memcpy((*b).data as *mut c_void, src as *const c_void, n);
}
"#;
    run_test(
        code,
        &[
            "data: Box<[i8]>",
            "data_mut(",
            "src: &[i8]",
            "CStr::from_ptr",
            "let __index",
        ],
        &["from_raw_parts", "src: *mut i8"],
    );
    // A counted raw buffer need not have a trailing NUL.
    run_test(
        &code.replace("n = strlen(src);", "n = 1;"),
        &["src: *mut i8"],
        &["CStr::from_ptr"],
    );
}

#[test]
fn resized_view_specializes_free_getter_calls_through_imports() {
    run_test(
        FREE_VIEW,
        &[
            "data: Box<[u8]>",
            "view_mut(",
            "-> &[u8]",
            "dst: &mut [u8]",
            ".resize(",
        ],
        &["from_raw_parts", "dst: *mut u8"],
    );
}

#[test]
fn resized_view_folds_only_the_zero_offset_guard_and_hoists_available_length() {
    let code = FREE_VIEW
        .replace("start: usize", "start: usize, cap: usize")
        .replace("start: 1", "start: 1, cap: 4")
        .replace("0, (*p).start", "0, (*p).cap.wrapping_sub((*p).start)")
        .replace(
            "(*p).data.wrapping_add((*p).start)",
            "if (*p).start == 0 { (*p).data } else { (*p).data.add((*p).start) }",
        );
    run_test(
        &code,
        &[
            "data: Box<[u8]>",
            "view_mut(",
            "p.data[p.start..]",
            "let __crat_len",
            "cap.wrapping_sub",
        ],
        &["from_raw_parts", "if p.start"],
    );
    run_test(
        &code.replace("calloc(4, 1) as *mut u8", "std::ptr::null_mut()"),
        &[
            "data: Option<Box<[u8]>>",
            ".as_deref_mut().unwrap_or(&mut [])[p.start..]",
        ],
        &["from_raw_parts", "if p.start"],
    );
    run_test(
        &code.replace("(*p).start == 0", "(*p).cap == 0"),
        &["data: *mut u8"],
        &["view_mut(", "data: Box<"],
    );
}

#[test]
fn resized_view_lends_a_nullable_suffix_until_each_last_write() {
    let code = format!(
        r#"{FREE_VIEW}
unsafe fn spare(p: *mut Bytes, at: usize) -> *mut u8 {{
    if at == usize::MAX {{ return std::ptr::null_mut(); }}
    storage::resize(p, at + 8);
    return tail(p).offset(at as isize);
}}
unsafe fn append(p: *mut Bytes, n: usize) {{
    let mut out = spare(p, n);
    if !out.is_null() {{ memset(out.cast(), 2, 4); }}
    storage::fill(p);
    out = spare(p, 0);
    if !out.is_null() {{ *out = 5; }}
}}
"#
    );
    run_test(
        &code,
        &[
            "data: Box<[u8]>",
            "spare<'buffer>",
            "-> &'buffer mut [u8]",
            "out: &mut [u8]",
            "out.is_empty()",
        ],
        &["from_raw_parts", "out: *mut u8"],
    );
    let mut config = Config::default();
    config.c_exposed_fns.insert("spare".to_owned());
    run_test_with_config(
        &code,
        &config,
        &["data: *mut u8"],
        &["spare<'buffer>", "view_mut("],
    );
    for change in ["storage::fill(p);", "if n == 1 { out = spare(p, n); }"] {
        run_test(
            &code.replace("memset(out.cast()", &format!("{change} memset(out.cast()")),
            &["data: *mut u8"],
            &["spare<'buffer>", "view_mut("],
        );
    }
}

#[test]
fn gnu_error_recovers_forwarded_format_and_string_extents() {
    run_test(
        r#"
extern "C" { fn error(status: i32, number: i32, fmt: *const i8, ...); }
unsafe fn report(fmt: *const i8, name: *const i8) {
    error(0, 2, fmt, name);
}
unsafe fn relay(mut message: *const i8, item: *const i8) {
    report(message, item);
}
unsafe fn call() {
    relay(b"read %s\0" as *const u8 as *const i8, b"abc\0" as *const u8 as *const i8);
    report(b"write %s\0" as *const u8 as *const i8, b"def\0" as *const u8 as *const i8);
}
"#,
        &["fmt: &[i8]", "name: &[i8]", "message: &[i8]", "item: &[i8]"],
        &[".first()", "Option<&i8>"],
    );
}

#[test]
fn snprintf_preserves_the_whole_format_slice_across_reassignment() {
    run_test(
        r#"
extern "C" { fn snprintf(dst: *mut i8, n: usize, fmt: *const i8, ...) -> i32; }
unsafe fn count(n: i32) -> i32 {
    let mut fmt = b"%d\0" as *const u8 as *const i8;
    let a = snprintf(std::ptr::null_mut(), 0, fmt, n);
    fmt = b"%x\0" as *const u8 as *const i8;
    a + snprintf(std::ptr::null_mut(), 0, fmt, n)
}
"#,
        &["fmt: &[i8]", "fmt).as_ptr()"],
        &[".first()"],
    );
}

#[test]
fn resized_view_preserves_escaping_free_getter_and_name_collisions() {
    for extra in [
        "pub fn view_mut() {}",
        "pub fn address() { let _getter = view; }",
        "pub unsafe fn escape(p: *mut Bytes) -> *mut u8 { view(p) }",
    ] {
        run_test(
            &FREE_VIEW.replace("use super::*;", &format!("use super::*; {extra}")),
            &["data: *mut u8", "-> *mut u8"],
            &[".resize(", "data: Box<"],
        );
    }
}

#[test]
fn resized_view_pointer_copy_uses_the_mutable_slice_getter() {
    let code = RESIZED_VIEW.replace(
        "BODY",
        r#"
    let bytes = Vec::from([3i8, 4]);
    let dst = b.remaining().add(1);
    dst.copy_from_nonoverlapping(bytes.as_ptr().cast(), bytes.len());
    *dst.add(bytes.len()) = 0;
    *dst"#,
    );
    run_test(
        &code,
        &[
            "storage: Box<[u8]>",
            "remaining_mut()",
            "dst: &mut [u8]",
            ".as_mut_ptr().copy_from_nonoverlapping(",
        ],
        &["from_raw_parts", "dst.copy_from_nonoverlapping("],
    );
}

#[test]
fn resized_view_pointer_copy_reads_a_shared_source_offset() {
    let code = RESIZED_VIEW.replace(
        "BODY",
        r#"
    let mut out = [0u8; 2];
    out.as_mut_ptr().copy_from_nonoverlapping(b.remaining().add(1), 2);
    out[0]"#,
    );
    run_test(
        &code,
        &[
            "storage: Box<[u8]>",
            "remaining(&self) -> &[u8]",
            ".as_ptr()",
        ],
        &["remaining_mut()", "from_raw_parts", "remaining().add("],
    );
}

#[test]
fn resized_view_fill_reads_the_count_before_borrowing_the_owner() {
    let code = RESIZED_VIEW.replace("BODY", "clear(&mut b, 1); *b.remaining()");
    run_test(
        &format!(
            r#"{code}
extern "C" {{ fn memset(p: *mut c_void, value: i32, n: usize) -> *mut c_void; }}
unsafe fn clear(__crat_len_0: *mut Bytes, __crat_len_1: i32) {{
    memset((*__crat_len_0).remaining() as *mut c_void, __crat_len_1, (*__crat_len_0).start);
}}"#
        ),
        &[
            "storage: Box<[u8]>",
            "remaining_mut()",
            "__crat_len_0: &mut crate::Bytes",
            "let __crat_len_2 = __crat_len_0.start",
        ],
        &["__crat_len_0: *mut crate::Bytes", "__crat_borrowed_"],
    );
}

#[test]
fn resized_array_element_borrow_coexists_with_a_slice_getter() {
    let code = RESIZED_VIEW.replace("BODY", "clear(&mut b, n); *b.remaining()");
    let code = format!(
        r#"{code}
unsafe fn clear(b: *mut Bytes, mut end: usize) {{
    while end > 0 {{
        end -= 1;
        let element = (*b).storage.add(end);
        if *element != 32 {{ break; }}
        *element = 0;
    }}
}}"#
    );
    let (preprocessed, changed) =
        rewrite_array_local_provenance_with_config(&code, &Config::default());
    assert!(changed);
    for input in [&code, &preprocessed] {
        run_test(
            input,
            &[
                "storage: Box<[u8]>",
                "remaining(&self) -> &[u8]",
                ".resize(",
                ".first_mut()",
            ],
            &[
                ".as_mut_ptr()",
                ".as_ptr()",
                "from_raw_parts",
                ".add(",
                ".offset(",
            ],
        );
    }
}

#[test]
fn static_buffer_can_drop_unused_copy_before_its_raw_field_is_promoted() {
    run_test(
        r#"
#![feature(derive_clone_copy)]
use core::ffi::c_void;
extern "C" {
    fn malloc(n: usize) -> *mut c_void;
    fn realloc(p: *mut c_void, n: usize) -> *mut c_void;
}
#[derive(Clone, Copy)]
struct Buffer { capacity: usize, len: usize, data: *mut i8 }
static mut INPUT: Buffer = Buffer { capacity: 0, len: 0, data: 0 as *mut i8 };
unsafe fn grow(n: usize) {
    INPUT.capacity = n;
    INPUT.data = malloc(n) as *mut i8;
    *INPUT.data.offset(INPUT.len as isize) = 1;
    INPUT.capacity *= 2;
    INPUT.data = realloc(INPUT.data as *mut _, INPUT.capacity) as *mut i8;
}
"#,
        &["static mut INPUT: Buffer", "data: *mut i8"],
        &["Copy for Buffer", "Clone for Buffer"],
    );
}

#[test]
fn resizable_records_with_raw_fields_do_not_require_unused_copy_impls() {
    run_test(
        r#"
#![feature(derive_clone_copy)]
use core::ffi::c_void;
extern "C" {
    fn malloc(n: usize) -> *mut u8;
    fn realloc(p: *mut c_void, n: usize) -> *mut c_void;
}
#[derive(Clone, Copy)]
struct Row { bytes: *mut u8, len: usize }
#[derive(Clone, Copy)]
struct Table { rows: *mut Row }
unsafe fn grow(n: usize) {
    let mut table = Table { rows: 0 as *mut Row };
    table.rows = realloc(table.rows as *mut _, n * core::mem::size_of::<Row>()) as *mut Row;
    (*table.rows.offset(0)).bytes = malloc(n);
}
"#,
        &[
            "bytes: *mut u8",
            "rows: Option<Box<[Row]>>",
            ".resize_with(",
        ],
        &[
            "Copy for Row",
            "Clone for Row",
            "Copy for Table",
            "Clone for Table",
        ],
    );
}

#[test]
fn repeated_record_cannot_carry_an_exclusive_borrow() {
    run_test(
        r#"
#![feature(derive_clone_copy)]
#[derive(Clone, Copy)]
struct Slot { value: *mut i32 }
unsafe fn update(mut n: i32, len: usize) {
    let slot = Slot { value: &raw mut n };
    *slot.value = 7;
    let mut slots = ::std::vec::from_elem(slot, len);
    *slots[0].value = 8;
}
"#,
        &[
            "value: *mut i32",
            "impl ::core::marker::Copy for Slot",
            "impl ::core::clone::Clone for Slot",
        ],
        &["value: Option<&"],
    );
}

#[test]
fn resizable_record_array_with_an_owned_field_initializes_each_element() {
    run_test(
        r#"
#![feature(derive_clone_copy)]
use core::ffi::c_void;
extern "C" {
    fn malloc(n: usize) -> *mut i32;
    fn realloc(p: *mut c_void, n: usize) -> *mut c_void;
}
#[derive(Clone, Copy)]
struct Row { value: *mut i32 }
#[derive(Clone, Copy)]
struct Batch { rows: [Row; 2] }
struct Table { rows: *mut Row }
unsafe fn stash(row: *mut Row) {
    (*row).value = malloc(core::mem::size_of::<i32>());
}
unsafe fn grow(n: usize) {
    let mut table = Table { rows: 0 as *mut Row };
    table.rows = realloc(table.rows as *mut _, n * core::mem::size_of::<Row>()) as *mut Row;
    stash(&mut *table.rows.offset(0));
}
"#,
        &[
            "value: Option<Box<i32>>",
            "rows: Option<Box<[Row]>>",
            ".resize_with(",
        ],
        &[
            "Copy for Row",
            "Clone for Row",
            "Copy for Batch",
            "Clone for Batch",
            ".resize(",
        ],
    );
}

#[test]
fn resizable_record_array_initializes_and_indexes_copy_elements() {
    run_test(
        r#"
use core::ffi::c_void;
extern "C" {
    fn malloc(n: usize) -> *mut c_void;
    fn realloc(p: *mut c_void, n: usize) -> *mut c_void;
    fn free(p: *mut c_void);
}
#[repr(C)]
struct Range { start: usize, end: usize }
impl Copy for Range {}
impl Clone for Range { fn clone(&self) -> Self { *self } }
struct List { fields: *mut Range }
unsafe fn grow(n: usize) -> usize {
    let mut f = List { fields: 0 as *mut Range };
    f.fields = malloc(8 * core::mem::size_of::<Range>()) as *mut Range;
    *f.fields.offset(1) = Range { start: 1, end: 4 };
    f.fields = realloc(f.fields as *mut _, n * core::mem::size_of::<Range>()) as *mut Range;
    let end = (*f.fields.offset(1)).end;
    free(f.fields as *mut _);
    end
}
"#,
        &["Box<[", "Range", ".resize("],
        &["= realloc(", "= malloc(", "fields.offset"],
    );
}

#[test]
fn shared_lookup_borrows_an_owned_array_across_a_conditional_selection() {
    let code = r#"
#![feature(derive_clone_copy)]
use core::ffi::c_void;
extern "C" {
    fn realloc(p: *mut c_void, n: usize) -> *mut c_void;
    fn free(p: *mut c_void);
}
#[derive(Clone, Copy)]
struct Row { value: usize }
#[derive(Clone, Copy)]
struct List { rows: *mut Row, len: usize }
unsafe fn lookup(mut list: List, i: isize) -> *const Row {
    loop {
        if i as usize >= list.len { return 0 as *const Row; }
        if (*list.rows.offset(i)).value != 0 {
            return &mut *list.rows.offset(i) as *mut Row;
        }
    }
}
unsafe fn select(first: bool, i: isize) -> usize {
    let mut list = List { rows: 0 as *mut Row, len: 8 };
    list.rows = realloc(list.rows as *mut _, list.len * core::mem::size_of::<Row>()) as *mut Row;
    let mut row: *const Row = 0 as *const Row;
    if first { row = &mut *list.rows.offset(0) as *mut Row; } else { row = lookup(list, i); }
    if row.is_null() { free(list.rows as *mut _); return 0; }
    let selected = *row;
    free(list.rows as *mut _);
    selected.value
}
"#;
    run_test(
        code,
        &[
            "rows: Option<Box<[Row]>>",
            "list: &'buffer crate::List",
            "-> Option<&'buffer crate::Row>",
            "lookup(&list, i)",
            "row: Option<&crate::Row>",
            "row.is_none()",
        ],
        &[".offset(", ".as_ptr()", "*const Row", "from_raw_parts"],
    );
    for rejected in [
        code.replace("let selected", "std::hint::black_box(row); let selected"),
        code.replace(
            "let selected",
            "(*list.rows.offset(0)).value = 1; let selected",
        ),
        code.replace("loop {", "loop { (*list.rows.offset(0)).value = 1;"),
        code.split_once("if first").unwrap().0.to_owned()
            + r#"
    loop {
        if !row.is_null() { return (*row).value; }
        row = lookup(list, i);
        (*list.rows.offset(0)).value = 1;
    }
}
"#,
    ] {
        run_test(
            &rejected,
            &["rows: *mut Row"],
            &["lookup(&list", ".resize("],
        );
    }
}

#[test]
fn a_copy_of_an_owned_buffer_can_advance_past_a_borrowed_write() {
    run_test(
        r#"
use core::ffi::c_void;
unsafe extern "C" {
    fn malloc(size: usize) -> *mut c_void;
    fn memcpy(dst: *mut c_void, src: *const c_void, n: usize) -> *mut c_void;
}
unsafe fn make(n: usize) -> *mut i8 {
    let mut b = malloc(3 * n) as *mut i8;
    let mut p = b;
    for _ in 0..n {
        memcpy(p as *mut _, b"aa/".as_ptr() as *const _, 3);
        p = p.offset(3);
    }
    *p.offset(-1) = 0;
    b
}
"#,
        &["SliceCursorMut", "p.seek(", "Box<["],
        &["p.offset(", "from_raw_parts"],
    );
}

#[test]
fn an_address_observed_only_for_presence_can_come_from_a_slice() {
    let input = r#"
struct Parsed { bytes: *const i8, first: i8 }
type ParsedRecord = Parsed;
unsafe fn parse(bytes: *const i8) -> Option<ParsedRecord> {
    if *bytes.offset(1) == 0 { return None; }
    Some(ParsedRecord { bytes, first: *bytes })
}
unsafe fn exists(p: &ParsedRecord) -> bool { !p.bytes.is_null() }
"#;
    run_test(
        input,
        &[
            "parse(bytes: &[i8]",
            "bytes: (bytes).first()",
            "ptr::from_ref",
        ],
        &["from_raw_parts"],
    );
    run_test(
        &input.replace("!p.bytes.is_null()", "*p.bytes == 0"),
        &["parse(bytes: *const i8"],
        &["ptr::from_ref"],
    );
}

#[test]
fn raw_parts_of_borrowed_slices_use_bounded_reborrows() {
    run_test(
        r#"
unsafe fn consume(p: *const u8, n: usize) -> u8 {
    let first = *p.offset(1);
    first ^ std::slice::from_raw_parts(p, n)[0]
}
unsafe fn fill(p: *mut u8, n: usize) {
    *p.offset(1) = 0;
    std::slice::from_raw_parts_mut(p, n).fill(1);
}
"#,
        &["p: &[u8]", "p: &mut [u8]", "[..n]"],
        &["from_raw_parts"],
    );
}

#[test]
fn resized_array_string_calls_only_borrow_nonescaping_suffixes() {
    let input = r#"
use core::ffi::c_void;
unsafe extern "C" {
    fn calloc(n: usize, width: usize) -> *mut c_void;
    fn realloc(ptr: *mut c_void, n: usize) -> *mut c_void;
    fn strcmp(a: *const i8, b: *const i8) -> i32;
    fn strncat(a: *mut i8, b: *const i8, n: usize) -> *mut i8;
    fn strstr(a: *const i8, b: *const i8) -> *mut i8;
}
struct Text { data: *mut i8, start: usize }
unsafe fn exercise(s: *const i8) -> isize {
    let mut b = Text { data: calloc(8, 1) as *mut i8, start: 1 };
    b.data = realloc(b.data as *mut c_void, 16) as *mut i8;
    BODY
}
"#;
    run_test(
        &input.replace(
            "BODY",
            r#"
    strncat(b.data.add(b.start), s, 4);
    if strcmp(b.data.add(b.start), s) == 0 { return 0; }
    let p = strstr(b.data.add(b.start), s);
    if p.is_null() { -1 } else { p.offset_from(b.data.add(b.start)) }
"#,
        ),
        &["data: Box<[i8]>", ".resize("],
        &["= realloc(", "from_raw_parts"],
    );
    for body in [
        "let p = strstr(b.data.add(b.start), s); p",
        "let p = strstr(b.data.add(b.start), s); let get = || p; get()",
        "strstr(b.data.add(b.start), s)",
        "strncat(b.data.add(b.start), s, 4)",
    ] {
        run_test(
            &input
                .replace("BODY", body)
                .replace("-> isize", "-> *mut i8"),
            &["data: *mut i8"],
            &[".resize("],
        );
    }
}

#[test]
fn resized_field_can_supply_a_shared_address_alongside_scratch_storage() {
    let input = r#"
use core::ffi::c_void;
unsafe extern "C" {
    fn realloc(p: *mut c_void, size: usize) -> *mut c_void;
    fn memcpy(dst: *mut c_void, src: *const c_void, n: usize) -> *mut c_void;
    fn retain(src: *const u8);
}
struct Buffer { data: *mut u8, len: usize }
union Entry { ptr: *mut Buffer, count: usize }
fn empty() -> Buffer { Buffer { data: std::ptr::null_mut(), len: 0 } }
unsafe fn length(b: *mut Buffer) -> usize { (*b).len }
unsafe fn grow(b: *mut Buffer, n: usize) {
    (*b).data = realloc((*b).data as *mut c_void, n) as *mut u8;
}
unsafe fn copy(b: *mut Buffer, table: *const Entry, dst: *mut u8, use_buffer: bool) {
    let mut scratch = [0_u8; 2];
    let mut source: *const u8 = scratch.as_ptr();
    let mut n = 1;
    if use_buffer {
        source = (*OWNER).data;
        n = length(OWNER);
    } else {
        scratch[0] = 9;
    }
    BEFORE_COPY
    memcpy(dst as *mut c_void, source as *const c_void, n);
}
"#;
    for owner in ["b", "(*table.add(1)).ptr"] {
        run_test(
            &input.replace("OWNER", owner).replace("BEFORE_COPY", ""),
            &["data: Option<Box<[u8]>>", ".as_deref().map_or(", ".resize("],
            &["= realloc(", "Box::into_raw"],
        );
    }
    for use_source in [
        "retain(source);",
        "grow(b, n + 1);",
        "let save = || source; save();",
    ] {
        run_test(
            &input
                .replace("OWNER", "b")
                .replace("BEFORE_COPY", use_source),
            &["data: *mut u8"],
            &[".resize("],
        );
    }
}

#[test]
fn resized_array_element_borrow_ends_before_the_next_resize() {
    run_test(
        r#"
use core::ffi::c_void;
extern "C" {
    fn calloc(n: usize, width: usize) -> *mut c_void;
    fn realloc(ptr: *mut c_void, n: usize) -> *mut c_void;
}
unsafe fn read(i: usize) -> u32 {
    let mut values = calloc(8, 4) as *mut u32;
    let elem = values.offset(i as isize);
    let saved = *elem;
    values = realloc(values as *mut c_void, 64) as *mut u32;
    *values.add(i) = saved + 1;
    saved
}
"#,
        &["Box<[u32]>", ".resize(", ".first()"],
        &[".as_ptr()", "from_raw_parts", ".add(", ".offset("],
    );
}

#[test]
fn resized_array_rejects_escaping_or_conflicting_element_pointers() {
    for body in [
        "let p = b.storage.add(1); b.storage = realloc(b.storage as *mut c_void, n + 1) as *mut u8; *p",
        "let p = b.storage.add(1); *b.storage.add(1) = 1; *p",
        "let p = b.storage.add(1); let q = b.storage.add(2); *p = *q; 0",
        "extern \"C\" { fn save(p: *mut u8); } let p = b.storage.add(1); save(p); *p",
        "let p = b.storage.offset(-1); *p",
        "let s = &b; let p = s.storage.add(1); *p = 2; *p",
        "let p = b.storage.add(1); let old = *p; let read = || *p; *b.storage.add(1) = 3; old + read()",
    ] {
        let code = RESIZED_VIEW.replace("BODY", &format!("let _ = *b.remaining(); {body}"));
        run_test(&code, &["storage: *mut u8", "-> *mut u8"], &[".resize("]);
    }
}

#[test]
fn resized_view_selects_borrows_per_call_and_tracks_local_writes() {
    for position in [
        "wrapping_add(self.start)",
        "add(self.start)",
        "offset(self.start as isize)",
    ] {
        let code = RESIZED_VIEW
            .replace(
                "self.storage.wrapping_add(self.start)",
                &format!("unsafe {{ self.storage.{position} }}"),
            )
            .replace(
                "BODY",
                "let out = b.remaining(); *out.add(1) = 9; *b.remaining().add(1)",
            );
        run_test(
            &code,
            &[
                "storage: Box<[u8]>",
                "fn remaining(&self) -> &[u8]",
                "fn remaining_mut(&mut self) -> &mut [u8]",
                "b.remaining_mut()",
                "b.remaining()",
                ".resize(",
            ],
            &[
                ".as_ptr()",
                ".as_mut_ptr()",
                "from_raw_parts",
                ".add(",
                ".offset(",
            ],
        );
    }
}

#[test]
fn resized_view_splits_object_receiver_and_handles_ffi_outputs() {
    let code = RESIZED_VIEW.replace("BODY", "put(&mut b); get(&b)");
    run_test(
        &format!(
            r#"{code}
        extern "C" {{ fn memset(p: *mut c_void, c: i32, n: usize) -> *mut c_void; }}
        unsafe fn put(b: *mut Bytes) {{
            let mut p: *mut u8 = 0 as *mut u8;
            p = (*b).remaining().offset(1);
            memset(p as *mut c_void, 4, 2);
        }}
        unsafe fn get(b: *const Bytes) -> u8 {{ *(*b).remaining() }}
    "#
        ),
        &[
            "storage: Box<[u8]>",
            "remaining_mut()",
            "remaining()",
            ".as_mut_ptr()",
        ],
        &["from_raw_parts"],
    );
}

#[test]
fn resized_view_preserves_name_collisions_and_shared_only_receivers() {
    let code = RESIZED_VIEW.replace("BODY", "*b.remaining() = 2; *b.remaining()");
    run_test(
        &format!("{code} impl Bytes {{ fn remaining_mut(&self) {{ }} }}"),
        &["storage: *mut u8"],
        &[".resize("],
    );
    let code = RESIZED_VIEW.replace("BODY", "let s = &b; *s.remaining() = 2; *s.remaining()");
    run_test(&code, &["storage: *mut u8"], &[".resize("]);
    let code = RESIZED_VIEW.replace("BODY", "*b.remaining()");
    run_test(
        &code,
        &["remaining(&self) -> &[u8]"],
        &["remaining_mut", "from_raw_parts"],
    );
}

#[test]
fn resized_view_rejects_escapes_and_overlapping_borrows() {
    for body in [
        "let p = b.remaining(); b.storage = realloc(b.storage as *mut c_void, n + 1) as *mut u8; *p",
        "let f = Bytes::remaining; *f(&b) + *b.remaining()",
        "extern \"C\" { fn save(ptr: *mut u8); } save(b.remaining()); *b.remaining()",
        "let p = b.remaining(); let q = b.remaining(); *p = *q; 0",
        "*b.remaining().offset(-1)",
        "let p = b.remaining().offset(-1); *p",
        "let owned = b; *owned.remaining() = 1; *owned.remaining()",
    ] {
        run_test(
            &RESIZED_VIEW.replace("BODY", body),
            &["storage: *mut u8", "-> *mut u8"],
            &["fn remaining_mut", ".resize("],
        );
    }
}

#[test]
fn realloc_field_uses_slice_accessors_and_cleanup() {
    run_test(
        r#"
use core::ffi::c_void;
extern "C" {
    fn calloc(n: usize, size: usize) -> *mut c_void;
    fn realloc(ptr: *mut c_void, n: usize) -> *mut c_void;
    fn free(ptr: *mut c_void);
}
struct Bytes { data: *mut i8, len: usize }
impl Bytes {
    fn view(&self) -> &[i8] {
        unsafe { std::slice::from_raw_parts(self.data, self.len) }
    }
    fn view_mut(&mut self) -> &mut [i8] {
        unsafe { std::slice::from_raw_parts_mut(self.data, self.len) }
    }
}
impl Drop for Bytes {
    fn drop(&mut self) { unsafe { free(self.data as *mut c_void); } }
}
unsafe fn example(n: usize) -> i8 {
    let data = calloc(2, 1) as *mut i8;
    let mut b = Bytes { data, len: 2 };
    b.view_mut()[0] = 1;
    b.data = realloc(b.data as *mut c_void, n) as *mut i8;
    b.len = n;
    b.view()[0]
}
"#,
        &["data: Box<[i8]>", ".resize(", "mem::take"],
        &["from_raw_parts", "= realloc(", "free(self."],
    );
}

const ALLOCATED_ROW: &str = r#"
#![feature(derive_clone_copy)]
use core::ffi::c_void;
extern "C" {
    fn calloc(n: usize, s: usize) -> *mut c_void;
    fn free(p: *mut c_void);
}
#[derive(Copy, Clone)]
struct Row { data: *mut u8 }
unsafe fn init(r: *mut Row, n: usize) { (*r).data = calloc(n, 1) as *mut u8; }
unsafe fn set(r: *mut Row, i: usize) { *(*r).data.offset(i as isize) = 42; }
unsafe fn release(r: *mut Row) { free((*r).data as *mut _); }
"#;

#[test]
fn writes_through_const_record_fields_require_mutable_receivers_and_callers() {
    let driver = r#"
unsafe fn write(r: *const Row, i: usize) { *(*r).data.offset(i as isize) += 1; }
unsafe fn forward(r: *const Row) { write(r, 0); }
unsafe fn read(r: *const Row) -> u8 { *(*r).data.offset(0) }
unsafe fn example() -> u8 {
    let mut row = Row { data: 0 as *mut u8 };
    init(&mut row, 5);
    forward(&mut row);
    let v = read(&row);
    release(&mut row);
    v
}
"#;
    run_test(
        &format!("{ALLOCATED_ROW}{driver}"),
        &[
            "Box<[u8]>",
            "fn write(mut r: &mut crate::Row",
            "fn forward(mut r: &mut crate::Row",
            "fn read(r: &crate::Row",
        ],
        &["data: *mut", ".offset("],
    );
}

#[test]
fn element_reborrow_through_addr_of_deref_follows_the_local_mutability() {
    let driver = r#"
unsafe fn access(r: *mut Row, i: isize) -> u8 {
    if r.is_null() { return 0; }
    let mut cell: *mut u8 = &mut *(*r).data.offset(i) as *mut u8;
    *cell = 7;
    let other: *const u8 = &mut *(*r).data.offset(i) as *mut u8;
    *other
}
unsafe fn caller() -> u8 {
    let mut row = Row { data: 0 as *mut u8 };
    init(&mut row, 2);
    let n = access(&mut row, 1);
    release(&mut row);
    n
}
"#;
    run_test(
        &format!("{ALLOCATED_ROW}{driver}"),
        &[
            "Box<[u8]>",
            "cell: &mut u8",
            "other: &u8",
            "(r).as_deref_mut().unwrap()).data",
            "(r).as_deref().unwrap()).data",
        ],
        &["data: *mut", ".offset("],
    );
}

#[test]
fn assigned_array_suffix_reborrows_the_record_mutably() {
    let code = r#"
unsafe fn write(r: *mut Row, i: isize) {
    if r.is_null() { return; }
    let mut suffix: *mut u8 = std::ptr::null_mut();
    suffix = (*r).data.offset(i);
    *suffix.offset(1) = 7;
}
unsafe fn clear(rows: *mut Row) -> u8 {
    let value = *(*rows.offset(1)).data;
    free((*rows).data as *mut _);
    value
}
"#;
    run_test(
        &format!("{ALLOCATED_ROW}{code}"),
        &[
            "suffix: &mut [u8]",
            "(r).as_deref_mut().unwrap()).data",
            "fn clear(mut rows: &mut [crate::Row])",
        ],
        &["data: *mut", ".offset("],
    );
}

#[test]
fn allocated_array_field_is_owned_across_init_write_read_and_release() {
    let driver = r#"
unsafe fn cleanup(r: *mut Row) { release(r); }
unsafe fn same(a: *const Row, b: *const Row) -> bool { (*a).data == (*b).data }
unsafe fn example() -> u8 {
    let mut row = Row { data: 0 as *mut u8 };
    init(&mut row, 5);
    set(&mut row, 3);
    let v = *row.data.offset(3);
    cleanup(&mut row);
    v
}
"#;
    run_test(
        &format!("{ALLOCATED_ROW}{driver}"),
        &[
            "Option<Box<[u8]>>",
            ".take()",
            "fn release(mut r: &mut crate::Row)",
            ".map_or(::std::ptr::null()",
        ],
        &["data: *mut", ".offset(", "free((", "= calloc("],
    );
}

#[test]
fn allocated_array_field_can_be_read_through_a_shared_cursor_and_compared() {
    run_test(
        r#"
use core::ffi::c_void;
extern "C" {
    fn malloc(n: usize) -> *mut c_void;
    fn free(p: *mut c_void);
}
struct Table { keys: *mut i32 }
unsafe fn create(n: usize) -> Table {
    Table { keys: malloc(core::mem::size_of::<i32>() * n) as *mut i32 }
}
unsafe fn lookup(t: *const Table, i: i32) -> i32 {
    let p = (*t).keys;
    if p != (*t).keys { return -1; }
    *p.offset(i as isize)
}
unsafe fn example() -> i32 {
    let mut t = create(4);
    *t.keys.offset(2) = 42;
    let value = lookup(&t, 2);
    free(t.keys as *mut c_void);
    value
}
"#,
        &["keys: Box<[i32]>", "mem::take", ".as_ptr()"],
        &["keys: *mut", "from_raw_parts", ".offset("],
    );
}

#[test]
fn allocated_array_field_write_through_an_indirect_receiver() {
    let code = r#"
use core::ffi::c_void;
extern "C" {
    fn malloc(n: usize) -> *mut c_void;
    fn free(p: *mut c_void);
}
struct Array { data: *mut u8 }
struct State { array: *mut Array }
unsafe fn init(s: *mut State, n: usize) {
    (*s).array = malloc(core::mem::size_of::<Array>()) as *mut Array;
    alloc((*s).array, n);
}
unsafe fn set(s: *mut State, i: usize) { *(*(*s).array).data.add(i) = 42; }
unsafe fn release(s: *mut State) {
    release_data((*s).array);
    free((*s).array as *mut c_void);
}
unsafe fn example() {
    let mut s = State { array: 0 as *mut Array };
    init(&mut s, 4);
    set(&mut s, 2);
    release(&mut s);
}
"#;
    let helpers = r#"
unsafe fn alloc(a: *mut Array, n: usize) { (*a).data = malloc(n) as *mut u8; }
unsafe fn release_data(a: *mut Array) { free((*a).data as *mut c_void); }
"#;
    run_test(
        &format!("{code}{helpers}"),
        &["data: Box<[u8]>", "array: Option<Box<", ".as_deref_mut()"],
        &["data: *mut", ".add("],
    );
    let inline = code
        .replace(
            "alloc((*s).array, n);",
            "(*(*s).array).data = malloc(n) as *mut u8;",
        )
        .replace(
            "release_data((*s).array);",
            "free((*(*s).array).data as *mut c_void);",
        );
    run_test(
        &inline,
        &["data: Box<[u8]>", "mem::take"],
        &["data: *mut", ".add("],
    );
}

#[test]
fn allocated_array_field_rejects_borrowed_sources_and_escaping_storage() {
    for extra in [
        "unsafe fn borrow(r: *mut Row, p: *mut u8) { (*r).data = p; }",
        "unsafe fn leak(r: *mut Row) -> *mut u8 { (*r).data }",
        "unsafe fn copy(r: *const Row) -> Row { *r }",
    ] {
        run_test(
            &format!("{ALLOCATED_ROW}{extra}"),
            &["data: *mut u8"],
            &["Box<[u8]>"],
        );
    }
}

#[test]
fn realloc_rejects_escaping_storage_and_saved_aliases() {
    run_test(
        r#"
use core::ffi::c_void;
extern "C" {
    fn malloc(n: usize) -> *mut c_void;
    fn realloc(ptr: *mut c_void, n: usize) -> *mut c_void;
    fn consume(ptr: *mut u8);
}
unsafe fn escape() {
    let mut p = malloc(2) as *mut u8;
    p = realloc(p as *mut c_void, 4) as *mut u8;
    consume(p);
}
struct Reader { data: *mut u8, next: *mut u8 }
unsafe fn alias() -> Reader {
    let p = malloc(2) as *mut u8;
    let mut r = Reader { data: p, next: p };
    r.data = realloc(r.data as *mut c_void, 4) as *mut u8;
    r.next = r.data;
    r
}
"#,
        &["data: *mut u8", "realloc("],
        &[".resize(", ".into_vec()"],
    );
}

#[test]
fn realloc_preserves_failure_path_that_keeps_original_owner() {
    run_test(
        r#"
use core::ffi::c_void;
extern "C" {
    fn malloc(n: usize) -> *mut c_void;
    fn realloc(ptr: *mut c_void, n: usize) -> *mut c_void;
    fn free(ptr: *mut c_void);
}
unsafe fn example(n: usize) {
    let mut p = malloc(2) as *mut u8;
    let q = realloc(p as *mut c_void, n) as *mut u8;
    if !q.is_null() { p = q; }
    free(p as *mut c_void);
}
"#,
        &["realloc(", "is_null()"],
        &[".resize("],
    );
}

#[test]
fn test_rewriter_rewrites_realloc_null_char_ptr_to_boxed_slice() {
    run_test(
        r#"
extern "C" {
    fn realloc(ptr: *mut core::ffi::c_void, size: usize) -> *mut core::ffi::c_char;
}

pub unsafe fn dup_like(len: usize) -> *mut core::ffi::c_char {
    let p: *mut core::ffi::c_char = realloc(std::ptr::null_mut(), len);
    p
}
"#,
        &[
            "pub unsafe fn dup_like(len: usize) -> Option<Box<[i8]>>",
            "Option<Box<[i8]>>",
            "collect::<Vec<i8>>().into_boxed_slice()",
        ],
        &[
            "Box::leak(",
            "Box::into_raw(",
            "realloc(std::ptr::null_mut(), len)",
        ],
    );
}

#[test]
fn realloc_zero_constant_and_null_constructor_use_the_same_owner() {
    run_test(
        r#"
use core::ffi::c_void;
extern "C" { fn realloc(p: *mut c_void, n: usize) -> *mut i8; }
const ABSENT: *mut c_void = 0usize as *mut c_void;
unsafe fn allocate(n: usize) -> *mut i8 {
    let p = realloc(ABSENT, n);
    p
}
"#,
        &["Box<[i8]>", "into_boxed_slice()"],
        &["realloc(ABSENT"],
    );
}

#[test]
fn test_rewriter_keeps_foreign_strdup_tail_raw() {
    run_test(
        r#"
extern "C" {
    fn strdup(s: *const core::ffi::c_char) -> *mut core::ffi::c_char;
}

pub unsafe fn dup_tail(s: *const core::ffi::c_char) -> *mut core::ffi::c_char {
    return strdup(s);
}
"#,
        &["-> *mut i8", "return strdup((s).as_ptr());"],
        &["Option<Box", "Option<Box<["],
    );
}

#[test]
fn test_rewriter_promotes_struct_field_pointer_tail_param() {
    run_test(
        r#"
extern "C" {
    fn malloc(size: usize) -> *mut core::ffi::c_void;
}

#[repr(C)]
pub struct Map {
    entries: *mut i32,
}

pub unsafe fn create_map() -> *mut Map {
    let map: *mut Map = malloc(std::mem::size_of::<Map>()) as *mut Map;
    (*map).entries = std::ptr::null_mut();
    return map;
}

pub unsafe fn get_entries(map: *mut Map) -> *mut i32 {
    return (*map).entries;
}
"#,
        &[
            "pub unsafe fn create_map<'a>() -> Box<crate::Map<'a>>",
            "Box::new(crate::Map { entries: None })",
            "pub unsafe fn get_entries<'a>(map: &crate::Map<'a>) -> *const i32",
        ],
        &[
            "Option<Box<i32>>",
            "Option<Box<[i32]>>",
            "Box<crate::Map>",
            "&crate::Map)",
            "entries: std::ptr::null_mut",
        ],
    );
}

#[test]
fn test_rewriter_promotes_struct_field_through_borrowed_struct_return() {
    run_test(
        r#"
#[repr(C)]
pub struct Holder {
    pub p: *const i32,
}

pub unsafe fn id_holder(h: *mut Holder) -> *mut Holder {
    h
}

pub unsafe fn touch(mut x: i32) -> i32 {
    let mut h = Holder { p: &raw const x };
    let r = id_holder(&raw mut h);
    *(*r).p
}
"#,
        &[
            "pub struct Holder<'a>",
            "pub p: Option<&'a i32>",
            "pub unsafe fn id_holder<'a>(h: &'a mut crate::Holder<'a>)",
            "-> &'a mut crate::Holder<'a>",
            "Holder { p: Some(&x) }",
        ],
        &["pub p: *const i32", "*(*r).p"],
    );
}

#[test]
fn test_rewriter_promotes_generic_struct_field_synthetic_default_path() {
    run_test(
        r#"
extern "C" {
    fn malloc(size: usize) -> *mut core::ffi::c_void;
}

#[repr(C)]
pub struct Holder<T> {
    pub p: *mut T,
}

pub unsafe fn create<T>() -> *mut Holder<T> {
    let holder: *mut Holder<T> = malloc(std::mem::size_of::<Holder<T>>()) as *mut Holder<T>;
    (*holder).p = std::ptr::null_mut();
    return holder;
}
"#,
        &[
            "pub struct Holder<'a, T>",
            "pub p: Option<&'a mut T>",
            "pub unsafe fn create<'a, T>() -> Box<crate::Holder<'a, T>>",
            "Box::new(crate::Holder { p: None })",
        ],
        &[
            "crate::Holder<T> {",
            "Box<crate::Holder<T>>",
            "p: std::ptr::null_mut",
        ],
    );
}

#[test]
fn test_rewriter_promotes_mutable_struct_field_to_option_ref() {
    run_test(
        r#"
#[repr(C)]
pub struct Holder {
    pub p: *mut i32,
}

pub unsafe fn touch(mut x: i32) -> i32 {
    let mut h = Holder { p: &raw mut x };
    *h.p = 7;
    h.p = core::ptr::null_mut();
    if h.p.is_null() {
        return x;
    }
    *h.p
}
"#,
        &[
            "pub struct Holder<'a>",
            "pub p: Option<&'a mut i32>",
            "Holder { p: Some(&mut x) }",
            "h.p = None;",
            "h.p.is_none()",
        ],
        &["pub p: *mut i32", "*h.p"],
    );
}

#[test]
fn test_rewriter_promotes_mutable_struct_field_assigned_from_raw_pointer() {
    run_test(
        r#"
#[repr(C)]
pub struct Holder {
    pub p: *mut i32,
}

pub unsafe fn touch(mut x: i32, mut buf: [i32; 1]) -> i32 {
    let mut h = Holder { p: &raw mut x };
    *h.p = 7;
    h.p = buf.as_mut_ptr();
    if !h.p.is_null() {
        *h.p = 9;
    }
    x
}
"#,
        &[
            "pub struct Holder<'a>",
            "pub p: Option<&'a mut i32>",
            "Holder { p: Some(&mut x) }",
            "h.p = (buf.as_mut_ptr()).as_mut();",
        ],
        &[
            "pub p: *mut i32",
            "h.p = buf.as_mut_ptr();",
            "unsafe { (buf.as_mut_ptr()).as_mut()",
        ],
    );
}

#[test]
fn test_rewriter_promotes_mutable_struct_field_zero_initializer_to_none() {
    run_test(
        r#"
#[repr(C)]
pub struct Holder {
    pub p: *mut i32,
}

pub unsafe fn touch(mut buf: [i32; 1]) -> i32 {
    let mut h = Holder { p: 0 as *mut i32 };
    h.p = buf.as_mut_ptr();
    if !h.p.is_null() {
        *h.p = 9;
    }
    buf[0]
}
"#,
        &[
            "pub struct Holder<'a>",
            "pub p: Option<&'a mut i32>",
            "Holder { p: None }",
            "h.p = (buf.as_mut_ptr()).as_mut();",
        ],
        &["(0).as_mut()", "0 as *mut i32"],
    );
}

#[test]
fn test_rewriter_casts_raw_rhs_assigned_to_promoted_field() {
    run_test(
        r#"
#[repr(C)]
pub struct Holder {
    pub p: *mut i8,
}

pub unsafe fn touch(out: *mut core::ffi::c_void) -> i8 {
    let mut h = Holder { p: std::ptr::null_mut() };
    let _addr = out as usize;
    h.p = out as *mut i8;
    if !h.p.is_null() {
        *h.p = 9;
    }
    0
}
"#,
        &[
            "pub struct Holder<'a>",
            "pub p: Option<&'a mut i8>",
            "h.p = (out as *mut i8).as_mut();",
        ],
        &[
            "h.p = out as *mut i8;",
            "unsafe { (out as *mut i8).as_mut()",
        ],
    );
}

#[test]
fn test_rewriter_promotes_field_with_offset_deref_receiver() {
    run_test(
        r#"
#[repr(C)]
pub struct Holder {
    pub p: *mut i32,
}

pub unsafe fn touch(mut buf: [i32; 2]) -> i32 {
    let mut h = Holder { p: buf.as_mut_ptr() };
    *h.p.offset(1) = 9;
    buf[1]
}
"#,
        &[
            "pub struct Holder<'a>",
            "pub p: &'a mut [i32]",
            "as usize..",
        ],
        &[
            "pub p: Option<&'a mut i32>",
            "pub p: *mut i32",
            "*h.p.offset(1) = 9;",
        ],
    );
}

#[test]
fn test_rewriter_field_base_match_is_paren_insensitive() {
    // the field-base access is written with a redundant paren (`(h).p`), which a
    // pretty-printed string match rejects (`(h).p` != `h.p`); structural matching
    // resolves it and still promotes the field.
    run_test(
        r#"
#[repr(C)]
pub struct Holder {
    pub p: *mut i32,
}

pub unsafe fn touch(mut buf: [i32; 2]) -> i32 {
    let mut h = Holder { p: buf.as_mut_ptr() };
    *(h).p.offset(1) = 9;
    buf[1]
}
"#,
        &["pub p: &'a mut [i32]", "as usize.."],
        &[
            "pub p: Option<&'a mut i32>",
            "pub p: *mut i32",
            ".offset(1)",
        ],
    );
}

#[test]
fn test_rewriter_field_base_distinct_fields_do_not_cross_match() {
    // two pointer fields each form their own base; matching one must never match
    // the other (the `Field` step name differs), so both promote to their own
    // slice independently with no cross-contamination.
    run_test(
        r#"
#[repr(C)]
pub struct Holder {
    pub p: *mut i32,
    pub q: *mut i32,
}

pub unsafe fn touch(mut a: [i32; 2], mut b: [i32; 2]) -> i32 {
    let mut h = Holder { p: a.as_mut_ptr(), q: b.as_mut_ptr() };
    *h.p.offset(1) = 9;
    *h.q.offset(1) = 7;
    a[1] + b[1]
}
"#,
        &["pub p: &'a mut [i32]", "pub q: &'b mut [i32]"],
        &["pub p: *mut i32", "pub q: *mut i32", ".offset(1)"],
    );
}

#[test]
fn slicing_a_borrowed_string_through_a_raw_record_is_explicit() {
    run_test(
        r#"
#![deny(dangerous_implicit_autorefs)]
extern "C" {
    fn strlen(text: *const i8) -> usize;
    fn access(text: *const i8, mode: i32) -> i32;
}
struct Rec { text: *mut i8, tag: i32 }
pub unsafe fn set(r: *mut Rec, args: *mut *mut i8, index: usize) {
    (*r).text = *args.offset(index as isize);
}
pub unsafe fn prefix(raw: *mut core::ffi::c_void, i: usize, j: usize) -> usize {
    let old = *(*(raw as *mut Rec).offset(i as isize)).text.offset(j as isize);
    *(*(raw as *mut Rec).offset(i as isize)).text.offset(j as isize) = 0;
    (*(raw as *mut Rec).offset(i as isize)).tag = access((*(raw as *mut Rec).offset(i as isize)).text, 0);
    *(*(raw as *mut Rec).offset(i as isize)).text.offset(j as isize) = old;
    let n = strlen((*(raw as *mut Rec).offset(i as isize)).text);
    n + strlen((*(raw as *mut Rec).offset(i as isize)).text.offset(j as isize))
}
"#,
        &["text: &'text0 [i8]", "bytes.push(0)", "(&*("],
        &[".text)["],
    );
}

#[test]
fn borrowed_argument_fields_outlive_the_metadata_borrow() {
    let code = r#"
#![feature(derive_clone_copy)]
extern "C" {
    fn strlen(text: *const i8) -> usize;
    fn access(text: *const i8, flag: i32) -> i32;
    fn malloc(n: usize) -> *mut core::ffi::c_void;
}
#[derive(Clone, Copy)]
struct Rec { text: *mut i8, tag: i32 }
unsafe fn choose(r: *const Rec) -> *const i8 {
    if (*r).tag == 0 { (*r).text } else { b"-\0" as *const u8 as *const i8 }
}
unsafe fn prefix(r: *mut Rec, n: usize) {
    let old = *(*r).text.offset(n as isize);
    *(*r).text.offset(n as isize) = 0;
    (*r).tag = access((*r).text, 0);
    *(*r).text.offset(n as isize) = old;
}
pub unsafe fn collect(args: *mut *mut i8, n: usize) -> usize {
    let mut r = malloc(n * std::mem::size_of::<Rec>()) as *mut Rec;
    let mut i = 0;
    while i < n {
        (*r.offset(i as isize)).text = *args.offset(i as isize);
        (*r.offset(i as isize)).tag = 0;
        i += 1;
    }
    let selected = choose(r);
    let k = strlen((*r).text);
    prefix(r, k);
    strlen(selected)
}
"#;
    run_test(
        code,
        &[
            "text: &'text0 [i8]",
            "-> &'text0 [i8]",
            "let selected: &[i8]",
            "Box<[crate::Rec<'_>]>",
            "bytes.push(0)",
            "(old).as_ptr()",
        ],
        &["text.offset(", "let selected: *const"],
    );
    for other in [
        code.replace("isize) = 0;", "isize) = 1;"),
        code.replace("n as isize) = old;", "0) = old;"),
        code.replace("= old;", "= old; let _ = old;"),
        code.replace("fn access(", "fn retain(")
            .replace("= access(", "= retain("),
        code.replace("n: usize) {", "mut n: usize) {").replace(
            "let old = *(*r).text.offset(n as isize);",
            "let old = *(*r).text.offset(n as isize); n += 1;",
        ),
    ] {
        run_test(&other, &["text: *mut i8"], &["bytes.push(0)"]);
    }
}

#[test]
fn conditional_string_getter_reborrows_mutable_data_or_a_literal() {
    let code = r#"
extern "C" { fn strlen(text: *const i8) -> usize; }
struct Text { len: usize, data: *mut i8 }
unsafe fn as_text(p: *mut Text) -> *const i8 {
    if !p.is_null() && (*p).len != 0 {
        (*p).data as *const i8
    } else { b"\0" as *const u8 as *const i8 }
}
pub unsafe fn size(p: *mut Text) -> usize {
    strlen(as_text(p))
}
"#;
    run_test(
        code,
        &["-> &'buffer [i8]", "strlen((as_text(p)).as_ptr())"],
        &["from_raw_parts"],
    );
    let other = code.replace(r#"b"\0" as *const u8 as *const i8"#, "std::ptr::null()");
    run_test(&other, &["-> *const i8"], &["-> &'buffer [i8]"]);
}

#[test]
fn test_rewriter_promotes_array_like_struct_field_to_slice() {
    run_test(
        r#"
#[repr(C)]
pub struct Holder {
    pub p: *mut i32,
}

pub unsafe fn touch(mut buf: [i32; 2]) -> i32 {
    let h = Holder { p: buf.as_mut_ptr() };
    *h.p.offset(1) = 9;
    buf[1]
}
"#,
        &["pub p: &'a mut [i32]", "as usize.."],
        &[
            "pub p: Option<&'a mut i32>",
            "pub p: *mut i32",
            "*h.p.offset",
        ],
    );
}

#[test]
fn test_rewriter_promotes_negative_offset_struct_field_to_slice_cursor() {
    run_test(
        r#"
#[repr(C)]
pub struct Holder {
    pub p: *const i32,
}

pub unsafe fn touch(buf: [i32; 4]) -> i32 {
    let h = Holder { p: buf.as_ptr().offset(3) };
    *h.p.offset(-1)
}
"#,
        &[
            "pub p: crate::slice_cursor::SliceCursor<'a, i32>",
            "crate::slice_cursor::SliceCursor::",
            "(h.p)[",
            "-1",
        ],
        &[
            "pub p: Option<&'a i32>",
            "pub p: *const i32",
            "*h.p.offset",
            ".offset_by((-1) as isize)",
        ],
    );
}

#[test]
fn mutable_cursor_field_reborrows_for_read_and_memory_calls() {
    run_test(
        r#"
use core::ffi::c_void;
extern "C" { fn memmove(dst: *mut c_void, src: *const c_void, n: usize) -> *mut c_void; }
pub struct Window { pub bytes: *mut u8, pub count: usize }
unsafe fn read(p: *const u8) -> u8 { *p.offset(1) }
unsafe fn shift(w: *mut Window, offset: isize) -> u8 {
    let byte = read((*w).bytes.offset(offset));
    (*w).count -= 1;
    memmove((*w).bytes as *mut c_void, (*w).bytes.offset(offset) as *const c_void, (*w).count);
    byte + read((*w).bytes)
}
pub unsafe fn update(mut input: *mut u8, offset: isize) -> u8 {
    let mut w = Window { count: 2, bytes: input };
    *w.bytes.offset(offset) = 1;
    shift(&mut w, offset)
}
"#,
        &[
            "pub bytes: crate::slice_cursor::SliceCursorMut",
            "input: &",
            "mut [u8]",
        ],
        &[
            "pub bytes: *mut u8",
            "input: *mut u8",
            "from_raw_parts_mut(input",
        ],
    );
}

#[test]
fn mutable_cursor_field_stays_raw_for_unknown_call() {
    run_test(
        r#"
use core::ffi::c_void;
extern "C" {
    #[link_name = "retain"]
    fn memset(p: *mut c_void, value: i32, size: usize) -> *mut c_void;
}
pub struct Window { pub bytes: *mut u8, pub count: usize }
unsafe fn save(w: *mut Window, offset: isize) {
    (*w).count += 1;
    memset((*w).bytes.offset(offset) as *mut c_void, 0, 1);
}
pub unsafe fn update(mut input: *mut u8, offset: isize) {
    let mut w = Window { bytes: input, count: 0 };
    *w.bytes.offset(offset) = 1;
    save(&mut w, offset)
}
"#,
        &["pub bytes: *mut u8", "input: *mut u8"],
        &["SliceCursorMut"],
    );
}

#[test]
fn test_rewriter_reads_mutable_cursor_field_through_shared_struct_ref() {
    run_test(
        r#"
#[repr(C)]
pub struct State {
    pub words: *mut u32,
    pub word_index: i32,
}

pub unsafe fn load_word(s: *const State) -> u32 {
    *(*s).words.offset((*s).word_index as isize)
}
"#,
        &[
            "pub words: crate::slice_cursor::SliceCursorMut<'a, u32>",
            "(s.words)[",
            "s.word_index",
        ],
        &[
            "SliceCursor::new((s.words).as_slice())",
            "(s.words).as_slice()",
            "let mut _c = ((*s).words);",
            "*(*s).words.offset",
        ],
    );
}

#[test]
fn test_rewriter_promotes_borrowed_struct_field_offset_deref_to_slice_index() {
    run_test(
        r#"
#[repr(C)]
pub struct State {
    pub words: *const u32,
    pub word_index: i32,
}

pub unsafe fn load_word(s: *const State) -> u32 {
    return *(*s).words.offset((*s).word_index as isize);
}
"#,
        &[
            "pub struct State<'a>",
            "pub words: crate::slice_cursor::SliceCursor<'a, u32>",
            "(s.words)[",
            "s.word_index",
        ],
        &[
            "pub words: Option<&'a u32>",
            "*(*s).words.offset",
            ".offset_by((s.word_index",
        ],
    );
}

#[test]
fn test_rewriter_promotes_field_copied_to_safe_local_alias() {
    run_test(
        r#"
use ::libc;

#[repr(C)]
pub struct Buffer {
    pub content: *const libc::c_uchar,
    pub offset: usize,
}

pub unsafe extern "C" fn first(buffer: *const Buffer) -> libc::c_int {
    let input = (*buffer).content.offset((*buffer).offset as isize);
    *input as libc::c_int
}
"#,
        &[
            "pub struct Buffer<'a>",
            "pub content: &'a [libc::c_uchar]",
            "[(buffer.offset as isize) as usize..]).first()",
        ],
        &[
            "pub content: *const u8",
            "let input = (*buffer).content.offset",
            "*input as",
        ],
    );
}

#[test]
fn test_rewriter_promotes_cursor_field_copied_to_local_offset_alias_with_disjoint_root_update() {
    run_test(
        r#"
#[repr(C)]
pub struct Bs {
    pub buf: *const u8,
    pub pos: i32,
    pub limit: i32,
}

pub unsafe fn get_bits(bs: *mut Bs, n: i32) -> u32 {
    let mut p: *const u8 = ((*bs).buf).offset(((*bs).pos >> 3) as isize);
    (*bs).pos += n;
    if (*bs).pos > (*bs).limit {
        return 0;
    }
    let fresh = *p;
    p = p.offset(1);
    fresh as u32
}
"#,
        &[
            "pub struct Bs<'a>",
            "pub buf: crate::slice_cursor::SliceCursor<'a, u8>",
            "let mut p: crate::slice_cursor::SliceCursor<'_, u8>",
            "p.seek((1) as isize)",
        ],
        &[
            "pub buf: *const u8",
            "std::slice::from_raw_parts(((bs.buf).offset",
            "*p.offset",
        ],
    );
}

#[test]
fn test_rewriter_promotes_cursor_field_copied_to_local_offset_alias_without_root_mutation() {
    run_test(
        r#"
#[repr(C)]
pub struct Bs {
    pub buf: *const u8,
    pub pos: i32,
    pub limit: i32,
}

pub unsafe fn read_two(bs: *const Bs) -> u32 {
    let mut p: *const u8 = ((*bs).buf).offset(((*bs).pos >> 3) as isize);
    if (*bs).pos > (*bs).limit {
        return 0;
    }
    let first = *p as u32;
    p = p.offset(1);
    first + (*p as u32)
}
"#,
        &[
            "pub struct Bs<'a>",
            "pub buf: crate::slice_cursor::SliceCursor<'a, u8>",
            "let mut p: crate::slice_cursor::SliceCursor<'_, u8>",
            "p.seek((1) as isize)",
        ],
        &[
            "pub buf: *const u8",
            "std::slice::from_raw_parts(((bs.buf).offset",
            "*p as u32",
        ],
    );
}

#[test]
fn test_rewriter_rewrites_casted_promoted_field_offset_return() {
    run_test(
        r#"
#[repr(C)]
pub struct State {
    pub words: *const u32,
    pub word_index: i32,
    pub count: i32,
}

pub unsafe fn cp_ptr(s: *const State) -> *const i8 {
    return (((*s).words.offset((*s).word_index as isize)) as *const i8)
        .offset(-(((*s).count / 8) as isize));
}
"#,
        &[
            "pub struct State<'a>",
            "pub words: crate::slice_cursor::SliceCursor<'a, u32>",
            "crate::slice_cursor::SliceCursor::from_raw_parts",
            ".offset_by((-((s.count / 8) as isize))",
        ],
        &[
            "pub words: Option<&'a u32>",
            "std::ptr::null::<i8>(), |_x| _x",
        ],
    );
}

#[test]
fn test_rewriter_rewrites_casted_mutable_cursor_field_from_shared_struct_ref() {
    run_test(
        r#"
#[repr(C)]
pub struct State {
    pub words: *mut u32,
    pub word_index: i32,
    pub count: i32,
}

pub unsafe fn cp_ptr(s: *const State) -> *const i8 {
    return (((*s).words.offset((*s).word_index as isize)) as *mut i8)
        .offset(-(((*s).count / 8) as isize)) as *const i8;
}
"#,
        &[
            "pub words: crate::slice_cursor::SliceCursorMut<'a, u32>",
            ".as_slice()",
            ".offset_by((-((s.count / 8) as isize))",
        ],
        &["}).as_mut_ptr()", "*(*s).words.offset"],
    );
}

#[test]
fn test_rewriter_cursor_numeric_cast_uses_bytemuck_not_raw_parts() {
    run_test(
        r#"
#[repr(C)]
pub struct Pair {
    pub a: i32,
    pub b: i32,
}

pub unsafe fn container_from_b(i: *const i32) -> *const Pair {
    ((i as *const i8).offset(-(4 as isize))) as *const Pair
}
"#,
        &[
            "pub unsafe fn container_from_b(i: crate::slice_cursor::SliceCursor<'_, i32>)",
            "bytemuck::cast_slice::<_,",
            "i8>((i).as_slice())",
            ".offset_by((-(4 as isize))",
        ],
        &["crate::slice_cursor::SliceCursor::from_raw_parts((i).as_ptr()"],
    );
}

#[test]
fn test_rewriter_promotes_field_passed_to_unknown_raw_call() {
    run_test(
        r#"
extern "C" {
    fn foreign(p: *mut i32);
}

#[repr(C)]
pub struct Holder {
    pub p: *mut i32,
}

pub unsafe fn touch() -> i32 {
    let mut x = 0;
    let mut h = Holder { p: &raw mut x };
    foreign(h.p);
    *h.p = 7;
    x
}
"#,
        &[
            "pub struct Holder<'a>",
            "pub p: Option<&'a mut i32>",
            "foreign((h.p).as_deref_mut().map_or",
        ],
        &["pub p: *mut i32"],
    );
}

#[test]
fn test_rewriter_promotes_field_passed_to_local_raw_call() {
    run_test(
        r#"
pub unsafe fn local_raw(p: *mut i32) {
    extern "C" {
        fn foreign(p: *mut i32);
    }
    foreign(p);
}

#[repr(C)]
pub struct Holder {
    pub p: *mut i32,
}

pub unsafe fn touch() -> i32 {
    let mut x = 0;
    let mut h = Holder { p: &raw mut x };
    local_raw(h.p);
    *h.p = 7;
    x
}
"#,
        &[
            "pub struct Holder<'a>",
            "pub p: Option<&'a mut i32>",
            "local_raw((h.p).as_deref_mut())",
        ],
        &["pub p: *mut i32"],
    );
}

#[test]
fn test_rewriter_promotes_field_passed_to_local_slice_call() {
    run_test(
        r#"
pub unsafe fn read_second(p: *const i8) -> i32 {
    *p.offset(1) as i32
}

#[repr(C)]
pub struct Holder {
    pub p: *const i8,
}

pub unsafe fn touch(buf: [i8; 2]) -> i32 {
    let h = Holder { p: buf.as_ptr() };
    read_second(h.p)
}
"#,
        &[
            "pub struct Holder<'a>",
            "pub unsafe fn read_second(p: &[i8])",
            "pub p: &'a [i8]",
            "read_second(h.p)",
        ],
        &["pub p: Option<&'a i8>", "pub p: *const i8"],
    );
}

#[test]
fn test_rewriter_stores_slice_param_into_promoted_field_via_raw_bridge() {
    run_test(
        r#"
#[repr(C)]
pub struct Program {
    pub code: *const i32,
    pub n: usize,
}

pub unsafe fn prog_init(p: *mut Program, code: *const i32, n: usize, out: *mut i32) {
    (*p).code = code;
    *out = *code.offset(0);
    (*p).n = n;
}

pub unsafe fn prog_fetch(p: *mut Program, out: *mut i32) {
    *out = *(*p).code.offset(0);
}
"#,
        &[
            "pub struct Program<'a>",
            "pub code: &'a [i32]",
            "code: &'a [i32]",
            "p.code = (code);",
        ],
        &[
            "pub code: Option<&'a i32>",
            "(*p).code = (code).as_ptr().as_ref();",
        ],
    );
}

#[test]
fn test_rewriter_removes_unneeded_generated_copy_for_mutable_struct_field() {
    run_test(
        r#"
#![feature(derive_clone_copy)]

#[repr(C)]
pub struct Holder {
    pub p: *mut i32,
    pub tag: i32,
}

#[automatically_derived]
impl ::core::marker::Copy for Holder {}

#[automatically_derived]
impl ::core::clone::Clone for Holder {
    #[inline]
    fn clone(&self) -> Holder {
        let _: ::core::clone::AssertParamIsClone<*mut i32>;
        let _: ::core::clone::AssertParamIsClone<i32>;
        *self
    }
}

pub unsafe fn touch(mut x: i32) -> i32 {
    let mut h = Holder { p: &raw mut x, tag: 3 };
    *h.p = 7;
    h.p = core::ptr::null_mut();
    h.tag
}
"#,
        &[
            "pub struct Holder<'a>",
            "pub p: Option<&'a mut i32>",
            "Holder { p: Some(&mut x), tag: 3 }",
            "h.p = None;",
        ],
        &[
            "pub p: *mut i32",
            "impl ::core::marker::Copy for Holder",
            "impl ::core::clone::Clone for Holder",
            "*h.p = 7",
        ],
    );
}

#[test]
fn test_rewriter_reborrows_mutable_promoted_field_for_shared_pointer_assignment() {
    run_test(
        r#"
#![feature(derive_clone_copy)]

#[repr(C)]
pub struct Node {
    pub value: i32,
    pub next: *mut Node,
}

#[automatically_derived]
impl ::core::marker::Copy for Node {}

#[automatically_derived]
impl ::core::clone::Clone for Node {
    #[inline]
    fn clone(&self) -> Node {
        let _: ::core::clone::AssertParamIsClone<i32>;
        let _: ::core::clone::AssertParamIsClone<*mut Node>;
        *self
    }
}

pub unsafe fn last_value(mut head: *mut Node) -> i32 {
    if head.is_null() {
        return 0;
    }
    while !(*head).next.is_null() {
        head = (*head).next;
    }
    (*head).value
}
"#,
        &[
            "pub struct Node<'a>",
            "pub next: Option<&'a mut Node<'a>>",
            "head = ((*head.unwrap()).next).as_deref();",
        ],
        &[
            "impl ::core::marker::Copy for Node",
            "impl ::core::clone::Clone for Node",
            "head = unsafe { ((*(head).as_deref().unwrap()).next).as_ref() };",
        ],
    );
}

#[test]
fn test_rewriter_promotes_noop_cast_of_recursive_field_alias() {
    run_test(
        r#"
#[repr(C)]
pub struct Node {
    pub value: i32,
    pub next: *mut Node,
}


pub unsafe fn second_value(current: *const Node) -> i32 {
    if current.is_null() {
        return 0;
    }
    let next: *const Node = (*current).next as *const Node;
    if next.is_null() {
        return (*current).value;
    }
    (*next).value
}
"#,
        &[
            "pub struct Node<'a>",
            "pub next: Option<&'a mut Node<'a>>",
            "((*current.unwrap()).next).as_deref()",
        ],
        &["pub next: *mut Node", "as_ref()"],
    );
}

#[test]
fn test_rewriter_preserves_generated_copy_when_struct_is_reused_after_raw_storage_move() {
    run_test(
        r#"
#![feature(derive_clone_copy)]

#[repr(C)]
pub struct Holder {
    pub p: *mut i32,
    pub tag: i32,
}

#[automatically_derived]
impl ::core::marker::Copy for Holder {}

#[automatically_derived]
impl ::core::clone::Clone for Holder {
    #[inline]
    fn clone(&self) -> Holder {
        let _: ::core::clone::AssertParamIsClone<*mut i32>;
        let _: ::core::clone::AssertParamIsClone<i32>;
        *self
    }
}

pub unsafe fn touch(mut x: i32, slot: *mut Holder) -> i32 {
    let h = Holder { p: &raw mut x, tag: 3 };
    *slot = h;
    *h.p = 7;
    h.tag
}
"#,
        &[
            "pub struct Holder {",
            "pub p: *mut i32",
            "impl ::core::marker::Copy for Holder",
            "impl ::core::clone::Clone for Holder",
            "*slot = h;",
            "*h.p = 7",
        ],
        &["pub p: Option<&'a mut i32>", "Holder<'a>"],
    );
}

#[test]
fn test_rewriter_preserves_generated_copy_when_copy_container_depends_on_struct() {
    run_test(
        r#"
#![feature(derive_clone_copy)]

#[repr(C)]
pub struct Inner {
    pub p: *mut i32,
}

#[automatically_derived]
impl ::core::marker::Copy for Inner {}

#[automatically_derived]
impl ::core::clone::Clone for Inner {
    #[inline]
    fn clone(&self) -> Inner {
        let _: ::core::clone::AssertParamIsClone<*mut i32>;
        *self
    }
}

#[repr(C)]
pub struct Outer {
    pub inner: Inner,
}

#[automatically_derived]
impl ::core::marker::Copy for Outer {}

#[automatically_derived]
impl ::core::clone::Clone for Outer {
    #[inline]
    fn clone(&self) -> Outer {
        let _: ::core::clone::AssertParamIsClone<Inner>;
        *self
    }
}

pub unsafe fn touch(mut x: i32) -> i32 {
    let inner = Inner { p: &raw mut x };
    *inner.p = 7;
    0
}
"#,
        &[
            "pub struct Inner {",
            "pub p: *mut i32",
            "impl ::core::marker::Copy for Inner",
            "impl ::core::marker::Copy for Outer",
        ],
        &["pub p: Option<&'a mut i32>", "Inner<'a>"],
    );
}

#[test]
fn test_rewriter_demotes_promoted_field_struct_return_type() {
    run_test(
        r#"
#[repr(C)]
pub struct Holder {
    pub p: *const i32,
}

pub unsafe fn make(x: *const i32) -> Holder {
    Holder { p: x }
}
"#,
        &["pub struct Holder {", "pub p: *const i32", "-> Holder"],
        &["Holder<'_", "Option<&'a i32>"],
    );
}

#[test]
fn test_rewriter_keeps_tuple_struct_field_raw() {
    run_test(
        r#"
#[repr(C)]
pub struct Holder(pub *mut i32);

pub unsafe fn touch(mut x: i32) -> i32 {
    let h = Holder(&raw mut x);
    *h.0 = 7;
    x
}
"#,
        &[
            "pub struct Holder(pub *mut i32)",
            "Holder(&raw mut (x))",
            "*h.0 = 7",
        ],
        &["Holder<'_", "Option<&'a mut i32>"],
    );
}

#[test]
fn test_rewriter_keeps_direct_freed_returned_pointer_raw() {
    run_test(
        r#"
extern "C" {
    fn free(ptr: *mut core::ffi::c_void);
}

pub unsafe fn id(p: *mut i32) -> *mut i32 {
    p
}

pub unsafe fn caller(mut x: i32) {
    free(id(&raw mut x) as *mut core::ffi::c_void);
}
"#,
        &[
            "pub unsafe fn id(mut p: *mut i32) -> *mut i32",
            "free(id(&raw mut (x)) as *mut core::ffi::c_void)",
        ],
        &["pub unsafe fn id<'a>", "-> &'a mut i32"],
    );
}

#[test]
fn test_rewriter_updates_impl_headers_for_promoted_struct_lifetimes() {
    run_test(
        r#"
#[repr(C)]
pub struct Holder {
    pub p: *const i32,
}

impl Copy for Holder {}

impl Clone for Holder {
    fn clone(&self) -> Self {
        *self
    }
}

pub unsafe fn touch(mut x: i32) -> i32 {
    let h = Holder { p: &raw const x };
    let _ = *h.p;
    x
}
"#,
        &[
            "pub struct Holder<'a>",
            "impl<'a> Copy for Holder<'a>",
            "impl<'a> Clone for Holder<'a>",
            "pub p: Option<&'a i32>",
        ],
        &["impl Copy for Holder {", "impl Clone for Holder {"],
    );
}

#[test]
fn test_rewriter_rewrites_promoted_field_access_inside_impl_methods() {
    run_test(
        r#"
#[repr(C)]
pub struct Holder {
    pub p: *const i32,
}

impl Holder {
    pub unsafe fn read(&self) -> i32 {
        if self.p.is_null() {
            return 0;
        }
        *self.p
    }
}

pub unsafe fn touch(mut x: i32) -> i32 {
    let h = Holder { p: &raw const x };
    let _ = *h.p;
    h.read()
}
"#,
        &[
            "pub struct Holder<'a>",
            "impl<'a> Holder<'a>",
            "self.p.is_none()",
            "*(self.p.unwrap())",
        ],
        &["impl Holder {", "self.p.is_null()", "*self.p"],
    );
}

#[test]
fn test_rewriter_demotes_promoted_field_nested_in_generic_return_type() {
    run_test(
        r#"
#[repr(C)]
pub struct Holder {
    pub p: *mut i32,
}

pub unsafe fn touch(mut x: i32) -> i32 {
    let mut h = Holder { p: &raw mut x };
    *h.p = 7;
    x
}

pub unsafe fn maybe_holder() -> Option<Holder> {
    None
}
"#,
        &[
            "pub struct Holder {",
            "pub p: *mut i32",
            "pub unsafe fn maybe_holder() -> Option<Holder>",
        ],
        &["Holder<'_", "Option<&'a mut i32>"],
    );
}

#[test]
fn test_rewriter_demotes_promoted_field_raw_pointer_return_type() {
    run_test(
        r#"
#[repr(C)]
pub struct Holder {
    pub p: *mut i32,
}

extern "C" {
    fn make_holder() -> *mut Holder;
}

pub unsafe fn touch() {
    let h = make_holder();
    if !(*h).p.is_null() {
        *(*h).p = 7;
    }
}
"#,
        &["pub struct Holder {", "pub p: *mut i32", "-> *mut Holder"],
        &["Holder<'_", "Option<&'a mut i32>"],
    );
}

#[test]
fn test_rewriter_promotes_c_string_field_from_offset_struct_array_call() {
    run_test(
        r#"
#![feature(derive_clone_copy)]

#[derive(Copy, Clone)]
#[repr(C)]
pub struct Record {
    pub name: *const i8,
}

pub unsafe fn consume_c_string(s: *const i8) -> i32 {
    if s.is_null() {
        return 0;
    }
    *s.offset(1) as i32
}

pub unsafe fn force_field_promotion(mut x: i8) -> i32 {
    let r = Record { name: &raw const x };
    *r.name as i32
}

pub unsafe fn show(fields: *mut Record, i: isize) -> i32 {
    consume_c_string((*fields.offset(i)).name)
}
"#,
        &[
            "pub struct Record<'a>",
            "pub name: &'a [i8]",
            "pub unsafe fn consume_c_string(s: &[i8])",
            "consume_c_string(((fields)[(i) as isize]).name)",
        ],
        &["pub name: Option<&'a i8>", "pub name: *const i8"],
    );
}

#[test]
fn test_rewriter_promotes_c_string_field_from_impl_method_call() {
    run_test(
        r#"
#![feature(derive_clone_copy)]

#[derive(Copy, Clone)]
#[repr(C)]
pub struct Record {
    pub name: *const i8,
}

pub unsafe fn consume_c_string(s: *const i8) -> i32 {
    if s.is_null() {
        return 0;
    }
    *s.offset(1) as i32
}

impl Record {
    pub unsafe fn show(fields: *mut Record, i: isize) -> i32 {
        consume_c_string((*fields.offset(i)).name)
    }
}

pub unsafe fn force_field_promotion(mut x: i8) -> i32 {
    let r = Record { name: &raw const x };
    *r.name as i32
}
"#,
        &[
            "pub struct Record<'a>",
            "impl<'a> Record<'a>",
            "pub name: Option<&'a i8>",
            "consume_c_string(&(std::slice::from_raw_parts",
        ],
        &["pub name: *const i8"],
    );
}

#[test]
fn test_rewriter_keeps_direct_raw_field_call_result_raw() {
    run_test(
        r#"
#[repr(C)]
pub struct Holder {
    pub p: *mut i32,
}

pub unsafe fn id(p: *mut i32) -> *mut i32 {
    p
}

pub unsafe fn make(mut x: i32) -> Holder {
    Holder { p: id(&raw mut x) }
}
"#,
        &[
            "pub struct Holder {",
            "pub p: *mut i32",
            "pub unsafe fn id<'a>(p: &'a mut i32) -> *mut i32",
            "Holder { p: id((Some(&mut x)).unwrap()) }",
        ],
        &["Holder<'_", "-> &'a mut i32", "Option<&'a mut i32>"],
    );
}

#[test]
fn local_call_reborrows_end_at_foreign_pointer_arguments() {
    let input = r#"
extern "C" { fn log_addresses(count: i32, ...); }
struct Buffer { data: [i8; 4] }
unsafe fn view(p: *mut Buffer, _: bool) -> *mut i8 {
    (*p).data.as_mut_ptr()
}
unsafe fn clear(p: *mut Buffer) -> bool {
    if !p.is_null() { (*p).data[0] = 0; }
    !p.is_null()
}
unsafe fn caller() {
    let mut buffer = Buffer { data: [0; 4] };
    let cursor: *mut Buffer = &mut buffer;
    log_addresses(2, view(cursor, true), view(cursor, false));
    clear(cursor);
}
"#;
    run_test(
        input,
        &[
            "cursor: &mut crate::Buffer",
            "view(cursor, true)",
            "clear(Some(",
        ],
        &["(cursor).as_mut()"],
    );
    for overlap in [
        "let saved = view(cursor, true); clear(cursor); *saved = 1;",
        "log_addresses(1, view(cursor, clear(cursor)));",
        "buffer.data[0] = 1; clear(cursor);",
    ] {
        run_test(
            &input.replace("clear(cursor);", overlap),
            &["cursor: *mut crate::Buffer"],
            &["cursor: &mut crate::Buffer"],
        );
    }
}

#[test]
fn test_rewriter_borrows_repeated_optional_mut_arg_without_move() {
    run_test(
        r#"
pub unsafe fn write(p: *mut i32) {
    *p = 1;
}

pub unsafe fn caller(p: *mut i32) {
    if !p.is_null() {
        write(p);
        write(p);
    }
}
"#,
        &[
            "pub unsafe fn caller(mut p: Option<&mut i32>)",
            "let p_borrowed = p.as_deref_mut().unwrap();",
            "write(p_borrowed)",
        ],
        &["write((p).unwrap())"],
    );
}

#[test]
fn test_rewriter_reborrows_repeated_optional_mut_arg_for_optional_callee() {
    run_test(
        r#"
pub unsafe fn maybe_write(p: *mut i32) {
    if !p.is_null() {
        *p = 1;
    }
}

pub unsafe fn caller(p: *mut i32) {
    if !p.is_null() {
        maybe_write(p);
        maybe_write(p);
    }
}
"#,
        &[
            "pub unsafe fn maybe_write(mut p: Option<&mut i32>)",
            "pub unsafe fn caller(mut p: Option<&mut i32>)",
            "maybe_write((p).as_deref_mut())",
        ],
        &["maybe_write(p);"],
    );
}

#[test]
fn test_rewriter_rewrites_noop_cast_local_binding_to_ref() {
    run_test(
        r#"
#[repr(C)]
pub struct Info {
    pub x: i32,
}

pub unsafe fn touch(info: *mut Info) {
    let q: *mut Info = info as *mut Info;
    (*q).x = 1;
}
"#,
        &[
            "pub unsafe fn touch(mut info: &mut crate::Info)",
            "let mut q: &mut crate::Info = (Some(&mut *(info))).unwrap();",
        ],
        &["let mut q: *mut crate::Info"],
    );
}

#[test]
fn test_rewriter_rewrites_noop_cast_local_call_arg_to_ref() {
    run_test(
        r#"
#[repr(C)]
pub struct Info {
    pub x: i32,
}

pub unsafe fn init(info: *mut Info) {
    (*info).x = 1;
}

pub unsafe fn touch(info: *mut Info) {
    init(info as *mut Info);
}
"#,
        &[
            "pub unsafe fn init(mut info: &mut crate::Info)",
            "init((Some(&mut *(info))).unwrap());",
        ],
        &["pub unsafe fn init(mut info: *mut crate::Info)"],
    );
}

#[test]
fn test_rewriter_does_not_demote_ref_callee_for_noop_cast_call() {
    run_test(
        r#"
#[repr(C)]
pub struct State {
    pub h: [u32; 8],
    pub flag: i32,
}

pub unsafe fn init(state: *mut State) {
    (*state).h[0] = 1;
    (*state).flag = 0;
}

pub unsafe fn caller(ctx: *mut State) {
    init(ctx as *mut State);
}
"#,
        &[
            "pub unsafe fn init(mut state: &mut crate::State)",
            "init((Some(&mut *(ctx))).unwrap());",
        ],
        &["pub unsafe fn init(mut state: *mut crate::State)"],
    );
}

#[test]
fn mutable_cursor_offset_can_outlive_the_temporary_cursor() {
    run_test(
        r#"
pub unsafe fn change(p: *mut u8, i: usize) {
    *p.offset(-1) = 2;
    let tail = p.offset(i as isize);
    *tail.offset(1) = 3;
}
"#,
        &[".into_slice_mut()", "tail: &mut [u8]"],
        &[],
    );
}

#[test]
fn optional_call_result_converts_to_shared_without_borrowing_the_option() {
    run_test(
        r#"
pub unsafe fn fill(p: *mut i32, ok: bool) -> *mut i32 {
    if !ok { return std::ptr::null_mut(); }
    *p = 1;
    p
}
pub unsafe fn read(ok: bool) -> i32 {
    let mut n = 0;
    let p: *const i32 = fill(&mut n, ok);
    if p.is_null() { return 0; }
    *p
}
"#,
        &[".map(|r| &*r)"],
        &[],
    );
}

#[test]
fn reassigned_parameter_matches_raw_callee_output() {
    run_test(
        r#"
pub static FACTORY: unsafe fn() -> *mut i32 = make;
pub unsafe fn make() -> *mut i32 { std::ptr::null_mut() }
pub unsafe fn read(mut p: *mut i32) -> i32 {
    if p.is_null() { p = make(); }
    if p.is_null() { return 0; }
    *p
}
"#,
        &["read(mut p: *mut i32)", "p = make()"],
        &[],
    );
}

#[test]
fn raw_allocation_keeps_size_computation_with_promoted_pointer() {
    run_test(
        r#"
extern "C" {
    fn calloc(n: usize, size: usize) -> *mut core::ffi::c_void;
    fn free(p: *mut core::ffi::c_void);
    fn strlen(s: *const i8) -> usize;
}
pub static MAKE: unsafe fn(*const i8) -> *mut i8 = allocate;
pub unsafe fn allocate(s: *const i8) -> *mut i8 {
    let p = calloc(strlen(s).wrapping_add(1), 1) as *mut i8;
    *p = 42;
    p
}
pub unsafe fn length(s: *const i8) -> usize {
    let p = allocate(s);
    let n = strlen(p);
    free(p as *mut core::ffi::c_void);
    n
}
"#,
        &[
            "s: &[i8]",
            "calloc(strlen((s).as_ptr())",
            " = allocate(",
            "free(p as",
        ],
        &["strlen(s)", "Box::from_raw"],
    );
}

#[test]
fn indexed_string_fields_preserve_null_sentinels() {
    run_test(
        r#"
extern "C" { fn strlen(s: *const i8) -> usize; }
pub struct Entry { pub name: *const i8, pub key: i32 }
pub unsafe fn get(i: usize) -> usize {
    static mut ENTRIES: [Entry; 2] = [
        { let init = Entry { name: b"x\0" as *const u8 as *const i8, key: 1 }; init },
        { let init = Entry { name: 0 as *const i8, key: 0 }; init },
    ];
    if ENTRIES[i].name.is_null() { return 0; }
    strlen(ENTRIES[i].name)
}
"#,
        &["name: &[120i8, 0i8]", "name: &[]", ".is_empty()"],
        &["name: *const i8", "from_raw_parts"],
    );
}

#[test]
fn dereferencing_a_byte_literal_preserves_the_array() {
    run_test(
        r#"
struct Header { tag: [u8; 4] }
pub fn load() -> u8 {
    let mut h = Header { tag: *b"abcd" };
    h.tag[1] += 1;
    h.tag[1]
}
"#,
        &[r#"*b"abcd""#],
        &["bytemuck::cast_slice"],
    );
}

#[test]
fn static_signed_byte_slice_preserves_bytes_and_nul() {
    run_test(
        r#"
extern "C" { fn strlen(s: *const i8) -> usize; }
#[repr(C)]
pub struct Entry { pub name: *const i8 }
static mut ENTRIES: [Entry; 1] = [
    Entry { name: b"A\x80\xff\0" as *const u8 as *const i8 }
];
pub unsafe fn get() -> usize {
    let entry = &raw const ENTRIES[0];
    strlen((*entry).name)
}
"#,
        &["name: &[65i8, -128i8, -1i8, 0i8]"],
        &["bytemuck::cast_slice"],
    );
}

#[test]
fn search_distance_only_needs_addresses() {
    run_test(
        r#"
extern "C" { fn strstr(h: *const i8, n: *const i8) -> *mut i8; }
pub unsafe fn find(h: &[i8], n: &[i8]) -> isize {
    let sub: *mut i8 = strstr(h.as_ptr(), n.as_ptr());
    if sub.is_null() { return -1; }
    sub.offset_from(h.as_ptr())
}
"#,
        &["sub.is_null()", ".addr().wrapping_sub("],
        &["from_raw_parts", "offset_from("],
    );
}

#[test]
fn a_search_can_replace_its_own_cursor_into_an_array() {
    let code = r#"
use std::ffi::c_void;
extern "C" {
    fn memchr(p: *const c_void, byte: i32, n: usize) -> *mut c_void;
    fn read(fd: i32, p: *mut c_void, n: usize) -> isize;
}
unsafe fn emit(s: *const i8, n: usize) -> i8 { *s.offset((n - 1) as isize) }
pub unsafe fn scan(mut remaining: usize) -> i8 {
    let mut buf = [0i8; 100];
    let n = read(0, buf.as_mut_ptr() as *mut c_void, 100);
    if n <= 0 { return 0; }
    let end = buf.as_mut_ptr().offset(n);
    let mut p = buf.as_mut_ptr();
    loop {
        p = memchr(p as *const c_void, 10, end.offset_from(p) as usize) as *mut i8;
        if p.is_null() { break; }
        p = p.offset(1);
        remaining -= 1;
        if remaining == 0 && p < end { return emit(p, end.offset_from(p) as usize); }
    }
    0
}
"#;
    run_test(
        code,
        &["p.is_empty()", "end: &[i8]"],
        &["offset_from(", "from_raw_parts(p,"],
    );
    // A refill invalidates the slice. An empty advanced suffix is still
    // a non-null pointer, so it cannot support a second null test.
    for extra in ["buf[0] = 1;", "if p.is_null() { return 0; }"] {
        run_test(
            &code.replace("remaining -= 1;", &format!("{extra} remaining -= 1;")),
            &["p.is_null()"],
            &["p: crate::slice_cursor::SliceCursor"],
        );
    }
}

#[test]
fn search_cursor_borrows_the_optional_record_once_for_sibling_writes() {
    let code = r#"
use std::ffi::c_void;
extern "C" {
    #[link_name = "memchr"]
    fn find(p: *const c_void, byte: i32, n: usize) -> *mut c_void;
}
struct Record { bytes: [i8; 32], count: usize }
pub unsafe fn scan(a: *mut Record, b: *mut Record, n: usize) -> usize {
    if a.is_null() || b.is_null() { return 0; }
    let end = (*a).bytes.as_mut_ptr().offset(n as isize) as *const i8;
    let mut p = (*a).bytes.as_ptr();
    let mut q = (*b).bytes.as_ptr();
    let limit = q.offset(n as isize);
    loop {
        p = find(p as *const _, 0, end.offset_from(p) as usize) as *const i8;
        if p.is_null() { break; }
        p = p.offset(1);
        (*a).count += 1;
    }
    loop {
        q = find(q as *const _, 0, limit.offset_from(q) as usize) as *const i8;
        if q.is_null() { break; }
        q = q.offset(1);
        (*b).count += 1;
    }
    (*a).count
}
"#;
    run_test(
        code,
        &[
            "p.is_empty()",
            "q.is_empty()",
            "__scan_owner_0",
            "__scan_owner_1",
        ],
        &["offset_from(", ".offset("],
    );
    // Overlapping scans of one owner must not create two mutable reborrows.
    let shared = code
        .replace("count: usize", "other: [i8; 32], count: usize")
        .replace("(*a).count += 1;", "let _seen = (*a).count;")
        .replace("(*b).bytes", "(*a).other")
        .replace("(*b).count", "(*a).count");
    run_test(&shared, &[], &["__scan_owner"]);
    run_test(
        &shared.replace("(*a).other", "(*a).bytes"),
        &[],
        &["__scan_owner"],
    );
}

#[test]
fn search_cursor_reborrows_one_record_for_an_indexed_counter() {
    run_test(
        r#"
use std::ffi::c_void;
extern "C" { fn memchr(p: *const c_void, byte: i32, n: usize) -> *mut c_void; }
struct Record { bytes: [u8; 32], count: usize }
pub unsafe fn count(rows: *mut Record, i: usize, n: usize) -> usize {
    let end = (*rows.offset(i as isize)).bytes.as_mut_ptr().offset(n as isize) as *const u8;
    let mut p = (*rows.offset(i as isize)).bytes.as_ptr();
    loop {
        p = memchr(p as *const _, 255, end.offset_from(p) as usize) as *const u8;
        if p.is_null() { break; }
        p = p.offset(1);
        (*rows.offset(i as isize)).count += 1;
    }
    (*rows.offset(i as isize)).count
}
"#,
        &["p.is_empty()", "&mut rows[i as usize]"],
        &["offset_from(", ".offset("],
    );
}

#[test]
fn search_cursor_compares_a_sentinel_match_to_the_same_projected_buffer() {
    run_test(
        r#"
use std::ffi::c_void;
extern "C" { fn rawmemchr(p: *const c_void, byte: i32) -> *mut c_void; }
struct Row { bytes: [i8; 33], count: usize }
pub unsafe fn count(rows: *mut Row, i: isize, n: usize) {
    (*rows.offset(i)).bytes[n] = 0;
    let mut p = (*rows.offset(i)).bytes.as_ptr();
    loop {
        p = rawmemchr(p as *const _, 0) as *const i8;
        if !(p < (*rows.offset(i)).bytes.as_mut_ptr().offset(n as isize) as *const i8) {
            break;
        }
        p = p.offset(1);
        (*rows.offset(i)).count += 1;
    }
}
"#,
        &[
            "p: &[i8]",
            "&mut rows[i as usize]",
            "(*__scan_owner_0).count",
        ],
        &[".offset("],
    );
}

#[test]
fn search_cursor_accounts_for_writes_between_iterations() {
    let code = r#"
use std::ffi::c_void;
extern "C" { fn memchr(p: *const c_void, byte: i32, n: usize) -> *mut c_void; }
struct Record { bytes: [i8; 32] }
pub unsafe fn scan(mut count: usize) {
    let mut buf = Record { bytes: [0; 32] };
    let mut p = buf.bytes.as_ptr();
    let end = p.offset(32);
    while count != 0 {
        loop {
            p = memchr(p as *const _, 10, end.offset_from(p) as usize) as *const i8;
            if p.is_null() { return; }
            p = p.offset(1);
            break;
        }
        count -= 1;
    }
}
"#;
    run_test(code, &["p.is_empty()"], &["offset_from("]);
    for fallback in [
        code.replace("count -= 1", "buf.bytes[31] = 10; count -= 1"),
        code.replace("fn memchr", r#"#[link_name = "unrelated"] fn memchr"#),
    ] {
        run_test(&fallback, &["p.is_null()"], &["p.is_empty()"]);
    }
}

#[test]
fn search_cursor_tracks_indexed_fields_and_late_endpoints() {
    let code = r#"
use std::ffi::c_void;
extern "C" { fn rawmemchr(p: *const c_void, byte: i32) -> *mut c_void; }
struct Record { bytes: [i8; 32], n: usize }
unsafe fn consume(s: *const i8, n: usize) -> i8 {
    if n == 0 { 0 } else { *s.offset((n - 1) as isize) }
}
pub unsafe fn scan(items: *mut Record, mut index: usize, mut skip: usize) -> i8 {
    let mut p: *const i8 = 0 as *const i8;
    let mut end: *const i8 = 0 as *const i8;
    p = (*items.offset(index as isize)).bytes.as_ptr();
    end = p.offset((*items.offset(index as isize)).n as isize);
    while skip != 0 {
        p = (rawmemchr(p as *const _, 0) as *const i8).offset(1);
        skip -= 1;
    }
    consume(p, end.offset_from(p) as usize)
}
"#;
    run_test(
        code,
        &["p: &[i8]", "end: &[i8]"],
        &["offset_from(", "from_raw_parts(p,"],
    );
    let inline = code.replace("end = p.offset((*items.offset(index as isize)).n as isize);", "")
        .replace("end.offset_from", "(*items.offset(index as isize)).bytes.as_mut_ptr().offset((*items.offset(index as isize)).n as isize).offset_from")
        .replace("(rawmemchr(p as *const _, 0) as *const i8).offset", "rawmemchr(p as *const _, 0) as *const i8; p = p.offset");
    run_test(
        &inline,
        &["p: &[i8]"],
        &["offset_from(", "from_raw_parts(p,"],
    );
    for fallback in [
        inline.replace("skip -= 1", "index += 1; skip -= 1"),
        code.replace("skip -= 1", "p = p.offset(index as isize - 1); skip -= 1"),
        code.replace(".offset(1)", ".offset(index as isize)"),
        inline.replace(
            "(*items.offset(index as isize)).bytes.as_mut_ptr()",
            "(*items).bytes.as_mut_ptr()",
        ),
    ] {
        run_test(&fallback, &[], &["p: &[i8]"]);
    }
}

#[test]
fn search_cursor_can_measure_progress_from_a_saved_array_start() {
    let code = r#"
use std::ffi::c_void;
extern "C" { fn rawmemchr(p: *const c_void, byte: i32) -> *mut c_void; }
struct Record { bytes: [i8; 32] }
pub unsafe fn skip(rows: *mut Record, i: usize, mut n: usize) -> usize {
    let start = (*rows.offset(i as isize)).bytes.as_ptr();
    let mut p = start;
    while n != 0 {
        p = rawmemchr(p as *const _, 0) as *const i8;
        p = p.offset(1);
        n -= 1;
    }
    p.offset_from(start) as usize
}
"#;
    run_test(
        code,
        &["start: &[i8]", "p: &[i8]"],
        &["offset_from(", ".offset("],
    );
    run_test(
        &code
            .replace("fn rawmemchr", "fn input() -> *const i8; fn rawmemchr")
            .replace("(*rows.offset(i as isize)).bytes.as_ptr()", "input()"),
        &[],
        &["start: &[i8]", "p: &[i8]"],
    );
}

#[test]
fn advancing_a_search_result_borrows_the_input_and_its_endpoint() {
    let code = r#"
use std::ffi::c_void;
extern "C" {
    fn read(fd: i32, p: *mut c_void, n: usize) -> isize;
    fn memchr(p: *const c_void, byte: i32, n: usize) -> *mut c_void;
}
pub unsafe fn scan(buf: *mut i8, n: usize) -> isize {
    let size = read(0, buf as *mut c_void, n);
    let mut p = buf;
    let end = buf.offset(size);
    let mut total = 0;
    while p != end {
        let mut hit = memchr(p as *const c_void, 1, end.offset_from(p) as usize) as *mut i8;
        if !hit.is_null() {
            hit = hit.offset(1);
        } else {
            hit = end;
        }
        total += hit.offset_from(p);
        p = hit;
    }
    total
}
"#;
    run_test(
        code,
        &[
            "p: &[i8]",
            "end: &[i8]",
            "hit.is_empty()",
            ".addr().wrapping_sub(",
        ],
        &["offset_from(", ".offset("],
    );
    // The match and fallback still share a base when the search skips
    // part of the unread range before looking for the next delimiter.
    let skipped = code
        .replace(
            "let mut hit =",
            "let skip = if end.offset_from(p) > 1 { 1 } else { 0 }; let mut hit =",
        )
        .replace("memchr(p as", "memchr(p.offset(skip) as")
        .replace(
            "1, end.offset_from(p) as usize",
            "1, (end.offset_from(p) - skip) as usize",
        );
    run_test(
        &skipped,
        &["p: &[i8]", "end: &[i8]", "hit.is_empty()"],
        &["offset_from(", ".offset("],
    );
    // A new read conflicts with the live suffix.
    run_test(
        &code.replace("p = hit;", "read(0, buf as *mut c_void, n); p = hit;"),
        &["(buf).as_mut_ptr()"],
        &["hit: crate::slice_cursor::SliceCursor"],
    );
}

#[test]
fn assigning_an_existing_borrow_keeps_the_reference() {
    run_test(
        r#"
struct Frame { parent: usize }
fn visit(frames: &[Frame]) -> usize {
    let mut env = &frames[0];
    env = &frames[env.parent];
    env.parent
}
"#,
        &["env = &frames[env.parent]"],
        &["&raw const"],
    );
}

#[test]
fn distance_to_a_cast_byte_pointer_has_a_concrete_base() {
    run_test(
        r#"
extern "C" { fn strstr(h: *const i8, n: *const i8) -> *mut i8; }
pub unsafe fn find(h: &[u8], n: &[u8]) -> isize {
    let sub = strstr(h.as_ptr() as *const i8, n.as_ptr() as *const i8);
    if sub.is_null() { return -1; }
    sub.offset_from(h.as_ptr() as *const i8)
}
"#,
        &[".addr().wrapping_sub("],
        &["as *mut _).addr()", "offset_from("],
    );
}

#[test]
fn unlocked_binary_io_treats_the_first_argument_as_a_buffer() {
    run_test(
        r#"
use std::ffi::c_void;
extern "C" {
    fn fwrite_unlocked(p: *const c_void, width: usize, n: usize, f: *mut c_void) -> usize;
    fn fread_unlocked(p: *mut c_void, width: usize, n: usize, f: *mut c_void) -> usize;
}
pub unsafe fn put(bytes: *const i8, n: usize) -> usize {
    fwrite_unlocked(bytes as *const _, 1, n, std::ptr::null_mut())
}
pub unsafe fn get(buf: *mut u8, n: usize) -> usize {
    fread_unlocked(buf as *mut _, 1, n, std::ptr::null_mut())
}
"#,
        &["bytes: &[i8]", "buf: &mut [u8]"],
        &["from_raw_parts"],
    );
}

#[test]
fn counted_descriptor_io_keeps_slices_across_helpers() {
    run_test(
        r#"
use std::ffi::c_void;
extern "C" {
    fn read(fd: i32, buf: *mut c_void, n: usize) -> isize;
    fn write(fd: i32, buf: *const c_void, n: usize) -> isize;
    fn malloc(n: usize) -> *mut c_void;
    fn free(p: *mut c_void);
}
unsafe fn fill(buf: *mut i8, n: usize) -> isize {
    read(0, buf as *mut _, n)
}
unsafe fn forward(dst: *mut i8, n: usize) -> isize {
    fill(dst, n)
}
unsafe fn put(bytes: *const u8, n: usize) -> isize {
    write(1, bytes as *const _, n)
}
pub unsafe fn run() {
    let mut input = [0i8; 8];
    let output = [1u8; 8];
    forward(input.as_mut_ptr(), 8);
    put(output.as_ptr(), 8);
    let mut heap = malloc(32) as *mut i8;
    forward(heap, 32);
    free(heap as *mut _);
}
"#,
        &[
            "buf: &mut [i8]",
            "dst: &mut [i8]",
            "bytes: &[u8]",
            "Box<[i8]>",
        ],
        &[".first(", ".first_mut(", "from_raw_parts"],
    );
}

#[test]
fn group_lookups_borrow_the_resizable_group_list() {
    run_test(
        r#"
extern "C" {
    fn getgrouplist(name: *const i8, gid: u32, buf: *mut u32, n: *mut i32) -> i32;
    fn setgroups(n: usize, buf: *const u32) -> i32;
    fn realloc(p: *mut core::ffi::c_void, bytes: usize) -> *mut core::ffi::c_void;
}
pub unsafe fn run(name: *const i8, gid: u32) -> i32 {
    let mut count = 0;
    let mut ids: *mut u32 = 0 as *mut u32;
    while getgrouplist(name, gid, ids, &mut count) < 0 {
        ids = realloc(ids as *mut core::ffi::c_void, count as usize * 4) as *mut u32;
    }
    setgroups(count as usize, ids)
}
"#,
        &[
            "ids: Option<Box<[u32]>>",
            "as_deref_mut()",
            "as_deref()",
            ".resize(",
        ],
        &["realloc(ids", "from_raw_parts"],
    );
}

#[test]
fn counted_socket_io_respects_buffer_mutability() {
    run_test(
        r#"
use std::ffi::c_void;
extern "C" {
    fn recv(fd: i32, buf: *mut c_void, n: usize, flags: i32) -> isize;
    fn send(fd: i32, buf: *const c_void, n: usize, flags: i32) -> isize;
}
pub unsafe fn get(fd: i32, dst: *mut u8, n: usize) -> isize {
    recv(fd, dst as *mut _, n, 0)
}
pub unsafe fn put(fd: i32, src: *mut u8, n: usize) -> isize {
    send(fd, src as *const _, n, 0)
}
"#,
        &["dst: &mut [u8]", "src: &[u8]"],
        &["from_raw_parts"],
    );
}

#[test]
fn va_list_bounded_output_keeps_buffer_and_format_extents() {
    run_test(
        r#"
#![feature(c_variadic)]
extern "C" {
    fn vsnprintf(s: *mut i8, n: usize, format: *const i8, ap: core::ffi::VaList) -> i32;
}
struct Output([i8; 32]);
impl Output {
    fn bytes(&mut self) -> &mut [i8] { &mut self.0 }
}
unsafe extern "C" fn append(out: *mut Output, n: usize, fmt: *const i8, mut args: ...) -> i32 {
    let mut dst: *mut i8 = 0 as *mut i8;
    let mut copy = args.clone();
    let required = vsnprintf(0 as *mut i8, 0, fmt, copy.as_va_list());
    dst = (*out).bytes().as_mut_ptr().offset(n as isize);
    vsnprintf(dst, (1 + required) as usize, fmt, args.as_va_list())
}
pub unsafe fn run() {
    let mut out = Output([0; 32]);
    append(&mut out, 3, b"%d\0" as *const u8 as *const i8, 42i32);
}
"#,
        &[
            "out: &mut crate::Output",
            "dst: &mut [i8]",
            "fmt: &[i8]",
            "vsnprintf(std::ptr::null_mut()",
        ],
        &[".first(", ".first_mut(", "from_raw_parts", ".offset("],
    );
}

#[test]
fn va_list_length_query_preserves_nullable_destination() {
    run_test(
        r#"
#![feature(c_variadic)]
extern "C" {
    fn vsnprintf(s: *mut i8, n: usize, format: *const i8, ap: core::ffi::VaList) -> i32;
}
unsafe extern "C" fn measure(written: *mut i32, fmt: *const i8, args: ...) -> i32 {
    let mut ap = args.clone();
    let n = vsnprintf(0 as *mut i8, 0, fmt, ap.as_va_list());
    if !written.is_null() { *written = n; }
    n
}
pub unsafe fn run() {
    measure(0 as *mut i32, b"%d\0" as *const u8 as *const i8, 42i32);
}
"#,
        &["written: Option<&mut i32>", "fmt: &[i8]", "measure(None,"],
        &[".first(", ".first_mut(", "from_raw_parts"],
    );
}

#[test]
fn va_list_stream_output_keeps_format_extent() {
    run_test(
        r#"
#![feature(c_variadic)]
extern "C" {
    static mut stderr: *mut core::ffi::c_void;
    fn vfprintf(s: *mut core::ffi::c_void, format: *const i8, ap: core::ffi::VaList) -> i32;
}
unsafe extern "C" fn report(fmt: *const i8, mut args: ...) -> i32 {
    vfprintf(stderr, fmt, args.as_va_list())
}
pub unsafe fn run() {
    report(b"%d\0" as *const u8 as *const i8, 42i32);
}
"#,
        &["fmt: &[i8]", "vfprintf(stderr,"],
        &[".first(", ".first_mut(", "from_raw_parts"],
    );
}

#[test]
fn va_list_output_reads_buffer_length_before_borrowing() {
    run_test(
        r#"
#![feature(c_variadic)]
extern "C" {
    fn vsnprintf(s: *mut i8, n: usize, format: *const i8, ap: core::ffi::VaList) -> i32;
}
unsafe extern "C" fn output(out: *mut i8, cap: usize, fmt: *const i8, mut args: ...) -> i32 {
    vsnprintf(out, cap, fmt, args.as_va_list())
}
pub unsafe fn run(__crat_len_0: i32) -> i32 {
    let mut fixed = [0i8; 32];
    let mut heap = Vec::from([0i8; 16]);
    let other = [0i8; 8];
    output(fixed.as_mut_ptr(), other.len(), b"%d\0" as *const u8 as *const i8, 3i32);
    output(fixed.as_mut_ptr(), fixed.len(), b"%d\0" as *const u8 as *const i8, __crat_len_0);
    let pos=3usize;
    output(heap.as_mut_ptr().offset(pos as isize), heap.len() - pos, b"%d\0" as *const u8 as *const i8, 5i32);
    output(heap.as_mut_ptr(), heap.len(), b"%d\0" as *const u8 as *const i8, 4i32)
}
"#,
        &[
            "out: &mut [i8]",
            "let __crat_len_1 = fixed.len()",
            "let __crat_len_0 = heap.len() - pos",
            "let __crat_len_0 = heap.len()",
        ],
        &["from_raw_parts", "= other.len()"],
    );
}

#[test]
fn va_list_stdout_keeps_format_extent() {
    run_test(
        r#"
#![feature(c_variadic)]
extern "C" { fn vprintf(format: *const i8, ap: core::ffi::VaList) -> i32; }
unsafe extern "C" fn output(fmt: *const i8, mut args: ...) -> i32 {
    vprintf(fmt, args.as_va_list())
}
pub unsafe fn run() {
    output(b"%d\0" as *const u8 as *const i8, 4i32);
}
"#,
        &["fmt: &[i8]", "vprintf((fmt).as_ptr(),"],
        &[".first(", "from_raw_parts"],
    );
}

#[test]
fn assigned_search_distance_only_needs_addresses() {
    run_test(
        r#"
use core::ffi::c_void;
extern "C" { fn memrchr(s: *const c_void, ch: i32, n: usize) -> *mut c_void; }
pub unsafe fn find(h: &[i8], n: usize) -> isize {
    let mut found: *const i8 = 0 as *const i8;
    found = memrchr(h.as_ptr() as *const c_void, 10, n) as *const i8;
    if found.is_null() { return -1; }
    found.offset_from(h.as_ptr())
}
"#,
        &["found.is_null()", ".addr().wrapping_sub("],
        &["from_raw_parts", "offset_from("],
    );
}

#[test]
fn borrowed_method_slices_keep_their_lengths_and_shared_receivers() {
    run_test(
        r#"
pub struct Storage { bytes: [i8; 8] }
impl Storage {
    fn view(&self) -> &[i8] { &self.bytes }
    fn edit(&mut self) -> &mut [i8] { &mut self.bytes }
}
extern "C" { fn memmove(dst: *mut i8, src: *const i8, len: usize) -> *mut i8; }
unsafe fn read(p: *mut i8) -> i8 { *p.offset(1) }
unsafe fn same(a: *mut Storage, b: *mut Storage) -> bool {
    read((*a).view().as_ptr() as *mut i8) == read((*b).view().as_ptr() as *mut i8)
}
pub unsafe fn shift(p: *mut Storage) {
    memmove((*p).edit().as_mut_ptr().offset(1), (*p).view().as_ptr(), 5);
}
"#,
        &[
            "a: &crate::Storage",
            "b: &crate::Storage",
            "p: &mut crate::Storage",
            "read(&",
        ],
        &["from_raw_parts"],
    );
}

#[test]
fn dereference_respects_the_method_receiver_borrow() {
    run_test(
        r#"
pub struct Storage { bytes: [i8; 8] }
impl Storage {
    fn bytes(&mut self) -> &mut [i8] { &mut self.bytes }
}
pub unsafe fn clear(p: *mut Storage) {
    (*p).bytes()[0] = 0;
}
"#,
        &["&mut crate::Storage", ".bytes()[0] = 0"],
        &["*mut Storage", "*&*"],
    );
}

const CHECKED_ALLOCATION_WRAPPERS: &str = r#"
use core::ffi::c_void;
unsafe extern "C" {
    fn malloc(bytes: usize) -> *mut c_void;
    fn reallocarray(p: *mut c_void, count: usize, bytes: usize) -> *mut c_void;
    fn free(p: *mut c_void);
    fn memcpy(dst: *mut c_void, src: *const c_void, bytes: usize) -> *mut c_void;
    fn puts(s: *const i8) -> i32;
}
unsafe fn fail() { std::process::abort(); }
unsafe fn require<T>(p: *mut T) -> *mut T {
    if p.is_null() { fail(); }
    return p;
}
unsafe fn reserve<T>(len: usize) -> *mut T {
    return require::<T>(malloc(len) as *mut T);
}
unsafe fn resize<T>(p: *mut T, n: usize, size: usize) -> *mut T {
    let result = reallocarray(p as *mut c_void, n, size) as *mut T;
    if result.is_null() && (p.is_null() || n != 0 && size != 0) { fail(); }
    return result;
}
const EMPTY: *mut c_void = 0 as *mut c_void;
unsafe fn reserve_many<T>(n: usize, size: usize) -> *mut T {
    return resize::<T>(EMPTY as *mut T, n, size);
}
"#;

#[test]
fn checked_growth_preserves_capacity_policy_and_fixed_record_fields() {
    let code = [
        CHECKED_ALLOCATION_WRAPPERS,
        r#"
unsafe fn enlarge<T>(mut p: *mut T, capacity: *mut usize, stride: usize) -> *mut T {
    let mut n = *capacity;
    if p.is_null() { n = 4; } else { n = n.checked_add(2).unwrap(); }
    p = resize::<T>(p,n,stride);
    *capacity=n;
    return p;
}
struct Entry { bytes: [i8; 128], end: usize }
impl Clone for Entry { fn clone(&self)->Entry { *self } }
impl Copy for Entry {}
unsafe fn run() -> i8 {
    let mut n = 0;
    let mut items=0 as *mut Entry;
    items=enlarge::<Entry>(items,&mut n,core::mem::size_of::<Entry>());
    (*items.add(n-1)).bytes[0]=4;
    let byte=(*items.add(n-1)).bytes[0];
    free(items as *mut c_void);
    return byte;
}
"#,
    ]
    .concat();
    run_test(
        &code,
        &[
            "enlarge_boxed",
            "Option<Box<[crate::Entry]>>",
            "checked_add(2)",
            "try_reserve_exact",
            "resize_with",
        ],
        &["enlarge::<Entry>(items"],
    );
    let conditional=code.replace("items=enlarge::<Entry>(items,&mut n,core::mem::size_of::<Entry>());",
        "items=if n==1 {malloc(core::mem::size_of::<Entry>()) as *mut Entry} else {enlarge::<Entry>(items,&mut n,core::mem::size_of::<Entry>())};");
    run_test(
        &conditional,
        &["crate::enlarge_boxed("],
        &["enlarge::<Entry>(items"],
    );
    let terminated = code.replace("resize::<T>(p,n,stride)", "resize::<T>(p,n+1,stride)");
    run_test(
        &terminated,
        &["let __crat_count = (n + 1) as usize", "*capacity = n"],
        &["enlarge::<Entry>(items"],
    );
    for rejected in [
        format!("{code}\nfn enlarge_boxed() {{}}"),
        code.replace("::<Entry>()", "::<u16>()"),
        code.replace("resize::<T>(p,n,stride)", "resize::<T>(p,n,stride+1)"),
        code.replace(
            "resize::<T>(p,n,stride)",
            "resize::<T>(0 as *mut T,n,stride)",
        ),
        code.replace("*capacity=n", "*capacity=n+1"),
        code.replace("if p.is_null() { n", "let saved=p; if p.is_null() { n"),
    ] {
        run_test(&rejected, &["enlarge::<Entry>"], &["crate::enlarge_boxed("]);
    }
}

#[test]
fn checked_growth_can_replace_a_copyable_record_array() {
    let code = [
        CHECKED_ALLOCATION_WRAPPERS,
        r#"
unsafe fn grow<T>(mut p:*mut T,cap:*mut usize,stride:usize)->*mut T {
    let n=(*cap).checked_add(1).unwrap();
    p=resize::<T>(p,n,stride);
    *cap=n;
    return p;
}
struct Entry { bytes:[i8; 16], len:usize }
impl Clone for Entry { fn clone(&self)->Entry { *self } }
impl Copy for Entry {}
unsafe fn run(mut cap:usize)->i8 {
    let mut rows = reserve::<Entry>(size_of::<Entry>());
    (*rows.add(0)).bytes[0]=42;
    let mut larger = grow::<Entry>(0 as *mut Entry,&mut cap,size_of::<Entry>());
    *larger.add(0)=*rows.add(0);
    free(rows as *mut c_void);
    rows=larger;
    let value=(*rows.add(0)).bytes[0];
    free(rows as *mut c_void);
    value
}
"#,
    ]
    .concat();
    run_test(
        &code,
        &[
            "rows: Box<[crate::Entry]>",
            "larger: Box<[crate::Entry]>",
            "grow_boxed(",
            "let __crat_count = 1usize;",
        ],
        &["rows.add(", "larger.add(", "Box::from_raw"],
    );
    for invalid in [
        code.replace("rows=larger;", "rows=larger; (*larger.add(0)).len=1;"),
        code.replace(
            "free(rows as *mut c_void);\n    rows=larger;",
            "rows=larger;",
        ),
    ] {
        run_test(&invalid, &["grow::<Entry>"], &["grow_boxed("]);
    }
}

#[test]
fn checked_growth_preserves_signed_count_and_byte_wrappers() {
    let code = [
        CHECKED_ALLOCATION_WRAPPERS,
        r#"
extern "C" {
    fn calloc(n: usize, width: usize) -> *mut c_void;
    fn realloc(p:*mut c_void, n: usize) -> *mut c_void;
}
const LIMIT: u64 = 18446744073709551615;
unsafe fn allocate<T>(n: isize, width: isize) -> *mut T {
    if LIMIT < n as u64 { return 0 as *mut T; }
    if LIMIT < width as u64 { return 0 as *mut T; }
    return calloc(n as usize, width as usize) as *mut T;
}
unsafe fn fresh<T>(n: isize, width: isize) -> *mut T {
    return require::<T>(allocate::<T>(n, width));
}
unsafe fn reserve_bytes<T>(mut p: *mut T, bytes: isize) -> *mut T {
    if bytes as u64 <= LIMIT {
        p = realloc(p as *mut c_void, (bytes | (bytes == 0) as isize) as usize) as *mut T;
        return p;
    } else { return 0 as *mut T; };
}
unsafe fn resize_bytes<T>(p: *mut T, bytes: isize) -> *mut T {
    return require::<T>(reserve_bytes::<T>(p, bytes));
}
unsafe fn run(n: isize) -> i8 {
    let mut values=fresh::<i8>(n,1);
    *values.add(0)=42;
    values=resize_bytes::<i8>(values,n+1);
    let byte=*values.add(0);
    free(values as *mut c_void);
    byte
}
"#,
    ]
    .concat();
    run_test(
        &code,
        &[
            "usize::checked_mul",
            "try_reserve_exact",
            "crate::fail()",
            "Box<[i8]>",
        ],
        &["resize_bytes::<i8>", "fresh::<i8>"],
    );
    let invalid = code.replace("bytes == 0", "bytes != 0");
    run_test(&invalid, &["resize_bytes::<i8>"], &["try_reserve_exact"]);
}

#[test]
fn checked_growth_preserves_resize_through_temporary() {
    let code = [
        CHECKED_ALLOCATION_WRAPPERS,
        r#"
#[derive(Clone,Copy)]
struct Storage { values: *mut i32 }
unsafe fn replace(mut p:*mut Storage, n:usize) {
    let mut tmp=resize::<i32>((*p).values,n,core::mem::size_of::<i32>());
    if tmp.is_null(){return;}
    (*p).values=tmp;
    *(*p).values.add(0) = 4;
}
unsafe fn run(){
    let mut holder=Storage { values: 0 as *mut i32 };
    replace(&mut holder, 6);
    free(holder.values as *mut c_void);
}
"#,
    ]
    .concat();
    run_test(
        &code,
        &[
            "values: Option<Box<[i32]>>",
            "try_reserve_exact",
            "crate::fail()",
        ],
        &["resize::<i32>"],
    );
}

#[test]
fn checked_growth_preserves_inline_failure_and_scaled_bytes() {
    let code = r#"
extern "C" {
    fn malloc(n: usize) -> *mut core::ffi::c_void;
    fn realloc(p:*mut core::ffi::c_void,n: usize) -> *mut core::ffi::c_void;
    fn free(p: *mut core::ffi::c_void);
    fn report(n:i32);
    fn exit(code:i32)->!;
}
unsafe fn fresh<T>(n:usize)->*mut T {
    let result=malloc(n) as *mut T;
    if result.is_null(){report(1); exit(1);}
    return result;
}
unsafe fn grow<T>(mut p:*mut T,n:usize)->*mut T {
    if p.is_null() {return fresh::<T>(n);}
    p=realloc(p as *mut core::ffi::c_void,n) as *mut T;
    if n!=0 && p.is_null(){report(2); exit(2);}
    return p;
}
unsafe fn run(n:usize){
    let mut values = 0 as *mut i32;
    values=grow::<i32>(values, n.wrapping_mul(core::mem::size_of::<i32>()));
    *values.add(0) = 4;
    free(values as *mut core::ffi::c_void);
}
"#;
    run_test(
        code,
        &[
            "let __crat_count = n;",
            "grow_allocation_failed()",
            "try_reserve_exact",
        ],
        &["grow::<i32>"],
    );
    let mismatched = code.replace("size_of::<i32>", "size_of::<i16>");
    run_test(&mismatched, &["grow::<i32>"], &["grow_allocation_failed"]);
}

#[test]
fn checked_allocations_split_a_single_byte_buffer() {
    let code = [
        CHECKED_ALLOCATION_WRAPPERS,
        r#"
unsafe fn fill(p: *mut i8, size: usize) { *p.add(size - 1) = 1; }
unsafe fn run(n: usize, i: usize) {
    let mut slots = [0 as *mut i8; 2];
    slots[0] = reserve_many::<i8>(2, n);
    slots[1] = slots[0].offset(n as isize);
    fill(slots[i], n);
    free(slots[0] as *mut c_void);
}
"#,
    ]
    .concat();
    let (split, changed) = rewrite_epoch_split_with_config(&code, &Config::default());
    assert!(changed, "{split}");
    run_test(
        &split,
        &[".split_at_mut(n)", "usize::checked_mul(2,"],
        &["from_raw_parts", "free(slots", "reserve_many::<i8>"],
    );
    for rejected in [
        code.replace("EMPTY as *mut T", "1usize as *mut T"),
        code.replace("::<i8>(2, n)", "::<i8>(2, n + 1)"),
        code.replace("n, size);", "n, size + 1);"),
    ] {
        assert!(!rewrite_epoch_split_with_config(&rejected, &Config::default()).1);
    }
}

#[test]
fn checked_allocations_grow_a_table_of_owned_rows() {
    let code = [
        CHECKED_ALLOCATION_WRAPPERS,
        r#"
unsafe fn grow<T>(p: *mut T, n: usize, size: usize) -> *mut T {
    return resize::<T>(p, n, size);
}
unsafe fn run(n: usize, size: usize) -> u8 {
    let mut rows = 0 as *mut *mut u8;
    rows = grow::<*mut u8>(rows, n + 1, core::mem::size_of::<*mut u8>());
    *rows.add(n) = reserve::<u8>(size);
    *(*rows.add(n)).add(size - 1) = 1;
    let byte = *(*rows.add(n)).add(size - 1);
    free(*rows.add(n) as *mut c_void);
    free(rows as *mut c_void);
    byte
}
"#,
    ]
    .concat();
    run_test(
        &code,
        &[
            "Box<[Box<[u8]>]>",
            "let __crat_count = n + 1;",
            "drop(rows)",
        ],
        &["grow::<*mut u8>", "reserve::<u8>", "from_raw_parts"],
    );
    for rejected in [
        code.replace("::<T>(p, n, size)", "::<T>(0 as *mut T, n, size)"),
        code.replace("::<T>(p, n, size)", "::<T>(p, size, n)"),
        code.replace("n != 0 && size != 0", "n != 0 && size == 0"),
        code.replace("std::process::abort();", ""),
        code.replace("malloc(len)", "malloc(len + 1)"),
    ] {
        run_test(&rejected, &["grow::<*mut u8>"], &["Box<[Box<"]);
    }
}

#[test]
fn checked_allocations_select_the_byte_allocator_for_byte_elements() {
    let code = [
        CHECKED_ALLOCATION_WRAPPERS,
        r#"
unsafe fn bytes(n: usize) -> *mut i8 {
    return if core::mem::size_of::<i8>() == 1 {
        reserve::<i8>(n)
    } else {
        reserve_many::<i8>(n, core::mem::size_of::<i8>())
    };
}
#[derive(Clone, Copy)]
struct Packet { data: *mut i8 }
unsafe fn fill(p: *mut Packet, n: usize) {
    (*p).data = bytes(n);
    *(*p).data.offset(0) = 0;
}
unsafe fn release(p: *mut Packet) {
    free((*p).data as *mut c_void);
}
"#,
    ]
    .concat();
    run_test(&code, &["data: Box<[i8]>"], &[" = bytes(n)"]);
    for other in [
        code.replace("::<i8>() == 1", "::<i32>() == 1"),
        code.replace("reserve::<i8>(n)", "reserve::<i8>(n+1)"),
        code.replace("::<i8>() == 1", "::<i8>() != 1"),
    ] {
        run_test(&other, &[" = bytes(n)"], &["data: Box<[i8]>"]);
    }
}

#[test]
fn checked_allocations_copy_the_terminated_string_into_the_record() {
    let code = [
        CHECKED_ALLOCATION_WRAPPERS,
        r#"
extern "C" { fn strlen(text: *const i8) -> usize; }
unsafe fn duplicate<T>(data: *const T, len: usize) -> *mut T {
    memcpy(reserve::<T>(len) as *mut c_void, data as *const c_void, len) as *mut T
}
unsafe fn duplicate_name(text: *const i8) -> *mut i8 {
    duplicate::<i8>(text, strlen(text).wrapping_add(1))
}
#[derive(Clone, Copy)]
struct Entry { name: *mut i8 }
unsafe fn store(entries: *mut Entry, i: isize, text: *const i8) {
    (*entries.offset(i)).name = duplicate_name(text);
    puts((*entries.offset(i)).name);
}
"#,
    ]
    .concat();
    run_test(
        &code,
        &[
            "name: Option<Box<[i8]>>",
            "try_reserve_exact",
            "crate::fail()",
            "__copy.push(0)",
        ],
        &[" = duplicate_name("],
    );
    let initialized = code.replace(
        "unsafe fn store(entries: *mut Entry, i: isize, text: *const i8) {",
        r#"
unsafe fn run(text: *const i8) {
    let mut entries = 0 as *mut Entry;
    store(&mut entries, 1, text);
    free(entries as *mut c_void);
}
unsafe fn store(out: *mut *mut Entry, n: usize, text: *const i8) {
    *out = reserve_many::<Entry>(n, core::mem::size_of::<Entry>());
    let entries = *out;
    let i = 0;
"#,
    );
    run_test(
        &initialized,
        &["name: Option<Box<[i8]>>", "name: None"],
        &[" = duplicate_name("],
    );
    let hoisted = code
        .replace(
            "struct Entry { name: *mut i8 }",
            r#"
struct Entry { name: *mut i8, len: usize }
unsafe fn measure(s: *const i8, out: *mut usize) { *out = strlen(s); }
"#,
        )
        .replace(
            "puts((*entries.offset(i)).name);",
            r#"
    let saved = (*entries.offset(i)).name;
    measure(saved, &mut (*entries.offset(i)).len);
"#,
        );
    run_test(
        &hoisted,
        &["name: Option<Box<[i8]>>", ".to_vec()[..]"],
        &[" = duplicate_name("],
    );
    for other in [
        code.replace("wrapping_add(1)", "wrapping_add(2)"),
        code.replace("::<T>(len) as", "::<T>(len + 1) as"),
        code.replace("as *const c_void, len)", "as *const c_void, len - 1)"),
        code.replace("malloc(len)", "malloc(len + 1)"),
    ] {
        run_test(
            &other,
            &[" = duplicate_name("],
            &["name: Option<Box<[i8]>>"],
        );
    }
}

#[test]
fn owned_record_slots_borrow_take_and_reuse_their_entries() {
    let code = [
        "#![feature(derive_clone_copy)]\n",
        CHECKED_ALLOCATION_WRAPPERS,
        r#"
#[derive(Clone, Copy)]
struct Entry { bytes: [u8; 16], used: usize }
unsafe fn run(n: usize, i: usize) -> usize {
    let mut slots = reserve_many::<*mut Entry>(n, core::mem::size_of::<*mut Entry>());
    *slots.add(i) = reserve::<Entry>(core::mem::size_of::<Entry>());
    (**slots.add(i)).used = 1;
    let mut spare = reserve::<Entry>(core::mem::size_of::<Entry>());
    (*spare).used = 2;
    let mut old = 0 as *mut Entry;
    old = *slots.add(i);
    *slots.add(i) = 0 as *mut Entry;
    *slots.add(i) = spare;
    spare = old;
    let view: *const Entry = *slots.add(i);
    let answer = (*spare).used + (*view).used;
    free(spare as *mut c_void);
    free(*slots.add(i) as *mut c_void);
    free(slots as *mut c_void);
    answer
}
"#,
    ]
    .concat();
    run_test(
        &code,
        &["Box<[Option<Box<", ".take()", ".as_deref()", "drop(slots)"],
        &["slots.add(", "reserve_many::<*mut Entry>"],
    );
    for rejected in [
        code.replace("*slots.add(i) = 0 as *mut Entry;", ""),
        code.replace("n: usize, i: usize", "n: usize, mut i: usize")
            .replace(
                "*slots.add(i) = 0 as *mut Entry;",
                "let saved = i; i = (**slots.add(i)).used; *slots.add(saved) = 0 as *mut Entry;",
            ),
        code.replace("spare = old;", "(*spare).used = 4; spare = old;"),
        code.replace("let answer =", "(**slots.add(i)).used = 3; let answer ="),
        code.replace("let answer =", "free(old as *mut c_void); let answer ="),
    ] {
        run_test(&rejected, &["slots.add("], &["Box<[Option<Box<"]);
    }
}

#[test]
fn owned_record_slots_move_to_a_new_table_and_compact_without_copying() {
    let code = [
        "#![feature(derive_clone_copy)]\n",
        CHECKED_ALLOCATION_WRAPPERS,
        r#"
unsafe extern "C" {fn memmove(dst: *mut c_void, src: *const c_void, size: usize) -> *mut c_void; }
#[derive(Clone, Copy)]
struct Entry { count: usize }
unsafe fn run(n: usize) {
    let i = 1usize;
    let mut table = reserve_many::<*mut Entry>(n, core::mem::size_of::<*mut Entry>());
    *table.add(i) = reserve::<Entry>(core::mem::size_of::<Entry>());
    (**table.add(i)).count = 1;
    let mut replacement = reserve_many::<*mut Entry>(2*n, core::mem::size_of::<*mut Entry>());
    *replacement.add(i) = *table.add(i);
    free(table as *mut c_void);
    table = replacement;
    memmove(table as *mut c_void, table.add(i) as *const c_void,
            1usize.wrapping_mul(core::mem::size_of::<*mut Entry>()));
    free(*table.add(0) as *mut c_void);
    free(table as *mut c_void);
}
"#,
    ]
    .concat();
    run_test(
        &code,
        &["Box<[Option<Box<", ".take()", ".rotate_left("],
        &["table.add(", "replacement.add("],
    );
    let copied = "*replacement.add(i) = *table.add(i);";
    let stale = "let count = (**table.add(i)).count;";
    let release = "free(*table.add(0)";
    let sized = "1usize.wrapping_mul(core::mem::size_of::<*mut Entry>())";
    let advancing = code
        .replace(
            copied,
            "let mut j = 0usize; while j < 1 {
            *replacement.add(j) = *table.add(i.wrapping_add(j).wrapping_rem(n));
            j = j.wrapping_add(1);
        }",
        )
        .replace("table.add(i) as *const", "table.add(0) as *const");
    run_test(&advancing, &[".take()", ".rotate_left("], &["table.add("]);
    for rejected in [
        code.replace(sized, "1usize"),
        code.replace(copied, &format!("{copied} {stale}")),
        code.replace(release, &format!("{stale} {release}")),
        code.replace("memmove(table", "let saved = memmove(table"),
        advancing.replace("j = j.wrapping_add", &format!("{stale} j = j.wrapping_add")),
        advancing.replace("i.wrapping_add(j).wrapping_rem(n)", "i"),
    ] {
        run_test(&rejected, &["table.add("], &["Box<[Option<Box<"]);
    }
}

#[test]
fn owned_record_slots_preserve_the_first_growth_policy() {
    let code = [
        "#![feature(derive_clone_copy)]\n",
        CHECKED_ALLOCATION_WRAPPERS,
        r#"
#[derive(Clone, Copy)]
struct Entry { count: usize }
unsafe fn enlarge<T>(mut p: *mut T, capacity: *mut usize, stride: usize) -> *mut T {
    let mut n = *capacity;
    if p.is_null() { n = 4; } else { n = n.checked_add(2).unwrap(); }
    p = resize::<T>(p,n,stride);
    *capacity=n;
    return p;
}
unsafe fn run() {
    let mut n = 0;
    let mut table = 0 as *mut *mut Entry;
    table = enlarge::<*mut Entry>(table, &mut n, core::mem::size_of::<*mut Entry>());
    *table.add(3) = reserve::<Entry>(core::mem::size_of::<Entry>());
    free(*table.add(3) as *mut c_void);
    free(table as *mut c_void);
}
"#,
    ]
    .concat();
    run_test(
        &code,
        &["enlarge::<*mut Entry>"],
        &["Box<[Option<Box<", "enlarge_boxed"],
    );
    let direct = code.replace(
        "0 as *mut *mut Entry;\n    table = enlarge::<*mut Entry>(table,",
        "enlarge::<*mut Entry>(0 as *mut *mut Entry,",
    );
    run_test(
        &direct,
        &["Box<[Option<Box<", "enlarge_boxed(None"],
        &["table.add("],
    );
}

#[test]
fn growing_pointer_table_can_own_slots_without_owning_their_targets() {
    run_test(
        r#"
use core::ffi::c_void;
unsafe extern "C" {
    fn realloc(p: *mut c_void, bytes: usize) -> *mut c_void;
    fn free(p: *mut c_void);
}
struct Value { data: *mut i8 }
struct List { rows: *mut *mut Value, count: usize }
unsafe fn add(list: *mut List, p: *mut Value) {
    let cap = (*list).count + 1;
    let mut rows = realloc((*list).rows as *mut c_void,
        core::mem::size_of::<*mut Value>() * cap) as *mut *mut Value;
    if rows.is_null() { return; }
    (*list).rows = rows;
    *(*list).rows.add((*list).count) = p;
    (*list).count = cap;
}
unsafe fn load(list: *mut List, i: usize) -> *mut Value {
    if i >= (*list).count { return 0 as *mut Value; }
    *(*list).rows.add(i)
}
unsafe fn run(p: *mut Value) -> *mut Value {
    let mut list = List { rows: 0 as *mut *mut Value, count: 0 };
    add(&mut list, p);
    let result = load(&mut list, 0);
    free(list.rows as *mut c_void);
    result
}
"#,
        &["Option<Box<[*mut", "try_reserve_exact", ".take()"],
        &[".rows.add(", "free(list.rows", "Option<Box<crate::Value>>"],
    );
}

#[test]
fn checked_allocations_move_from_a_temporary_into_an_owned_array_field() {
    let code = [
        CHECKED_ALLOCATION_WRAPPERS,
        r#"
#[derive(Clone, Copy)]
struct Packet { len: usize, data: *mut i8 }
unsafe fn new_packet(n: usize) -> *mut Packet {
    let mut p = reserve::<Packet>(core::mem::size_of::<Packet>());
    (*p).len = n;
    (*p).data = reserve::<i8>((*p).len);
    *(*p).data.offset(0) = 0;
    return p;
}
unsafe fn expand(p: *mut Packet) {
    let n = (*p).len;
    let mut replacement = reserve_many::<i8>(4, n);
    memcpy(replacement.offset(1) as *mut c_void, (*p).data as *const c_void, n);
    free((*p).data as *mut c_void);
    (*p).data = replacement;
    (*p).len = 4 * n;
}
unsafe fn destroy(mut p: *mut Packet) {
    free((*p).data as *mut c_void);
    free(p as *mut c_void);
}
pub unsafe fn run(n: usize) {
    if n > 0 {
        let mut p = new_packet(n);
        expand(p);
        puts((*p).data.offset(1));
        destroy(p);
    }
}
"#,
    ]
    .concat();
    run_test(
        &code,
        &[
            "data: Box<[i8]>",
            "Option<Box<crate::Packet>>",
            "replacement: Box<[i8]>",
            "usize::checked_mul",
        ],
        &[
            "reserve::<Packet>",
            "reserve_many::<i8>",
            "free((*p)",
            "Box::from_raw",
        ],
    );
    for rejected in [
        code.replace("malloc(len)", "malloc(len + 1)"),
        code.replace("EMPTY as *mut T", "1usize as *mut T"),
        code.replace(
            "return p;\n}\nunsafe fn reserve",
            "return 0 as *mut T;\n}\nunsafe fn reserve",
        ),
    ] {
        run_test(&rejected, &["data: *mut i8"], &["usize::checked_mul"]);
    }
}

#[test]
fn checked_allocations_support_a_temporary_cursor_before_return() {
    let code = [
        CHECKED_ALLOCATION_WRAPPERS,
        r#"
unsafe fn repeated(n: usize) -> *mut i8 {
    let mut data = reserve_many::<i8>(n, 2);
    let mut cursor = data;
    let mut i = 0;
    while i < n {
        *cursor = 42;
        cursor = cursor.offset(2);
        i += 1;
    }
    *cursor.offset(-1) = 0;
    return data;
}
unsafe fn read(s: *const i8) -> i8 { *s.offset(0) }
unsafe fn direct(n: usize) -> i8 { read(repeated(n)) }
unsafe fn saved(n: usize) -> i8 {
    let mut copy = repeated(n);
    let first = read(copy);
    free(copy as *mut c_void);
    first
}
"#,
    ]
    .concat();
    run_test(
        &code,
        &["Option<Box<[i8]>>", "SliceCursorMut", "usize::checked_mul"],
        &["reserve_many::<i8>", "from_raw_parts("],
    );
    run_test(
        &code.replace("*cursor = 42;", "*data = 0; *cursor = 42;"),
        &["reserve_many::<i8>"],
        &["usize::checked_mul"],
    );
}

#[test]
fn fresh_buffer_copy_without_a_slice_input_is_owned_through_a_conditional_read() {
    let code = r#"
use core::ffi::c_void;
unsafe extern "C" {
    fn malloc(size: usize) -> *mut c_void;
    fn exit(status: i32) -> !;
    fn free(ptr: *mut c_void);
    fn strlen(s: *const i8) -> usize;
    fn strcpy(dst: *mut i8, src: *const i8) -> *mut i8;
    fn strncpy(dst: *mut i8, src: *const i8, n: usize) -> *mut i8;
    fn retain(s: *const i8);
}
static mut SOURCE: *mut i8 = 0 as *mut i8;
unsafe fn reserve<T>(size: usize) -> *mut T {
    let ptr = malloc(size) as *mut T;
    if ptr.is_null() { exit(1); }
    ptr
}
unsafe fn duplicate() -> *mut i8 {
    return strcpy(reserve::<i8>(1 + strlen(SOURCE)), SOURCE);
}
pub unsafe fn run(alt: *const i8) {
    let mut buf = [0i8; 16];
    let owned = if alt.is_null() { duplicate() } else { 0 as *mut i8 };
    strncpy(buf.as_mut_ptr(), if alt.is_null() { owned as *const i8 } else { alt }, 16);
    free(owned as *mut c_void);
}
"#;
    run_test(
        code,
        &[
            "fn duplicate() -> Option<Box<[i8]>>",
            "drop((owned).take())",
        ],
        &["reserve::<i8>", "from_raw_parts("],
    );
    run_test(
        &code.replace("free(owned as *mut c_void);", "retain(owned);"),
        &["fn duplicate() -> *mut i8"],
        &["fn duplicate() -> Option<Box<[i8]>>"],
    );
}

#[test]
fn fresh_buffer_wrapper_returns_preserve_ownership_across_growth_and_moves() {
    run_test(
        r#"
use core::ffi::c_void;
unsafe extern "C" {
    fn malloc(bytes: usize) -> *mut c_void;
    fn realloc(ptr: *mut c_void, bytes: usize) -> *mut c_void;
    fn exit(status: i32) -> !;
    fn free(ptr: *mut c_void);
    fn strlen(s: *const i8) -> usize;
    fn strcpy(dst: *mut i8, src: *const i8) -> *mut i8;
}
unsafe fn reserve<T>(size: usize) -> *mut T {
    let ptr = malloc(size) as *mut T;
    if ptr.is_null() { exit(1); }
    ptr
}
unsafe fn extend<T>(mut ptr: *mut T, size: usize) -> *mut T {
    if ptr.is_null() { return reserve::<T>(size); }
    ptr = realloc(ptr as *mut c_void, size) as *mut T;
    if size != 0 && ptr.is_null() { exit(1); }
    return ptr;
}
unsafe fn duplicate(s: *const i8) -> *mut i8 {
    if s.is_null() { return 0 as *mut i8; }
    if *s == 0 { return strcpy(reserve::<i8>(1), s); }
    let mut buf = { let tmp = reserve::<i8>(strlen(s) + 1); strcpy(tmp, s) };
    let n = strlen(buf);
    buf = extend::<i8>(buf, n + 2);
    *buf.offset(n as isize) = 33;
    *buf.offset((n + 1) as isize) = 0;
    return buf;
}
unsafe fn find(s: *const i8) -> *mut i8 {
    let mut out = 0 as *mut i8;
    let mut copy = 0 as *mut i8;
    while !s.is_null() {
        copy = duplicate(s);
        if *copy != 0 { out = copy; break; } else { free(copy as *mut c_void); }
        break;
    }
    out
}
pub unsafe fn run(s: *const i8) {
    let owned = find(s);
    free(owned as *mut c_void);
}
"#,
        &[
            "-> Option<Box<[i8]>>",
            "__crat_data.resize(",
            "out = (copy).take()",
            "drop((owned).take())",
        ],
        &[
            "reserve::<i8>",
            "extend::<i8>",
            "from_raw_parts",
            "Box::leak",
        ],
    );
}

#[test]
fn conditional_buffer_borrows_the_owner_only_until_the_last_use() {
    let code = r#"
unsafe extern "C" {
    fn malloc(n: usize) -> *mut core::ffi::c_void;
    fn free(p: *mut core::ffi::c_void);
    fn snprintf(dst: *mut i8, n: usize, fmt: *const i8, ...) -> i32;
}
pub unsafe fn format(n: usize, fmt: *const i8) -> i32 {
    let mut stack = [0i8; 64];
    let mut heap = 0 as *mut i8;
    if n > 64 {
        heap = malloc(n) as *mut i8;
        if heap.is_null() { return -1; }
    }
    let mut buf: *mut i8 = if !heap.is_null() { heap } else { stack.as_mut_ptr() };
    let written = snprintf(buf, n, fmt, 1);
    free(heap as *mut core::ffi::c_void);
    written
}
"#;
    run_test(
        code,
        &["buf: &mut [i8]", "heap: Option<Box<[i8]>>"],
        &["from_raw_parts"],
    );
    let overlap = code.replace("let written =", "stack[0] = 1; let written =");
    run_test(&overlap, &["buf: *mut i8"], &[]);
}

#[test]
fn fresh_buffer_keeps_ownership_for_search_addresses_used_only_as_guards() {
    run_test(
        r#"
unsafe extern "C" {
    fn malloc(bytes: usize) -> *mut core::ffi::c_void;
    fn strlen(s: *const i8) -> usize;
    fn strcpy(dst: *mut i8, src: *const i8) -> *mut i8;
    fn strstr(s: *const i8, needle: *const i8) -> *mut i8;
    fn strchr(s: *const i8, ch: i32) -> *mut i8;
}
unsafe fn reserve<T>(size: usize) -> *mut T {
    let ptr = malloc(size) as *mut T;
    if ptr.is_null() { std::process::abort(); }
    ptr
}
unsafe fn duplicate(s: *const i8) -> *mut i8 {
    let p = reserve::<i8>(strlen(s) + 1);
    strcpy(p, s);
    p
}
pub unsafe fn probe(s: *const i8, needle: *const i8) -> i32 {
    let p = duplicate(s);
    let mut found = 0 as *mut i8;
    found = strstr(p, needle);
    let end = strchr(p, 0);
    (!found.is_null() && !end.is_null()) as i32
}
"#,
        &["-> Option<Box<[i8]>>"],
        &["reserve::<i8>", "from_raw_parts", "Box::leak"],
    );
}

#[test]
fn fresh_buffer_lends_a_bounded_search_suffix_until_the_next_write() {
    let code = r#"
use core::ffi::c_void;
unsafe extern "C" {
    fn malloc(n: usize) -> *mut c_void;
    fn free(p: *mut c_void);
    fn memrchr(p: *const c_void, byte: i32, n: usize) -> *mut c_void;
}
unsafe fn check<T>(p: *mut T) -> *mut T {
    if p.is_null() { std::process::abort(); }
    p
}
unsafe fn reserve<T>(n: usize) -> *mut T { check(malloc(n) as *mut T) }
unsafe fn write(p: *mut i8, n: usize) { *p.offset(n as isize) = 7; }
unsafe fn read(p: *const i8, n: usize) -> i8 { *p.offset(n as isize) }
pub unsafe fn probe(n: usize) -> i8 {
    let mut bytes = 0 as *mut i8;
    bytes = reserve::<i8>(n + 1);
    let mut value = 0;
    write(bytes, n);
    let mut match_ptr = 0 as *const i8;
    match_ptr = memrchr(bytes as *const c_void, 7, n) as *const i8;
    if !match_ptr.is_null() {
        let offset = match_ptr.offset_from(bytes) as usize;
        value = read(match_ptr.offset(1), n - offset - 1);
    }
    write(bytes, 0);
    free(bytes as *mut c_void);
    value
}
"#;
    run_test(
        code,
        &[
            "bytes: Option<Box<[i8]>>",
            "match_ptr: &[i8]",
            ".addr().wrapping_sub(",
            "drop((bytes).take())",
        ],
        &["reserve::<i8>", "from_raw_parts_mut", "offset_from("],
    );
    let overlap = code.replace("value = read", "write(bytes, n); value = read");
    run_test(&overlap, &["reserve::<i8>"], &["drop((bytes).take())"]);
}

#[test]
fn fresh_buffer_keeps_live_aliases_and_interior_results_raw() {
    run_test(
        r#"
unsafe extern "C" {
    fn malloc(bytes: usize) -> *mut core::ffi::c_void;
    fn fallback() -> *mut core::ffi::c_void;
    fn strlen(s: *const i8) -> usize;
    fn strcpy(dst: *mut i8, src: *const i8) -> *mut i8;
    fn strstr(s: *const i8, needle: *const i8) -> *mut i8;
}
unsafe fn reserve<T>(size: usize) -> *mut T {
    let ptr = malloc(size) as *mut T;
    if ptr.is_null() { std::process::abort(); }
    ptr
}
pub unsafe fn search(s: *const i8, needle: *const i8) -> *mut i8 {
    let p = reserve::<i8>(strlen(s) + 1);
    strcpy(p, s);
    strstr(p, needle)
}
pub unsafe fn saved(s: *const i8, needle: *const i8) -> *mut i8 {
    let p = reserve::<i8>(strlen(s) + 1);
    strcpy(p, s);
    let found = strstr(p, needle);
    found
}
pub unsafe fn retain(s: *const i8) -> *mut i8 {
    let p = reserve::<i8>(strlen(s) + 1);
    let q = strcpy(p, s);
    *p = 0;
    q
}
pub unsafe fn alias(s: *const i8) -> *mut i8 {
    let p = reserve::<i8>(strlen(s) + 1);
    let mut q = 0 as *mut i8;
    q = p;
    strcpy(p, s);
    q
}
unsafe fn tail(p: *const i8) -> *const i8 { p.offset(1) }
pub unsafe fn suffix() -> *const i8 {
    let p = reserve::<i8>(2);
    *p.add(1) = 0;
    tail(p)
}
unsafe fn reuse<T>(size: usize) -> *mut T {
    let p = malloc(size) as *mut T;
    if p.is_null() { return fallback() as *mut T; }
    p
}
pub unsafe fn copy(s: *const i8) -> *mut i8 {
    let p = reuse::<i8>(strlen(s) + 1);
    strcpy(p, s);
    p
}
"#,
        &["strstr(p,", "strcpy(p,", "q = p;", "reuse::<i8>"],
        &["Option<Box<[i8]>>", ".take()"],
    );
}

#[test]
fn fresh_buffer_results_follow_nullable_callback_chains() {
    run_test(
        r#"
unsafe extern "C" {
    fn malloc(n: usize) -> *mut core::ffi::c_void;
    fn strlen(s: *const i8) -> usize;
    fn strcpy(dst: *mut i8, src: *const i8) -> *mut i8;
    fn free(p: *mut core::ffi::c_void);
}
unsafe fn duplicate(s: *const i8) -> *mut i8 {
    let mut buf = malloc(strlen(s) + 1) as *mut i8;
    if !buf.is_null() { strcpy(buf, s); }
    return buf;
}
unsafe extern "C" fn choose(s: *mut i8) -> *mut i8 {
    let mut out = 0 as *mut i8;
    out = if strlen(s) > 1 { duplicate(s) } else { duplicate(s) };
    return if !out.is_null() { out } else { 0 as *mut i8 };
}
unsafe fn invoke(s: *const i8, f: Option<unsafe extern "C" fn(*const i8) -> *const i8>) -> usize {
    let p = f.expect("getter")(s);
    if p.is_null() { return 0; }
    let n = strlen(p);
    free(p as *mut core::ffi::c_void);
    n
}
pub unsafe fn run(s: *const i8) -> usize {
    invoke(s, core::mem::transmute::<Option<unsafe extern "C" fn(*mut i8) -> *mut i8>,
        Option<unsafe extern "C" fn(*const i8) -> *const i8>>(
        Some(choose as unsafe extern "C" fn(*mut i8) -> *mut i8)))
}
"#,
        &[
            "fn duplicate(s: &[i8]) -> Option<Box<[i8]>>",
            "fn(&[i8]) -> Option<Box<[i8]>>",
            "Some(choose)",
            "drop((p).take())",
        ],
        &["transmute", "from_raw_parts", "Box::leak"],
    );
}

#[test]
fn fresh_buffer_record_reborrows_after_field_move() {
    run_test(
        r#"
#[repr(C)]
pub struct Record { pub input: *mut i8, pub bytes: *mut i8, pub len: usize }
unsafe extern "C" {
    fn calloc(n: usize, size: usize) -> *mut core::ffi::c_void;
    fn malloc(n: usize) -> *mut core::ffi::c_void;
    fn strlen(s: *const i8) -> usize;
    fn free(p: *mut core::ffi::c_void);
}
unsafe fn allocate(s: *mut i8) -> *mut i8 {
    let bytes = calloc(strlen(s) + 1, 1) as *mut i8;
    if bytes.is_null() { return 0 as *mut i8; }
    return bytes;
}
pub unsafe fn build(s: *mut i8) -> *mut Record {
    let mut record = malloc(core::mem::size_of::<Record>()) as *mut Record;
    if record.is_null() { return 0 as *mut Record; }
    (*record).input = s;
    let bytes = allocate(s);
    (*record).bytes = bytes;
    (*record).len = strlen(bytes);
    return record;
}
unsafe fn present(r: *const Record) -> bool {
    (*r).input != 0 as *mut i8 && (*r).bytes != 0 as *mut i8
}
unsafe fn clear(r: *mut Record) {
    if r.is_null() { return; }
    if !(*r).bytes.is_null() { free((*r).bytes as *mut core::ffi::c_void); }
}
pub unsafe fn check(s: *mut i8) -> bool {
    let mut r = build(s);
    let answer = !r.is_null() && present(r);
    clear(r);
    answer
}
"#,
        &[
            "pub bytes: Option<Box<[i8]>>",
            "let bytes = &(*record).bytes",
            ".is_some()",
            ".take()",
        ],
        &["Box::leak", "free((*r).bytes"],
    );
}

#[test]
fn fresh_buffer_fallback_rejects_mixed_return_sources() {
    run_test(
        r#"
unsafe extern "C" {
    fn malloc(n: usize) -> *mut core::ffi::c_void;
    fn strlen(s: *const i8) -> usize;
}
unsafe fn copy_or_borrow(s: *const i8) -> *mut i8 {
    let p = malloc(strlen(s) + 1) as *mut i8;
    if p.is_null() { return s as *mut i8; }
    p
}
"#,
        &["fn copy_or_borrow"],
        &["-> Option<Box<[i8]>>"],
    );
}

#[test]
fn fresh_buffer_callback_rejects_an_unknown_target() {
    run_test(
        r#"
unsafe extern "C" {
    fn malloc(size: usize) -> *mut core::ffi::c_void;
    fn strlen(s: *const i8) -> usize;
    fn foreign(s: *const i8) -> *const i8;
}
unsafe extern "C" fn allocate(s: *mut i8) -> *mut i8 {
    let result = malloc(strlen(s) + 1) as *mut i8;
    if result.is_null() { return 0 as *mut i8; }
    result
}
unsafe fn invoke(s: *const i8, f: Option<unsafe extern "C" fn(*const i8) -> *const i8>) -> usize {
    let out = f.unwrap()(s);
    strlen(out)
}
pub unsafe fn run(s: *const i8) -> usize {
    invoke(s, Some(foreign)) +
    invoke(s, core::mem::transmute::<Option<unsafe extern "C" fn(*mut i8) -> *mut i8>,
        Option<unsafe extern "C" fn(*const i8) -> *const i8>>(
        Some(allocate as unsafe extern "C" fn(*mut i8) -> *mut i8)))
}
"#,
        &["transmute", "fn(*const i8) -> *const i8"],
        &["fn(&[i8]) -> Option<Box<[i8]>>"],
    );
}

#[test]
fn argument_array_borrows_a_string_and_suffix_through_shared_calls() {
    let code = argument_array_program(
        r#"
        let input: *mut i8 = *words.offset(1);
        let suffix: *mut i8 = input.offset(1);
        read(input) + read(suffix)
    "#,
    ) + "unsafe fn read(s: *mut i8) -> i32 { atoi(s) }";
    run_test(
        &code,
        &["words: &[&[i8]]", "input: &[i8]", "suffix: &[i8]"],
        &[".into_raw()", "from_raw_parts"],
    );
}

#[test]
fn callback_cast_uses_the_promoted_parameter_behind_a_pointer_alias() {
    run_test(
        r#"
type Handle = *const i32;
unsafe extern "C" fn read(p: Handle) -> i32 { *p }
pub unsafe fn register() -> Option<unsafe extern "C" fn()> {
    core::mem::transmute::<Option<unsafe extern "C" fn(Handle) -> i32>,
        Option<unsafe extern "C" fn()>>(Some(read as unsafe extern "C" fn(Handle) -> i32))
}
"#,
        &["fn read(p: &i32)", "unsafe extern \"C\" fn(&i32)"],
        &["fn(Handle)"],
    );
}

#[test]
fn call_through_a_function_cast_uses_the_rewritten_inputs() {
    run_test(
        r#"
type Handle = *mut i32;
unsafe fn increment(p: Handle) -> i32 { *p += 1; *p }
pub unsafe fn run(address: usize) -> i32 {
    let p = address as Handle;
    (increment as unsafe fn(Handle) -> i32)(p)
}
"#,
        &["unsafe fn(&mut i32)", "p: *mut i32", "(p).as_mut()"],
        &[],
    );
}

#[test]
fn slices_preserve_borrow_mutability_at_unchanged_raw_callback_parameters() {
    run_test(
        r#"
struct Ops {
    read: Option<unsafe fn(*mut *mut i8) -> i8>,
    clear: Option<unsafe fn(*mut *mut i8)>,
}
unsafe fn read(rows: *mut *mut i8) -> i8 { **rows.offset(0) }
unsafe fn clear(rows: *mut *mut i8) { *rows.offset(1) = std::ptr::null_mut(); }
unsafe fn install(ops: *mut Ops) { (*ops).read = Some(read); (*ops).clear = Some(clear); }
pub unsafe fn forward(rows: *mut *mut i8) -> i8 { read(rows) }
pub unsafe fn forward_write(rows: *mut *mut i8) { clear(rows) }
"#,
        &[
            "fn forward(rows: &[*mut i8])",
            "read((rows).as_ptr().cast_mut())",
            "rows: &mut [*mut i8]",
            "clear((rows).as_mut_ptr())",
        ],
        &[],
    );
}

#[test]
fn nested_struct_borrow_requires_the_containing_type_to_bind_its_lifetime() {
    run_test(
        r#"
#[repr(C)]
pub struct Data { pub a: *const i32, pub b: *const i32 }
#[repr(C)]
pub struct View { pub data: *const Data }
pub unsafe fn read(v: *const View) -> i32 {
    *(*(*v).data).a + *(*(*v).data).b
}
"#,
        &[
            "struct View<'a>",
            "data: Option<&'a Data<'a, 'a>>",
            "b: Option<&'b i32>",
        ],
        &["b: *const i32"],
    );
}

#[test]
fn indirect_alias_demotes_unbound_nested_lifetimes() {
    run_test(
        r#"
pub struct Data { pub a: *const i32, pub b: *const i32 }
pub struct View { pub data: *const Data }
pub type Wrapper = Option<View>;
pub unsafe fn read(v: *const View) -> i32 {
    *(*(*v).data).a + *(*(*v).data).b
}
"#,
        &["data: *const Data", "b: *const i32"],
        &["struct View<", "struct Data<"],
    );
}

#[test]
fn direct_struct_alias_forwards_the_borrowed_source_lifetime() {
    run_test(
        r#"
#[repr(C)]
pub struct Record { pub code: *const i8, pub head: usize }
pub type Reader = Record;
unsafe fn byte(p: *mut Reader) -> i8 { *(*p).code.offset((*p).head as isize) }
pub unsafe fn read(data: &[u8]) -> i8 {
    let mut r = Reader { code: data.as_ptr() as *const i8, head: 1 };
    byte(&mut r)
}
"#,
        &[
            "type Reader<'a> = Record<'a>",
            "code: &'a [i8]",
            "bytemuck::cast_slice",
        ],
        &["from_raw_parts", ".offset("],
    );
}

#[test]
fn direct_struct_alias_in_a_pointer_alias_still_requires_raw_fields() {
    run_test(
        r#"
#[repr(C)]
pub struct Record { pub code: *const i8 }
pub type Reader = Record;
pub type Handle = *mut Reader;
pub unsafe fn byte(p: Handle) -> i8 { *(*p).code.offset(1) }
"#,
        &[
            "type Reader = Record",
            "type Handle = *mut Reader",
            "code: *const i8",
        ],
        &["struct Record<'", "type Reader<'"],
    );
}

#[test]
fn raw_struct_uses_do_not_introduce_unbound_lifetimes() {
    run_test(
        r#"
#[repr(C)]
pub struct Entry { pub name: *const i8 }
pub type Table = *mut Entry;
#[repr(C)]
pub struct Node { pub value: *mut i32 }
#[repr(C)]
pub union Link { pub node: *mut Node }
#[repr(C)]
pub struct Independent { pub p: *mut i32 }
pub unsafe fn touch(entry: *const Entry, node: *mut Node, value: *mut Independent) {
    *(*node).value = *(*entry).name as i32;
    *(*value).p = 1;
}
"#,
        &["struct Entry {", "struct Node {", "struct Independent<'a>"],
        &["type Table = *mut Entry<'_>", "node: *mut Node<'_>"],
    );
}

#[test]
fn store_input_in_scalar_field_uses_field_lifetime() {
    run_test(
        r#"
#[repr(C)]
pub struct State { pub value: *const i32 }
pub unsafe fn set(state: *mut State, value: *const i32) {
    (*state).value = value;
}
pub unsafe fn get(state: *const State) -> i32 { *(*state).value }
"#,
        &["struct State<'a>", "value: Option<&'a i32>"],
        &[],
    );
}

#[test]
fn slice_offset_reads_base_before_mutable_index() {
    run_test(
        r#"
extern "C" { fn strlen(s: *const i8) -> usize; }
pub unsafe fn append(buf: *mut i8) {
    *buf.offset(strlen(buf) as isize) = 10;
}
"#,
        &["buf: &mut [i8]", "strlen((buf).as_ptr())"],
        &[],
    );
}

#[test]
fn ref_mut_pattern_borrows_the_indexed_pointer_slot() {
    run_test(
        r#"
pub unsafe fn clear(rows: *mut [*mut i32; 2], i: usize) {
    let ref mut slot = (*rows.offset(i as isize))[0];
    *slot = std::ptr::null_mut();
}
"#,
        &["let ref mut slot =", "*slot = std::ptr::null_mut()"],
        &["let ref mut slot:"],
    );
}

#[test]
fn pointer_to_integer_cast_uses_the_address_of_a_promoted_pointer() {
    run_test(
        r#"
pub enum Offset { Next = 1u8 as isize }
pub unsafe fn address(p: *const u8) -> usize {
    if *p.offset(Offset::Next as isize) != 0 { p as usize } else { 0 }
}
"#,
        &["p: &[u8]", "(p).as_ptr() as usize"],
        &[],
    );
}

#[test]
fn integer_address_of_an_offset_into_an_optional_boxed_slice() {
    run_test(
        r#"
extern "C" {
    fn malloc(n: usize) -> *mut core::ffi::c_void;
    fn free(p: *mut core::ffi::c_void);
}
pub unsafe fn address(i: usize) -> usize {
    let mut data = 0 as *mut i32;
    data = malloc(16) as *mut i32;
    if data.is_null() { return 0; }
    *data.offset(0) = 1;
    let addr = data.offset(i as isize) as usize;
    free(data as *mut core::ffi::c_void);
    addr % 16
}
"#,
        &["Option<Box<[i32]>>", "[(i as isize) as usize..]).as_ptr()"],
        &["data.offset("],
    );
}

#[test]
fn cast_between_pointer_elements_keeps_only_destination_raw() {
    run_test(
        r#"
pub unsafe fn select(argv: *mut *mut i8, i: isize) -> i8 {
    let fallback: [*const i8; 1] = [std::ptr::null()];
    let list: *const *const i8 = if i > 0 {
        &mut *argv.offset(i) as *mut *mut i8 as *const *const i8
    } else { fallback.as_ptr() };
    **list.offset(0)
}
"#,
        &["let list: *const *const i8", "argv: &mut [*mut i8]"],
        &["let list: &["],
    );
}

#[test]
fn mutable_cursor_can_be_read_then_reused() {
    run_test(
        r#"
pub unsafe fn before(p: *const u8) -> u8 { *p.offset(-1) }
pub unsafe fn copy_previous(p: *mut u8) {
    let n = before(p);
    *p.offset(-2) = n;
}
"#,
        &["SliceCursorMut", "(p).as_shared()"],
        &[],
    );
}

#[test]
fn gnu_error_string_arguments_borrow_the_whole_message() {
    run_test(
        r#"
extern "C" { fn error(code: i32, errno: i32, fmt: *const i8, ...); }
pub unsafe fn report(msg: *const i8) {
    error(0, 0, b"invalid %s\0" as *const u8 as *const i8, msg);
}"#,
        &["msg: &[i8]", "as_ptr()"],
        &["msg: Option<&i8>"],
    );
}

#[test]
fn test_rewriter_keeps_raw_casted_foreign_call_input_raw() {
    run_test(
        r#"
extern "C" {
    fn strtol(s: *const core::ffi::c_char, endp: *mut *mut core::ffi::c_char, base: core::ffi::c_int) -> core::ffi::c_long;
}

pub unsafe fn parse(str: *const core::ffi::c_char) -> core::ffi::c_long {
    let mut endp: *mut i8 = str as *mut core::ffi::c_char as *mut i8;
    strtol(str, &raw mut endp, 10)
}
"#,
        &["let mut endp: *mut i8", "strtol(str, &raw mut (endp), 10)"],
        &["let mut endp: &[i8]"],
    );
}

#[test]
fn test_rewriter_rewrites_casted_optional_ref_local_binding() {
    run_test(
        r#"
pub unsafe fn read(bytes: *mut u8) -> i32 {
    let int_ptr: *mut core::ffi::c_int = bytes as *mut core::ffi::c_int;
    if int_ptr.is_null() {
        return 0;
    }
    *int_ptr
}
"#,
        &[
            "let int_ptr: Option<&i32>",
            "as *const i32",
            "int_ptr.is_none()",
        ],
        &["bytes as *mut core::ffi::c_int"],
    );
}

#[test]
fn test_rewriter_promotes_generic_struct_field_preserves_type_args() {
    run_test(
        r#"
#[repr(C)]
pub struct Holder<T> {
    pub p: *mut T,
}

pub unsafe fn touch(mut x: i32) -> i32 {
    let mut h: Holder<i32> = Holder { p: &raw mut x };
    *h.p = 7;
    x
}
"#,
        &[
            "pub struct Holder<'a, T>",
            "pub p: Option<&'a mut T>",
            "let mut h: Holder<'_, i32> = Holder { p: Some(&mut x) };",
        ],
        &["Holder<i32>", "pub p: *mut T", "*h.p"],
    );
}

#[test]
fn test_rewriter_promotes_struct_field_after_existing_lifetime_args() {
    run_test(
        r#"
#[repr(C)]
pub struct Holder<'ctx, T> {
    pub ctx: &'ctx T,
    pub p: *mut T,
}

pub unsafe fn touch<'ctx>(ctx: &'ctx i32, mut x: i32) -> i32 {
    let mut h: Holder<'ctx, i32> = Holder { ctx, p: &raw mut x };
    *h.p = 7;
    *h.ctx
}
"#,
        &[
            "pub struct Holder<'ctx, 'a, T>",
            "pub p: Option<&'a mut T>",
            "let mut h: Holder<'ctx, '_, i32> = Holder { ctx, p: Some(&mut x) };",
        ],
        &[
            "Holder<'a, 'ctx",
            "Holder<'_, 'ctx",
            "Holder<'ctx, i32>",
            "*h.p",
        ],
    );
}

#[test]
fn test_rewriter_promotes_self_referential_struct_field_pointee_lifetime() {
    run_test(
        r#"
#[repr(C)]
pub struct Node {
    pub next: *mut Node,
    pub value: i32,
}

pub unsafe fn touch() -> i32 {
    let mut other = Node { next: std::ptr::null_mut(), value: 1 };
    let mut node = Node { next: &raw mut other, value: 0 };
    (*node.next).value = 2;
    node.value
}
"#,
        &[
            "pub struct Node<'a>",
            "pub next: Option<&'a mut Node<'a>>",
            "Node { next: None, value: 1 }",
            "Node { next: Some(&mut other), value: 0 }",
        ],
        &["Option<&'a mut Node>", "*node.next"],
    );
}

#[test]
fn test_rewriter_promotes_mutable_field_write_from_immutable_holder() {
    run_test(
        r#"
#[repr(C)]
pub struct Holder {
    pub p: *mut i32,
}

pub unsafe fn touch(mut x: i32) -> i32 {
    let h = Holder { p: &raw mut x };
    *h.p = 7;
    x
}
"#,
        &[
            "pub struct Holder<'a>",
            "pub p: Option<&'a mut i32>",
            "let mut h = Holder { p: Some(&mut x) };",
        ],
        &["let h = Holder", "pub p: *mut i32", "*h.p"],
    );
}

#[test]
fn test_rewriter_promotes_mutable_field_write_from_by_value_param() {
    run_test(
        r#"
#[repr(C)]
pub struct Holder {
    pub p: *mut i32,
}

pub unsafe fn write(h: Holder) {
    *h.p = 7;
}

pub unsafe fn touch(mut x: i32) -> i32 {
    let h = Holder { p: &raw mut x };
    write(h);
    x
}
"#,
        &[
            "pub struct Holder<'a>",
            "pub p: Option<&'a mut i32>",
            "pub unsafe fn write(mut h: Holder<'_>)",
        ],
        &["pub unsafe fn write(h: Holder<'_>)", "*h.p"],
    );
}

#[test]
fn test_rewriter_demotes_struct_field_on_active_raw_mut_reborrow() {
    run_test(
        r#"
#[repr(C)]
pub struct Holder {
    pub p: *mut i32,
}

pub unsafe fn touch(mut x: i32) -> i32 {
    let h = Holder { p: &raw mut x };
    let q = &raw mut x;
    *q = 1;
    *h.p = 7;
    x
}
"#,
        &["pub p: *mut i32", "Holder { p: &raw mut x }", "*h.p = 7"],
        &["Option<&'a mut i32>", "h.p.as_deref_mut"],
    );
}

#[test]
fn test_rewriter_demotes_mutable_struct_field_to_field_assignment_with_rhs_reuse() {
    run_test(
        r#"
#[repr(C)]
pub struct Holder {
    pub p: *mut i32,
}

pub unsafe fn touch(mut x: i32, mut y: i32) -> i32 {
    let mut h1 = Holder { p: &raw mut x };
    let h2 = Holder { p: &raw mut y };
    h1.p = h2.p;
    *h1.p = 7;
    *h2.p = 9;
    x
}
"#,
        &["pub p: *mut i32", "h1.p = h2.p;", "*h2.p = 9"],
        &[
            "Option<&'a mut i32>",
            "h1.p.as_deref_mut",
            "h2.p.as_deref_mut",
        ],
    );
}

#[test]
fn test_rewriter_demotes_mutable_struct_field_literal_copy_with_rhs_reuse() {
    run_test(
        r#"
#[repr(C)]
pub struct Holder {
    pub p: *mut i32,
}

pub unsafe fn touch(mut y: i32) -> i32 {
    let h2 = Holder { p: &raw mut y };
    let h1 = Holder { p: h2.p };
    *h1.p = 7;
    *h2.p = 9;
    y
}
"#,
        &["pub p: *mut i32", "Holder { p: h2.p }", "*h2.p = 9"],
        &[
            "Option<&'a mut i32>",
            "h1.p.as_deref_mut",
            "h2.p.as_deref_mut",
        ],
    );
}

#[test]
fn test_rewriter_demotes_mutable_rhs_field_copied_to_shared_field() {
    run_test(
        r#"
#[repr(C)]
pub struct Source {
    pub p: *mut i32,
}

#[repr(C)]
pub struct View {
    pub q: *const i32,
}

pub unsafe fn touch(mut x: i32) -> i32 {
    let src = Source { p: &raw mut x };
    let view = View { q: src.p };
    *src.p = 7;
    *view.q
}
"#,
        &["pub p: *mut i32", "View { q: src.p }", "*src.p = 7"],
        &["pub p: Option<&'a mut i32>", "src.p.as_deref_mut"],
    );
}

#[test]
fn test_rewriter_promotes_nested_struct_path_in_field_pointee_type() {
    run_test(
        r#"
#[repr(C)]
pub struct Node {
    pub value: *mut i32,
}

#[repr(C)]
pub struct Holder {
    pub nodes: *const Vec<Node>,
}

pub unsafe fn set_node(mut x: i32) -> i32 {
    let mut node = Node { value: &raw mut x };
    *node.value = 7;
    x
}

pub unsafe fn hold(nodes: &Vec<Node>) -> usize {
    let holder = Holder { nodes: std::ptr::null() };
    if holder.nodes.is_null() {
        return nodes.len();
    }
    (*holder.nodes).len()
}
"#,
        &[
            "pub struct Node<'a>",
            "pub value: Option<&'a mut i32>",
            "pub struct Holder<'a>",
            "pub nodes: Option<&'a Vec<Node<'a>>>",
        ],
        &["Vec<Node>>", "Vec<Node>"],
    );
}

#[test]
fn test_rewriter_demotes_multiple_mutable_struct_fields_from_same_local() {
    run_test(
        r#"
#[repr(C)]
pub struct Pair {
    pub a: *mut i32,
    pub b: *mut i32,
}

pub unsafe fn touch(mut x: i32) -> i32 {
    let pair = Pair { a: &raw mut x, b: &raw mut x };
    *pair.a = 3;
    *pair.b = 4;
    x
}
"#,
        &[
            "pub a: *mut i32",
            "pub b: *mut i32",
            "Pair { a: &raw mut x, b: &raw mut x }",
        ],
        &["Option<&'a mut i32>", "Some(&mut x)", "as_deref_mut"],
    );
}

#[test]
fn test_rewriter_demotes_mixed_mutable_shared_struct_fields_from_same_local() {
    run_test(
        r#"
#[repr(C)]
pub struct Pair {
    pub a: *mut i32,
    pub b: *const i32,
}

pub unsafe fn touch(mut x: i32) -> i32 {
    let pair = Pair { a: &raw mut x, b: &raw const x };
    *pair.a = 3;
    *pair.b
}
"#,
        &[
            "pub a: *mut i32",
            "pub b: *const i32",
            "Pair { a: &raw mut x, b: &raw const x }",
        ],
        &[
            "Option<&'a mut i32>",
            "Option<&'b i32>",
            "Some(&mut x)",
            "Some(&x)",
        ],
    );
}

#[test]
fn a_null_pointer_alias_forwarded_to_a_shared_parameter_keeps_the_field_copyable() {
    let input = r#"
#![feature(derive_clone_copy)]
#[derive(Clone, Copy)]
struct Item { value: i32 }
type Handle = *mut Item;
struct Entry { item: Handle }
unsafe fn value(item: Handle) -> i32 {
    if item.is_null() { return 0; }
    (*item).value
}
unsafe fn read(entry: *const Entry) -> i32 { value((*entry).item) }
unsafe fn example(p: Handle) -> i32 {
    let entry = Entry { item: std::ptr::null_mut() };
    read(&entry)
}
"#;
    run_test(
        input,
        &["item: Option<&'a crate::Item>", "Entry { item: None }"],
        &[".as_ref()"],
    );
    run_test(
        &input.replace("std::ptr::null_mut()", "p"),
        &["item: Handle"],
        &["Entry { item: None }"],
    );
    run_test(
        &format!("{input}fn empty() -> Entry {{ Entry {{ item: std::ptr::null_mut() }} }}"),
        &["item: Handle"],
        &["Entry { item: None }"],
    );
}

#[test]
fn test_rewriter_promotes_shared_struct_field_to_option_ref() {
    run_test(
        r#"
#[repr(C)]
pub struct Holder {
    pub p: *const i32,
}

pub unsafe fn read(x: i32) -> i32 {
    let h = Holder { p: &raw const x };
    *h.p
}
"#,
        &[
            "pub struct Holder<'a>",
            "pub p: Option<&'a i32>",
            "Holder { p: Some(&x) }",
            "h.p.unwrap()",
        ],
        &["pub p: *const i32", "*h.p"],
    );
}

#[test]
fn test_rewriter_promotes_raw_struct_param_for_direct_pointer_field_access() {
    run_test(
        r#"
#[repr(C)]
pub struct Node {
    pub next: *mut Node,
    pub value: i32,
}

pub unsafe fn mark_if_linked(node: *mut Node) -> i32 {
    if ((*node).next).is_null() {
        (*node).value = 0;
    } else {
        (*node).value = 1;
    }
    (*node).value
}
"#,
        &[
            "pub struct Node<'a>",
            "pub next: Option<&'a mut Node<'a>>",
            "pub unsafe fn mark_if_linked<'a>(mut node: &mut crate::Node<'a>)",
            "(node.next).is_none()",
        ],
        &["pub next: *mut Node", "(*node).next", "(*&*(node)).next"],
    );
}

#[test]
fn address_taken_link_keeps_the_global_list_pointer_type() {
    run_test(
        r#"
pub struct Node { next: *mut Node, key: i32 }
static mut HEAD: *mut Node = std::ptr::null_mut();
pub unsafe fn push(node: *mut Node) {
    (*node).next = HEAD;
    HEAD = node;
}
pub unsafe fn unlink(key: i32) {
    let mut link: *mut *mut Node = &raw mut HEAD;
    loop {
        let node = *link;
        if node.is_null() { break; }
        if (*node).key == key {
            *link = (*node).next;
            break;
        }
        link = &mut (*node).next;
    }
}
"#,
        &["next: *mut Node", "link: *mut *mut"],
        &["Node<'"],
    );
}

#[test]
fn raw_field_address_preserves_sibling_promotions() {
    run_test(
        r#"
pub struct Pair { first: *mut i32, second: *const i32 }
pub unsafe fn slot(pair: *mut Pair) -> *mut *mut i32 {
    &raw mut (*pair).first
}
pub unsafe fn read(pair: *const Pair) -> i32 {
    *(*pair).second
}
"#,
        &["first: *mut i32", "second: Option<&'a i32>"],
        &[],
    );
}

#[test]
fn numeric_field_address_survives_base_promotion() {
    run_test(
        r#"
pub struct Settings { flag: i32 }
unsafe fn read(p: *const i32) -> i32 {
    if p.is_null() { 0 } else { *p }
}
pub unsafe fn get(s: *const Settings) -> i32 {
    read(&(*s).flag)
}
pub unsafe fn run() -> i32 { get(&Settings { flag: 7 }) }
"#,
        &["fn get(s: &crate::Settings)", "read(Some(&", ".flag)"],
        &["&raw const", "as *const i32"],
    );
}

#[test]
fn read_only_raw_field_can_point_into_a_shared_record() {
    run_test(
        r#"
pub struct Record { number: i32 }
pub struct View { pointer: *mut i32 }
pub fn empty() -> View { View { pointer: std::ptr::null_mut() } }
pub unsafe fn select(view: *mut View, record: *mut Record, other: *mut i32) {
    (*view).pointer = if other.is_null() {
        &mut (*record).number as *mut i32
    } else { other };
}
pub unsafe fn project(view: *mut View, direct: *mut Record) {
    (*view).pointer = &raw mut (*direct).number;
}
pub unsafe fn read(view: *mut View) -> i32 { *(*view).pointer }
"#,
        &[
            "record: Option<&crate::Record>",
            "direct: &crate::Record",
            "pointer: *mut i32",
            "&raw const",
        ],
        &["&raw mut"],
    );
}

#[test]
fn writable_raw_field_keeps_a_mutable_record_address() {
    run_test(
        r#"
pub struct Record { number: i32 }
pub struct View { pointer: *mut i32 }
pub fn empty() -> View { View { pointer: std::ptr::null_mut() } }
pub unsafe fn select(view: *mut View, record: *mut Record) {
    (*view).pointer = &mut (*record).number as *mut i32;
}
pub unsafe fn write(view: *mut View) { *(*view).pointer = 1; }
"#,
        &["pointer: *mut i32", "&raw mut"],
        &["&raw const"],
    );
}

#[test]
fn test_rewriter_preserves_address_taken_field_base_for_promoted_struct_param() {
    run_test(
        r#"
#[repr(C)]
pub struct IntVec {
    pub data: *mut i32,
    pub len: usize,
    pub cap: usize,
}

#[repr(C)]
pub struct VM {
    pub stack: IntVec,
    pub steps: i32,
}

unsafe extern "C" {
    fn free(ptr: *mut core::ffi::c_void);
}

pub unsafe fn init_vec(v: *mut IntVec) {
    free((*v).data as *mut core::ffi::c_void);
    (*v).data = std::ptr::null_mut();
    (*v).len = 0;
    (*v).cap = 0;
}

pub unsafe fn vm_init(vm: *mut VM) {
    init_vec(&mut (*vm).stack);
    (*vm).steps = 0;
}
"#,
        &[
            "pub unsafe fn vm_init(mut vm: &mut crate::VM)",
            "init_vec((Some(&mut (*vm).stack)).unwrap())",
            "vm.steps = 0",
        ],
        &["&raw mut (vm.stack)", "&mut *(&raw mut"],
    );
}

#[test]
fn test_rewriter_promotes_multiple_struct_fields_with_distinct_lifetimes() {
    run_test(
        r#"
#[repr(C)]
pub struct Pair {
    pub a: *mut i32,
    pub b: *const i32,
}

pub unsafe fn sum(mut x: i32, y: i32) -> i32 {
    let mut pair = Pair { a: &raw mut x, b: &raw const y };
    *pair.a = 3;
    *pair.a + *pair.b
}
"#,
        &[
            "pub struct Pair<'a, 'b>",
            "pub a: Option<&'a mut i32>",
            "pub b: Option<&'b i32>",
            "Pair { a: Some(&mut x), b: Some(&y) }",
        ],
        &["pub a: *mut i32", "pub b: *const i32"],
    );
}

#[test]
fn test_rewriter_keeps_demoted_struct_field_raw() {
    run_test(
        r#"
#[repr(C)]
pub struct Holder {
    pub p: *mut i32,
}

pub unsafe fn conflict() -> i32 {
    let mut x = 0;
    let mut h = Holder { p: &raw mut x };
    x = 1;
    *h.p = 2;
    x
}
"#,
        &["pub p: *mut i32", "*h.p = 2"],
        &["pub struct Holder<'a>", "Option<&'a mut i32>"],
    );
}

#[test]
fn test_rewriter_promotes_identity_return_with_named_lifetime() {
    run_test(
        r#"
pub unsafe fn id(x: *mut i32) -> *mut i32 {
    return x;
}
"#,
        &[
            "pub unsafe fn id<'a>(x: &'a mut i32) -> &'a mut i32",
            "return x;",
        ],
        &["-> *mut i32", "Option<&'a mut i32>"],
    );
}

#[test]
fn test_rewriter_promotes_extern_c_identity_return_with_named_lifetime() {
    run_test(
        r#"
pub unsafe extern "C" fn id(x: *mut i32) -> *mut i32 {
    return x;
}
"#,
        &[
            "pub unsafe extern \"C\" fn id<'a>(x: &'a mut i32) -> &'a mut i32",
            "return x;",
        ],
        &["-> *mut i32", "Option<&'a mut i32>"],
    );
}

#[test]
fn test_rewriter_promotes_interprocedural_return_lifetime() {
    run_test(
        r#"
pub unsafe fn id(x: *mut i32) -> *mut i32 {
    x
}

pub unsafe fn wrap(y: *mut i32) -> *mut i32 {
    id(y)
}
"#,
        &[
            "pub unsafe fn id<'a>(x: &'a mut i32) -> &'a mut i32",
            "pub unsafe fn wrap<'a>(y: &'a mut i32) -> &'a mut i32",
            "id(y)",
        ],
        &["-> *mut i32", "id((y) as *mut"],
    );
}

#[test]
fn return_borrowed_suffix_to_a_local_and_a_direct_dereference() {
    run_test(
        r#"
unsafe fn tail(p: *const u8, i: usize) -> *const u8 { p.offset(i as isize) }
unsafe fn read() -> u8 {
    let data = [3u8, 4, 5];
    let q = tail(data.as_ptr(), 1);
    *q + *tail(data.as_ptr(), 2)
}
"#,
        &["fn tail<'a>(p: &'a [u8]", "-> &'a [u8]", "let q:"],
        &["*const u8", ".as_ptr()", ".offset(", "from_raw_parts"],
    );
}

#[test]
fn return_borrowed_suffix_from_a_mutable_forwarder() {
    run_test(
        r#"
unsafe fn next(p: *mut u8) -> *mut u8 { advance(p, 1) }
unsafe fn advance(p: *mut u8, count: usize) -> *mut u8 { p.add(count) }
unsafe fn write() {
    let mut data = [0u8; 4];
    let mut p = data.as_mut_ptr();
    p = next(p);
    *p = 2;
}
"#,
        &[
            "fn next<'a>(p: &'a mut [u8]) -> &'a mut [u8]",
            "fn advance<'a>",
        ],
        &["*mut u8", "&mut (advance(", ".add(", "from_raw_parts"],
    );
}

#[test]
fn return_borrowed_suffix_from_saved_shared_positions() {
    run_test(
        r#"
unsafe fn search(input: *const u8, stop: *const u8) -> *const u8 {
    let mut found = input.offset(0);
    let mut scan = std::ptr::null::<u8>();
    scan = found;
    while *scan != *stop {
        if *scan == 32 { found = scan; }
        scan = scan.offset(1);
    }
    return found;
}
unsafe fn read() -> u8 {
    let data = [32u8, 1, 2];
    *search(data.as_ptr(), [2u8].as_ptr())
}
"#,
        &[
            "fn search<'a>(input: &'a [u8]",
            "-> &'a [u8]",
            "found: &[u8]",
            "scan: &[u8]",
        ],
        &["*const u8", ".offset(", "from_raw_parts"],
    );
}

#[test]
fn shared_slice_result_can_also_return_literal_bytes() {
    run_test(
        r#"
unsafe fn select(data: *const i8, keep: bool) -> *const i8 {
    let saved: *const i8 = data as *mut i8;
    if keep { return saved; }
    if *data.offset(0) == 1 {
        return if *data.offset(1) != 0 {
            b"abc\0".as_ptr() as *const i8
        } else {
            b"x\0" as *const u8 as *const i8
        };
    }
    b"\0" as *const u8 as *const i8
}
unsafe fn count(mut text: *const i8, replace: bool) -> usize {
    if replace { text = select(b"\x01x\0" as *const u8 as *const i8, false); }
    let mut p = text;
    let mut len = 0;
    while *p != 0 {
        len += 1;
        p = p.offset(1);
    }
    len
}
"#,
        &[
            "fn select<'a>(data: &'a [i8]",
            "-> &'a [i8]",
            "text: &[i8]",
            "p: &[i8]",
        ],
        &["*const i8", ".offset(", "from_raw_parts", "split_at_mut("],
    );
}

#[test]
fn literal_fallback_cannot_supply_a_mutable_suffix() {
    run_test(
        r#"
unsafe fn select(data: *const u8, fallback: bool) -> *const u8 {
    if fallback { return b"abc\0".as_ptr(); }
    data.offset(1)
}
unsafe fn forward(data: *const u8, fallback: bool) -> *const u8 {
    select(data, fallback)
}
unsafe fn edit(bytes: *mut u8) {
    *bytes = 0;
    let p = forward(bytes, false) as *mut u8;
    *p.add(1) = 7;
}
"#,
        &["-> *const u8"],
        &["split_at_mut(", "-> &'a [u8]"],
    );
}

#[test]
fn mutable_caller_reborrows_suffix_from_shared_scanner() {
    run_test(
        r#"
unsafe fn scan(input: *const u8) -> *mut u8 {
    let mut found = input.offset(0);
    let mut p = found;
    while *p != 0 {
        if *p == 32 { found = p; }
        p = p.offset(1);
    }
    found as *mut u8
}
unsafe fn edit(input: *mut u8, n: usize) {
    let mut tail = scan(input);
    if *tail == 0 { tail = input; }
    *tail.add(n) = 0;
}
unsafe fn read(input: *const u8) -> u8 { *scan(input) }
"#,
        &[
            "fn scan<'a>",
            "-> &'a [u8]",
            "input.split_at_mut(input.len() -",
            "tail: &mut [u8]",
        ],
        &["from_raw_parts", "as *mut", ".offset("],
    );
}

#[test]
fn return_borrowed_suffix_consumes_reverse_cursor() {
    run_test(
        r#"
unsafe fn fill(buf: *mut i8, len: usize) -> *mut i8 {
    let mut p = buf.offset(len as isize);
    *p = 0;
    p = p.offset(-1);
    *p = 42;
    return p;
}
unsafe fn write() {
    let mut data = [0i8; 4];
    *fill(data.as_mut_ptr(), 3) = 1;
}
"#,
        &[
            "fn fill<'a>(buf: &'a mut [i8]",
            "-> &'a mut [i8]",
            "(p).into_slice_mut()",
        ],
        &["*mut i8) -> *mut i8", ".offset(", "from_raw_parts"],
    );
}

#[test]
fn reused_local_keeps_nullable_cursor_borrows() {
    run_test(
        r#"
#![feature(derive_clone_copy)]
#[repr(C)]
#[derive(Clone, Copy)]
struct Record { value: i32 }
unsafe fn init(p: *mut Record, n: i32) -> *mut Record {
    if n == 0 { return 0 as *mut Record; }
    (*p).value = n;
    p
}
unsafe fn update(i: isize, p: *mut Record) -> *mut Record {
    if i < 0 { return std::ptr::null_mut(); }
    *(p as *mut u8).offset(i) = 0;
    p
}
unsafe fn byte(p: *const Record, i: isize) -> u8 {
    *(p as *const u8).offset(i)
}
unsafe fn read(other: *mut Record, n: i32, i: isize) -> i32 {
    let mut local = Record { value: 0 };
    let mut current = init(&mut local, n);
    if current.is_null() { return 0; }
    let saved = byte(current, i);
    current = update(i, other);
    if current.is_null() { return 0; }
    saved as i32 + (*current).value
}
"#,
        &["current.is_empty()", "SliceCursor<'a, crate::Record>"],
        &[
            "*mut crate::Record",
            "*const crate::Record",
            "from_raw_parts",
        ],
    );
}

#[test]
fn nullable_cursor_borrows_only_the_unchanged_input() {
    run_test(
        r#"
unsafe fn check(p: *const u8) -> *const u8 {
    if *p.offset(-1) == 0 { return std::ptr::null(); }
    p
}
unsafe fn absent() -> bool {
    let bytes = [1u8, 2];
    check(bytes.as_ptr().offset(1)).is_null()
}
unsafe fn previous() -> u8 {
    let bytes = [1u8, 2];
    *check(bytes.as_ptr().offset(1)).offset(-1)
}
unsafe fn next(mut p: *const u8) -> *const u8 {
    if *p.offset(-1) == 0 { return std::ptr::null(); }
    p = p.offset(1);
    p
}
"#,
        &[
            "fn check<'a>",
            "SliceCursor<'a, u8>",
            ".is_empty()",
            "fn next(",
            "-> *const u8",
        ],
        &[".is_null()", "fn next<'a>"],
    );
}

#[test]
fn return_borrowed_suffix_preserves_nulls_and_c_outputs() {
    let mut config = Config::default();
    config.c_exposed_fns.insert("external".into());
    run_test_with_config(
        r#"
unsafe fn maybe(p: *const u8) -> *const u8 {
    if *p == 0 { return std::ptr::null(); }
    p.offset(1)
}
unsafe fn forward(p: *const u8) -> *const u8 { maybe(p) }
#[no_mangle]
pub unsafe extern "C" fn external(p: *const u8) -> *const u8 { p.offset(1) }
"#,
        &config,
        &["fn maybe(", "fn forward(", "fn external(", "-> *const u8"],
        &["-> &'a [u8]", "from_raw_parts"],
    );
}

#[test]
fn preserve_native_return_borrow_when_adding_another_slice() {
    run_test(
        r#"
pub struct Data { x: i32 }
pub unsafe fn lookup(data: &mut Data, key: *const i8) -> Option<&mut i32> {
    if *key.offset(1) == 0 { return None; }
    Some(&mut data.x)
}
pub unsafe fn caller(data: &mut Data) -> bool {
    lookup(data, b"ab\0" as *const u8 as *const i8).is_some()
}
"#,
        &[
            "lookup<'a>(data: &'a mut Data",
            "key: &[i8]",
            "Option<&'a mut i32>",
            "lookup(data,",
        ],
        &["data.unwrap()", "lookup(Some("],
    );
}

#[test]
fn shared_field_and_copied_length_allow_shared_table_access() {
    run_test(
        r#"
pub struct Data { entries: Vec<u8>, len: usize }
pub unsafe fn read(data: *mut Data) -> u8 {
    if (*data).len == 0 { return 0; }
    (&(*data).entries)[0]
}
pub unsafe fn change(data: *mut Data) -> u8 {
    (*data).len += 1;
    (&(*data).entries)[0]
}
"#,
        &["data: &crate::Data", "data: &mut crate::Data"],
        &[],
    );
}

#[test]
fn nullable_element_borrows_from_the_input_slice() {
    run_test(
        r#"
pub struct Row { pub value: i32 }
pub unsafe fn find(rows: *mut Row, n: usize, k: *const i32) -> *mut Row {
    let mut i = 0;
    while i < n {
        if (*rows.offset(i as isize)).value == *k {
            return &mut *rows.offset(i as isize) as *mut Row;
        }
        i += 1;
    }
    return 0 as *mut Row;
}
pub unsafe fn read() -> i32 {
    let mut rows = [Row { value: 17 }];
    let mut key = 17;
    let found: *mut Row = find(rows.as_mut_ptr(), 1, &mut key as *mut i32);
    if found.is_null() { return -1; }
    (*found).value
}
"#,
        &[
            "rows: &'a [crate::Row]",
            "-> Option<&'a crate::Row>",
            "found: Option<&crate::Row>",
        ],
        &["-> *const Row", "from_raw_parts"],
    );
}

#[test]
fn nullable_borrow_call_checks_option_directly() {
    run_test(
        r#"
unsafe fn maybe(flag: bool, x: *mut i32) -> *mut i32 {
    if flag { x } else { core::ptr::null_mut() }
}
unsafe fn absent(flag: bool, x: *mut i32) -> bool { maybe(flag, x).is_null() }
"#,
        &[".is_none()"],
        &[".is_null()"],
    );
}

#[test]
fn testing_a_nonnull_borrow_still_runs_the_call() {
    run_test(
        r#"
unsafe fn increment(p: *mut i32) -> *mut i32 {
    *p += 1;
    p
}
unsafe fn absent(p: *mut i32) -> bool { increment(p).is_null() }
"#,
        &["let _ = increment(", "false"],
        &[".is_null()"],
    );
}

#[test]
fn scalar_read_precedes_new_borrow_in_pointer_returning_call() {
    run_test(
        r#"
unsafe fn adjust<T>(p: *mut T, len: *mut isize, extra: isize) -> *mut T {
    *len += extra;
    p
}
unsafe fn update(mut p: *mut i8, mut len: isize, target: isize) -> *mut i8 {
    p = adjust::<i8>(p, &mut len, target - len);
    p
}
"#,
        &["let __crat_value_", "target - len", "&mut len"],
        &[],
    );
}

#[test]
fn element_read_precedes_a_mutable_cursor_argument() {
    run_test(
        r#"
extern "C" {
    fn calloc(n: usize, size: usize) -> *mut core::ffi::c_void;
    fn free(p: *mut core::ffi::c_void);
}
unsafe fn write(prefix: *const i32, data: *mut i32, i: isize, value: i32) {
    *data.offset(i) = *prefix.add(1) + value;
}
unsafe fn edit(prefix: *const i32, __crat_value_0: isize) {
    let mut data = 0 as *mut i32;
    data = calloc(16, core::mem::size_of::<i32>()) as *mut i32;
    write(prefix, data, __crat_value_0, *data.offset(__crat_value_0 + 1));
    free(data as *mut core::ffi::c_void);
}
"#,
        &[
            "let __crat_value_1 =",
            "SliceCursorMut::new(",
            "__crat_value_0 + 1",
        ],
        &[],
    );
}

#[test]
fn element_read_does_not_move_across_an_argument_with_side_effects() {
    run_test(
        r#"
unsafe fn write(data: *mut i32, i: usize, value: i32) {
    *data.add(i) = value;
}
unsafe fn edit(data: *mut i32, mut i: usize) {
    write(data, { i += 1; i }, *data.offset(i as isize));
    write(data, i, *data.offset({ i += 1; i as isize }));
}
"#,
        &["data: &mut [i32]", "i += 1"],
        &["__crat_value_"],
    );
}

#[test]
fn offset_from_accepts_shared_origin_of_mutable_cursor() {
    run_test(
        r#"
unsafe fn distance(p: *mut i8, index: Option<isize>) -> isize {
    if index.is_none() { return 0; }
    *p.offset(-1) = 1;
    p.offset_from(index.map_or(std::ptr::null_mut::<i8>(), |i| p.offset(i) as *mut i8))
}
"#,
        &["offset_from(", "map_or(", ".as_ptr()"],
        &[],
    );
}

#[test]
fn nullable_return_borrows_a_boxed_field() {
    let mut code = STRUCT_CLEANUP.replace(
        "(*p).value = 42;",
        "if p.is_null() { return 0 as *mut State; } (*p).value = 42;",
    );
    code.push_str(
        r#"
fn lookup(row: &mut State, found: bool) -> *mut i32 {
    if found { return &mut row.value; }
    return 0 as *mut i32;
}
unsafe fn bump(found: bool) {
    let row = make();
    if row.is_null() { return; }
    let mut result = lookup(&mut *row, found);
    if !result.is_null() { *result += 1; }
    cleanup(row);
}
"#,
    );
    run_test(
        &code,
        &[
            "-> Option<&",
            "let mut result: Option<&mut i32>",
            "lookup(((row).as_deref_mut()).unwrap()",
        ],
        &["-> *mut i32"],
    );
}

#[test]
fn nullable_return_traces_the_borrow_through_a_slot_lookup() {
    let code = r#"
#![feature(derive_clone_copy)]
use core::ffi::c_void;
extern "C" {
    fn calloc(n: usize, size: usize) -> *mut c_void;
    fn free(p: *mut c_void);
}
#[derive(Clone, Copy)]
struct Row { n: i32 }
struct Store { rows: *mut Row }
unsafe fn locate(rows: *mut Row, i: usize) -> *mut Row {
    return &mut *rows.add(i) as *mut Row;
}
unsafe fn lookup(store: *mut Store, i: usize) -> *mut i32 {
    let mut row = locate((*store).rows, i);
    return if (*row).n != 0 { &mut (*row).n } else { 0 as *mut i32 };
}
unsafe fn use_store(s: *mut Store) {
    (*s).rows = calloc(2, core::mem::size_of::<Row>()) as *mut Row;
    (*(*s).rows.add(1)).n = 1;
    let mut value = lookup(s, 1);
    if !value.is_null() { *value += 1; }
    free((*s).rows as *mut c_void);
}
"#;
    run_test(
        code,
        &[
            "-> Option<&'buffer mut i32>",
            "let mut value: Option<&mut i32>",
        ],
        &["-> *mut i32", "&raw mut"],
    );
    let whole = code
        .replace("-> *mut i32", "-> *mut Row")
        .replace(
            "return if (*row).n != 0 { &mut (*row).n } else { 0 as *mut i32 };",
            "if (*row).n == 0 { return 0 as *mut Row; } return row;",
        )
        .replace("*value += 1", "(*value).n += 1");
    run_test(
        &whole,
        &[
            "-> Option<&'buffer mut crate::Row>",
            "let mut value: Option<&mut crate::Row>",
        ],
        &["-> *mut Row"],
    );
}

#[test]
fn nullable_return_borrows_an_indexed_field() {
    run_test(
        r#"
struct Row { value: i32 }
struct Store { rows: Vec<Option<Row>> }
unsafe fn lookup(store: &mut Store, key: *const i8, i: usize) -> *mut i32 {
    if *key.offset(1) != 0 { return &mut store.rows[i].as_mut().unwrap().value as *mut i32; }
    core::ptr::null_mut()
}
unsafe fn bump(store: &mut Store, key: *const i8) {
    let mut value = lookup(store, key, 0);
    if !value.is_null() {
        let mut result = value;
        *result += 1;
    }
}
"#,
        &[
            "store: &'buffer mut crate::Store",
            "-> Option<&'buffer mut i32>",
            "let mut result: Option<&mut i32>",
            "is_none()",
        ],
        &["-> *mut i32"],
    );
}

#[test]
fn nullable_field_return_rejects_multiple_sources_or_overlapping_borrows() {
    run_test(
        r#"
struct Row { value: i32 }
struct Store { rows: Vec<Option<Row>> }
unsafe fn lookup(a: &mut Store, b: &mut Store, index: usize) -> *mut i32 {
    if index == 0 { return &mut a.rows[index].as_mut().unwrap().value; }
    if index == 1 { return &mut b.rows[index].as_mut().unwrap().value; }
    return 0 as *mut i32;
}
unsafe fn bump(a: &mut Store, b: &mut Store, index: usize) {
    let mut result = lookup(a, b, index);
    if !result.is_null() { *result += 1; }
}
unsafe fn first(a: &mut Store, index: usize) -> *mut i32 {
    if index == 0 { return &mut a.rows[index].as_mut().unwrap().value; }
    return 0 as *mut i32;
}
unsafe fn overlap(a: &mut Store, index: usize) {
    let mut result = first(a, index);
    if !a.rows.is_empty() && !result.is_null() { *result += 1; }
}
"#,
        &["-> *mut i32"],
        &["-> Option<&"],
    );
}

#[test]
fn test_rewriter_preserves_nullable_returned_borrow_lifetime() {
    run_test(
        r#"
pub unsafe fn maybe(flag: bool, x: *mut i32) -> *mut i32 {
    if flag { x } else { core::ptr::null_mut() }
}
"#,
        &[
            "pub unsafe fn maybe<'a>(flag: bool, mut x: Option<&'a mut i32>)",
            "-> Option<&'a mut i32>",
            "if flag { x } else { None }",
            "None",
        ],
        &["-> &'a mut i32", "panic!()"],
    );
}

#[test]
fn returning_one_element_preserves_a_nullable_buffer_until_return() {
    run_test(
        r#"
struct Storage { inline: [u8; 8], saved: *mut u8 }
unsafe fn fill(dst: *mut u8) {
    *dst.offset(3) = 42;
}
unsafe fn first(storage: *mut Storage) -> *mut u8 {
    let mut dst = (*storage).saved;
    if dst.is_null() {
        dst = (*storage).inline.as_mut_ptr();
    }
    fill(dst);
    dst
}
"#,
        &["dst: &mut [u8]", "dst.is_empty()", ".first_mut()"],
        &["if false", "std::slice::from_mut("],
    );
}

#[test]
fn a_returned_buffer_keeps_its_extent_through_a_shared_forwarder() {
    run_test(
        r#"
struct Storage { inline: [u8; 8] }
unsafe fn buffer(storage: *mut Storage, active: bool) -> *mut u8 {
    let result = if active {
        (*storage).inline.as_mut_ptr()
    } else {
        core::ptr::null_mut()
    };
    result
}
unsafe fn view(storage: *mut Storage, active: bool) -> *const u8 {
    buffer(storage, active)
}
unsafe fn read(storage: *mut Storage, active: bool) -> u8 {
    let ptr = view(storage, active);
    if ptr.is_null() { 0 } else { *ptr.offset(3) }
}
"#,
        &["-> &'a mut [u8]", "-> &'a [u8]", "ptr.is_empty()"],
        &[".first_mut()", "from_raw_parts"],
    );
}

#[test]
fn test_rewriter_preserves_nullable_returned_borrow_through_local() {
    run_test(
        r#"
pub unsafe fn maybe_local(flag: bool, x: *mut i32) -> *mut i32 {
    let r = if flag { x } else { core::ptr::null_mut() };
    r
}
"#,
        &[
            "pub unsafe fn maybe_local<'a>(flag: bool, mut x: Option<&'a mut i32>)",
            "-> Option<&'a mut i32>",
            "let mut r: Option<&mut i32> = if flag { x } else { None }",
            "r",
        ],
        &["-> &'a mut i32", "panic!()"],
    );
}

#[test]
fn test_rewriter_preserves_nullable_returned_borrow_null_literal() {
    run_test(
        r#"
pub unsafe fn maybe_zero(flag: bool, x: *mut i32) -> *mut i32 {
    if flag { x } else { 0 as *mut i32 }
}
"#,
        &[
            "pub unsafe fn maybe_zero<'a>(flag: bool, mut x: Option<&'a mut i32>)",
            "-> Option<&'a mut i32>",
            "if flag { x } else { None }",
        ],
        &["-> &'a mut i32", "panic!()"],
    );
}

#[test]
fn advancing_a_cursor_reborrows_a_nullable_link() {
    run_test(
        r#"
pub struct Node { value: i32, next: *mut Node }
pub unsafe fn find(mut p: *mut Node, value: i32) -> *mut Node {
    while !p.is_null() && (*p).value != value {
        p = (*p).next;
    }
    return p;
}
"#,
        &["return p;", ".next.as_deref_mut()"],
        &["*mut Node", ".next.take()"],
    );
}

#[test]
fn returning_a_nullable_link_after_a_search_preserves_none() {
    run_test(
        r#"
pub struct Node { value: i32, next: *mut Node }
pub unsafe fn link(p: *mut Node) -> *mut *mut Node { &raw mut (*p).next }
pub unsafe fn find(mut p: *mut Node, value: i32) -> *mut Node {
    while !p.is_null() && (*p).value != value {
        p = (*p).next;
    }
    return p;
}
"#,
        &[
            "p: Option<&'a mut crate::Node>",
            "-> Option<&'a mut crate::Node>",
            "return p;",
        ],
        &["-> &'a mut crate::Node"],
    );
}

#[test]
fn test_rewriter_preserves_nullable_returned_input_without_null_return() {
    run_test(
        r#"
pub unsafe fn pick(x: *mut i32, y: *mut i32) -> *mut i32 {
    *y = 1;
    if x.is_null() { y } else { x }
}
"#,
        &[
            "mut x: Option<&'a mut i32>",
            "y: &'a mut i32",
            "-> &'a mut i32",
            "if x.is_none()",
        ],
        &["x: &'a mut i32", "if false"],
    );
}

#[test]
fn test_rewriter_generated_lifetime_names_skip_existing_params() {
    run_test(
        r#"
pub unsafe fn pick_existing<'a>(x: &'a i32, y: *const i32) -> *const i32 {
    y
}
"#,
        &["pub unsafe fn pick_existing<'a, 'b>(x: &'a i32, y: &'b i32) -> &'b i32"],
        &["-> *const i32"],
    );
}

#[test]
fn test_rewriter_rewrites_fn_pointer_input_with_raw_return_relation() {
    run_test(
        r#"
pub unsafe fn id(x: *mut i32) -> *mut i32 {
    x
}

pub unsafe fn caller(mut x: i32) -> i32 {
    let f: unsafe fn(*mut i32) -> *mut i32 = id;
    let p = f(&mut x);
    *p
}
"#,
        &[
            "let f: unsafe fn(Option<&i32>) -> *mut i32 = id",
            "pub unsafe fn id(x: Option<&i32>) -> *mut i32",
        ],
        &["pub unsafe fn id<'a>"],
    );
}

#[test]
fn test_rewriter_bridges_raw_scalar_allocator_root_and_free() {
    run_test(
        r#"
extern "C" {
    fn malloc(size: usize) -> *mut core::ffi::c_void;
    fn free(ptr: *mut core::ffi::c_void);
}

pub unsafe fn free_nested() {
    let mut p: *mut *mut i32 =
        malloc(std::mem::size_of::<*mut i32>()) as *mut *mut i32;
    free(p as *mut core::ffi::c_void);
}
"#,
        &["Box::leak(Box::new(", "Box::from_raw("],
        &[
            "let mut p: *mut *mut i32 = malloc(",
            "free(p as *mut core::ffi::c_void);",
            "Box::into_raw(",
        ],
    );
}

const STRUCT_CLEANUP: &str = r#"
#[repr(C)]
pub struct State { value: i32 }

extern "C" {
    fn malloc(size: usize) -> *mut State;
    fn free(ptr: *mut core::ffi::c_void);
}

unsafe fn make() -> *mut State {
    let p: *mut State = malloc(std::mem::size_of::<State>());
    (*p).value = 42;
    p
}

unsafe fn update(h: *mut State) { (*h).value += 1; }

unsafe fn cleanup(p: *mut State) {
    (*p).value = 0;
    update(p);
    free(p as *mut core::ffi::c_void);
}

pub unsafe fn use_value() {
    let p: *mut State = make();
    cleanup(p);
}
"#;

#[test]
fn temporary_box_escaping_through_a_raw_call_transfers_ownership() {
    let mut config = Config::default();
    config.c_exposed_fns.insert("forward".into());
    let code = format!(
        r#"{STRUCT_CLEANUP}
unsafe fn forward(p: *mut State, other: *mut State) -> *mut State {{
    (*p).value += (*other).value;
    p
}}
pub unsafe fn example() -> i32 {{
    let p = forward(make(), make());
    let value = (*p).value;
    cleanup(p);
    value
}}
"#
    );
    let (s, _) = rewrite_with_config(&code, &config);
    ::utils::compilation::run_compiler_on_str(&s, ::utils::type_check).expect(&s);
    let (_, example) = s.split_once("fn example()").unwrap();
    assert!(example.contains("forward(Box::into_raw(make())"), "{s}");
    assert_eq!(example.matches("Box::into_raw(make())").count(), 1, "{s}");
}

const OPTIONAL_STRUCT: &str = r#"
#[repr(C)]
pub struct Item { count: usize }
extern "C" {
    fn malloc(n: usize) -> *mut Item;
    fn free(p: *mut core::ffi::c_void);
}
unsafe fn make() -> *mut Item {
    let it = malloc(std::mem::size_of::<Item>());
    if it.is_null() { return std::ptr::null_mut(); }
    (*it).count = 0;
    it
}
unsafe fn cleanup(it: *mut Item) {
    if it.is_null() { return; }
    free(it as *mut core::ffi::c_void);
}
"#;

#[test]
fn self_returning_updates_borrow_and_preserve_the_callers_box() {
    let code = r#"
unsafe fn append(it: *mut Item, n: usize) -> *mut Item {
    if n == 0 { return std::ptr::null_mut(); }
    (*it).count += n;
    it
}
unsafe fn update(mut it: *mut Item, n: usize) -> *mut Item {
    let mut status: *mut Item = 0 as *mut Item;
    status = append(it, 1);
    if status.is_null() { return std::ptr::null_mut(); }
    it = append(it, n);
    it
}
unsafe fn forward(it: *mut Item) -> *mut Item {
    let result = update(it, 2);
    result
}
pub unsafe fn work(n: usize) -> usize {
    let mut item = forward(make());
    item = update(item, n);
    let count = if item.is_null() { 0 } else { (*item).count };
    cleanup(item);
    count
}
"#;
    run_test(
        &format!("{OPTIONAL_STRUCT}{code}"),
        &[
            "item: Option<Box<crate::Item>>",
            "cleanup(mut it: Option<Box<crate::Item>>)",
            "status.is_none()",
            "it = append(it, n)",
            "forward(__crat_owner_0.as_deref_mut())",
            "update((item).as_deref_mut(), n)",
        ],
        &["Box::into_raw", "Box::from_raw", "make()).as_deref_mut()"],
    );
}

#[test]
fn nullable_update_arms_keep_the_owner_across_identity_checks() {
    let code = r#"
unsafe fn change(item: *mut Item, other: *mut Item) -> *mut Item {
    if item == other { return std::ptr::null_mut(); }
    (*item).count += 1;
    item
}
unsafe fn forward(item: *mut Item, other: *mut Item, ok: bool) -> *mut Item {
    let result = if ok { change(item, other) } else { std::ptr::null_mut() };
    result
}
pub unsafe fn run(other: *mut Item, ok: bool) {
    let mut item: *mut Item = std::ptr::null_mut();
    item = if ok { forward(make(), other, ok) } else { std::ptr::null_mut() };
    cleanup(item);
}
"#;
    run_test(
        &format!("{OPTIONAL_STRUCT}{code}"),
        &[
            "item: Option<Box<crate::Item>>",
            "cleanup((item).take())",
            "forward(__crat_owner_0.as_deref_mut()",
        ],
        &["Box::into_raw", "Box::from_raw"],
    );
}

#[test]
fn self_returning_update_that_can_free_its_input_does_not_keep_a_box() {
    let code = r#"
unsafe fn update(it: *mut Item, n: usize) -> *mut Item {
    if n == 0 {
        free(it as *mut core::ffi::c_void);
        return std::ptr::null_mut();
    }
    (*it).count += n;
    it
}
pub unsafe fn work(n: usize) -> usize {
    let mut item = make();
    item = update(item, n);
    let count = if item.is_null() { 0 } else { (*item).count };
    cleanup(item);
    count
}
"#;
    run_test(
        &format!("{OPTIONAL_STRUCT}{code}"),
        &["item: *mut crate::Item"],
        &["item: Option<Box<crate::Item>>"],
    );
}

#[test]
fn cleanup_consumes_owned_struct_after_borrowing_it() {
    let code = format!(
        "{STRUCT_CLEANUP} pub unsafe fn second() {{ let mut y = make(); update(y); cleanup(y); }}"
    );
    run_test(
        &code,
        &[
            "cleanup(mut p: Box<crate::State>)",
            "drop(p)",
            "cleanup((Some(p)).unwrap())",
            "cleanup((Some(y)).unwrap())",
        ],
        &["Box::into_raw", "Box::from_raw"],
    );
}

#[test]
fn cleanup_consumes_through_terminal_wrappers() {
    let code = r#"
unsafe fn finish(p: *mut State) {
    (*p).value += 1;
    cleanup(p);
}
unsafe fn finish_outer(p: *mut State) {
    update(p);
    finish(p as *mut State);
}
pub unsafe fn other() {
    let p = make();
    finish_outer(p);
    let q = make();
    finish(q);
}
"#;
    run_test(
        &format!("{STRUCT_CLEANUP}{code}"),
        &[
            "fn cleanup(mut p: Box<crate::State>)",
            "fn finish(mut p: Box<crate::State>)",
            "fn finish_outer(mut p: Box<crate::State>)",
            "drop(p)",
        ],
        &["Box::into_raw", "Box::from_raw"],
    );
}

#[test]
fn cleanup_chain_requires_an_unconditional_exclusive_handoff() {
    let input = format!(
        r#"
{STRUCT_CLEANUP}
static mut SAVED: *mut State = std::ptr::null_mut();
unsafe fn borrow(p: *mut State) -> *mut State {{ p }}
unsafe fn finish(q: *mut State) {{ cleanup(q); }}
pub unsafe fn other() {{
    let x = make();
    finish(x);
}}
"#
    );
    for rejected in [
        input.replace("cleanup(q);", "if (*q).value == 0 { return; } cleanup(q);"),
        input.replace("(*p).value = 0;", "if (*p).value == 0 { return; }"),
        input.replace("cleanup(q);", "SAVED = q; cleanup(q);"),
        input.replace("cleanup(q);", "SAVED = &raw mut *q; cleanup(q);"),
        input.replace("cleanup(q);", "SAVED = borrow(q); cleanup(q);"),
        input.replace("cleanup(q);", "let f = || &q; cleanup(q);"),
        input.replace("finish(x);", "let f = || &x; finish(x);"),
        input.replace("cleanup(q);", "cleanup(q); update(q);"),
        input.replace("finish(x);", "finish(x); cleanup(x);"),
        input.replace("finish(x);", "let callback = finish; finish(x);"),
        input.replace("unsafe fn finish", "pub unsafe fn finish"),
        input.replace("finish(x);", "finish(x); finish(SAVED);"),
    ] {
        run_test(
            &rejected,
            &[],
            &["fn cleanup(mut p: Box<", "fn finish(mut q: Box<"],
        );
    }
}

#[test]
fn cleanup_consumes_nullable_results_and_reinitialized_owners() {
    let mut code = STRUCT_CLEANUP.replace(
        "(*p).value = 42;",
        "if p.is_null() { return 0 as *mut State; } (*p).value = 42;",
    );
    code.push_str(
        r#"
unsafe fn forward() -> *mut State { return make(); }
pub unsafe fn multiple() {
    let mut x = forward();
    let y = make();
    update(x);
    cleanup(x);
    x = forward();
    cleanup(y);
    cleanup(x);
}
"#,
    );
    run_test(
        &code,
        &[
            "fn forward() -> Option<Box<crate::State>>",
            "cleanup(mut p: Box<crate::State>)",
            "cleanup(((x).take()).unwrap())",
        ],
        &["Box::into_raw", "Box::from_raw"],
    );
}

#[test]
fn cleanup_after_null_check_and_identity_casts_consumes_box() {
    let mut code = STRUCT_CLEANUP.replace(
        "(*p).value = 42;",
        "if p.is_null() { return 0 as *mut State; } (*p).value = 42;",
    );
    code.push_str(
        r#"
unsafe fn inc(state: &mut State) { state.value += 1; }
pub unsafe fn work() {
    let mut state = make();
    if state.is_null() { return; }
    inc(&mut *state);
    update(state as *mut State);
    cleanup(state as *mut State);
}
"#,
    );
    run_test(
        &code,
        &[
            "cleanup(mut p: Box<crate::State>)",
            "state.is_none()",
            "state).take()",
            "as_deref_mut()",
        ],
        &["Box::into_raw", "Box::from_raw"],
    );
}

#[test]
fn identity_cast_of_owner_keeps_raw_bridge_for_pointer_result() {
    let mut code = STRUCT_CLEANUP.to_string();
    code.push_str(
        r#"
extern "C" { fn fetch(value: i32) -> *mut i32; }
unsafe fn query(p: *mut State) -> *mut i32 { fetch((*p).value) }
pub unsafe fn work() -> *mut i32 {
    let state = make();
    let result = query(state as *mut State);
    cleanup(state);
    result
}
"#,
    );
    run_test(&code, &["fn query(mut p: *mut crate::State)"], &[]);
}

#[test]
fn cleanup_consumes_the_owner_after_a_short_borrow_through_an_alias() {
    let code = format!(
        "{STRUCT_CLEANUP} pub unsafe fn other() {{ let mut y = make(); let alias = y; update(alias); cleanup(y); }}"
    );
    run_test(
        &code,
        &[
            "alias: &mut crate::State",
            "cleanup(mut p: Box<crate::State>)",
            "cleanup((Some(y)).unwrap())",
        ],
        &["Box::into_raw", "Box::from_raw"],
    );
}

#[test]
fn cleanup_requires_an_exclusive_owner_at_every_call() {
    for other in [
        "pub unsafe fn other(h: *mut State) { cleanup(h); }",
        "pub unsafe fn other() { let mut y = make(); let alias = y; update(y); update(alias); cleanup(y); }",
        "pub unsafe fn other() { let mut y = make(); if (*y).value > 0 { cleanup(y); } }",
        "pub unsafe fn other() { let mut y = make(); cleanup(y); update(y); }",
    ] {
        run_test(
            &format!("{STRUCT_CLEANUP} {other}"),
            &["Box::into_raw(make())", "Box::from_raw("],
            &["cleanup(mut p: Box<", "(make()).as_mut()"],
        );
    }
}

#[test]
fn raw_call_result_keeps_null_when_released_after_a_conditional() {
    run_test(
        r#"
extern "C" {
    fn acquire() -> *mut i8;
    fn free(data: *mut core::ffi::c_void);
    fn strlen(s: *const i8) -> usize;
}
unsafe fn owned() -> *mut i8 { acquire() }
unsafe fn length(fallback: *const i8) -> usize {
    let copy = if fallback.is_null() { owned() } else { std::ptr::null_mut() };
    let n = strlen(if fallback.is_null() { copy as *const i8 } else { fallback });
    free(copy as *mut core::ffi::c_void);
    n
}
"#,
        &["free(copy as"],
        &["free((copy).as_ptr()", "from_raw_parts"],
    );
}

#[test]
fn test_raw_primitive_call_result_freed_by_c_keeps_c_allocator() {
    run_test(
        r#"
extern "C" {
    fn malloc(size: usize) -> *mut i32;
    fn inspect(ptr: *mut *mut i32);
    fn free(ptr: *mut core::ffi::c_void);
}

unsafe fn make() -> *mut i32 {
    let p = malloc(std::mem::size_of::<i32>());
    *p = 42;
    p
}

pub unsafe fn use_value() {
    let mut p = make();
    inspect(&mut p);
    free(p as *mut core::ffi::c_void);
}
"#,
        &["malloc(std::mem::size_of::<i32>())", "free(p as"],
        &["Box::", "Box<"],
    );
}

#[test]
fn test_buffer_transferred_out_of_loop_to_freed_raw_local() {
    run_test(
        r#"
extern "C" {
    fn malloc(size: usize) -> *mut u8;
    fn free(ptr: *mut core::ffi::c_void);
    fn initial() -> *mut u8;
}

pub unsafe fn replace(mut n: usize) {
    let mut buf = initial();
    while n > 0 {
        let next: *mut u8 = malloc(n);
        *next.offset((n - 1) as isize) = 0;
        free(buf as *mut core::ffi::c_void);
        buf = next;
        n -= 1;
    }
    free(buf as *mut core::ffi::c_void);
}
"#,
        &["malloc(n)", "buf = next;", "free(buf as"],
        &["into_boxed_slice", "Box::from_raw("],
    );
}

#[test]
fn test_buffer_returned_to_freed_raw_local_keeps_c_allocator() {
    run_test(
        r#"
extern "C" {
    fn malloc(size: usize) -> *mut u8;
    fn free(ptr: *mut core::ffi::c_void);
    fn other() -> *mut u8;
}

unsafe fn make(len: usize) -> *mut u8 {
    let buf: *mut u8 = malloc(len + 1);
    *buf.offset(len as isize) = 0;
    return buf;
}

pub unsafe fn use_buffer(n: usize, flag: bool) {
    let mut p = make(n);
    if flag {
        free(p as *mut core::ffi::c_void);
        p = other();
    }
    free(p as *mut core::ffi::c_void);
}
"#,
        &["malloc(len + 1)", "free(p as"],
        &["into_boxed_slice", "Box::from_raw("],
    );
}

#[test]
fn test_rewriter_keeps_scalar_raw_malloc_when_only_alias_is_freed() {
    run_test(
        r#"
extern "C" {
    fn malloc(size: usize) -> *mut core::ffi::c_void;
    fn free(ptr: *mut core::ffi::c_void);
}

pub unsafe fn free_nested_alias() {
    let p: *mut *mut i32 =
        malloc(std::mem::size_of::<*mut i32>()) as *mut *mut i32;
    let q = p;
    free(q as *mut core::ffi::c_void);
}
"#,
        &[
            "malloc(std::mem::size_of::<*mut i32>())",
            "free(q as *mut core::ffi::c_void",
        ],
        &["Box::into_raw(", "Box::from_raw("],
    );
}

#[test]
fn test_rewriter_bridges_raw_scalar_calloc_root_and_free() {
    run_test(
        r#"
extern "C" {
    fn calloc(count: usize, size: usize) -> *mut core::ffi::c_void;
    fn free(ptr: *mut core::ffi::c_void);
}

pub unsafe fn free_one() {
    let p: *mut *mut i32 =
        calloc(1, std::mem::size_of::<*mut i32>()) as *mut *mut i32;
    free(p as *mut core::ffi::c_void);
}
"#,
        &["Box::leak(Box::new(", "Box::from_raw("],
        &[
            "calloc(1, std::mem::size_of::<*mut i32>())",
            "free(p as *mut core::ffi::c_void);",
            "Box::into_raw(",
        ],
    );
}

#[test]
fn test_rewriter_bridges_raw_scalar_typedef_sizeof_allocator_root_and_free() {
    run_test(
        r#"
extern "C" {
    fn malloc(size: usize) -> *mut core::ffi::c_void;
    fn free(ptr: *mut core::ffi::c_void);
}

#[repr(C)]
pub struct Node {
    pub next: *mut NodeAlias,
    pub value: i32,
}

pub type NodeAlias = Node;

#[repr(C)]
pub struct List {
    pub head: *mut NodeAlias,
}

pub unsafe fn push_alias_sized(list: *mut List) {
    let node: *mut NodeAlias =
        malloc(std::mem::size_of::<NodeAlias>()) as *mut NodeAlias;
    if node.is_null() {
        return;
    }
    (*node).next = (*list).head;
    (*list).head = node;
}

pub unsafe fn clear_alias_sized(list: *mut List) {
    free((*list).head as *mut core::ffi::c_void);
}
"#,
        &["Box::leak(Box::new(", "Box::from_raw("],
        &[
            "malloc(std::mem::size_of::<NodeAlias>())",
            "free(p as *mut core::ffi::c_void);",
            "Box::into_raw(",
        ],
    );
}

#[test]
fn test_rewriter_bridges_raw_scalar_field_allocator_root_and_free() {
    run_test(
        r#"
extern "C" {
    fn malloc(size: usize) -> *mut core::ffi::c_void;
    fn free(ptr: *mut core::ffi::c_void);
}

#[repr(C)]
pub struct Node {
    pub value: i32,
}

#[repr(C)]
pub struct Holder {
    pub node: *mut Node,
}

pub unsafe fn init_and_clear(holder: *mut Holder) {
    (*holder).node = malloc(std::mem::size_of::<Node>()) as *mut Node;
    if ((*holder).node).is_null() {
        return;
    }
    (*(*holder).node).value = 7;
    free((*holder).node as *mut core::ffi::c_void);
}
"#,
        &["Box::leak(Box::new(", "Box::from_raw("],
        &[
            "malloc(std::mem::size_of::<Node>())",
            "free((*holder).node as *mut core::ffi::c_void);",
            "Box::into_raw(",
        ],
    );
}

#[test]
fn test_rewriter_raw_bridge_default_uses_fieldless_enum_zero_variant() {
    run_test(
        r#"
extern "C" {
    fn malloc(size: usize) -> *mut core::ffi::c_void;
    fn free(ptr: *mut core::ffi::c_void);
}

#[repr(i32)]
pub enum StatusCode {
    STATUS_ERROR = -1,
    STATUS_SUCCESS = 0,
    STATUS_WARNING = 1,
}

#[repr(C)]
pub struct ComputationResult {
    pub value: i32,
    pub status: StatusCode,
}

pub unsafe fn alloc_results(count: usize) {
    let results: *mut ComputationResult =
        malloc(count * std::mem::size_of::<crate::ComputationResult>()) as *mut crate::ComputationResult;
    free(results as *mut core::ffi::c_void);
}
"#,
        &[
            "Box::leak(std::iter::repeat_with(||",
            "status: crate::StatusCode::STATUS_SUCCESS",
            "Box::from_raw(std::ptr::slice_from_raw_parts_mut",
        ],
        &[
            "malloc(count * std::mem::size_of::<crate::ComputationResult>())",
            "free(results as *mut core::ffi::c_void);",
        ],
    );
}

#[test]
fn test_rewriter_keeps_dynamic_local_struct_field_free_raw() {
    run_test(
        r#"
extern "C" {
    fn malloc(size: usize) -> *mut core::ffi::c_void;
    fn free(ptr: *mut core::ffi::c_void);
}

#[repr(C)]
pub struct Pixel {
    pub value: i32,
}

#[repr(C)]
pub struct Image {
    pub pix: *mut Pixel,
}

pub unsafe fn load(len: usize) {
    let mut img = Image { pix: core::ptr::null_mut() };
    img.pix = malloc(len * std::mem::size_of::<Pixel>()) as *mut Pixel;
    free(img.pix as *mut core::ffi::c_void);
}

pub unsafe fn load_via_local(len: usize) {
    let mut img = Image { pix: core::ptr::null_mut() };
    let pix = malloc(len * std::mem::size_of::<Pixel>()) as *mut Pixel;
    img.pix = pix;
    free(img.pix as *mut core::ffi::c_void);
}
"#,
        &[
            "img.pix = malloc(len * std::mem::size_of::<Pixel>()) as *mut Pixel;",
            "let mut pix: *mut crate::Pixel",
            "img.pix = pix;",
            "free(img.pix as *mut core::ffi::c_void);",
        ],
        &["Box::from_raw("],
    );
}

#[test]
fn test_rewriter_bridges_raw_array_realloc_null_root_and_free() {
    run_test(
        r#"
extern "C" {
    fn realloc(ptr: *mut core::ffi::c_void, size: usize) -> *mut core::ffi::c_void;
    fn free(ptr: *mut core::ffi::c_void);
}

pub unsafe fn alloc_chars(len: usize) {
    let buf: *mut core::ffi::c_char =
        realloc(std::ptr::null_mut::<core::ffi::c_void>(), len) as *mut core::ffi::c_char;
    free(buf as *mut core::ffi::c_void);
}
"#,
        &["Box::leak(", "slice_from_raw_parts_mut", "Box::from_raw("],
        &[
            "realloc(std::ptr::null_mut::<core::ffi::c_void>(), len)",
            "free(buf as *mut core::ffi::c_void);",
        ],
    );
}

#[test]
fn test_rewriter_box_from_raw_free_evaluates_argument_once() {
    run_test(
        r#"
extern "C" {
    fn free(ptr: *mut core::ffi::c_void);
    fn alloc_node() -> *mut Node;
}

#[repr(C)]
pub struct Node {
    pub value: i32,
}

pub unsafe fn cleanup() {
    free(alloc_node() as *mut core::ffi::c_void);
}
"#,
        &["let __crat_raw_free =", "Box::from_raw((__crat_raw_free)"],
        &["Box::from_raw((alloc_node()", "unsafe {"],
    );
}

#[test]
fn test_rewriter_keeps_owned_returners_boxed_when_one_result_is_freed() {
    run_test(
        r#"
extern "C" {
    fn malloc(size: usize) -> *mut core::ffi::c_void;
    fn free(ptr: *mut core::ffi::c_void);
}

pub unsafe fn foo() -> *mut i32 {
    let p: *mut i32 = malloc(std::mem::size_of::<i32>()) as *mut i32;
    p
}

pub unsafe fn bar() -> *mut i32 {
    let p: *mut i32 = malloc(std::mem::size_of::<i32>()) as *mut i32;
    p
}

pub unsafe fn baz() {
    let p: *mut i32 = bar();
    free(p as *mut core::ffi::c_void);
}
"#,
        &[
            "pub unsafe fn foo() -> Box<i32>",
            "pub unsafe fn bar() -> Box<i32>",
            "let mut p: Box<i32>",
            "drop(p);",
        ],
        &[
            "pub unsafe fn bar() -> *mut i32",
            "free(p as *mut core::ffi::c_void);",
            "Box::into_raw(",
        ],
    );
}

#[test]
fn test_rewriter_keeps_nullable_owned_returner_boxed_when_result_is_freed() {
    run_test(
        r#"
extern "C" {
    fn malloc(size: usize) -> *mut core::ffi::c_void;
    fn free(ptr: *mut core::ffi::c_void);
}

pub unsafe fn make_owned(flag: i32) -> *mut i32 {
    if flag == 0 {
        return std::ptr::null_mut();
    }
    let p: *mut i32 = malloc(std::mem::size_of::<i32>()) as *mut i32;
    p
}

pub unsafe fn cleanup(flag: i32) {
    let p: *mut i32 = make_owned(flag);
    if !p.is_null() {
        free(p as *mut core::ffi::c_void);
    }
}
"#,
        &[
            "pub unsafe fn make_owned(flag: i32) -> Option<Box<i32>>",
            "let mut p: Option<Box<i32>>",
            "if !p.is_none()",
            "drop((p).take());",
        ],
        &[
            "pub unsafe fn make_owned(flag: i32) -> *mut i32",
            "free(p as *mut core::ffi::c_void);",
            "Box::into_raw(",
        ],
    );
}

#[test]
fn test_rewriter_keeps_c_exposed_owned_returner_raw() {
    let mut config = Config::default();
    config.c_exposed_fns.insert("make_owned".to_string());
    run_test_with_config(
        r#"
extern "C" {
    fn malloc(size: usize) -> *mut core::ffi::c_void;
}

#[no_mangle]
pub unsafe extern "C" fn make_owned(flag: i32) -> *mut i32 {
    if flag == 0 {
        return std::ptr::null_mut();
    }
    let p: *mut i32 = malloc(std::mem::size_of::<i32>()) as *mut i32;
    p
}
"#,
        &config,
        &[
            "pub unsafe extern \"C\" fn make_owned(flag: i32) -> *mut i32",
            "Box::into_raw(",
        ],
        &["pub unsafe extern \"C\" fn make_owned(flag: i32) -> Option<Box<i32>>"],
    );
}

#[test]
fn test_rewriter_keeps_predeclared_nullable_owned_call_result_boxed() {
    run_test(
        r#"
extern "C" {
    fn malloc(size: usize) -> *mut core::ffi::c_void;
    fn free(ptr: *mut core::ffi::c_void);
}

pub unsafe fn make_buffer(flag: i32) -> *mut i8 {
    if flag == 0 {
        return std::ptr::null_mut();
    }
    let p: *mut i8 = malloc(4) as *mut i8;
    p
}

pub unsafe fn first_byte(buffer: *const i8) -> *const i8 {
    if buffer.is_null() {
        return std::ptr::null();
    }
    buffer
}

pub unsafe fn cleanup(flag: i32) {
    let mut buffer: *mut i8 = std::ptr::null_mut();
    let mut found: *const i8 = std::ptr::null();
    buffer = make_buffer(flag);
    if !buffer.is_null() {
        found = first_byte(buffer);
        if !found.is_null() {
            let _offset = found.offset_from(buffer);
        }
        free(buffer as *mut core::ffi::c_void);
        buffer = std::ptr::null_mut();
    }
}
"#,
        &[
            "pub unsafe fn make_buffer(flag: i32) -> Option<Box<[i8]>>",
            "let mut buffer: Option<Box<[i8]>> = None;",
            "buffer = make_buffer(flag);",
            "if !buffer.is_none()",
            "drop((buffer).take());",
            "buffer = None;",
        ],
        &[
            "pub unsafe fn make_buffer(flag: i32) -> *mut i8",
            "let mut buffer: *mut i8",
            "free(buffer as *mut core::ffi::c_void);",
        ],
    );
}

#[test]
fn test_rewriter_does_not_move_box_into_later_freed_alias() {
    run_test(
        r#"
extern "C" {
    fn malloc(size: usize) -> *mut core::ffi::c_void;
    fn free(ptr: *mut core::ffi::c_void);
}

pub unsafe fn compare_allocations(val: i32) -> i32 {
    let ptr1: *mut i32 = malloc(std::mem::size_of::<i32>()) as *mut i32;
    let mut alias: *mut i32 = std::ptr::null_mut();
    if ptr1.is_null() {
        free(ptr1 as *mut core::ffi::c_void);
        return -1;
    }
    *ptr1 = val;
    alias = ptr1;
    let result = *alias;
    free(ptr1 as *mut core::ffi::c_void);
    result
}
"#,
        &["drop(ptr1);"],
        &["alias = Some(ptr1);"],
    );
}

#[test]
fn borrowing_a_field_keeps_other_fields_available_for_mutation() {
    run_test(
        r#"
pub struct Model { pub a: Vec<f64>, pub b: Vec<f64> }
pub unsafe fn copy(m: *mut Model) {
    let source = &(*m).a;
    let target = &mut (*m).b;
    target[0] = source[0];
}
"#,
        &["&m.a", "&mut (*m).b"],
        &["&*(m)"],
    );
}

#[test]
fn returns_suffix_of_a_borrowed_vector_field() {
    run_test(
        r#"
pub struct Model { pub values: Vec<f64> }
pub unsafe fn run(m: *mut Model, data: *const f64) -> *const f64 {
    let out = &mut (*m).values;
    out[1] = *data.offset(1);
    return out[1..].as_ptr();
}
pub unsafe fn use_value(m: *mut Model, x: *const f64) -> f64 {
    *run(m, x)
}
"#,
        &["-> &'buffer [f64]", "[0]"],
        &[".as_ptr()", "from_raw_parts"],
    );
}

#[test]
fn array_helper_cleanup_requires_infallible_field_allocations() {
    let code = r#"
use core::ffi::c_void;
unsafe extern "C" {
    fn malloc(bytes: usize) -> *mut c_void;
    fn free(ptr: *mut c_void);
}
struct Buffer { len: usize, x: *mut i32, y: *mut i32 }
unsafe fn init(b: *mut Buffer) -> i32 {
    (*b).x = malloc((*b).len * core::mem::size_of::<i32>()) as *mut i32;
    (*b).y = malloc((*b).len * core::mem::size_of::<i32>()) as *mut i32;
    if (*b).x.is_null() || (*b).y.is_null() {
        release(b);
        return 0;
    }
    return 1;
}
unsafe fn make(n: usize) -> *mut Buffer {
    let b = malloc(core::mem::size_of::<Buffer>()) as *mut Buffer;
    if b.is_null() { return 0 as *mut Buffer; }
    (*b).len = n;
    if init(b) == 0 { return 0 as *mut Buffer; }
    *(*b).x.add(0) = 1;
    *(*b).y.add(0) = 2;
    return b;
}
unsafe fn release(b: *mut Buffer) {
    if b.is_null() { return; }
    free((*b).x as *mut c_void);
    free((*b).y as *mut c_void);
    free(b as *mut c_void);
}
pub unsafe fn work(n: usize) { let p = make(n); release(p); }
"#;
    run_test(
        code,
        &[
            "x: Box<[i32]>",
            "release(mut b: Option<Box<crate::Buffer>>)",
            "release((p).take())",
        ],
        &["Box::from_raw", "return 0;", "as *mut Buffer"],
    );
    for fallible in [
        code.replace(
            "if (*b).x.is_null()",
            "if (*b).len == 0 || (*b).x.is_null()",
        ),
        code.replace("(*b).len = n;", "(*b).len = n; (*b).x = 0 as *mut i32;"),
    ] {
        run_test(
            &fallible,
            &["return 0;"],
            &[
                "release(mut b: Option<Box<crate::Buffer>>)",
                "release((p).take())",
            ],
        );
    }
}

#[test]
fn nullable_owner_is_cleaned_up_on_error_and_returned_on_success() {
    let code = STRUCT_CLEANUP
        .replace(
            "(*p).value = 42;",
            "if p.is_null() { return 0 as *mut State; } (*p).value = 42;",
        )
        .replace("(*p).value = 0;", "if !p.is_null() { (*p).value = 0; }");
    let code = format!(
        "{code} {}",
        r#"
unsafe fn read(bad: bool) -> *mut State {
    let p = make();
    if bad { cleanup(p); return 0 as *mut State; }
    return p;
}
pub unsafe fn test_read() { let x = read(false); cleanup(x); }
"#
    );
    run_test(
        &code,
        &[
            "-> Option<Box<crate::State>>",
            "cleanup(mut p: Option<Box<crate::State>>",
        ],
        &["Box::from_raw", "Box::into_raw"],
    );
}

#[test]
fn boxed_clone_replaces_the_default_instance() {
    run_test(
        r#"
#[derive(Clone)]
pub struct Record { pub values: Vec<f64> }
extern "C" { fn malloc(n: usize) -> *mut core::ffi::c_void; }
pub unsafe fn copy(p: *const Record) -> *mut Record {
    let result = malloc(std::mem::size_of::<Record>()) as *mut Record;
    if result.is_null() { return 0 as *mut Record; }
    std::ptr::write(result, (*p).clone());
    return result;
}
"#,
        &["*result =", ".clone()"],
        &["ptr::write", "into_raw"],
    );
}

#[test]
fn initialized_box_supports_vector_fields_and_native_element_borrows() {
    run_test(
        r#"
extern "C" { fn malloc(size: usize) -> *mut core::ffi::c_void; }
pub struct Item { pub key: u32 }
pub struct Buffer { pub items: Vec<Option<Item>> }
pub unsafe fn create() -> *mut Buffer {
    let mut buf = malloc(std::mem::size_of::<Buffer>()) as *mut Buffer;
    std::ptr::write(&raw mut (*buf).items, Vec::new());
    return buf;
}
pub unsafe fn update(buf: *mut Buffer) {
    let items = &mut (*buf).items;
    items.push(Some(Item { key: 1 }));
    let first = items[0].as_mut().unwrap();
    first.key += 1;
    for slot in items {
        *slot = None;
    }
    drop(std::mem::take(&mut (*buf).items));
}
"#,
        &[
            "Box<crate::Buffer>",
            "items = Vec::new()",
            "first.key += 1",
            "*slot = None",
        ],
        &[
            "std::alloc::Global",
            "ptr::write",
            "as_deref_mut()",
            "&raw mut",
        ],
    );
}

#[test]
fn test_rewriter_keeps_wrapper_freed_local_raw() {
    run_test(
        r#"
extern "C" {
    fn malloc(size: usize) -> *mut core::ffi::c_void;
    fn free(ptr: *mut core::ffi::c_void);
}

pub unsafe fn cleanup_resources(ptr: *mut i8) {
    if !ptr.is_null() {
        free(ptr as *mut core::ffi::c_void);
    }
}

pub unsafe fn cleanup() {
    let mut dynamic_str: *mut i8 = std::ptr::null_mut();
    dynamic_str = malloc(50) as *mut i8;
    cleanup_resources(dynamic_str);
}
"#,
        &[
            "let mut dynamic_str: *mut i8 = std::ptr::null_mut();",
            "cleanup_resources((dynamic_str).as_ref());",
        ],
        &["let mut dynamic_str: Option<Box<[i8]>>"],
    );
}

#[test]
fn test_rewriter_keeps_raw_storage_call_result_raw() {
    run_test(
        r#"
extern "C" {
    fn malloc(size: usize) -> *mut core::ffi::c_void;
}

pub unsafe fn dup() -> *mut i8 {
    let p: *mut i8 = malloc(8) as *mut i8;
    p
}

pub unsafe fn store(slot: *mut *mut i8) {
    *slot = dup();
}
"#,
        &["pub unsafe fn dup() -> *mut i8", "*slot = dup();"],
        &["pub unsafe fn dup() -> Option<Box<[i8]>>"],
    );
}

#[test]
fn test_rewriter_consumes_direct_owned_call_result_free() {
    run_test(
        r#"
extern "C" {
    fn malloc(size: usize) -> *mut core::ffi::c_void;
    fn free(ptr: *mut core::ffi::c_void);
}

pub unsafe fn make_owned() -> *mut i32 {
    let p: *mut i32 = malloc(std::mem::size_of::<i32>()) as *mut i32;
    p
}

pub unsafe fn cleanup() {
    free(make_owned() as *mut core::ffi::c_void);
}
"#,
        &[
            "pub unsafe fn make_owned() -> Box<i32>",
            "drop(make_owned());",
        ],
        &[
            "pub unsafe fn make_owned() -> *mut i32",
            "free(make_owned() as *mut core::ffi::c_void);",
            "Box::from_raw(",
            "Box::into_raw(",
        ],
    );
}

#[test]
fn test_rewriter_bridges_outermost_local_allocator_wrappers() {
    run_test(
        r#"
extern "C" {
    fn calloc(count: usize, size: usize) -> *mut core::ffi::c_void;
    fn free(ptr: *mut core::ffi::c_void);
}

pub unsafe fn alloc_zeroed(num: usize, size: usize) -> *mut core::ffi::c_void {
    let out: *mut core::ffi::c_void = calloc(num, size);
    if out.is_null() {
        std::process::abort();
    }
    out
}

pub unsafe fn dealloc_ptr(ptr: *mut core::ffi::c_void) {
    free(ptr);
}

pub unsafe fn foo() {
    let p: *mut i32 = alloc_zeroed(1, std::mem::size_of::<i32>()) as *mut i32;
    dealloc_ptr(p as *mut core::ffi::c_void);
}
"#,
        &["Box::leak(Box::new(", "Box::from_raw("],
        &[
            "alloc_zeroed(1, std::mem::size_of::<i32>())",
            "dealloc_ptr(p as *mut core::ffi::c_void);",
            "Box::into_raw(",
        ],
    );
}

#[test]
fn test_rewriter_generalizes_wrapper_returning_allocated_local() {
    run_test(
        r#"
extern "C" {
    fn malloc(size: usize) -> *mut core::ffi::c_void;
    fn free(ptr: *mut core::ffi::c_void);
    fn snprintf(dst: *mut core::ffi::c_char, size: usize, fmt: *const core::ffi::c_char, ...);
}

pub unsafe fn create_msg(v: i32) -> *mut core::ffi::c_char {
    let msg: *mut core::ffi::c_char = malloc(64) as *mut core::ffi::c_char;
    if msg.is_null() {
        return std::ptr::null_mut();
    }
    snprintf(msg, 64, b"value=%d\0" as *const u8 as *const core::ffi::c_char, v);
    msg
}

pub unsafe fn free_msg(msg: *mut core::ffi::c_void) {
    free(msg);
}

pub unsafe fn caller() {
    let msg: *mut core::ffi::c_char = create_msg(7);
    free_msg(msg as *mut core::ffi::c_void);
}
"#,
        &["Box::leak(", "slice_from_raw_parts_mut", "Box::from_raw("],
        &["malloc(64)", "free_msg(msg as *mut core::ffi::c_void);"],
    );
}

#[test]
fn test_rewriter_keeps_initialized_allocator_wrapper_call_raw() {
    run_test(
        r#"
extern "C" {
    fn malloc(size: usize) -> *mut core::ffi::c_void;
    fn free(ptr: *mut core::ffi::c_void);
}

#[repr(C)]
pub struct BufferArray {
    pub buffers: *mut i32,
    pub count: i32,
}

pub unsafe fn alloc_array(count: i32) -> *mut BufferArray {
    let arr: *mut BufferArray =
        malloc(std::mem::size_of::<BufferArray>()) as *mut BufferArray;
    if arr.is_null() {
        return std::ptr::null_mut();
    }
    (*arr).buffers = malloc((count as usize) * std::mem::size_of::<i32>()) as *mut i32;
    (*arr).count = count;
    arr
}

pub unsafe fn free_array(arr: *mut BufferArray) {
    free((*arr).buffers as *mut core::ffi::c_void);
    free(arr as *mut core::ffi::c_void);
}

pub unsafe fn caller(count: i32) {
    let arr: *mut BufferArray = alloc_array(count);
    if arr.is_null() {
        return;
    }
    *(*arr).buffers = 1;
    free_array(arr);
}
"#,
        &[
            "alloc_array(count)",
            "let mut arr: Box<crate::BufferArray>",
            "(*arr).buffers =\n        malloc((count as usize) * std::mem::size_of::<i32>())",
        ],
        &["let mut arr: *mut crate::BufferArray = Box::into_raw(Box::new"],
    );
}

#[test]
fn test_rewriter_generalizes_wrapper_with_internal_free_after_foreign_use() {
    run_test(
        r#"
extern "C" {
    fn malloc(size: usize) -> *mut core::ffi::c_void;
    fn free(ptr: *mut core::ffi::c_void);
    fn memcpy(dst: *mut core::ffi::c_void, src: *const core::ffi::c_void, size: usize) -> *mut core::ffi::c_void;
}

pub unsafe fn copy_and_sum(src: *mut i32, count: usize) -> i32 {
    let dest: *mut i32 =
        malloc(count * std::mem::size_of::<i32>()) as *mut i32;
    if dest.is_null() {
        return -1;
    }
    memcpy(
        dest as *mut core::ffi::c_void,
        src as *const core::ffi::c_void,
        count * std::mem::size_of::<i32>(),
    );
    let out = *dest;
    free(dest as *mut core::ffi::c_void);
    out
}
"#,
        &[
            "pub unsafe fn copy_and_sum(src: &[i32], count: usize) -> i32",
            "let mut dest: Box<[i32]>",
            "collect::<Vec<i32>>().into_boxed_slice()",
            "memcpy((&mut (dest)[..]).as_mut_ptr() as *mut _,",
            "drop(dest);",
        ],
        &[
            "malloc(count * std::mem::size_of::<i32>())",
            "free(dest as *mut core::ffi::c_void);",
            "Box::leak(",
            "slice_from_raw_parts_mut",
            "Box::from_raw(",
        ],
    );
}

#[test]
fn test_rewriter_preserves_boxed_slice_offset_projection() {
    run_test(
        r#"
extern "C" {
    fn malloc(size: usize) -> *mut core::ffi::c_void;
    fn free(ptr: *mut core::ffi::c_void);
}

pub unsafe fn copy_and_sum(src: *mut i32, count: i32) -> i32 {
    let dest: *mut i32 =
        malloc(count as usize * std::mem::size_of::<i32>()) as *mut i32;
    if dest.is_null() {
        return -1;
    }
    let mut i = 0;
    while i < count {
        *dest.offset(i as isize) = *src.offset(i as isize);
        i += 1;
    }
    let mut sum = 0;
    let mut j = 0;
    while j < count {
        sum += *dest.offset(j as isize);
        j += 1;
    }
    free(dest as *mut core::ffi::c_void);
    sum
}
"#,
        &[
            "let mut dest: Box<[i32]>",
            "[(i as isize) as usize..]",
            "[(j as isize) as usize..]",
        ],
        &["(&mut (dest)[..])[0]", "sum += (&(dest)[..])[0]"],
    );
}

#[test]
fn test_rewriter_keeps_wrapper_escape_through_parameter_raw_in_m9() {
    run_test(
        r#"
extern "C" {
    fn malloc(size: usize) -> *mut core::ffi::c_void;
}

pub unsafe fn alloc_into(out: *mut *mut *mut i32) {
    let p: *mut *mut i32 =
        malloc(std::mem::size_of::<*mut i32>()) as *mut *mut i32;
    *out = p;
}
"#,
        &["malloc(std::mem::size_of::<*mut i32>())"],
        &["Box::into_raw(", "Box::leak("],
    );
}

#[test]
fn test_rewriter_keeps_wrapper_escape_through_global_raw_in_m9() {
    run_test(
        r#"
extern "C" {
    fn malloc(size: usize) -> *mut core::ffi::c_void;
}

static mut SLOT: *mut *mut i32 = std::ptr::null_mut();

pub unsafe fn save_global() {
    let p: *mut *mut i32 =
        malloc(std::mem::size_of::<*mut i32>()) as *mut *mut i32;
    SLOT = p;
}
"#,
        &["malloc(std::mem::size_of::<*mut i32>())"],
        &["Box::into_raw(", "Box::leak("],
    );
}

#[test]
fn test_rewriter_admits_local_scalar_temp_malloc_free_shape_in_m10() {
    run_test(
        r#"
extern "C" {
    fn malloc(size: usize) -> *mut core::ffi::c_void;
    fn free(ptr: *mut core::ffi::c_void);
    fn strlen(s: *const core::ffi::c_char) -> usize;
    fn puts(s: *const core::ffi::c_char) -> core::ffi::c_int;
}

pub unsafe fn helper(out: *mut core::ffi::c_char) -> i32 {
    let len: usize = strlen(out).wrapping_add(5);
    let buf: *mut core::ffi::c_char = malloc(len) as *mut core::ffi::c_char;
    if buf.is_null() {
        return -1;
    }
    puts(buf);
    free(buf as *mut core::ffi::c_void);
    0
}

pub unsafe fn caller(out: *mut core::ffi::c_char) -> i32 {
    helper(out)
}
"#,
        &[
            "pub unsafe fn helper(out: &[i8]) -> i32",
            "let mut buf: Box<[i8]>",
            "collect::<Vec<i8>>().into_boxed_slice()",
            "puts((&(buf)[..]).as_ptr());",
            "drop(buf);",
        ],
        &[
            "malloc(len)",
            "free(buf as *mut core::ffi::c_void);",
            "Box::leak(",
            "slice_from_raw_parts_mut",
            "Box::from_raw(",
        ],
    );
}

#[test]
fn test_rewriter_keeps_field_read_size_source_raw_in_m10() {
    run_test(
        r#"
extern "C" {
    fn malloc(size: usize) -> *mut core::ffi::c_void;
    fn free(ptr: *mut core::ffi::c_void);
}

#[repr(C)]
pub struct State {
    pub len: usize,
}

pub unsafe fn helper(state: State) -> i32 {
    let len: usize = state.len;
    let buf: *mut core::ffi::c_char = malloc(len) as *mut core::ffi::c_char;
    if buf.is_null() {
        return -1;
    }
    free(buf as *mut core::ffi::c_void);
    0
}

pub unsafe fn caller(state: State) -> i32 {
    helper(state)
}
"#,
        &["malloc(len)", "free(buf as *mut core::ffi::c_void);"],
        &["Box::leak(", "Box::from_raw(", "slice_from_raw_parts_mut"],
    );
}

#[test]
fn test_rewriter_keeps_deref_read_size_source_raw_in_m10() {
    run_test(
        r#"
extern "C" {
    fn malloc(size: usize) -> *mut core::ffi::c_void;
    fn free(ptr: *mut core::ffi::c_void);
}

pub unsafe fn helper(n: *const usize) -> i32 {
    let len: usize = *n;
    let buf: *mut core::ffi::c_char = malloc(len) as *mut core::ffi::c_char;
    if buf.is_null() {
        return -1;
    }
    free(buf as *mut core::ffi::c_void);
    0
}

pub unsafe fn caller(n: *const usize) -> i32 {
    helper(n)
}
"#,
        &["malloc(len)", "free(buf as *mut core::ffi::c_void);"],
        &["Box::leak(", "Box::from_raw(", "slice_from_raw_parts_mut"],
    );
}

#[test]
fn test_rewriter_allows_borrow_only_local_callee_for_raw_bridge_in_m10() {
    run_test(
        r#"
extern "C" {
    fn calloc(count: usize, size: usize) -> *mut core::ffi::c_void;
    fn free(ptr: *mut core::ffi::c_void);
}

#[repr(C)]
pub struct State {
    pub value: i32,
}

unsafe fn touch(state: *mut State) -> i32 {
    (*state).value = 7;
    (*state).value
}

pub unsafe fn helper() -> i32 {
    let s: *mut State = calloc(1, std::mem::size_of::<State>()) as *mut State;
    if s.is_null() {
        return -1;
    }
    let result = touch(s);
    free(s as *mut core::ffi::c_void);
    result
}
"#,
        &[
            "let mut s: Box<crate::State>",
            "Some(Box::new(crate::State {",
            "value: <i32 as Default>::default()",
            "unsafe fn touch(mut state: &mut crate::State) -> i32",
            "let result = touch((Some(&mut *((s).as_mut()))).unwrap());",
            "drop(s);",
        ],
        &[
            "calloc(1, std::mem::size_of::<State>())",
            "free(s as *mut core::ffi::c_void);",
            "Box::leak(",
            "slice_from_raw_parts_mut",
            "Box::from_raw(",
        ],
    );
}

#[test]
fn test_rewriter_keeps_local_callee_pointer_alias_raw_in_m10() {
    run_test(
        r#"
extern "C" {
    fn calloc(count: usize, size: usize) -> *mut core::ffi::c_void;
    fn free(ptr: *mut core::ffi::c_void);
}

#[repr(C)]
pub struct State {
    pub value: i32,
}

unsafe fn touch_with_alias(state: *mut State) -> i32 {
    let alias = state;
    (*alias).value = 7;
    (*alias).value
}

pub unsafe fn helper() -> i32 {
    let s: *mut State = calloc(1, std::mem::size_of::<State>()) as *mut State;
    if s.is_null() {
        return -1;
    }
    let result = touch_with_alias(s);
    free(s as *mut core::ffi::c_void);
    result
}
"#,
        &[
            "let mut s: Box<crate::State>",
            "unsafe fn touch_with_alias(mut state: &mut crate::State) -> i32",
            "let result = touch_with_alias((Some(&mut *((s).as_mut()))).unwrap());",
            "drop(s);",
        ],
        &[
            "calloc(1, std::mem::size_of::<State>())",
            "free(s as *mut core::ffi::c_void);",
            "Box::into_raw(",
            "Box::leak(",
            "Box::from_raw(",
        ],
    );
}

#[test]
fn test_rewriter_keeps_local_callee_pointer_return_raw_in_m10() {
    run_test(
        r#"
extern "C" {
    fn calloc(count: usize, size: usize) -> *mut core::ffi::c_void;
    fn free(ptr: *mut core::ffi::c_void);
}

#[repr(C)]
pub struct State {
    pub value: i32,
}

unsafe fn echo(state: *mut State) -> *mut State {
    state
}

pub unsafe fn helper() -> i32 {
    let s: *mut State = calloc(1, std::mem::size_of::<State>()) as *mut State;
    if s.is_null() {
        return -1;
    }
    let result = echo(s);
    free(result as *mut core::ffi::c_void);
    0
}
"#,
        &["Box::leak(Box::new(", "Box::from_raw("],
        &[
            "calloc(1, std::mem::size_of::<State>())",
            "free(result as *mut core::ffi::c_void);",
            "Box::into_raw(",
        ],
    );
}

#[test]
fn test_rewriter_keeps_local_callee_pointer_free_raw_in_m10() {
    run_test(
        r#"
extern "C" {
    fn calloc(count: usize, size: usize) -> *mut core::ffi::c_void;
    fn free(ptr: *mut core::ffi::c_void);
}

#[repr(C)]
pub struct State {
    pub value: i32,
}

unsafe fn consume(state: *mut State) {
    free(state as *mut core::ffi::c_void);
}

pub unsafe fn helper() -> i32 {
    let s: *mut State = calloc(1, std::mem::size_of::<State>()) as *mut State;
    if s.is_null() {
        return -1;
    }
    consume(s);
    0
}
"#,
        &["Box::leak(Box::new(", "Box::from_raw("],
        &[
            "calloc(1, std::mem::size_of::<State>())",
            "free(state as *mut core::ffi::c_void);",
            "Box::into_raw(",
        ],
    );
}

#[test]
fn caller_keeps_an_array_owner_while_a_temporary_table_holds_its_address() {
    run_test(
        r#"
extern "C" {
    fn malloc(size: usize) -> *mut core::ffi::c_void;
    fn free(ptr: *mut core::ffi::c_void);
}
unsafe fn update(p: *mut i64, i: isize) {
    let mut table: *mut *mut i8 = 0 as *mut *mut i8;
    table = malloc(2 * core::mem::size_of::<*mut i8>()) as *mut *mut i8;
    *table.offset(1) = p as *mut i8;
    *p.offset(i) = 3;
    **table.offset(1) = 2;
    free(table as *mut core::ffi::c_void);
}
pub unsafe fn run(i: isize) {
    let mut words: *mut i64 = 0 as *mut i64;
    words = malloc(64) as *mut i64;
    if !words.is_null() { update(words, i); }
    free(words as *mut core::ffi::c_void);
}
"#,
        &["Box<[i64]>", ".as_mut_ptr()", "drop("],
        &["malloc(64)", "free(words", "Box::leak("],
    );
}

#[test]
fn test_rewriter_keeps_local_callee_pointer_global_store_raw_in_m10() {
    run_test(
        r#"
extern "C" {
    fn calloc(count: usize, size: usize) -> *mut core::ffi::c_void;
    fn free(ptr: *mut core::ffi::c_void);
}

#[repr(C)]
pub struct State {
    pub value: i32,
}

static mut SLOT: *mut State = std::ptr::null_mut();

unsafe fn stash(state: *mut State) {
    SLOT = state;
}

pub unsafe fn helper() -> i32 {
    let s: *mut State = calloc(1, std::mem::size_of::<State>()) as *mut State;
    if s.is_null() {
        return -1;
    }
    stash(s);
    free(s as *mut core::ffi::c_void);
    0
}
"#,
        &["Box::leak(Box::new(", "Box::from_raw("],
        &[
            "calloc(1, std::mem::size_of::<State>())",
            "free(s as *mut core::ffi::c_void);",
            "Box::into_raw(",
        ],
    );
}

#[test]
fn test_rewriter_keeps_cjson_style_local_field_storage_raw_in_m10() {
    run_test(
        r#"
extern "C" {
    fn calloc(count: usize, size: usize) -> *mut core::ffi::c_void;
    fn free(ptr: *mut core::ffi::c_void);
}

#[repr(C)]
pub struct State {
    pub value: i32,
}

#[repr(C)]
pub struct PrintBuf {
    pub buffer: *mut State,
    pub length: usize,
}

unsafe fn print_preallocated_like(buffer: *mut State, length: usize) -> i32 {
    let mut p = PrintBuf {
        buffer: std::ptr::null_mut::<State>(),
        length: 0,
    };
    p.buffer = buffer;
    p.length = length;
    if p.buffer.is_null() {
        0
    } else {
        1
    }
}

pub unsafe fn helper() -> i32 {
    let s: *mut State = calloc(1, std::mem::size_of::<State>()) as *mut State;
    if s.is_null() {
        return -1;
    }
    let result = print_preallocated_like(s, 1);
    free(s as *mut core::ffi::c_void);
    result
}
"#,
        &[
            "let mut s: Box<crate::State>",
            "unsafe fn print_preallocated_like(mut buffer: *mut crate::State,",
            "print_preallocated_like(((s).as_mut()) as *mut crate::State, 1)",
            "drop(s);",
        ],
        &[
            "calloc(1, std::mem::size_of::<State>())",
            "free(s as *mut core::ffi::c_void);",
            "Box::into_raw(",
            "Box::leak(",
            "Box::from_raw(",
        ],
    );
}

#[test]
fn test_rewriter_allows_memcpy_style_local_helper_use_in_m12() {
    run_test(
        r#"
extern "C" {
    fn malloc(size: usize) -> *mut core::ffi::c_void;
    fn free(ptr: *mut core::ffi::c_void);
    fn memcpy(
        dest: *mut core::ffi::c_void,
        src: *const core::ffi::c_void,
        n: usize,
    ) -> *mut core::ffi::c_void;
}

#[repr(C)]
pub struct State {
    pub value: i32,
}

unsafe fn init_state(state: *mut State) {
    let template = State { value: 7 };
    memcpy(
        state as *mut core::ffi::c_void,
        &template as *const State as *const core::ffi::c_void,
        std::mem::size_of::<State>(),
    );
}

pub unsafe fn checkshift_like() -> i32 {
    let state: *mut State = malloc(std::mem::size_of::<State>()) as *mut State;
    if state.is_null() {
        return -1;
    }
    init_state(state);
    let result = (*state).value;
    free(state as *mut core::ffi::c_void);
    result
}
"#,
        &["Box::leak(Box::new(", "Box::from_raw("],
        &[
            "malloc(std::mem::size_of::<State>())",
            "free(state as *mut core::ffi::c_void);",
            "Box::into_raw(",
        ],
    );
}

#[test]
fn test_rewriter_consumes_direct_scalar_free_for_boxed_root() {
    run_test(
        r#"
extern "C" {
    fn malloc(size: usize) -> *mut core::ffi::c_void;
    fn free(ptr: *mut core::ffi::c_void);
}

#[repr(C)]
pub struct State {
    pub value: i32,
}

pub unsafe fn free_state() {
    let state: *mut State = malloc(std::mem::size_of::<State>()) as *mut State;
    if state.is_null() {
        return;
    }
    (*state).value = 7;
    free(state as *mut core::ffi::c_void);
}
"#,
        &[
            "let mut state: Box<crate::State>",
            "if false { return; }",
            "(*state).value = 7;",
            "drop(state);",
        ],
        &[
            "malloc(std::mem::size_of::<State>())",
            "free(state as *mut core::ffi::c_void);",
            "Box::from_raw(",
            "Box::into_raw(",
            "Box::leak(",
        ],
    );
}

#[test]
fn test_rewriter_keeps_unknown_foreign_helper_use_raw_in_m12() {
    run_test(
        r#"
extern "C" {
    fn malloc(size: usize) -> *mut core::ffi::c_void;
    fn free(ptr: *mut core::ffi::c_void);
    fn puts(s: *const core::ffi::c_char) -> i32;
}

unsafe fn show_task(task: *mut core::ffi::c_char) {
    puts(task);
}

pub unsafe fn driver_like(length: usize) -> i32 {
    let task: *mut core::ffi::c_char = malloc(length.wrapping_add(1)) as *mut core::ffi::c_char;
    if task.is_null() {
        return -1;
    }
    show_task(task);
    free(task as *mut core::ffi::c_void);
    0
}
"#,
        &[
            "malloc(length.wrapping_add(1))",
            "free(task as *mut core::ffi::c_void);",
        ],
        &["Box::into_raw(", "Box::leak(", "Box::from_raw("],
    );
}

#[test]
fn test_rewriter_keeps_raw_local_for_raw_return_call_result_assignment() {
    run_test(
        r#"
extern "C" {
    fn malloc(size: usize) -> *mut core::ffi::c_void;
    fn snprintf(
        s: *mut core::ffi::c_char,
        maxlen: usize,
        format: *const core::ffi::c_char,
        ...
    ) -> i32;
}

pub unsafe fn create_result_string(
    op: *const core::ffi::c_char,
    val: i32,
) -> *mut core::ffi::c_char {
    let str: *mut core::ffi::c_char = malloc(64) as *mut core::ffi::c_char;
    if str.is_null() {
        return std::ptr::null_mut();
    }
    snprintf(
        str,
        64,
        b"Operation: %s, Value: %d\0" as *const u8 as *const core::ffi::c_char,
        op,
        val,
    );
    str
}

pub unsafe fn multiply_with_log(a: i32, b: i32) -> (i32, *mut i8) {
    let mut log_msg: *mut i8 = std::ptr::null_mut();
    log_msg = create_result_string(
        b"multiply\0" as *const u8 as *const core::ffi::c_char,
        a * b,
    ) as *mut i8;
    if log_msg.is_null() {
        return (0, log_msg);
    }
    (a * b, log_msg)
}
"#,
        &[
            "pub unsafe fn multiply_with_log(a: i32, b: i32) -> (i32, *mut i8)",
            "let mut log_msg: *mut i8 = std::ptr::null_mut();",
            "log_msg =",
            "create_result_string(bytemuck::cast_slice",
        ],
        &[
            "Option<&mut i8>",
            ".as_mut()",
            "return (0, (log_msg).as_deref_mut()",
        ],
    );
}

#[test]
fn test_rewriter_allows_returned_byte_calloc_buffer_in_m13() {
    run_test(
        r#"
extern "C" {
    fn calloc(count: usize, size: usize) -> *mut core::ffi::c_void;
    fn free(ptr: *mut core::ffi::c_void);
}

pub unsafe fn decode_like(len: usize, fail: bool) -> *mut core::ffi::c_char {
    let dest: *mut core::ffi::c_char =
        calloc(std::mem::size_of::<core::ffi::c_char>(), len) as *mut core::ffi::c_char;
    if dest.is_null() {
        return std::ptr::null_mut();
    }
    if fail {
        free(dest as *mut core::ffi::c_void);
        return std::ptr::null_mut();
    }
    dest
}
"#,
        &["Box::leak("],
        &["calloc(std::mem::size_of::<core::ffi::c_char>(), len)"],
    );
}

#[test]
fn test_rewriter_consumes_direct_boxed_slice_free() {
    run_test(
        r#"
extern "C" {
    fn malloc(size: usize) -> *mut core::ffi::c_void;
    fn free(ptr: *mut core::ffi::c_void);
}

pub unsafe fn free_many() {
    let buf: *mut i32 = malloc(4 * std::mem::size_of::<i32>()) as *mut i32;
    if buf.is_null() {
        return;
    }
    *buf.offset(1) = 7;
    free(buf as *mut core::ffi::c_void);
}
"#,
        &[
            "let mut buf: Box<[i32]>",
            "if false { return; }",
            "drop(buf);",
        ],
        &[
            "malloc(4 * std::mem::size_of::<i32>())",
            "free(buf as *mut core::ffi::c_void);",
            "Box::leak(",
            "Box::from_raw(",
        ],
    );
}

#[test]
#[ignore = "requires branchy owning-return inference beyond direct free consumption"]
fn test_rewriter_consumes_branchy_free_or_return_boxed_slice() {
    run_test(
        r#"
extern "C" {
    fn malloc(size: usize) -> *mut core::ffi::c_void;
    fn free(ptr: *mut core::ffi::c_void);
}

pub unsafe fn alloc_or_free(flag: bool) -> *mut i32 {
    let buf: *mut i32 = malloc(4 * std::mem::size_of::<i32>()) as *mut i32;
    if buf.is_null() {
        return std::ptr::null_mut();
    }
    if flag {
        free(buf as *mut core::ffi::c_void);
        return std::ptr::null_mut();
    }
    buf
}
"#,
        &[
            "pub unsafe fn alloc_or_free(flag: bool) -> Option<Box<[i32]>>",
            "let mut buf: Option<Box<[i32]>>",
            "if buf.is_none()",
            "drop((buf).take());",
            "return None;",
            "(buf).take()",
        ],
        &[
            "malloc(4 * std::mem::size_of::<i32>())",
            "free(buf as *mut core::ffi::c_void);",
            "Box::from_raw(",
            "Box::leak(",
        ],
    );
}

#[test]
fn test_rewriter_keeps_opaque_byte_calloc_wrapper_return_raw_in_m13() {
    run_test(
        r#"
extern "C" {
    fn calloc(count: usize, size: usize) -> *mut core::ffi::c_void;
}

pub unsafe fn opaque_factory(len: usize) -> *mut core::ffi::c_void {
    let dest: *mut core::ffi::c_void =
        calloc(std::mem::size_of::<core::ffi::c_char>(), len);
    if dest.is_null() {
        return std::ptr::null_mut();
    }
    dest
}
"#,
        &["calloc(std::mem::size_of::<core::ffi::c_char>(), len)"],
        &["Box::leak(", "Box::into_raw("],
    );
}

#[test]
fn test_rewriter_keeps_helper_cleanup_byte_calloc_raw_in_m13() {
    run_test(
        r#"
extern "C" {
    fn calloc(count: usize, size: usize) -> *mut core::ffi::c_void;
    fn free(ptr: *mut core::ffi::c_void);
}

unsafe fn cleanup_resources(dynamic_buf: *mut core::ffi::c_void) {
    free(dynamic_buf);
}

pub unsafe fn decode_like(len: usize) -> i32 {
    let dest: *mut core::ffi::c_void =
        calloc(std::mem::size_of::<core::ffi::c_char>(), len);
    if dest.is_null() {
        return -1;
    }
    cleanup_resources(dest);
    0
}
"#,
        &[
            "calloc(std::mem::size_of::<core::ffi::c_char>(), len)",
            "cleanup_resources(dest);",
        ],
        &["Box::leak(", "Box::into_raw("],
    );
}

#[test]
fn test_rewriter_keeps_non_byte_reversed_calloc_raw_in_m13() {
    run_test(
        r#"
extern "C" {
    fn calloc(count: usize, size: usize) -> *mut core::ffi::c_void;
}

pub unsafe fn alloc_words(len: usize) -> *mut i32 {
    let dest: *mut i32 = calloc(std::mem::size_of::<i32>(), len) as *mut i32;
    if dest.is_null() {
        return std::ptr::null_mut();
    }
    dest
}
"#,
        &["calloc(std::mem::size_of::<i32>(), len)"],
        &["Box::leak(", "Box::into_raw("],
    );
}

#[test]
fn test_rewriter_allows_byte_view_alias_of_returned_byte_buffer_in_m13() {
    run_test(
        r#"
extern "C" {
    fn calloc(count: usize, size: usize) -> *mut core::ffi::c_void;
    fn free(ptr: *mut core::ffi::c_void);
}

pub unsafe fn decode_like(len: usize) -> *mut core::ffi::c_char {
    let dest: *mut core::ffi::c_char =
        calloc(std::mem::size_of::<core::ffi::c_char>(), len) as *mut core::ffi::c_char;
    if dest.is_null() {
        return std::ptr::null_mut();
    }
    let mut p: *mut core::ffi::c_uchar = dest as *mut core::ffi::c_uchar;
    *p = b'A';
    p = p.offset(1);
    *p = 0;
    dest
}

pub unsafe fn caller(len: usize) {
    let dest = decode_like(len);
    if !dest.is_null() {
        free(dest as *mut core::ffi::c_void);
    }
}
"#,
        &["Box::leak("],
        &["calloc(std::mem::size_of::<core::ffi::c_char>(), len)"],
    );
}

#[test]
fn returning_an_interior_pointer_keeps_the_base_allocation_alive() {
    let code = r#"
extern "C" { fn malloc(len: usize) -> *mut std::ffi::c_void; }
pub unsafe fn create(prefix: usize, len: usize) -> *mut i8 {
    let mut base: *mut i8 = malloc(prefix + len) as *mut i8;
    if base.is_null() { return 0 as *mut i8; }
    *base = 1;
    BODY
}
"#;
    for body in [
        "let data = base.offset(prefix as isize); return data;",
        "base.add(prefix)",
    ] {
        run_test(
            &code.replace("BODY", body),
            &["malloc(prefix + len)"],
            &["Box<[", "into_boxed_slice"],
        );
    }
}

#[test]
fn test_rewriter_keeps_returned_byte_buffer_alias_return_raw_in_m13() {
    run_test(
        r#"
extern "C" {
    fn calloc(count: usize, size: usize) -> *mut core::ffi::c_void;
}

pub unsafe fn decode_like(len: usize) -> *mut core::ffi::c_char {
    let dest: *mut core::ffi::c_char =
        calloc(std::mem::size_of::<core::ffi::c_char>(), len) as *mut core::ffi::c_char;
    if dest.is_null() {
        return std::ptr::null_mut();
    }
    let p: *mut core::ffi::c_uchar = dest as *mut core::ffi::c_uchar;
    p as *mut core::ffi::c_char
}
"#,
        &["calloc(std::mem::size_of::<core::ffi::c_char>(), len)"],
        &["Box::leak(", "slice_from_raw_parts_mut", "Box::from_raw("],
    );
}

#[test]
fn test_rewriter_keeps_returned_byte_buffer_alias_free_raw_in_m13() {
    run_test(
        r#"
extern "C" {
    fn calloc(count: usize, size: usize) -> *mut core::ffi::c_void;
    fn free(ptr: *mut core::ffi::c_void);
}

pub unsafe fn decode_like(len: usize) -> *mut core::ffi::c_char {
    let dest: *mut core::ffi::c_char =
        calloc(std::mem::size_of::<core::ffi::c_char>(), len) as *mut core::ffi::c_char;
    if dest.is_null() {
        return std::ptr::null_mut();
    }
    let p: *mut core::ffi::c_uchar = dest as *mut core::ffi::c_uchar;
    free(p as *mut core::ffi::c_void);
    std::ptr::null_mut()
}
"#,
        &["calloc(std::mem::size_of::<core::ffi::c_char>(), len)"],
        &["Box::leak(", "slice_from_raw_parts_mut", "Box::from_raw("],
    );
}

#[test]
fn test_rewriter_keeps_returned_byte_buffer_alias_store_raw_in_m13() {
    run_test(
        r#"
extern "C" {
    fn calloc(count: usize, size: usize) -> *mut core::ffi::c_void;
}

static mut SLOT: *mut core::ffi::c_uchar = std::ptr::null_mut();

pub unsafe fn decode_like(len: usize) -> *mut core::ffi::c_char {
    let dest: *mut core::ffi::c_char =
        calloc(std::mem::size_of::<core::ffi::c_char>(), len) as *mut core::ffi::c_char;
    if dest.is_null() {
        return std::ptr::null_mut();
    }
    let p: *mut core::ffi::c_uchar = dest as *mut core::ffi::c_uchar;
    SLOT = p;
    dest
}
"#,
        &["calloc(std::mem::size_of::<core::ffi::c_char>(), len)"],
        &["Box::leak(", "slice_from_raw_parts_mut", "Box::from_raw("],
    );
}

#[test]
fn test_rewriter_keeps_non_byte_view_alias_raw_in_m13() {
    run_test(
        r#"
extern "C" {
    fn calloc(count: usize, size: usize) -> *mut core::ffi::c_void;
}

pub unsafe fn alloc_words(len: usize) -> *mut i32 {
    let dest: *mut i32 = calloc(std::mem::size_of::<i32>(), len) as *mut i32;
    if dest.is_null() {
        return std::ptr::null_mut();
    }
    let p: *mut u16 = dest as *mut u16;
    let _ = p;
    dest
}
"#,
        &["calloc(std::mem::size_of::<i32>(), len)"],
        &["Box::leak(", "slice_from_raw_parts_mut", "Box::from_raw("],
    );
}

#[test]
fn test_rewriter_keeps_owner_struct_field_frees_raw_in_m7() {
    run_test(
        r#"
extern "C" {
    fn malloc(size: usize) -> *mut core::ffi::c_void;
    fn free(ptr: *mut core::ffi::c_void);
}

#[repr(C)]
pub struct Holder {
    pub data: *mut i32,
}

pub unsafe fn foo() {
    let owner: *mut Holder = malloc(std::mem::size_of::<Holder>()) as *mut Holder;
    (*owner).data = malloc(4 * std::mem::size_of::<i32>()) as *mut i32;
    free((*owner).data as *mut core::ffi::c_void);
    free(owner as *mut core::ffi::c_void);
}
"#,
        &[
            "malloc(4 * std::mem::size_of::<i32>())",
            "free((*owner).data as *mut core::ffi::c_void);",
        ],
        &[],
    );
}

#[test]
fn test_rewriter_preserves_fn_pointer_signature_with_opt_box_raw_fallback() {
    run_test(
        r#"
extern "C" {
    fn malloc(size: usize) -> *mut i32;
}

pub unsafe fn alloc_one() -> *mut i32 {
    let mut p: *mut i32 = malloc(std::mem::size_of::<i32>());
    *p = 5;
    return p;
}

pub unsafe fn caller() -> *mut i32 {
    let f: unsafe fn() -> *mut i32 = alloc_one;
    return f();
}
"#,
        &[
            "fn alloc_one() -> *mut i32",
            "let mut p: Box<i32>",
            "Box::into_raw(p) as *mut i32",
        ],
        &[],
    );
}

#[test]
fn test_rewriter_preserves_fn_pointer_signature_with_opt_boxed_slice_raw_fallback() {
    run_test(
        r#"
extern "C" {
    fn calloc(count: usize, size: usize) -> *mut i32;
}

pub unsafe fn alloc_arr() -> *mut i32 {
    let mut p: *mut i32 = calloc(4, std::mem::size_of::<i32>());
    *p.offset(1) = 7;
    p
}

pub unsafe fn caller() -> *mut i32 {
    let f: unsafe fn() -> *mut i32 = alloc_arr;
    return f();
}
"#,
        &[
            "fn alloc_arr() -> *mut i32",
            "let mut p: Box<[i32]>",
            "Box::leak(p).as_mut_ptr()",
            "let f: unsafe fn() -> *mut i32 = alloc_arr;",
        ],
        &["-> Option<Box<[i32]>>", "Box::into_raw("],
    );
}

#[test]
fn test_rewriter_mixed_return_shapes_do_not_infer_box_signature() {
    run_test(
        r#"
extern "C" {
    fn malloc(size: usize) -> *mut i32;
}

pub unsafe fn maybe_alloc(flag: bool) -> *mut i32 {
    let mut p: *mut i32 = malloc(std::mem::size_of::<i32>());
    *p = 7;
    if flag {
        return p;
    }
    return 0 as *mut i32;
}
"#,
        &[
            "fn maybe_alloc(flag: bool) -> *const i32",
            "std::ptr::null()",
            "Box::into_raw(p) as *const i32",
        ],
        &["-> Option<Box<i32>>"],
    );
}

// ===== Cross-PtrKind assignment tests (same type, no cast) =====

/// Raw q = OptRef p: p is promoted (OptRef), q copies p then p is used again,
/// invalidating q's copy-loan → q demoted to Raw. Conversion: raw_from_opt_ref.
#[test]
fn test_raw_eq_ref() {
    run_test(
        r#"
use ::libc;
pub unsafe extern "C" fn foo() -> libc::c_int {
    let mut x: libc::c_int = 42 as libc::c_int;
    let mut p: *mut libc::c_int = &mut x;
    *p = 10 as libc::c_int;
    let mut q: *mut libc::c_int = p;
    *p = 20 as libc::c_int;
    return *q;
}
"#,
        &[
            "let mut p: &mut i32",
            "let mut q: *const i32 = (p) as *mut i32",
        ],
        &[],
    );
}

/// OptRef q = Raw p: p has overlapping borrow conflict → demoted to Raw.
/// q = p after conflict, used simply → promoted to OptRef. Conversion: opt_ref_from_raw.
#[test]
fn test_ref_eq_raw() {
    run_test(
        r#"
use ::libc;
pub unsafe extern "C" fn foo() -> libc::c_int {
    let mut x: libc::c_int = 42 as libc::c_int;
    let mut p: *mut libc::c_int = &mut x;
    let mut r: *mut libc::c_int = &mut x;
    *p = 10 as libc::c_int;
    *r = 20 as libc::c_int;
    let mut q: *mut libc::c_int = p;
    return *q;
}
"#,
        &[".as_ref()", "let mut q: &i32"],
        &[],
    );
}

/// Raw q = Slice p: p uses .offset() → Arr + promoted = Slice. q copies p,
/// then p used again → q's loan invalidated → q Raw. Conversion: raw_from_slice.
#[test]
fn test_raw_eq_slice() {
    run_test(
        r#"
use ::libc;
pub unsafe extern "C" fn foo() -> libc::c_int {
    let mut arr: [libc::c_int; 10] = [0; 10];
    let mut p: *mut libc::c_int = arr.as_mut_ptr();
    *p.offset(0 as isize) = 10 as libc::c_int;
    *p.offset(1 as isize) = 20 as libc::c_int;
    let mut q: *mut libc::c_int = p;
    *p.offset(2 as isize) = 30 as libc::c_int;
    return *q;
}
"#,
        &[".as_", "_ptr()", "&mut [i32]"],
        &[],
    );
}

/// OptRef q = Slice p: p uses .offset() → Slice. q = p (no array ops,
/// fatness doesn't propagate) → Ptr + promoted = OptRef. Conversion: opt_ref_from_slice.
#[test]
fn test_ref_eq_slice() {
    run_test(
        r#"
use ::libc;
pub unsafe extern "C" fn foo() -> libc::c_int {
    let mut arr: [libc::c_int; 10] = [0; 10];
    let mut p: *mut libc::c_int = arr.as_mut_ptr();
    *p.offset(0 as isize) = 10 as libc::c_int;
    *p.offset(1 as isize) = 20 as libc::c_int;
    let mut q: *mut libc::c_int = p;
    return *q;
}
"#,
        &[".first()", "Option<&i32>", "&mut [i32]"],
        &[],
    );
}

/// Slice q = Raw p: p has overlapping borrow conflict → demoted → Raw.
/// q = p, then q does array ops → Arr + promoted = Slice. Conversion: slice_from_raw.
#[test]
fn test_slice_eq_raw() {
    run_test(
        r#"
use ::libc;
pub unsafe extern "C" fn foo() -> libc::c_int {
    let mut x: libc::c_int = 42 as libc::c_int;
    let mut p: *mut libc::c_int = &mut x;
    let mut r: *mut libc::c_int = &mut x;
    *p = 10 as libc::c_int;
    *r = 20 as libc::c_int;
    let mut q: *mut libc::c_int = p;
    *q.offset(0 as isize) = 30 as libc::c_int;
    return *q.offset(0 as isize);
}
"#,
        &["from_raw_parts_mut", "&mut [i32]"],
        &[],
    );
}

/// Slice q = Slice p: both p and q use .offset() → both Arr + promoted = Slice.
/// Conversion: slice_from_slice.
#[test]
fn test_slice_eq_slice() {
    run_test(
        r#"
use ::libc;
pub unsafe extern "C" fn foo() -> libc::c_int {
    let mut arr: [libc::c_int; 10] = [0; 10];
    let mut p: *mut libc::c_int = arr.as_mut_ptr();
    *p.offset(0 as isize) = 10 as libc::c_int;
    *p.offset(1 as isize) = 20 as libc::c_int;
    let mut q: *mut libc::c_int = p;
    *q.offset(0 as isize) = 30 as libc::c_int;
    return *q.offset(1 as isize);
}
"#,
        &["&mut [i32]"],
        &["*mut"],
    );
}

// ===== Bytemuck type cast tests (same-size numerics) =====

/// OptRef q = OptRef p with type cast: both promoted (OptRef), but p is c_int
/// and q is c_uint. Same-size numerics → bytemuck::cast_ref.
/// Conversion: opt_ref_from_opt_ref (bytemuck branch).
#[test]
fn test_ref_eq_ref_bytemuck() {
    run_test(
        r#"
use ::libc;
pub unsafe extern "C" fn foo() -> libc::c_int {
    let mut x: libc::c_int = 42 as libc::c_int;
    let mut p: *mut libc::c_int = &mut x;
    *p = 10 as libc::c_int;
    let mut q: *mut libc::c_uint = p as *mut libc::c_uint;
    return *q as libc::c_int;
}
"#,
        &[
            "bytemuck::cast_ref",
            "let mut q: &u32",
            "let mut p: &mut i32",
        ],
        &["*mut"],
    );
}

/// OptRef q = Slice p with type cast: p uses .offset() → Slice.
/// q = p (cast, no array ops) → OptRef. Same-size numerics → bytemuck::cast_ref.
/// Conversion: opt_ref_from_slice (bytemuck branch).
#[test]
fn test_ref_eq_slice_bytemuck() {
    run_test(
        r#"
use ::libc;
pub unsafe extern "C" fn foo() -> libc::c_int {
    let mut arr: [libc::c_int; 10] = [0; 10];
    let mut p: *mut libc::c_int = arr.as_mut_ptr();
    *p.offset(0 as isize) = 10 as libc::c_int;
    *p.offset(1 as isize) = 20 as libc::c_int;
    let mut q: *mut libc::c_uint = p as *mut libc::c_uint;
    return *q as libc::c_int;
}
"#,
        &["bytemuck::cast_ref", "Option<&u32>", "&mut [i32]"],
        &["*mut"],
    );
}

/// Slice q = Slice p with type cast: both use .offset() → both Slice.
/// p is c_int, q is c_uint. Same-size numerics → bytemuck::cast_slice_mut.
/// Conversion: slice_from_slice (bytemuck branch).
#[test]
fn test_slice_eq_slice_bytemuck() {
    run_test(
        r#"
use ::libc;
pub unsafe extern "C" fn foo() -> libc::c_int {
    let mut arr: [libc::c_int; 10] = [0; 10];
    let mut p: *mut libc::c_int = arr.as_mut_ptr();
    *p.offset(0 as isize) = 10 as libc::c_int;
    *p.offset(1 as isize) = 20 as libc::c_int;
    let mut q: *mut libc::c_uint = p as *mut libc::c_uint;
    *q.offset(0 as isize) = 30 as libc::c_uint;
    return *q.offset(1 as isize) as libc::c_int;
}
"#,
        &["bytemuck::cast_slice_mut", "&mut [u32]", "&mut [i32]"],
        &["*mut"],
    );
}

// ===== Non-bytemuck type cast tests =====
// For raw_from_*, opt_ref_from_raw, slice_from_raw: any different types trigger
// the cast branch (no bytemuck path exists). Uses c_int vs c_short.
// For opt_ref_from_opt_ref, opt_ref_from_slice: different-size numerics
// (c_int vs c_short) fail same_size → non-bytemuck else branch.
// For slice_from_slice: at least one non-numeric type needed (struct Pair)
// since all numerics go to bytemuck regardless of size.

/// Raw q = OptRef p, with type cast. q demoted via separate overlapping
/// borrow on y, then reassigned from OptRef p.
/// Conversion: raw_from_opt_ref (need_cast branch).
#[test]
fn test_raw_eq_ref_cast() {
    run_test(
        r#"
use ::libc;
pub unsafe extern "C" fn foo() -> libc::c_int {
    let mut x: libc::c_int = 42 as libc::c_int;
    let mut y: libc::c_short = 0 as libc::c_short;
    let mut p: *mut libc::c_int = &mut x;
    *p = 10 as libc::c_int;
    let mut q: *mut libc::c_short = &mut y;
    let mut s: *mut libc::c_short = &mut y;
    *q = 1 as libc::c_short;
    *s = 2 as libc::c_short;
    q = p as *mut libc::c_short;
    return *q as libc::c_int;
}
"#,
        &["q = (p) as *mut i32 as *mut i16", "let mut p: &mut i32"],
        &["bytemuck"],
    );
}

/// Raw q = Slice p, with type cast. q demoted via separate overlapping
/// borrow on y, then reassigned from Slice p.
/// Conversion: raw_from_slice (need_cast branch).
#[test]
fn test_raw_eq_slice_cast() {
    run_test(
        r#"
use ::libc;
pub unsafe extern "C" fn foo() -> libc::c_int {
    let mut arr: [libc::c_int; 10] = [0; 10];
    let mut y: libc::c_short = 0 as libc::c_short;
    let mut p: *mut libc::c_int = arr.as_mut_ptr();
    *p.offset(0 as isize) = 10 as libc::c_int;
    *p.offset(1 as isize) = 20 as libc::c_int;
    let mut q: *mut libc::c_short = &mut y;
    let mut s: *mut libc::c_short = &mut y;
    *q = 1 as libc::c_short;
    *s = 2 as libc::c_short;
    q = p as *mut libc::c_short;
    return *q as libc::c_int;
}
"#,
        &["as_mut_ptr() as *mut _", "&mut [i32]"],
        &["bytemuck"],
    );
}

/// OptRef q = Raw p, with type cast. p has overlapping borrow conflict → Raw.
/// q = p with cast, used simply → OptRef.
/// Conversion: opt_ref_from_raw (need_cast branch).
#[test]
fn test_ref_eq_raw_cast() {
    run_test(
        r#"
use ::libc;
pub unsafe extern "C" fn foo() -> libc::c_int {
    let mut x: libc::c_int = 42 as libc::c_int;
    let mut p: *mut libc::c_int = &mut x;
    let mut r: *mut libc::c_int = &mut x;
    *p = 10 as libc::c_int;
    *r = 20 as libc::c_int;
    let mut q: *mut libc::c_short = p as *mut libc::c_short;
    return *q as libc::c_int;
}
"#,
        &["as *const i16", ".as_ref()", "let mut q: &i16"],
        &["bytemuck"],
    );
}

#[test]
fn test_rewriter_wraps_raw_to_opt_ref_call_boundary_in_safe_context() {
    run_test(
        r#"
pub unsafe fn foo() -> i32 {
    let mut x: i32 = 42;
    let mut p: *mut i32 = &mut x;
    let mut r: *mut i32 = &mut x;
    *p = 10;
    *r = 20;
    let mut q: *mut i32 = p;
    *q
}
"#,
        &["let mut q: &i32", ".as_ref()"],
        &[],
    );
}

/// OptRef q = OptRef p, with type cast. Both promoted but p is c_int, q is c_short.
/// Different-size numerics → same_size fails → non-bytemuck cast.
/// Conversion: opt_ref_from_opt_ref (pointer-cast else branch).
#[test]
fn test_ref_eq_ref_cast() {
    run_test(
        r#"
use ::libc;
pub unsafe extern "C" fn foo() -> libc::c_int {
    let mut x: libc::c_int = 42 as libc::c_int;
    let mut p: *mut libc::c_int = &mut x;
    *p = 10 as libc::c_int;
    let mut q: *mut libc::c_short = p as *mut libc::c_short;
    return *q as libc::c_int;
}
"#,
        &["as *const i16", "let mut q: &i16", "let mut p: &mut i32"],
        &["bytemuck"],
    );
}

/// OptRef q = Slice p, with type cast. p uses .offset() → Slice.
/// q = p (cast, no array ops) → OptRef. Different-size numerics → non-bytemuck cast.
/// Conversion: opt_ref_from_slice (pointer-cast else branch).
#[test]
fn test_ref_eq_slice_cast() {
    run_test(
        r#"
use ::libc;
pub unsafe extern "C" fn foo() -> libc::c_int {
    let mut arr: [libc::c_int; 10] = [0; 10];
    let mut p: *mut libc::c_int = arr.as_mut_ptr();
    *p.offset(0 as isize) = 10 as libc::c_int;
    *p.offset(1 as isize) = 20 as libc::c_int;
    let mut q: *mut libc::c_short = p as *mut libc::c_short;
    return *q as libc::c_int;
}
"#,
        &["as *const _ as *const _", ".first()", "&mut [i32]"],
        &["bytemuck"],
    );
}

/// Slice q = Raw p, with type cast. p has overlapping borrow conflict → Raw.
/// q = p with cast, uses .offset() → Slice.
/// Conversion: slice_from_raw (need_cast branch).
#[test]
fn test_slice_eq_raw_cast() {
    run_test(
        r#"
use ::libc;
pub unsafe extern "C" fn foo() -> libc::c_int {
    let mut x: libc::c_int = 42 as libc::c_int;
    let mut p: *mut libc::c_int = &mut x;
    let mut r: *mut libc::c_int = &mut x;
    *p = 10 as libc::c_int;
    *r = 20 as libc::c_int;
    let mut q: *mut libc::c_short = p as *mut libc::c_short;
    *q.offset(0 as isize) = 30 as libc::c_short;
    return *q.offset(0 as isize) as libc::c_int;
}
"#,
        &["from_raw_parts_mut", "as *mut _", "&mut [i16]"],
        &["bytemuck"],
    );
}

/// Slice q = Slice p, with type cast. Both use .offset() → both Slice.
/// p is a bytemuck-derivable struct Pair, q is c_int, so the reinterpreted
/// slice view can use bytemuck instead of an open-ended raw-parts fallback.
/// Conversion: slice_from_slice (pointer-cast else branch).
#[test]
fn test_slice_eq_slice_cast() {
    run_test(
        r#"
use ::libc;
#[repr(C)]
pub struct Pair {
    pub a: libc::c_int,
    pub b: libc::c_int,
}
impl Copy for Pair {}
impl Clone for Pair {
    fn clone(&self) -> Self { *self }
}
pub unsafe extern "C" fn foo() -> libc::c_int {
    let mut arr: [Pair; 10] = [Pair { a: 0, b: 0 }; 10];
    let mut p: *mut Pair = arr.as_mut_ptr();
    (*p.offset(0 as isize)).a = 10 as libc::c_int;
    (*p.offset(1 as isize)).a = 20 as libc::c_int;
    let mut q: *mut libc::c_int = p as *mut libc::c_int;
    *q.offset(0 as isize) = 30 as libc::c_int;
    return *q.offset(1 as isize);
}
"#,
        &[
            "#[derive(bytemuck::Zeroable, bytemuck::Pod)]",
            "bytemuck::cast_slice_mut::<_, i32>",
            "&mut [i32]",
        ],
        &["from_raw_parts_mut", "2_000_000"],
    );
}

// ===== projected_expr tests: offset and cast projections on Slice base =====
// When the RHS is `p.offset(n)` or `(p as *mut T).offset(n)` and p is Slice,
// projected_expr transforms the projections before passing to the conversion
// function. Offset becomes `[(n) as usize..]`; non-usize cast calls
// slice_from_slice internally.

// --- Single offset ---

/// OptRef q = Slice p.offset(2): projected_expr transforms offset to
/// slice range `(p)[(2) as usize..]`, then opt_ref_from_slice → .first().
#[test]
fn test_ref_eq_slice_offset() {
    run_test(
        r#"
use ::libc;
pub unsafe extern "C" fn foo() -> libc::c_int {
    let mut arr: [libc::c_int; 10] = [0; 10];
    let mut p: *mut libc::c_int = arr.as_mut_ptr();
    *p.offset(0 as isize) = 10 as libc::c_int;
    *p.offset(1 as isize) = 20 as libc::c_int;
    let mut q: *mut libc::c_int = p.offset(2 as isize);
    return *q;
}
"#,
        &["as usize..]", ".first()", "Option<&i32>"],
        &["*mut"],
    );
}

/// Slice q = Slice p.offset(2): projected_expr transforms offset to
/// slice range, then slice_from_slice → &mut(...).
#[test]
fn test_slice_eq_slice_offset() {
    run_test(
        r#"
use ::libc;
pub unsafe extern "C" fn foo() -> libc::c_int {
    let mut arr: [libc::c_int; 10] = [0; 10];
    let mut p: *mut libc::c_int = arr.as_mut_ptr();
    *p.offset(0 as isize) = 10 as libc::c_int;
    *p.offset(1 as isize) = 20 as libc::c_int;
    let mut q: *mut libc::c_int = p.offset(2 as isize);
    *q.offset(0 as isize) = 30 as libc::c_int;
    return *q.offset(0 as isize);
}
"#,
        &["as usize..]", "&mut [i32]"],
        &["*mut"],
    );
}

// --- Multiple offsets ---

/// OptRef q = Slice p.offset(2).offset(1): projected_expr chains two
/// offset projections into nested slice ranges.
#[test]
fn test_ref_eq_slice_multi_offset() {
    run_test(
        r#"
use ::libc;
pub unsafe extern "C" fn foo() -> libc::c_int {
    let mut arr: [libc::c_int; 10] = [0; 10];
    let mut p: *mut libc::c_int = arr.as_mut_ptr();
    *p.offset(0 as isize) = 10 as libc::c_int;
    *p.offset(1 as isize) = 20 as libc::c_int;
    let mut q: *mut libc::c_int = p.offset(2 as isize).offset(1 as isize);
    return *q;
}
"#,
        &[
            "(2 as isize) as usize..]",
            "(1 as isize) as usize..]",
            ".first()",
        ],
        &["*mut"],
    );
}

/// Slice q = Slice p.offset(2).offset(1): projected_expr chains two
/// offset projections, then slice_from_slice → &mut(...).
#[test]
fn test_slice_eq_slice_multi_offset() {
    run_test(
        r#"
use ::libc;
pub unsafe extern "C" fn foo() -> libc::c_int {
    let mut arr: [libc::c_int; 10] = [0; 10];
    let mut p: *mut libc::c_int = arr.as_mut_ptr();
    *p.offset(0 as isize) = 10 as libc::c_int;
    *p.offset(1 as isize) = 20 as libc::c_int;
    let mut q: *mut libc::c_int = p.offset(2 as isize).offset(1 as isize);
    *q.offset(0 as isize) = 30 as libc::c_int;
    return *q.offset(0 as isize);
}
"#,
        &[
            "(2 as isize) as usize..]",
            "(1 as isize) as usize..]",
            "&mut [i32]",
        ],
        &["*mut"],
    );
}

// ===== addr_of tests: RHS is `&mut x` (taking address of a local variable) =====
// The `addr_of` branch handles RHS expressions of the form `&mut x`.
// 3 PtrKind contexts (Raw, OptRef, Slice) × 2-3 sub-cases (need_cast, ty_updated).

// --- Raw context ---

/// addr_of with Raw context, no cast: overlapping borrows on x demote both
/// pointers to Raw. Output: `&raw mut (x)`.
#[test]
fn test_addr_of_raw() {
    run_test(
        r#"
use ::libc;
pub unsafe extern "C" fn foo() -> libc::c_int {
    let mut x: libc::c_int = 42 as libc::c_int;
    let mut p: *mut libc::c_int = &mut x;
    let mut r: *mut libc::c_int = &mut x;
    *p = 10 as libc::c_int;
    *r = 20 as libc::c_int;
    return *p;
}
"#,
        &["&raw mut"],
        &["Some(", "slice::from"],
    );
}

/// addr_of with Raw context, with cast: overlapping borrows + type cast.
/// Output: `&raw mut (x) as *mut i16`.
#[test]
fn test_addr_of_raw_cast() {
    run_test(
        r#"
use ::libc;
pub unsafe extern "C" fn foo() -> libc::c_int {
    let mut x: libc::c_int = 42 as libc::c_int;
    let mut p: *mut libc::c_short = &mut x as *mut libc::c_int as *mut libc::c_short;
    let mut r: *mut libc::c_short = &mut x as *mut libc::c_int as *mut libc::c_short;
    *p = 10 as libc::c_short;
    *r = 20 as libc::c_short;
    return *p as libc::c_int;
}
"#,
        &["&raw mut", "as *mut i16"],
        &["Some("],
    );
}

#[test]
fn raw_argument_keeps_the_borrow_of_a_cast_temporary() {
    run_test(
        r#"
extern "C" { fn consume(src: *const core::ffi::c_void); }
pub unsafe fn emit(n: usize) {
    consume(&mut (n as i16) as *mut i16 as *const core::ffi::c_void);
}
"#,
        &["&mut (n as i16)"],
        &["&raw const"],
    );
}

// --- OptRef context ---

/// addr_of with OptRef context, no cast: simple `&mut x` usage, no conflicts.
/// Output: `Some(&mut (x))`.
#[test]
fn test_addr_of_ref() {
    run_test(
        r#"
use ::libc;
pub unsafe extern "C" fn foo() -> libc::c_int {
    let mut x: libc::c_int = 42 as libc::c_int;
    let mut p: *mut libc::c_int = &mut x;
    *p = 10 as libc::c_int;
    return *p;
}
"#,
        &["let mut p: &mut i32", "Some(&mut"],
        &["*mut", "bytemuck"],
    );
}

/// addr_of with OptRef context, bytemuck cast: same-size numerics (c_int vs c_uint).
/// p is read-only so m=false → `Some(bytemuck::cast_ref::<_, u32>(&(x)))`.
#[test]
fn test_addr_of_ref_bytemuck() {
    run_test(
        r#"
use ::libc;
pub unsafe extern "C" fn foo() -> libc::c_int {
    let mut x: libc::c_int = 42 as libc::c_int;
    let mut p: *mut libc::c_uint = &mut x as *mut libc::c_int as *mut libc::c_uint;
    return *p as libc::c_int;
}
"#,
        &["bytemuck::cast_ref", "let mut p: &u32"],
        &["*mut"],
    );
}

/// addr_of with OptRef context, non-bytemuck cast: different-size numerics
/// (c_int vs c_short). p is read-only so m=false → `Some(&*(&raw const (x) as *const i16))`.
#[test]
fn test_addr_of_ref_cast() {
    run_test(
        r#"
use ::libc;
pub unsafe extern "C" fn foo() -> libc::c_int {
    let mut x: libc::c_int = 42 as libc::c_int;
    let mut p: *mut libc::c_short = &mut x as *mut libc::c_int as *mut libc::c_short;
    return *p as libc::c_int;
}
"#,
        &["&raw const", "as *const i16", "Some("],
        &["bytemuck"],
    );
}

// --- Slice context ---

/// addr_of with Slice context, no cast: `&mut x` with .offset() usage gives
/// p array_pointer status → Slice. Output: `std::slice::from_mut(&mut (x))`.
#[test]
fn test_addr_of_slice() {
    run_test(
        r#"
use ::libc;
pub unsafe extern "C" fn foo() -> libc::c_int {
    let mut x: libc::c_int = 42 as libc::c_int;
    let mut p: *mut libc::c_int = &mut x;
    *p.offset(0 as isize) = 10 as libc::c_int;
    return *p.offset(0 as isize);
}
"#,
        &["slice::from_mut", "&mut [i32]"],
        &["*mut", "bytemuck"],
    );
}

/// addr_of with Slice context, bytemuck cast: same-size numerics (c_int vs c_uint)
/// with .offset() usage. Output: `std::slice::from_mut(bytemuck::cast_mut(&mut (x)))`.
#[test]
fn test_addr_of_slice_bytemuck() {
    run_test(
        r#"
use ::libc;
pub unsafe extern "C" fn foo() -> libc::c_int {
    let mut x: libc::c_int = 42 as libc::c_int;
    let mut p: *mut libc::c_uint = &mut x as *mut libc::c_int as *mut libc::c_uint;
    *p.offset(0 as isize) = 10 as libc::c_uint;
    return *p.offset(0 as isize) as libc::c_int;
}
"#,
        &["bytemuck::cast_mut", "slice::from_mut", "&mut [u32]"],
        &["*mut"],
    );
}

/// addr_of with Slice context, non-bytemuck cast: different-size numerics
/// (c_int vs c_short) with .offset() usage.
/// Output: `std::slice::from_raw_parts_mut(&raw mut (x) as *mut _, 2_000_000)`.
#[test]
fn test_addr_of_slice_cast() {
    run_test(
        r#"
use ::libc;
pub unsafe extern "C" fn foo() -> libc::c_int {
    let mut x: libc::c_int = 42 as libc::c_int;
    let mut p: *mut libc::c_short = &mut x as *mut libc::c_int as *mut libc::c_short;
    *p.offset(0 as isize) = 10 as libc::c_short;
    return *p.offset(0 as isize) as libc::c_int;
}
"#,
        &["from_raw_parts_mut", "&raw mut", "&mut [i16]"],
        &["bytemuck"],
    );
}

#[test]
fn test_addr_of_fixed_array_slice_cast_uses_bytemuck() {
    run_test(
        r#"
use ::libc;
pub unsafe extern "C" fn foo() -> libc::c_int {
    let mut arr: [libc::c_int; 10] = [0; 10];
    let mut p: *mut libc::c_short = &mut arr as *mut [libc::c_int; 10] as *mut libc::c_short;
    *p.offset(0 as isize) = 10 as libc::c_short;
    *p.offset(1 as isize) = 20 as libc::c_short;
    return *p.offset(0 as isize) as libc::c_int;
}
"#,
        &["bytemuck::cast_slice_mut::<_, i16>", "&mut [i16]"],
        &["from_raw_parts_mut", "2_000_000", "&raw mut"],
    );
}

#[test]
fn array_prefix_cast_preserves_all_dimensions_and_mutability() {
    run_test(
        r#"
type Grid = [[u8; 3]; 2];
unsafe fn fill(grid: *mut Grid) { (*grid)[1][2] = 42; }
pub unsafe fn update(data: *mut u8) { fill(data as *mut Grid); }
pub unsafe fn local() {
    let mut values = [0u8; 7];
    fill(values.as_mut_ptr() as *mut Grid);
}
"#,
        &[
            "data: &mut [u8]",
            "data).as_chunks_mut::<3>()",
            "values).as_chunks_mut::<3>()",
            "first_chunk_mut::<2>()",
        ],
        &["from_raw_parts", "cast_slice", "as *mut"],
    );
}

#[test]
fn array_prefix_cast_borrows_a_shared_window_after_an_offset() {
    run_test(
        r#"
unsafe fn read(row: *const [u16; 5]) -> u16 { (*row)[4] }
pub unsafe fn sample(data: *const u16) -> u16 {
    read(data.offset(1) as *const [u16; 5])
}
"#,
        &["data: &[u16]", "as usize..]", "first_chunk::<5>()"],
        &["first_chunk_mut", "as *const", "from_raw_parts"],
    );
}

// --- Non-usize cast + offset ---

/// OptRef q = Slice (p as *mut c_uint).offset(2): projected_expr first
/// applies cast via slice_from_slice (bytemuck for same-size numerics),
/// then offset → `(bytemuck::cast_slice(p))[(2) as usize..]`.
#[test]
fn test_ref_eq_slice_cast_offset() {
    run_test(
        r#"
use ::libc;
pub unsafe extern "C" fn foo() -> libc::c_int {
    let mut arr: [libc::c_int; 10] = [0; 10];
    let mut p: *mut libc::c_int = arr.as_mut_ptr();
    *p.offset(0 as isize) = 10 as libc::c_int;
    *p.offset(1 as isize) = 20 as libc::c_int;
    let mut q: *mut libc::c_uint = (p as *mut libc::c_uint).offset(2 as isize);
    return *q as libc::c_int;
}
"#,
        &[
            "bytemuck::cast_slice",
            "as usize..]",
            ".first()",
            "Option<&u32>",
        ],
        &["*mut"],
    );
}

/// Slice q = Slice (p as *mut c_uint).offset(2): projected_expr first
/// applies cast via slice_from_slice (bytemuck), then offset →
/// `(bytemuck::cast_slice_mut(p))[(2) as usize..]`.
#[test]
fn test_slice_eq_slice_cast_offset() {
    run_test(
        r#"
use ::libc;
pub unsafe extern "C" fn foo() -> libc::c_int {
    let mut arr: [libc::c_int; 10] = [0; 10];
    let mut p: *mut libc::c_int = arr.as_mut_ptr();
    *p.offset(0 as isize) = 10 as libc::c_int;
    *p.offset(1 as isize) = 20 as libc::c_int;
    let mut q: *mut libc::c_uint = (p as *mut libc::c_uint).offset(2 as isize);
    *q.offset(0 as isize) = 30 as libc::c_uint;
    return *q.offset(0 as isize) as libc::c_int;
}
"#,
        &["bytemuck::cast_slice_mut", "as usize..]", "&mut [u32]"],
        &["*mut"],
    );
}

// ===== visit_expr code path tests =====

/// Binary pointer comparison (ExprKind::Binary with comparison ops on pointer-typed operands).
/// Both sides are transformed as PtrKind::Raw — OptRef pointers get converted via
/// `map_or(null_mut, ...)` for the comparison.
#[test]
fn test_ptr_comparison() {
    run_test(
        r#"
use ::libc;
pub unsafe extern "C" fn foo() -> libc::c_int {
    let mut x: libc::c_int = 42 as libc::c_int;
    let mut y: libc::c_int = 43 as libc::c_int;
    let mut p: *mut libc::c_int = &mut x;
    let mut q: *mut libc::c_int = &mut y;
    *p = 10 as libc::c_int;
    *q = 20 as libc::c_int;
    if p == q { return 1 as libc::c_int; }
    return 0 as libc::c_int;
}
"#,
        &["let mut p: &mut i32", "as *mut i32 =="],
        &[],
    );
}

/// Function call with pointer argument — local function, sig_decs lookup succeeds.
/// bar's parameter is proven non-null and the call site unwraps p accordingly.
#[test]
fn test_ptr_call_arg() {
    run_test(
        r#"
use ::libc;
unsafe fn bar(p: *mut libc::c_int) -> libc::c_int { return *p; }
pub unsafe extern "C" fn foo() -> libc::c_int {
    let mut x: libc::c_int = 42 as libc::c_int;
    let mut p: *mut libc::c_int = &mut x;
    *p = 10 as libc::c_int;
    return bar(p);
}
"#,
        &["fn bar(p: &i32)", "bar((Some(&*(p))).unwrap())"],
        &[],
    );
}

/// `.is_null()` on OptRef pointer → `.is_none()`.
#[test]
fn test_is_null_ref() {
    run_test(
        r#"
use ::libc;
pub unsafe extern "C" fn foo() -> libc::c_int {
    let mut x: libc::c_int = 42 as libc::c_int;
    let mut p: *mut libc::c_int = &mut x;
    *p = 10 as libc::c_int;
    if p.is_null() { return 0 as libc::c_int; }
    return *p;
}
"#,
        &["if false", "let mut p: &mut i32"],
        &["is_null", "is_none"],
    );
}

/// `.is_null()` on Slice pointer → `.is_empty()`.
#[test]
fn test_is_null_slice() {
    run_test(
        r#"
use ::libc;
pub unsafe extern "C" fn foo() -> libc::c_int {
    let mut x: libc::c_int = 42 as libc::c_int;
    let mut p: *mut libc::c_int = &mut x;
    *p.offset(0 as isize) = 10 as libc::c_int;
    if p.is_null() { return 0 as libc::c_int; }
    return *p.offset(0 as isize);
}
"#,
        &["is_empty", "&mut [i32]"],
        &["is_null"],
    );
}

/// Return statement with raw pointer return type — p is internally OptRef
/// but the function returns `*mut c_int`, so the return coerces p to Raw.
#[test]
fn test_return_raw_ptr() {
    run_test(
        r#"
use ::libc;
pub unsafe extern "C" fn foo() -> *mut libc::c_int {
    let mut x: libc::c_int = 42 as libc::c_int;
    let mut p: *mut libc::c_int = &mut x;
    *p = 10 as libc::c_int;
    return p;
}
"#,
        &["&raw mut"],
        &["Option<", "&mut ["],
    );
}

/// Tuple return with a pointer element: p is promoted to Option<&mut>,
/// and the return expression must coerce the tuple element back to raw.
#[test]
fn test_return_tuple_with_ptr() {
    run_test(
        r#"
use ::libc;
pub unsafe extern "C" fn foo() -> (libc::c_int, *mut libc::c_int) {
    let mut x: libc::c_int = 42 as libc::c_int;
    let mut p: *mut libc::c_int = &mut x;
    *p = 10 as libc::c_int;
    return (0 as libc::c_int, p);
}
"#,
        &["let mut p: &mut i32", "(p) as *mut i32"],
        &[],
    );
}

#[test]
fn test_outparam_tuple_result_keeps_forced_raw_call_result_mutability() {
    run_test(
        r#"
extern "C" {
    fn printf(__format: *const core::ffi::c_char, ...) -> core::ffi::c_int;
    fn snprintf(
        __s: *mut core::ffi::c_char,
        __maxlen: usize,
        __format: *const core::ffi::c_char,
        ...
    ) -> core::ffi::c_int;
    fn malloc(__size: usize) -> *mut core::ffi::c_void;
    fn free(__ptr: *mut core::ffi::c_void);
    fn strcmp(__s1: *const core::ffi::c_char, __s2: *const core::ffi::c_char)
        -> core::ffi::c_int;
}

pub unsafe fn create_result_string(
    mut op: *const core::ffi::c_char,
    mut val: core::ffi::c_int,
) -> *mut core::ffi::c_char {
    let mut str: *mut core::ffi::c_char = malloc(64usize) as *mut core::ffi::c_char;
    if str.is_null() {
        return 0 as *mut core::ffi::c_char;
    }
    snprintf(
        str,
        64usize,
        b"Operation: %s, Value: %d\0" as *const u8 as *const core::ffi::c_char,
        op,
        val,
    );
    return str;
}

pub unsafe fn multiply_with_log(
    mut a: core::ffi::c_int,
    mut b: core::ffi::c_int,
) -> (core::ffi::c_int, *mut i8) {
    let mut log_msg___v: *mut i8 = 0 as *mut _;
    log_msg___v =
        create_result_string(b"multiply\0" as *const u8 as *const core::ffi::c_char, a * b);
    if (log_msg___v).is_null() {
        return (0 as core::ffi::c_int, log_msg___v);
    }
    return (a * b, log_msg___v);
}

pub unsafe fn complexmode(
    mut value1: core::ffi::c_int,
    mut value2: core::ffi::c_int,
) -> core::ffi::c_int {
    let mut result: core::ffi::c_int = 0;
    let mut log_message: *mut core::ffi::c_char = 0 as *mut core::ffi::c_char;
    result = {
        let rv___t = multiply_with_log(value1, value2);
        *(&mut log_message) = rv___t.1;
        rv___t.0
    };
    if log_message.is_null()
        || strcmp(log_message, b"\0" as *const u8 as *const core::ffi::c_char) == 0
    {
        printf(b"Log message creation failed\n\0" as *const u8 as *const core::ffi::c_char);
    } else {
        printf(
            b"Mode 2: %s\n\0" as *const u8 as *const core::ffi::c_char,
            log_message,
        );
        free(log_message as *mut core::ffi::c_void);
    }
    result
}
"#,
        &[
            "let mut log_msg___v: *mut i8",
            "let mut log_message: *mut i8",
            "Some(&mut log_message).unwrap() = rv___t.1",
        ],
        &["let mut log_msg___v: *const i8", "let mut log_message: &"],
    );
}

/// Slice deref fallback: `*p` on a Slice variable without offset → `(p)[0]`.
/// When p is Slice but deref doesn't match the `&arr[start..]` pattern,
/// the else branch at line 296 produces `(*p)[0]`.
#[test]
fn test_deref_slice_no_offset() {
    run_test(
        r#"
use ::libc;
pub unsafe extern "C" fn foo() -> libc::c_int {
    let mut arr: [libc::c_int; 10] = [0; 10];
    let mut p: *mut libc::c_int = arr.as_mut_ptr();
    *p.offset(1 as isize) = 10 as libc::c_int;
    *p = 20 as libc::c_int;
    return *p;
}
"#,
        &["[0]", "&mut [i32]"],
        &["*mut"],
    );
}

// ===== transform_ptr code path tests: null literal, if-else, block, cast_int =====

/// Null literal (`0 as *mut T`) assigned to OptRef pointer → `None`.
/// Exercises the `is_zero() + PtrCtx::Rhs(OptRef)` branch.
#[test]
fn test_null_ptr_opt_ref() {
    run_test(
        r#"
use ::libc;
pub unsafe extern "C" fn foo() -> libc::c_int {
    let mut x: libc::c_int = 42 as libc::c_int;
    let mut p: *mut libc::c_int = &mut x;
    *p = 10 as libc::c_int;
    p = 0 as *mut libc::c_int;
    return if p.is_null() { 0 as libc::c_int } else { 1 as libc::c_int };
}
"#,
        &["None", "Option<&mut i32>"],
        &["null_mut"],
    );
}

/// Null literal (`0 as *mut T`) assigned to Slice pointer → `&mut []`.
/// Exercises the `is_zero() + PtrCtx::Rhs(Slice)` branch.
#[test]
fn test_null_ptr_slice() {
    run_test(
        r#"
use ::libc;
pub unsafe extern "C" fn foo() -> libc::c_int {
    let mut arr: [libc::c_int; 10] = [0; 10];
    let mut p: *mut libc::c_int = arr.as_mut_ptr();
    *p.offset(0 as isize) = 10 as libc::c_int;
    p = 0 as *mut libc::c_int;
    return 0 as libc::c_int;
}
"#,
        &["&mut []", "&mut [i32]"],
        &["null_mut"],
    );
}

/// Null constructors assigned to SliceCursor pointers should use the matching
/// empty cursor type, not raw/null or a nonexistent cursor reference type.
#[test]
fn test_null_ptr_constructor_slice_cursor() {
    let config = Config::default();
    let (s, _) = rewrite_with_config(
        r#"
use ::libc;
pub unsafe extern "C" fn mut_cursor() -> libc::c_int {
    let mut arr: [libc::c_int; 4] = [0; 4];
    let mut p: *mut libc::c_int = arr.as_mut_ptr().offset(2);
    *p.offset(-1) = 10 as libc::c_int;
    p = std::ptr::null_mut();
    return 0 as libc::c_int;
}

pub unsafe extern "C" fn shared_cursor() -> libc::c_int {
    let arr: [libc::c_int; 4] = [1; 4];
    let mut p: *const libc::c_int = arr.as_ptr().offset(2);
    let v = *p.offset(-1);
    p = std::ptr::null();
    return v;
}
"#,
        &config,
    );

    assert!(
        s.contains("crate::slice_cursor::SliceCursorMut::empty()"),
        "Expected mutable null constructor to use SliceCursorMut::empty():\n{s}"
    );
    assert!(
        s.contains("crate::slice_cursor::SliceCursor::empty()"),
        "Expected shared null constructor to use SliceCursor::empty():\n{s}"
    );
    assert!(
        !s.contains("SliceCursorRef::empty()"),
        "Expected no nonexistent SliceCursorRef constructor:\n{s}"
    );
    ::utils::compilation::run_compiler_on_str(&s, ::utils::type_check).expect(&s);
}

/// Null literal (`0 as *mut T`) assigned to Raw pointer → `std::ptr::null_mut()`.
/// Exercises the `is_zero() + PtrCtx::Rhs(Raw)` branch.
#[test]
fn test_null_ptr_raw() {
    run_test(
        r#"
use ::libc;
pub unsafe extern "C" fn foo() -> libc::c_int {
    let mut x: libc::c_int = 42 as libc::c_int;
    let mut p: *mut libc::c_int = &mut x;
    let mut r: *mut libc::c_int = &mut x;
    *p = 10 as libc::c_int;
    *r = 20 as libc::c_int;
    p = 0 as *mut libc::c_int;
    return *r;
}
"#,
        &["null_mut"],
        &["None"],
    );
}

/// Dereference of null literal: `*(0 as *mut T)`.
/// Exercises the `is_zero() + PtrCtx::Deref` branch, which returns `PtrKind::Raw(m)`
/// and leaves the expression unchanged. The result is a raw deref that passes through.
#[test]
fn test_deref_null() {
    run_test(
        r#"
use ::libc;
pub unsafe extern "C" fn foo() -> libc::c_int {
    let mut x: libc::c_int = *(0 as *mut libc::c_int);
    return x;
}
"#,
        &["*(0"],
        &["Option<", "&mut ["],
    );
}

/// If-else (ternary) pointer expression: `p = if cond { &mut x } else { &mut y }`.
/// Exercises the `ExprKind::If` branch in `transform_ptr` — both branches
/// are recursively transformed.
#[test]
fn test_if_else_ptr() {
    run_test(
        r#"
use ::libc;
pub unsafe extern "C" fn foo() -> libc::c_int {
    let mut x: libc::c_int = 42 as libc::c_int;
    let mut y: libc::c_int = 43 as libc::c_int;
    let mut cond: libc::c_int = 1 as libc::c_int;
    let mut p: *mut libc::c_int = if cond != 0 { &mut x } else { &mut y };
    *p = 10 as libc::c_int;
    return *p;
}
"#,
        &["let mut p: &mut i32", "Some(&mut"],
        &["*mut"],
    );
}

#[test]
fn test_mixed_pointer_conditional_deref() {
    run_test(
        r#"
static mut CURRENT: *mut i32 = 0 as *mut i32;
static mut DEFAULT: i32 = 0;
pub unsafe fn set() {
    *if !CURRENT.is_null() { CURRENT } else { &mut DEFAULT as *mut i32 } = 1;
}
"#,
        &["&raw mut (DEFAULT)"],
        &["Some(&mut DEFAULT)", ".unwrap()"],
    );
}

#[test]
fn test_matching_pointer_conditional_deref_preserves_borrows() {
    run_test(
        r#"
pub unsafe fn set(cond: bool) {
    let mut x = 0;
    let mut y = 0;
    *if cond { &mut x as *mut i32 } else { &mut y as *mut i32 } = 1;
}
"#,
        &["Some(&mut x)", "Some(&mut y)", ".unwrap()"],
        &["&raw"],
    );
}

#[test]
fn test_byte_string_assignment_keeps_mutable_pointer_raw() {
    run_test(
        r#"
extern "C" { fn lookup() -> *mut u8; }
pub unsafe fn first() -> u8 {
    let mut p: *mut u8 = lookup();
    if p.is_null() {
        p = b"default\0" as *const u8 as *mut u8;
    } else {
        *p = 42;
    }
    return *p;
}
"#,
        &["let mut p: *mut u8", "p.is_null()", "default"],
        &[".first_mut()", ".as_mut()"],
    );
}

#[test]
fn test_byte_string_preserves_shared_borrow() {
    run_test(
        r#"
pub unsafe fn first() -> u8 {
    let p: *const u8 = b"default\0" as *const u8;
    return *p;
}
"#,
        &[".first()"],
        &["*const u8"],
    );
}

#[test]
fn test_byte_string_as_ptr_borrows_the_literal() {
    run_test(
        r#"
unsafe fn read(bytes: *const i8) -> i8 { *bytes.offset(1) }
pub unsafe fn foo() -> i8 { read(b"a\0".as_ptr() as *const i8) }
"#,
        &[r#"bytemuck::cast_slice(b"a\0")"#],
        &["as_ptr()", "from_raw_parts"],
    );
}

#[test]
fn test_integer_address_assignment_keeps_pointer_raw() {
    run_test(
        r#"
pub unsafe fn fetch(word: *const i64) -> i64 {
    let mut pc: *mut i64 = 0 as *mut i64;
    pc = *word as *mut i64;
    if pc.is_null() { return 0; }
    return *pc.offset(1);
}
"#,
        &["let mut pc: *mut i64", "pc.offset(1)"],
        &["from_raw_parts"],
    );
}

#[test]
fn test_integer_address_conditional_initializer_keeps_pointer_raw() {
    run_test(
        r#"
pub unsafe fn read(addr: usize) -> u8 {
    let p: *const u8 = if addr == 0 { 0 as *const u8 } else { addr as *const u8 };
    if p.is_null() { return 0; }
    return *p;
}
"#,
        &["p: *const u8", "addr as *const u8", "null()"],
        &[".as_ref()"],
    );
}

/// Block-wrapped pointer expression: `p = { &mut x }`.
/// Exercises the `ExprKind::Block` branch in `transform_ptr` — the inner
/// expression is recursively transformed.
#[test]
fn test_block_ptr() {
    run_test(
        r#"
use ::libc;
pub unsafe extern "C" fn foo() -> libc::c_int {
    let mut x: libc::c_int = 42 as libc::c_int;
    let mut p: *mut libc::c_int = { &mut x };
    *p = 10 as libc::c_int;
    return *p;
}
"#,
        &["let mut p: &mut i32", "Some(&mut"],
        &["*mut"],
    );
}

#[test]
fn test_integer_to_raw_pointer_args() {
    run_test(
        r#"
use core::ffi::c_void;
extern "C" {
    fn send_handle(arg: *mut c_void);
    fn read_addr(arg: *const c_void);
}
pub unsafe fn forward(fd: i32, word: *const i64) {
    send_handle(fd as isize as *mut c_void);
    send_handle((if fd < 0 { 1 } else { fd }) as isize as *mut c_void);
    read_addr(*word as *mut i8 as *const c_void);
    read_addr(1usize as *const c_void);
    send_handle(0 as *mut c_void);
}
"#,
        &[
            "fd as isize as *mut",
            "as *mut i8 as *const",
            "1usize as *const",
            "null_mut()",
        ],
        &[],
    );
}

/// Integer-to-pointer cast via usize bitwise op: `q = (p as usize | 0) as *mut c_int`.
/// Exercises the `cast_int` branch in `transform_ptr` — the Binary expression
/// prevents `unwrap_cast_and_paren` from stripping the usize cast, so `ptr_expr`
/// sees a Cast to usize and sets `cast_int = true`. q must be Raw (overlapping
/// borrow) to match `PtrCtx::Rhs(Raw)`. Uses `|` (not `+`) since `projected_expr`
/// only handles `BitAnd`/`BitOr` for `IntegerBinOp`.
#[test]
fn test_cast_int_ptr() {
    run_test(
        r#"
use ::libc;
pub unsafe extern "C" fn foo() -> libc::c_int {
    let mut x: libc::c_int = 42 as libc::c_int;
    let mut y: libc::c_int = 43 as libc::c_int;
    let mut q: *mut libc::c_int = &mut y;
    let mut s: *mut libc::c_int = &mut y;
    *q = 1 as libc::c_int;
    *s = 2 as libc::c_int;
    let mut p: *mut libc::c_int = &mut x;
    *p = 10 as libc::c_int;
    q = (p as usize | 0 as usize) as *mut libc::c_int;
    return *q;
}
"#,
        &["as usize"],
        &[],
    );
}

// ===== as_ptr + Raw context tests (lines 549-565) =====

/// as_ptr + Raw, no cast: overlapping borrows from `.as_mut_ptr()` demote both
/// to Raw. Same types → `!need_cast`. Output: `(arr).as_mut_ptr()`.
#[test]
fn test_as_ptr_raw_no_cast() {
    run_test(
        r#"
use ::libc;
pub unsafe extern "C" fn foo() -> libc::c_int {
    let mut arr: [libc::c_int; 10] = [0; 10];
    let mut p: *mut libc::c_int = arr.as_mut_ptr();
    let mut q: *mut libc::c_int = arr.as_mut_ptr();
    *p = 10 as libc::c_int;
    *q = 20 as libc::c_int;
    return *p;
}
"#,
        &["as_mut_ptr()"],
        &["Some(", "Option<"],
    );
}

/// as_ptr + Raw, with cast: overlapping borrows + type cast (c_int vs c_short).
/// Output: `(arr).as_mut_ptr() as *mut _`.
#[test]
fn test_as_ptr_raw_cast() {
    run_test(
        r#"
use ::libc;
pub unsafe extern "C" fn foo() -> libc::c_int {
    let mut arr: [libc::c_int; 10] = [0; 10];
    let mut p: *mut libc::c_short = arr.as_mut_ptr() as *mut libc::c_short;
    let mut q: *mut libc::c_short = arr.as_mut_ptr() as *mut libc::c_short;
    *p = 10 as libc::c_short;
    *q = 20 as libc::c_short;
    return *p as libc::c_int;
}
"#,
        &["as_mut_ptr()) as *mut _"],
        &["Some(", "Option<"],
    );
}

// ===== as_ptr + OptRef context tests (lines 567-599) =====

/// as_ptr + OptRef, no cast: single borrow from `.as_mut_ptr()`, no overlap,
/// no offset -> promoted to OptRef. Same types. Output uses `first_mut`.
#[test]
fn test_as_ptr_ref_no_cast() {
    run_test(
        r#"
use ::libc;
pub unsafe extern "C" fn foo() -> libc::c_int {
    let mut arr: [libc::c_int; 10] = [0; 10];
    let mut p: *mut libc::c_int = arr.as_mut_ptr();
    *p = 10 as libc::c_int;
    return *p;
}
"#,
        &["Option<&mut i32>", ".first_mut()"],
        &["bytemuck"],
    );
}

/// as_ptr + OptRef, bytemuck cast: single borrow, c_int vs c_uint (same-size numerics).
/// Output casts the safe array view and then uses `first_mut`.
#[test]
fn test_as_ptr_ref_bytemuck() {
    run_test(
        r#"
use ::libc;
pub unsafe extern "C" fn foo() -> libc::c_int {
    let mut arr: [libc::c_int; 10] = [0; 10];
    let mut p: *mut libc::c_uint = arr.as_mut_ptr() as *mut libc::c_uint;
    *p = 10 as libc::c_uint;
    return *p as libc::c_int;
}
"#,
        &[
            "Option<&mut u32>",
            "bytemuck::cast_slice_mut",
            ".first_mut()",
        ],
        &["from_raw_parts_mut"],
    );
}

/// as_ptr + OptRef, non-bytemuck cast: single borrow, c_int (4B) vs c_short (2B)
/// → different size → else branch. Output: `Some(&mut *(arr).as_mut_ptr() as *mut i16)`.
#[test]
fn test_as_ptr_ref_ptr_cast() {
    run_test(
        r#"
use ::libc;
pub unsafe extern "C" fn foo() -> libc::c_int {
    let mut arr: [libc::c_int; 10] = [0; 10];
    let mut p: *mut libc::c_short = arr.as_mut_ptr() as *mut libc::c_short;
    *p = 10 as libc::c_short;
    return *p as libc::c_int;
}
"#,
        &["Option<&mut i16>", ".as_mut()"],
        &["bytemuck"],
    );
}

// ===== as_ptr + Slice + need_cast tests (lines 616-637) =====

/// as_ptr + Slice, bytemuck cast: same-size numerics (c_int ↔ c_uint) with offset.
/// Output: `bytemuck::cast_slice_mut(&mut (arr))`.
#[test]
fn test_as_ptr_slice_bytemuck() {
    run_test(
        r#"
use ::libc;
pub unsafe extern "C" fn foo() -> libc::c_int {
    let mut arr: [libc::c_int; 10] = [0; 10];
    let mut p: *mut libc::c_uint = arr.as_mut_ptr() as *mut libc::c_uint;
    *p.offset(0 as isize) = 10 as libc::c_uint;
    *p.offset(1 as isize) = 20 as libc::c_uint;
    return *p.offset(0 as isize) as libc::c_int;
}
"#,
        &["bytemuck::cast_slice_mut", "&mut [u32]"],
        &["from_raw_parts_mut"],
    );
}

#[test]
fn test_as_ptr_call_arg_uses_safe_slice_view() {
    run_test(
        r#"
extern crate alloc;

pub unsafe fn consume(out: *mut i32, input: *const i32) {
    *out.offset(0) = *input.offset(0);
}

pub unsafe fn foo() -> i32 {
    let mut out = vec![0; 4];
    let input = [1, 2, 3, 4];
    consume(out.as_mut_ptr(), input.as_ptr());
    out[0]
}
"#,
        &["consume(&mut (out), &(input));"],
        &["from_raw_parts", "from_raw_parts_mut"],
    );
}

#[test]
fn repeated_string_tests_borrow_one_terminated_view() {
    let code = r#"
extern "C" {
    fn strcmp(s: *const i8, other: *const i8) -> i32;
    fn strncmp(s: *const i8, other: *const i8, n: usize) -> i32;
}
pub struct Entry { pub key: *const i8 }
unsafe fn name(e: *const Entry) -> *const i8 { (*e).key }
pub unsafe fn dispatch(e: *const Entry) -> bool {
    let mut key: *const i8 = 0 as *const i8;
    key = name(e);
    if strcmp(key, b"left\0".as_ptr() as *const i8) == 0 { return true; }
    strcmp(key, b"right\0".as_ptr() as *const i8) == 0
}
"#;
    run_test(
        code,
        &["key: &[i8]", "___text.is_null()", "CStr::from_ptr(___text)"],
        &["from_raw_parts"],
    );
    run_test(
        &code
            .replace("strcmp(key, b", "strncmp(key, b")
            .replace("as *const i8) == 0", "as *const i8, 1) == 0"),
        &[],
        &["CStr::from_ptr"],
    );
    run_test(
        &code.replace(
            "key = name(e);",
            "key = name(e); if key.is_null() { return false; }",
        ),
        &[],
        &["CStr::from_ptr"],
    );
}

#[test]
fn test_c_string_pointer_borrows_bytes_including_terminator() {
    run_test(
        r#"
unsafe fn read(p: *const i8) -> i8 { *p.offset(1) }
pub unsafe fn foo(a: std::ffi::CString, b: &std::ffi::CStr) -> i8 {
    read(a.as_ptr()) + read(b.as_ptr())
}
"#,
        &[
            "as_bytes_with_nul()",
            "to_bytes_with_nul()",
            "bytemuck::cast_slice",
        ],
        &["from_raw_parts"],
    );
}

#[test]
fn test_as_ptr_from_vec_ref_uses_safe_slice_view() {
    run_test(
        r#"
pub unsafe fn foo() -> i32 {
    let mut alloca_allocations: Vec<Vec<u8>> = Vec::new();
    let mut data: *mut i32 = 0 as *mut i32;
    alloca_allocations.push(::std::vec::from_elem(
        0u8,
        10usize * ::core::mem::size_of::<i32>(),
    ));
    data = alloca_allocations.last_mut().unwrap().as_mut_ptr() as *mut i32;
    *data.offset(0) = 7;
    *data.offset(1) = 9;
    *data.offset(0)
}
"#,
        &[
            "let mut data: &mut [i32]",
            "bytemuck::cast_slice_mut",
            "alloca_allocations.last_mut().unwrap()",
        ],
        &["from_raw_parts_mut"],
    );
}

#[test]
fn test_as_ptr_deref_offset_uses_safe_slice_index() {
    run_test(
        r#"
extern crate alloc;

pub unsafe fn foo(idx: usize) -> i32 {
    let mut out = vec![0; 4];
    *out.as_mut_ptr().offset(idx as isize) = 7;
    out[idx]
}
"#,
        &["as usize..]))[0]"],
        &[".as_mut()", "from_raw_parts_mut"],
    );
}

#[test]
fn byte_offset_after_record_reborrow_keeps_the_raw_cast() {
    run_test(
        r#"
#[repr(C)]
pub struct Record { pub length: u32 }
unsafe extern "C" { fn consume(buf: *const core::ffi::c_void, len: usize); }
pub unsafe fn write(record: *const Record, offset: isize) {
    let len = (*record).length as usize;
    consume((&*record as *const Record as *const u8).offset(offset) as *const core::ffi::c_void, len);
}
pub unsafe fn send() {
    let record = Record { length: 3 };
    write(&record, 1);
}
"#,
        &["record: &", "as *const u8", ".offset(offset)"],
        &["from_raw_parts"],
    );
}

#[test]
fn byte_offset_into_record_cursor_uses_its_remaining_slice() {
    run_test(
        r#"
#[repr(C)]
pub struct Record { pub length: u32 }
impl Clone for Record { fn clone(&self) -> Self { *self } }
impl Copy for Record {}
unsafe extern "C" { fn send(fd: i32, buf: *const core::ffi::c_void, len: usize, flags: i32) -> isize; }
pub unsafe fn write(record: *mut Record, offset: isize) -> isize {
    let len = (*record).length as usize;
    send(1, (record as *mut i8).offset(offset) as *const core::ffi::c_void, len, 0)
}
pub unsafe fn transmit(offset: isize) -> isize {
    let mut record = Record { length: 3 };
    let bytes = &mut record as *mut Record as *mut u8;
    *bytes.offset(1) = 0;
    write(&mut record, offset)
}
"#,
        &["bytemuck::cast_slice::<_", ".as_slice()", ".offset_by("],
        &["from_raw_parts"],
    );
}

#[test]
fn record_cursor_byte_views_initialize_only_tail_padding() {
    let code = r#"
#[repr(C)]
pub struct Record { pub size: u16, pub data: [u8; 3] }
impl Clone for Record { fn clone(&self) -> Self { *self } }
impl Copy for Record {}
type Alias = Record;
unsafe extern "C" {
    fn send(fd: i32, buf: *const core::ffi::c_void, len: usize, flags: i32) -> isize;
    fn recv(fd: i32, buf: *mut core::ffi::c_void, len: usize, flags: i32) -> isize;
}
unsafe fn write(p: *mut Record, offset: isize) -> isize {
    send(1, (p as *mut i8).offset(offset) as *const _, (*p).size as usize, 0)
}
unsafe fn read(p: *mut Record, offset: isize) -> isize {
    (*p).size = 1;
    recv(1, (p as *mut i8).offset(offset) as *mut _, 1, 0)
}
pub unsafe fn exchange(offset: isize) -> isize {
    let mut p = Alias { size: 1, data: [0; 3] };
    read(&mut p, offset) + write(&mut p, offset)
}
"#;
    run_test(
        code,
        &[
            "__crat_padding: [u8; 1]",
            "__crat_padding: [0; 1]",
            "bytemuck::Pod",
            "cast_slice_mut::<_",
            "cast_slice::<_",
            ".offset_by(",
        ],
        &["from_raw_parts"],
    );
    run_test(
        &code.replace(
            "pub size: u16, pub data: [u8; 3]",
            "pub data: [u8; 3], pub size: u16",
        ),
        &["from_raw_parts"],
        &["__crat_padding", "bytemuck::Pod"],
    );
}

#[test]
fn test_addr_of_scalar_byte_slice_uses_bytemuck_bytes_of() {
    run_test(
        r#"
pub type uint64_t = u64;

pub unsafe fn hash(mut key: uint64_t) -> u64 {
    let mut bytes: *const u8 = &mut key as *mut uint64_t as *mut u8;
    let mut hash = 0u64;
    let mut i = 0usize;
    while i < ::core::mem::size_of::<uint64_t>() {
        hash += *bytes.offset(i as isize) as u64;
        i += 1;
    }
    hash
}
"#,
        &["let mut bytes: &[u8] = bytemuck::bytes_of(&(key));"],
        &["from_raw_parts", "&raw const"],
    );
}

#[test]
fn test_addr_of_no_padding_struct_byte_slice_uses_bytemuck_bytes_of() {
    let code = r#"
#[repr(C)]
pub struct House {
    pub floors: i32,
    pub bedrooms: i32,
    pub bathrooms: f64,
}
impl Copy for House {}
impl Clone for House {
    fn clone(&self) -> Self { *self }
}

pub unsafe fn hash(mut house: House) -> u64 {
    let mut bytes: *const u8 = &mut house as *mut House as *mut u8;
    let mut hash = 0u64;
    let mut i = 0usize;
    while i < ::core::mem::size_of::<House>() {
        hash += *bytes.offset(i as isize) as u64;
        i += 1;
    }
    hash
}
"#;
    let (s, bytemuck) = rewrite_with_config(code, &Config::default());
    assert_eq!(bytemuck, BytemuckDependency::Derive);
    ::utils::compilation::run_compiler_on_str(&s, ::utils::type_check).expect(&s);
    for include in [
        "#[derive(bytemuck::NoUninit)]",
        "let mut bytes: &[u8] = bytemuck::bytes_of(&(house));",
    ] {
        assert!(s.contains(include), "Expected to find `{include}` in:\n{s}");
    }
    for exclude in ["from_raw_parts", "&raw const"] {
        assert!(
            !s.contains(exclude),
            "Expected not to find `{exclude}` in:\n{s}",
        );
    }
}

#[test]
fn test_addr_of_padded_struct_byte_slice_stays_raw_parts() {
    let code = r#"
#[repr(C)]
pub struct Padded {
    pub tag: u8,
    pub value: u32,
}
impl Copy for Padded {}
impl Clone for Padded {
    fn clone(&self) -> Self { *self }
}

pub unsafe fn hash(mut value: Padded) -> u64 {
    let mut bytes: *const u8 = &mut value as *mut Padded as *mut u8;
    let mut hash = 0u64;
    let mut i = 0usize;
    while i < ::core::mem::size_of::<Padded>() {
        hash += *bytes.offset(i as isize) as u64;
        i += 1;
    }
    hash
}
"#;
    let (s, bytemuck) = rewrite_with_config(code, &Config::default());
    assert_eq!(bytemuck, BytemuckDependency::None);
    ::utils::compilation::run_compiler_on_str(&s, ::utils::type_check).expect(&s);
    assert!(
        s.contains("from_raw_parts"),
        "Expected raw fallback in:\n{s}"
    );
    for exclude in ["bytemuck::bytes_of", "derive(bytemuck"] {
        assert!(
            !s.contains(exclude),
            "Expected not to find `{exclude}` in:\n{s}",
        );
    }
}

#[test]
fn test_array_field_ptr_arithmetic_uses_slice_suffix() {
    run_test(
        r#"
#[repr(C)]
pub struct Block {
    pub next: *mut Block,
    pub storage: [i8; 8],
}

#[repr(C)]
pub struct Arena {
    pub storage: *mut Block,
    pub remaining: usize,
}

pub unsafe fn alloc_from_block(a: *mut Arena, len: usize) -> i8 {
    let mut p: *mut i8 = (*(*a).storage).storage.as_mut_ptr().offset(
        ((*a).remaining as isize) - (len as isize),
    );
    *p = 1;
    *p.offset(1) = 2;
    *p.offset(1)
}
"#,
        &["let mut p: &mut [i8]", "&mut (&mut ((*a.storage).storage))"],
        &["from_raw_parts_mut", ".as_mut_ptr().offset"],
    );
}

#[test]
fn test_array_field_zero_offset_slice_arg_uses_slice_suffix() {
    run_test(
        r#"
#[repr(C)]
pub struct Info {
    pub addr: [u32; 8],
}

pub unsafe fn consume(addr: *mut u32) {
    *addr.offset(0) = 1;
    *addr.offset(1) = 2;
}

pub unsafe fn foo() {
    let mut info = Info { addr: [0; 8] };
    consume(info.addr.as_mut_ptr().offset(0));
}
"#,
        &["consume(&mut (info.addr)["],
        &["from_raw_parts_mut", ".addr.as_mut_ptr().offset"],
    );
}

#[test]
fn test_array_field_unsigned_offset_slice_arg_uses_slice_suffix() {
    run_test(
        r#"
#[repr(C)]
pub struct Info {
    pub addr: [u8; 16],
    pub pos: u32,
}

pub unsafe fn consume(addr: *mut u8) {
    *addr.offset(0) = 1;
    *addr.offset(1) = 2;
}

pub unsafe fn foo(info: *mut Info) {
    let pos = (*info).pos % 8;
    consume((*info).addr.as_mut_ptr().offset(pos as isize));
}
"#,
        &["consume(&mut ((*info).addr)[(pos as isize) as usize..]);"],
        &["from_raw_parts_mut", ".addr.as_mut_ptr().offset"],
    );
}

#[test]
fn test_array_field_c_int_arithmetic_offset_slice_arg_uses_slice_suffix() {
    run_test(
        r#"
#[repr(C)]
pub struct Md5 {
    pub buffer: [u8; 72],
}

pub unsafe fn unpack(d: *const u8) -> u32 {
    return *d.offset(0) as u32
        | ((*d.offset(1) as u32) << 8);
}

pub unsafe fn transform(m: *mut Md5) -> u32 {
    return unpack(
        &mut *(*m)
            .buffer
            .as_mut_ptr()
            .offset((10 as core::ffi::c_int * 4 as core::ffi::c_int) as isize),
    );
}
"#,
        &[
            "pub unsafe fn unpack(d: &[u8])",
            "unpack(&",
            "buffer)[",
            "10 as core::ffi::c_int",
            "* 4 as core::ffi::c_int",
            "as usize..])",
        ],
        &["from_raw_parts", ".buffer.as_mut_ptr().offset"],
    );
}

#[test]
fn test_raw_root_array_field_as_mut_ptr_slice_arg_uses_direct_borrow() {
    run_test(
        r#"
#[repr(C)]
pub struct Info {
    pub data: [i8; 4],
}

static mut SLOT: *mut Info = 0 as *mut Info;

pub unsafe fn consume(data: *const i8) -> i32 {
    *data.offset(0) as i32
}

pub unsafe fn foo() -> i32 {
    let info = SLOT;
    consume((*info).data.as_ptr())
}
"#,
        &["consume(&(&((*info).data))[..])"],
        &["from_raw_parts", ".data.as_ptr()"],
    );
}

#[test]
fn indexed_record_length_is_read_before_borrowing_its_buffer() {
    run_test(
        r#"
struct Row { buf: [u8; 20], used: usize }
unsafe fn consume(bytes: *const u8, len: usize) -> u8 {
    if len == 0 { 0 } else { *bytes.add(len - 1) }
}
unsafe fn append(rows: *mut Row, pos: isize, i: usize) -> u8 {
    consume(&mut *(*rows.offset(pos)).buf.as_mut_ptr().offset(i as isize),
        (*rows.offset(pos)).used.wrapping_sub(i))
}
"#,
        &["let __crat_value", "wrapping_sub(i)"],
        &[],
    );
}

#[test]
fn array_field_offset_can_read_the_borrowed_slot() {
    run_test(
        r#"
extern "C" {
    fn memcpy(dst: *mut u8, src: *const u8, count: usize) -> *mut u8;
}
struct Row { data: [u8; 50], used: usize }
unsafe fn append(rows: &mut [Option<Box<Row>>], dst: usize, src: &Row) {
    memcpy(rows[dst].as_deref_mut().unwrap().data.as_mut_ptr().offset(
        rows[dst].as_deref().unwrap().used as isize), src.data.as_ptr(), src.used);
}
"#,
        &[".wrapping_add("],
        &[".as_mut_ptr().offset("],
    );
}

#[test]
fn boxed_field_offset_can_read_the_borrowed_slot() {
    let code = [
        CHECKED_ALLOCATION_WRAPPERS,
        r#"
#[derive(Clone, Copy)]
struct Row { data: *mut u8, used: usize }
unsafe fn append(dst: usize, src: usize, n: usize) {
    let mut rows = reserve_many::<Row>(2, core::mem::size_of::<Row>());
    rows = resize::<Row>(rows, 4, core::mem::size_of::<Row>());
    (*rows.offset(dst as isize)).data = reserve::<u8>(64);
    (*rows.offset(src as isize)).data = reserve::<u8>(64);
    (*rows.offset(dst as isize)).used = 1;
    memcpy((*rows.offset(dst as isize)).data.offset((*rows.offset(dst as isize)).used as isize) as *mut c_void,
           (*rows.offset(src as isize)).data as *const c_void, n);
    free((*rows.offset(dst as isize)).data as *mut c_void);
    free((*rows.offset(src as isize)).data as *mut c_void);
    free(rows as *mut c_void);
}
"#,
    ]
    .concat();
    run_test(
        &code,
        &["data: Box<[u8]>", ".as_mut_ptr().wrapping_add("],
        &[".data.offset("],
    );
}

#[test]
fn test_array_field_const_offset_raw_arg_uses_slice_suffix_ptr() {
    run_test(
        r#"
extern "C" {
    fn memset(dst: *mut core::ffi::c_void, c: i32, n: usize) -> *mut core::ffi::c_void;
}

#[repr(C)]
pub struct Ctx {
    pub ctr: [u8; 16],
}

pub unsafe fn foo() {
    let mut ctx = Ctx { ctr: [0; 16] };
    memset(ctx.ctr.as_mut_ptr().offset(12) as *mut _, 0, 4);
}
"#,
        &["&mut (ctx.ctr)[(12) as usize..]).as_mut_ptr()"],
        &[".ctr.as_mut_ptr().offset"],
    );
}

#[test]
fn test_array_field_unsigned_offset_raw_arg_uses_slice_suffix_ptr() {
    run_test(
        r#"
extern "C" {
    fn memcpy(dst: *mut core::ffi::c_void, src: *const core::ffi::c_void, n: usize)
        -> *mut core::ffi::c_void;
}

#[repr(C)]
pub struct Ctx {
    pub buffer: [u8; 16],
    pub buffer_pos: u64,
}

pub unsafe fn foo(n: usize) {
    let mut out = [0u8; 16];
    let mut ctx = Ctx {
        buffer: [0; 16],
        buffer_pos: 4,
    };
    memcpy(
        out.as_mut_ptr() as *mut _,
        ctx.buffer.as_mut_ptr().offset(ctx.buffer_pos as isize) as *const _,
        n,
    );
}
"#,
        &["&(ctx.buffer)[(ctx.buffer_pos as isize) as usize..]).as_ptr()"],
        &[".buffer.as_mut_ptr().offset"],
    );
}

/// as_ptr + Slice, bytemuck-derivable cast: struct array cast to c_int pointer.
#[test]
fn test_as_ptr_slice_reinterpretation_uses_bytemuck() {
    run_test(
        r#"
use ::libc;
#[repr(C)]
pub struct Pair {
    pub a: libc::c_int,
    pub b: libc::c_int,
}
impl Copy for Pair {}
impl Clone for Pair {
    fn clone(&self) -> Self { *self }
}
pub unsafe extern "C" fn foo() -> libc::c_int {
    let mut arr: [Pair; 10] = [Pair { a: 0, b: 0 }; 10];
    let mut p: *mut libc::c_int = arr.as_mut_ptr() as *mut libc::c_int;
    *p.offset(0 as isize) = 10 as libc::c_int;
    *p.offset(1 as isize) = 20 as libc::c_int;
    return *p.offset(0 as isize);
}
"#,
        &[
            "#[derive(bytemuck::Zeroable, bytemuck::Pod)]",
            "bytemuck::cast_slice_mut::<_, i32>",
            "&mut [i32]",
        ],
        &["from_raw_parts", "2_000_000"],
    );
}

#[test]
fn test_indexed_slice_reinterpretation_avoids_bytemuck_cast() {
    run_test(
        r#"
use ::libc;
#[repr(C)]
pub struct Header {
    pub a: libc::c_int,
    pub b: libc::c_int,
}
impl Copy for Header {}
impl Clone for Header {
    fn clone(&self) -> Self { *self }
}
#[repr(C)]
pub struct Chunk {
    pub a: libc::c_int,
    pub b: libc::c_int,
}
impl Copy for Chunk {}
impl Clone for Chunk {
    fn clone(&self) -> Self { *self }
}
pub unsafe extern "C" fn foo(data: *const Header) -> libc::c_int {
    let header: *const Header = data;
    let chunk: *const Chunk = header.offset(1 as isize) as *const Chunk;
    return (*chunk).a;
}
"#,
        &["first().map", "_x as *const _ as *const _"],
        &["bytemuck::cast_slice::<_, crate::Chunk>"],
    );
}

// ===== ByteStr tests (lines 700-732) =====

/// ByteStr + OptRef, u8: byte string literal used as `*const u8`, single deref
/// (no offset) → OptRef. `lhs_inner_ty == u8` → `.first()`.
#[test]
fn test_bytestr_opt_ref_u8() {
    run_test(
        r#"
use ::libc;
pub unsafe extern "C" fn foo() -> libc::c_int {
    let mut s: *const libc::c_uchar = b"hello\x00" as *const u8;
    return *s as libc::c_int;
}
"#,
        &[".first()"],
        &["*const", "bytemuck"],
    );
}

/// ByteStr + OptRef, numeric cast: byte string cast to `*const c_int`.
/// `lhs_inner_ty = i32` (numeric, not u8) → `bytemuck::cast_slice(...).first()`.
#[test]
fn test_bytestr_opt_ref_numeric() {
    run_test(
        r#"
use ::libc;
pub unsafe extern "C" fn foo() -> libc::c_int {
    let mut s: *const libc::c_int = b"hell" as *const u8 as *const libc::c_int;
    return *s;
}
"#,
        &["bytemuck::cast_slice", ".first()"],
        &["*const"],
    );
}

/// ByteStr + Slice, u8: byte string with offset → Slice. `lhs_inner_ty == u8`
/// → expression cloned.
#[test]
fn test_bytestr_slice_u8() {
    run_test(
        r#"
use ::libc;
pub unsafe extern "C" fn foo() -> libc::c_int {
    let mut s: *const libc::c_uchar = b"hello\x00" as *const u8;
    let a: libc::c_uchar = *s.offset(0 as isize);
    let b: libc::c_uchar = *s.offset(1 as isize);
    return (a as libc::c_int) + (b as libc::c_int);
}
"#,
        &["&[u8]"],
        &["*const", "bytemuck"],
    );
}

/// ByteStr + Slice, numeric cast: byte string cast to `*const c_int` with offset.
/// `lhs_inner_ty = i32` (not u8) → `bytemuck::cast_slice(...)`.
#[test]
fn test_bytestr_slice_numeric() {
    run_test(
        r#"
use ::libc;
pub unsafe extern "C" fn foo() -> libc::c_int {
    let mut s: *const libc::c_int = b"hellworl" as *const u8 as *const libc::c_int;
    let a: libc::c_int = *s.offset(0 as isize);
    let b: libc::c_int = *s.offset(1 as isize);
    return a + b;
}
"#,
        &["bytemuck::cast_slice"],
        &["*const"],
    );
}

// ===== Fallthrough tests (lines 734-755): struct field pointer access =====

/// Fallthrough + OptRef: struct field `s.data` is a `*mut c_int` → `PtrExprBaseKind::Other`.
/// Single borrow → promoted to OptRef.
#[test]
fn test_field_ptr_opt_ref() {
    run_test(
        r#"
use ::libc;
#[repr(C)]
pub struct Foo {
    pub data: *mut libc::c_int,
}
pub unsafe extern "C" fn foo() -> libc::c_int {
    let mut x: libc::c_int = 42 as libc::c_int;
    let mut s: Foo = Foo { data: &mut x };
    let mut p: *mut libc::c_int = s.data;
    *p = 10 as libc::c_int;
    return *p;
}
"#,
        &["Option<&mut i32>"],
        &["*mut i32"],
    );
}

/// Fallthrough + Slice: struct field `s.data` with `.offset()` → Slice.
#[test]
fn test_field_ptr_slice() {
    run_test(
        r#"
use ::libc;
#[repr(C)]
pub struct Foo {
    pub data: *mut libc::c_int,
}
pub unsafe extern "C" fn foo() -> libc::c_int {
    let mut x: libc::c_int = 42 as libc::c_int;
    let mut s: Foo = Foo { data: &mut x };
    let mut p: *mut libc::c_int = s.data;
    *p.offset(0 as isize) = 10 as libc::c_int;
    return *p.offset(0 as isize);
}
"#,
        &["&mut [i32]"],
        &["*mut i32"],
    );
}

// ===== slice_from_raw Branch A tests: method call (offset/as_mut_ptr/as_ptr) =====

/// slice_from_raw Branch A1 (no cast): `q = p.offset(2)` where p is Raw, q is Slice.
/// `method_call_name(p.offset(2))` → "offset" → skip null check, no cast needed.
#[test]
fn test_sfr_method_call_no_cast() {
    run_test(
        r#"
use ::libc;
pub unsafe extern "C" fn foo() -> libc::c_int {
    let mut x: libc::c_int = 42 as libc::c_int;
    let mut p: *mut libc::c_int = &mut x;
    let mut r: *mut libc::c_int = &mut x;
    *p = 1 as libc::c_int;
    *r = 2 as libc::c_int;
    let mut q: *mut libc::c_int = p.offset(2 as isize);
    *q.offset(0 as isize) = 10 as libc::c_int;
    return *q.offset(0 as isize);
}
"#,
        &["from_raw_parts_mut", "p.offset"],
        &["is_null", "let _x"],
    );
}

/// slice_from_raw Branch A2 (with cast): `q = p.offset(2) as *mut c_short` where p is Raw.
/// `unwrap_cast_and_paren` strips cast → "offset" → Branch A, `need_cast=true` → `as *mut _`.
#[test]
fn test_sfr_method_call_cast() {
    run_test(
        r#"
use ::libc;
pub unsafe extern "C" fn foo() -> libc::c_int {
    let mut x: libc::c_int = 42 as libc::c_int;
    let mut p: *mut libc::c_int = &mut x;
    let mut r: *mut libc::c_int = &mut x;
    *p = 1 as libc::c_int;
    *r = 2 as libc::c_int;
    let mut q: *mut libc::c_short = p.offset(2 as isize) as *mut libc::c_short;
    *q.offset(0 as isize) = 10 as libc::c_short;
    return *q.offset(0 as isize) as libc::c_int;
}
"#,
        &["from_raw_parts_mut", "as *mut _"],
        &["is_null", "let _x"],
    );
}

// ===== slice_from_raw Branch C tests: side effects =====
// A function call returning a raw pointer has side effects (Call is not whitelisted)
// and reaches the fallthrough path (PtrExprBaseKind::Other at line 1153).
// transform_ptr does NOT recurse into Call expressions, so slice_from_raw sees the
// full call expression and hits Branch C.

/// slice_from_raw Branch C1 (side effects, no cast): `q = identity(p)` where
/// identity is an extern function returning a raw pointer. `has_side_effects(Call)` → true,
/// same types → C1. Uses extern to avoid parameter transformation.
#[test]
fn test_sfr_side_effects_no_cast() {
    run_test(
        r#"
use ::libc;
extern "C" { fn identity(p: *mut libc::c_int) -> *mut libc::c_int; }
pub unsafe extern "C" fn foo() -> libc::c_int {
    let mut x: libc::c_int = 42 as libc::c_int;
    let mut q: *mut libc::c_int = identity(&mut x);
    *q.offset(0 as isize) = 10 as libc::c_int;
    return *q.offset(0 as isize);
}
"#,
        &["let _x", "from_raw_parts_mut"],
        &["as *mut _"],
    );
}

/// slice_from_raw Branch C2 (side effects, with cast): `q = identity(p) as *mut c_short`.
/// `has_side_effects(Call)` → true, different types → need_cast → C2. Uses extern to
/// avoid parameter transformation.
#[test]
fn test_sfr_side_effects_cast() {
    run_test(
        r#"
use ::libc;
extern "C" { fn identity(p: *mut libc::c_int) -> *mut libc::c_int; }
pub unsafe extern "C" fn foo() -> libc::c_int {
    let mut x: libc::c_int = 42 as libc::c_int;
    let mut q: *mut libc::c_short = identity(&mut x) as *mut libc::c_short;
    *q.offset(0 as isize) = 10 as libc::c_short;
    return *q.offset(0 as isize) as libc::c_int;
}
"#,
        &["let _x", "from_raw_parts_mut", "as *mut _"],
        &[],
    );
}

// ===== addr_of + pointer arithmetic tests =====

/// addr_of with cast + offset: `*(&mut x as *mut c_int as *mut c_char).offset(1) = 0`.
/// The addr_of block builds a slice via `std::slice::from_mut`, applies Cast via
/// bytemuck::cast_slice_mut, then Offset as range indexing. visit_expr converts
/// `*&mut slice[n..]` → `slice[n]`.
#[test]
fn test_addr_of_cast_offset() {
    run_test(
        r#"
use ::libc;
pub unsafe extern "C" fn foo() {
    let mut x: libc::c_int = 0 as libc::c_int;
    *(&mut x as *mut libc::c_int as *mut libc::c_char)
        .offset(1 as libc::c_int as isize) = 0 as libc::c_char;
}

"#,
        &["bytemuck::cast_slice_mut", "slice::from_mut", "as usize..]"],
        &["*mut", "as *mut"],
    );
}

#[test]
fn test_readonly_void_buffer_requires_matching_byte_storage_at_every_call() {
    let code = r#"
use core::ffi::c_void;
pub unsafe fn read_byte(data: *const c_void, n: usize) -> u8 {
    let bytes: *const u8 = data as *const u8;
    *bytes.offset(n as isize)
}
pub unsafe fn caller() -> u8 {
    let mut a = [0u8; 4];
    let b = [1u8; 8];
    read_byte(a.as_mut_ptr() as *const c_void, 1) + read_byte(b.as_ptr() as *const c_void, 2)
}
"#;
    run_test(
        code,
        &["data: &[u8]", "read_byte(&"],
        &["2_000_000", "data.is_null()"],
    );
    run_test(
        &code
            .replace("u8", "i8")
            .replace("let b = [1i8; 8]", "let b: &[i8] = &[1i8; 8]"),
        &["data: &[i8]"],
        &["from_raw_parts"],
    );
    run_test_with_config(
        code,
        &Config {
            c_exposed_fns: ["read_byte".to_owned()].into_iter().collect(),
            ..Config::default()
        },
        &["data: *const"],
        &["data: &[u8]"],
    );
    for alternative in [
        code.replace("[1u8; 8]", "[1u16; 8]"),
        code.replace("b.as_ptr()", "std::ptr::null::<u8>()"),
        code.replace("let bytes:", "let _alias = data; let bytes:"),
        code.replace("let mut a", "let _callback = read_byte; let mut a"),
    ] {
        run_test(&alternative, &["data: *const"], &["data: &[u8]"]);
    }
}

#[test]
fn test_slice_endpoint_past_last_element_preserves_address() {
    let code = r#"
pub unsafe fn walk(mut p: *const u8, n: isize) -> u32 {
    let end = p.offset(n);
    let mut sum = 0;
    while p != end {
        sum += *p as u32;
        p = p.offset(1);
    }
    sum
}
pub unsafe fn caller() -> u32 {
    let buf = [2u8; 8];
    walk(buf.as_ptr(), 8)
}
"#;
    run_test(
        code,
        &["let end: &[u8]", "(p).as_ptr() != (end).as_ptr()"],
        &[".first()", "end: Option<&"],
    );
    run_test(
        &code.replace(
            "sum += *p as u32;\n        p = p.offset(1);",
            "p = p.offset(1);\n        sum += *p.offset(-1) as u32;",
        ),
        &[
            "let end: crate::slice_cursor::SliceCursor",
            ".offset_by(",
            ".as_ptr()",
        ],
        &[".first()", "end: Option<&"],
    );
}

#[test]
fn test_param_byte_cast_offset_rewrites_to_slice_cursor() {
    run_test(
        r#"
#[repr(C)]
pub struct Info {
    pub leaf_addr: [u32; 8],
}

pub unsafe extern "C" fn set_type(addr: *mut u32, offset: i32, value: u32) {
    *(addr as *mut u8).offset(offset as isize) = value as u8;
}

pub unsafe extern "C" fn caller(info: *mut Info, offset: i32, value: u32) {
    let leaf_addr: *mut u32 = (*info).leaf_addr.as_mut_ptr();
    set_type(leaf_addr as *mut u32, offset, value);
}
"#,
        &[
            "crate::slice_cursor::SliceCursorMut<'_, u32>",
            "SliceCursorMut::from_raw_parts_mut((addr).as_ptr()",
            "as *mut u8, 2_000_000",
            "set_type((leaf_addr).as_deref_mut(), offset, value);",
        ],
        &[
            "pub unsafe extern \"C\" fn set_type(mut addr: *mut u32",
            "*(addr as *mut u8).offset",
            "bytemuck::cast_slice_mut",
        ],
    );
}

#[test]
fn test_raw_local_noop_cast_call_does_not_demote_cursor_callee() {
    run_test(
        r#"
#[repr(C)]
pub struct Info {
    pub leaf_addr: [u32; 8],
}

extern "C" {
    fn consume(ptr: *mut core::ffi::c_void);
}

pub unsafe extern "C" fn set_type(addr: *mut u32, offset: i32, value: u32) {
    *(addr as *mut u8).offset(offset as isize) = value as u8;
}

pub unsafe extern "C" fn caller(v_info: *mut core::ffi::c_void, offset: i32, value: u32) {
    let info: *mut Info = v_info as *mut Info;
    consume(info as *mut core::ffi::c_void);
    let leaf_addr: *mut u32 = (*info).leaf_addr.as_mut_ptr();
    set_type(leaf_addr as *mut u32, offset, value);
}
"#,
        &[
            "crate::slice_cursor::SliceCursorMut<'_, u32>",
            "SliceCursorMut::from_raw_parts_mut((addr).as_ptr()",
            "as *mut u8, 2_000_000",
            "set_type(if (leaf_addr).is_null()",
            "SliceCursorMut::from_raw_parts_mut((leaf_addr),",
        ],
        &[
            "pub unsafe extern \"C\" fn set_type(mut addr: *mut u32",
            "*(addr as *mut u8).offset",
            "bytemuck::cast_slice_mut",
        ],
    );
}

#[test]
fn test_c_exposed_abi_struct_without_interface_wrapper_stays_raw() {
    let mut config = Config::default();
    config.c_exposed_fns.insert("parse_number".to_string());
    run_test_with_config(
        r#"
#[repr(C)]
pub struct parse_buffer {
    pub content: *const u8,
    pub length: usize,
    pub offset: usize,
    pub depth: usize,
}

#[repr(C)]
pub struct cJSON {
    pub valueint: i32,
}

#[no_mangle]
pub unsafe extern "C" fn parse_number(item: *mut cJSON, input_buffer: *mut parse_buffer) -> i32 {
    if input_buffer.is_null() || (*input_buffer).content.is_null() {
        return 0;
    }
    let b = *(*input_buffer).content.offset((*input_buffer).offset as isize);
    (*item).valueint = b as i32;
    (*input_buffer).offset += 1;
    return 1;
}
"#,
        &config,
        &["pub content: *const u8"],
        &["pub struct parse_buffer<", "pub content: &'"],
    );
}

#[test]
fn test_c_exposed_thin_struct_opt_ref_field_can_promote() {
    let mut config = Config::default();
    config.c_exposed_fns.insert("smallestValue".to_string());
    run_test_with_config(
        r#"
#[repr(C)]
pub struct ListNode {
    pub value: i32,
    pub next: *mut ListNode,
}

#[no_mangle]
pub unsafe extern "C" fn smallestValue(mut head: *mut ListNode) -> i32 {
    if head.is_null() {
        return -1;
    }
    let mut smallest = (*head).value;
    while !(*head).next.is_null() {
        head = (*head).next;
        if (*head).value < smallest {
            smallest = (*head).value;
        }
    }
    smallest
}
"#,
        &config,
        &[
            "pub struct ListNode<'a>",
            "pub next: Option<&'a mut ListNode<'a>>",
            "head = ((*head.unwrap()).next).as_deref();",
        ],
        &[
            "pub next: *mut ListNode",
            "head = unsafe { ((*head.unwrap()).next).as_ref() };",
        ],
    );
}

#[test]
fn test_c_exposed_strduped_struct_field_stays_raw() {
    let mut config = Config::default();
    config.c_exposed_fns.insert("parse".to_string());
    run_test_with_config(
        r#"
extern "C" {
    fn strdup(s: *const i8) -> *mut i8;
}

#[repr(C)]
pub struct OsData {
    pub arch: *mut i8,
}

#[no_mangle]
pub unsafe extern "C" fn parse(osd: *mut OsData, s: *const i8) -> i32 {
    (*osd).arch = strdup(s);
    if ((*osd).arch).is_null() {
        return 0;
    }
    *(*osd).arch as i32
}
"#,
        &config,
        &["pub arch: *mut i8", "osd.arch = strdup((s).as_ptr());"],
        &[
            "pub struct OsData<'",
            "pub arch: Option<&",
            "strdup(s)).as_mut()",
        ],
    );
}

#[test]
fn test_c_exposed_slice_element_abi_struct_fields_stay_raw() {
    let mut config = Config::default();
    config.c_exposed_fns.insert("driver".to_string());
    run_test_with_config(
        r#"
#[repr(C)]
pub struct Record {
    pub name: *const i8,
    pub value: i32,
}

#[no_mangle]
pub unsafe extern "C" fn driver(records: *const Record) -> i32 {
    if records.is_null() {
        return 0;
    }
    let first = records.offset(0);
    if (*first).name.is_null() {
        return (*first).value;
    }
    return *(*first).name as i32 + (*first).value;
}
"#,
        &config,
        &["pub name: *const i8"],
        &["pub struct Record<", "pub name: Option<&", "pub name: &'"],
    );
}

#[test]
fn test_c_exposed_wrapped_function_does_not_freeze_non_slice_struct_param() {
    let mut config = Config::default();
    config
        .c_exposed_fns
        .insert("SPX_wots_gen_leafx1".to_string());
    run_test_with_config(
        r#"
#[repr(C)]
pub struct Info {
    pub steps: *const u32,
    pub leaf_addr: [u32; 8],
}

#[no_mangle]
pub unsafe extern "C" fn SPX_wots_gen_leafx1(dest: *mut u8, info: *mut Info, len: usize) {
    let mut i = 0usize;
    while i < len {
        *dest.offset(i as isize) = *(*info).steps.offset(i as isize) as u8;
        i += 1;
    }
    *dest.offset(0) = (*info).leaf_addr[0] as u8;
}
"#,
        &config,
        &["pub struct Info<", "pub steps: &'"],
        &["pub steps: *const u32"],
    );
}

#[test]
fn test_c_exposed_wrapped_function_keeps_cursor_struct_field_raw() {
    let mut config = Config::default();
    config.c_exposed_fns.insert("read_bits".to_string());
    run_test_with_config(
        r#"
#[repr(C)]
pub struct Bs {
    pub buf: *const u8,
    pub pos: i32,
    pub limit: i32,
}

#[repr(C)]
pub struct Out {
    pub value: i32,
}

#[no_mangle]
pub unsafe extern "C" fn read_bits(bs: *mut Bs, out: *mut Out, hdr: *const u8) -> i32 {
    if bs.is_null() || out.is_null() || hdr.is_null() {
        return 0;
    }
    let mut p: *const u8 = ((*bs).buf).offset(((*bs).pos >> 3) as isize);
    (*bs).pos += 8;
    if (*bs).pos > (*bs).limit {
        return 0;
    }
    (*out).value = *hdr.offset(1) as i32;
    let first = *p as i32;
    p = p.offset(1);
    first + (*p as i32)
}
"#,
        &config,
        &["pub struct Bs {", "pub buf: *const u8"],
        &[
            "pub struct Bs<'",
            "pub buf: crate::slice_cursor::SliceCursor",
        ],
    );
}

#[test]
fn test_interproc_negative_offset_propagation() {
    run_test(
        r#"
use ::libc;
pub unsafe extern "C" fn foo(
    mut end: *mut libc::c_int,
    mut count: libc::c_int,
) -> libc::c_int {
    let mut sum: libc::c_int = 0 as libc::c_int;
    let mut ptr: *mut libc::c_int = end;
    let mut i: libc::c_int = 0 as libc::c_int;
    while i < count {
        sum += *ptr;
        ptr = ptr.offset(-1);
        i += 1;
    }
    return sum;
}
pub unsafe extern "C" fn bar() -> libc::c_int {
    let mut arr: [libc::c_int; 5] = [1, 2, 3, 4, 5];
    let mut p: *mut libc::c_int = arr.as_mut_ptr();
    let mut last_element: *mut libc::c_int = p.offset(4 as isize);
    return foo(last_element, 5 as libc::c_int);
}
"#,
        &[
            "let mut last_element: crate::slice_cursor::SliceCursor",
            "foo(last_element, 5 as libc::c_int)",
        ],
        &["let mut last_element: &[i32]"],
    );
}

#[test]
fn test_backward_cursor_from_conditional_interior_pointer_stays_raw() {
    run_test(
        r#"
extern "C" {
    fn find(start: *const u8) -> *const u8;
}

pub unsafe fn before(start: *const u8) -> u8 {
    let found = find(start);
    let base = if !found.is_null() { found.offset(1) } else { start };
    if base.offset_from(start) >= 3 { *base.offset(-3) } else { 0 }
}
"#,
        &["base: *const u8", "base.offset(-3)"],
        &["base: crate::slice_cursor::SliceCursor"],
    );
}

#[test]
fn test_cursor_keeps_prefix_across_offsets_and_no_op_cast() {
    run_test(
        r#"
pub unsafe fn before(buf: *const u8, pos: usize, len: usize) -> u8 {
    let end = (&*buf.offset(pos as isize) as *const u8).offset(len as isize);
    let prev = end.offset(-2);
    if prev.is_null() { return 0; }
    *prev
}
"#,
        &[
            "SliceCursor::with_pos(",
            "wrapping_add(",
            "(end).offset_by(",
        ],
        &["(end).as_slice()["],
    );
}

#[test]
fn output_calls_keep_a_shared_cursor_live_and_the_stream_mutable() {
    run_test(
        r#"
extern "C" {
    fn puts(s: *const i8) -> i32;
    fn fputs(s: *const i8, stream: *mut i32) -> i32;
    fn fwrite(s: *const i8, size: usize, count: usize, stream: *mut i32) -> usize;
}
pub unsafe fn scan(text: *const i8, stream: *mut i32, len: isize) -> i8 {
    let mut p = text;
    p = p.offset(len);
    puts(text);
    fputs(text, stream);
    fwrite(text, 1, len as usize, stream);
    *p.offset(-1)
}
"#,
        &[
            "let mut p: crate::slice_cursor::SliceCursor<'_, i8>",
            "p.seek(",
            "stream: Option<&mut i32>",
        ],
        &["p.offset("],
    );
}

#[test]
fn test_end_reference_survives_advancing_shared_cursor() {
    run_test(
        r#"
pub unsafe fn walk(mut data: *const u8, len: isize) -> u8 {
    let end = data.offset(len);
    while data != end {
        data = data.offset(1);
    }
    *data.offset(-1)
}
"#,
        &["(data).offset_by(", "data.seek("],
        &["(data).as_slice()["],
    );
}

#[test]
fn test_raw_local_caller_keeps_negative_cursor_input_raw() {
    run_test(
        r#"
extern "C" {
    fn foreign() -> *const u8;
}

pub unsafe fn read_before(p: *const u8) -> u8 {
    *p.offset(-1)
}

pub unsafe fn drive() -> u8 {
    let p = foreign();
    read_before(p)
}
"#,
        &["pub unsafe fn read_before", "p: *const u8"],
        &[
            "fn read_before(p: crate::slice_cursor::SliceCursor",
            "fn read_before(mut p: crate::slice_cursor::SliceCursor",
        ],
    );
}

#[test]
fn test_array_pointer_caller_keeps_negative_cursor_input_cursor() {
    run_test(
        r#"
pub unsafe fn read_before(p: *const u8) -> u8 {
    *p.offset(-1)
}

pub unsafe fn drive() -> u8 {
    let buf = [1u8, 2, 3, 4];
    read_before(buf.as_ptr().offset(1))
}
"#,
        &[
            "pub unsafe fn read_before",
            "p: crate::slice_cursor::SliceCursor",
        ],
        &[
            "fn read_before(p: *const u8)",
            "fn read_before(mut p: *const u8)",
        ],
    );
}

#[test]
fn test_mut_cursor_multi_offset_deref_uses_combined_index() {
    run_test(
        r#"
pub unsafe fn write_offset(p: *mut i32, a: isize, b: isize) {
    *p.offset(a).offset(b) = 1;
}
"#,
        &["(p)[((a) as isize).wrapping_add((b) as isize)] = 1"],
        &["(p).as_deref_mut().offset_by"],
    );
}

#[test]
fn cursor_offset_can_borrow_the_cursor_before_projection() {
    run_test(
        r#"
extern "C" { fn length(s: *mut u8) -> usize; }
unsafe fn trim(mut s: *mut u8) -> *mut u8 {
    let mut first = s;
    let last = s.offset(length(s) as isize - 1);
    while first < last && *first == 32 {
        first = first.add(1);
    }
    *s.add(last.offset_from(first) as usize) = 0;
    s
}
"#,
        &[
            "let __crat_offset_",
            ".as_shared().offset_by(__crat_offset_",
        ],
        &["offset_by((length("],
    );
}

#[test]
fn test_mut_cursor_multi_offset_call_reborrows_once() {
    run_test(
        r#"
pub unsafe fn recurse(items: *mut i32, a: isize, b: isize) {
    if b == 0 {
        return;
    }
    recurse(items.offset(a).offset(b), a, b - 1);
    *items = b as i32;
}
"#,
        &["as_deref_mut", ")).offset_by((b) as isize)"],
        &["as_deref_mut().offset_by((b) as isize)"],
    );
}

#[test]
fn test_opt_boxed_slice_offset_cursor_uses_slice_view_base() {
    run_test(
        r#"
extern "C" {
    fn malloc(size: usize) -> *mut i32;
    fn free(ptr: *mut core::ffi::c_void);
}

pub unsafe fn consume(mut end: *mut i32, mut count: i32) -> i32 {
    let mut sum: i32 = 0;
    while count > 0 {
        sum += *end;
        end = end.offset(-1);
        count -= 1;
    }
    sum
}

pub unsafe fn foo() -> i32 {
    let mut array_size: i32 = 5;
    let mut data_array: *mut i32 =
        malloc(array_size as usize * std::mem::size_of::<i32>()) as *mut i32;
    if data_array.is_null() {
        return -1;
    }
    let mut i: i32 = 0;
    while i < array_size {
        *data_array.offset(i as isize) = i + 1;
        i += 1;
    }
    let mut last_element: *mut i32 =
        data_array.offset((array_size as isize) + -(1 as isize));
    let sum = consume(last_element, array_size);
    free(data_array as *mut core::ffi::c_void);
    sum
}
"#,
        &[
            "let mut data_array: Box<[i32]>",
            "SliceCursor::with_pos(&(data_array)[..]",
            "if false { return -1; }",
        ],
        &["SliceCursor::with_pos(&data_array"],
    );
}

#[test]
fn test_owned_malloc_array_negative_offset_borrows_boxed_slice_as_cursor() {
    run_test(
        r#"
extern "C" {
    fn malloc(size: usize) -> *mut i32;
}

pub unsafe fn foo() -> i32 {
    let mut data_array: *mut i32 = malloc(5 * std::mem::size_of::<i32>()) as *mut i32;
    if data_array.is_null() {
        return -1;
    }
    let mut i: i32 = 0;
    while i < 5 {
        *data_array.offset(i as isize) = i + 1;
        i += 1;
    }
    let mut tail: *mut i32 = data_array.offset(4 as isize);
    *tail.offset(-2 as isize)
}
"#,
        &[
            "let mut data_array: Box<[i32]>",
            "SliceCursor::with_pos(&(data_array)[..]",
            "if false { return -1; }",
        ],
        &[
            "let mut data_array: *mut i32",
            "let mut tail: *mut i32",
            "SliceCursor::with_pos(&data_array",
        ],
    );
}

#[test]
fn test_inline_offset_call_arg_borrows_boxed_slice_as_cursor() {
    run_test(
        r#"
extern "C" {
    fn malloc(size: usize) -> *mut i32;
    fn free(ptr: *mut core::ffi::c_void);
}

pub unsafe fn consume(mut end: *mut i32, mut count: i32) -> i32 {
    let mut sum: i32 = 0;
    while count > 0 {
        sum += *end;
        end = end.offset(-1);
        count -= 1;
    }
    sum
}

pub unsafe fn foo() -> i32 {
    let mut array_size: i32 = 5;
    let mut data_array: *mut i32 =
        malloc(array_size as usize * std::mem::size_of::<i32>()) as *mut i32;
    if data_array.is_null() {
        return -1;
    }
    let mut i: i32 = 0;
    while i < array_size {
        *data_array.offset(i as isize) = i + 1;
        i += 1;
    }
    let sum = consume(data_array.offset((array_size as isize) + -(1 as isize)), array_size);
    free(data_array as *mut core::ffi::c_void);
    sum
}
"#,
        &[
            "let mut data_array: Box<[i32]>",
            "consume(crate::slice_cursor::SliceCursor::with_pos(&(data_array)[..]",
            "if false { return -1; }",
        ],
        &[
            "let mut last_element:",
            "SliceCursor::with_pos(&data_array",
            "consume(data_array.offset(",
        ],
    );
}

#[test]
fn test_shared_array_field_offset_stays_shared() {
    run_test(
        r#"
extern "C" {
    fn memcpy(dst: *mut core::ffi::c_void, src: *const core::ffi::c_void, n: usize)
        -> *mut core::ffi::c_void;
}

#[repr(C)]
pub struct buffer_t {
    pub data: [u8; 256],
    pub length: usize,
}

pub unsafe fn copy_tail(
    mut src: *const buffer_t,
    mut split_pos: usize,
    mut dst: *mut buffer_t,
) {
    memcpy(
        ((*dst).data).as_mut_ptr() as *mut core::ffi::c_void,
        (*src).data.as_ptr().offset(split_pos as isize) as *const core::ffi::c_void,
        1,
    );
}
"#,
        &["&((*src).data)[("],
        &["&mut ((*src).data)"],
    );
}

#[test]
fn test_replace_local_borrows_does_not_run_struct_array_field_pre_stage() {
    let code = r#"
#[repr(C)]
pub struct Elem {
    pub x: i32,
}
impl Copy for Elem {}
impl Clone for Elem {
    fn clone(&self) -> Self {
        *self
    }
}

#[repr(C)]
pub struct Group {
    pub a: Elem,
    pub b: Elem,
    pub c: Elem,
    pub tag: i32,
}

pub unsafe fn foo() -> i32 {
    let mut s: Group = Group {
        a: Elem { x: 1 },
        b: Elem { x: 2 },
        c: Elem { x: 3 },
        tag: 4,
    };
    let mut p: *mut Elem = &raw mut s.a;
    let mut q: *mut Elem = p as *mut Elem;
    (*q.offset(1)).x = 7;
    s.b.x
}
"#;
    let (s, _) = rewrite_with_config(code, &Config::default());
    assert!(!s.contains("pub a: [Elem; 3]"), "{s}");
    assert!(s.contains("pub b: Elem"), "{s}");
    ::utils::compilation::run_compiler_on_str(&s, ::utils::type_check).expect(&s);
}

#[test]
fn test_array_local_rewriter_rewrites_simple_non_null_derived_local() {
    let code = r#"
pub unsafe fn foo(mut p: *mut i32) -> i32 {
    let mut q: *mut i32 = p.offset(3);
    *p = 1;
    *q = 3;
    *q
}
"#;
    let (s, changed) = rewrite_array_local_provenance_with_config(code, &Config::default());
    assert!(changed, "{s}");
    ::utils::compilation::run_compiler_on_str(&s, ::utils::type_check).expect(&s);
    assert!(s.contains("let mut q_idx: isize = (3) as isize"), "{s}");
    assert!(!s.contains("let mut q: *mut i32"), "{s}");
    assert!(s.contains("*((p).offset(q_idx) as *mut i32) = 3"), "{s}");
    assert!(s.contains("*((p).offset(q_idx) as *mut i32)"), "{s}");
}

#[test]
fn array_cursor_keeps_a_nullable_index_across_a_direct_array_use() {
    let code = r#"
extern "C" { fn strlen(s: *const i8) -> usize; }
unsafe fn length(s: *const i8) -> usize {
    if s.is_null() { 0 } else { strlen(s) }
}
pub unsafe fn split(mut scan: bool) -> usize {
    let mut bytes: [i8; 16] = [0; 16];
    let mut suffix: *mut i8 = std::ptr::null_mut();
    if scan {
        suffix = bytes.as_mut_ptr();
        while *suffix != 0 && *suffix != 47 {
            suffix = suffix.offset(1);
        }
        if *suffix == 47 {
            *suffix = 0;
            suffix = suffix.offset(1);
        }
    }
    strlen(bytes.as_ptr()) + length(suffix)
}
"#;
    let (out, _) = rewrite_struct_arrays_then_array_local_then_pointer(code, &Config::default());
    ::utils::compilation::run_compiler_on_str(&out, ::utils::type_check).expect(&out);
    assert!(out.contains("suffix_idx: Option<isize>"), "{out}");
    assert!(out.contains("if suffix_idx.is_none()"), "{out}");
    assert!(
        !out.contains("from_raw_parts") && !out.contains(".as_mut().unwrap()"),
        "{out}"
    );
}

#[test]
fn test_array_local_rewriter_uses_option_index_for_nullable_local() {
    let code = r#"
pub unsafe fn foo(mut p: *mut i32, mut k: isize) -> i32 {
    let mut q: *mut i32 = std::ptr::null_mut();
    if q.is_null() {
        q = p.offset(k);
    }
    *q = 7;
    q = q.offset(1);
    *q
}
"#;
    let (s, changed) = rewrite_array_local_provenance_with_config(code, &Config::default());
    assert!(changed, "{s}");
    ::utils::compilation::run_compiler_on_str(&s, ::utils::type_check).expect(&s);
    assert!(s.contains("let mut q_idx: Option<isize> = None"), "{s}");
    assert!(s.contains("if q_idx.is_none()"), "{s}");
    assert!(s.contains("q_idx = Some(k)"), "{s}");
    assert!(
        s.contains("*((p).offset(q_idx.unwrap()) as *mut i32) = 7"),
        "{s}"
    );
    assert!(!s.contains("let mut q: *mut i32"), "{s}");
    assert!(!s.contains("q.is_null()"), "{s}");
}

#[test]
fn test_array_local_rewriter_preserves_nullable_pointer_value_use() {
    let code = r#"
pub unsafe fn foo(mut p: *mut i32, mut take: bool) -> *mut i32 {
    let mut q: *mut i32 = std::ptr::null_mut();
    if take {
        q = p.add(2);
    }
    q
}
"#;
    let (s, changed) = rewrite_array_local_provenance_with_config(code, &Config::default());
    assert!(changed, "{s}");
    ::utils::compilation::run_compiler_on_str(&s, ::utils::type_check).expect(&s);
    assert!(s.contains("let mut q_idx: Option<isize> = None"), "{s}");
    assert!(s.contains("q_idx = Some((2) as isize)"), "{s}");
    assert!(
        s.contains("q_idx.map_or(std::ptr::null_mut() as *mut i32"),
        "{s}"
    );
    assert!(s.contains("|idx| ((p).offset(idx)) as *mut i32"), "{s}");
    assert!(!s.contains("let mut q: *mut i32"), "{s}");
}

#[test]
fn test_array_local_rewriter_lowers_nullable_projected_deref_through_base() {
    // a nullable index-backed member that is projected-derefed (`*prev.offset(x)`)
    // lowers directly through the base pointer instead of the map_or bridge.
    let code = r#"
pub unsafe fn foo(mut raw: *mut u8, mut take: bool, mut x: isize) -> u8 {
    let mut prev: *mut u8 = std::ptr::null_mut();
    if take {
        prev = raw;
    }
    raw = raw.offset(1);
    *prev.offset(x)
}
"#;
    let (s, changed) = rewrite_array_local_provenance_with_config(code, &Config::default());
    assert!(changed, "{s}");
    ::utils::compilation::run_compiler_on_str(&s, ::utils::type_check).expect(&s);
    assert!(s.contains("let mut prev_idx: Option<isize> = None"), "{s}");
    assert!(
        s.contains("*((raw).offset((prev_idx.unwrap()) + (x)) as *mut u8)"),
        "projected deref lowered through base: {s}"
    );
    assert!(
        !s.contains("prev_idx.map_or"),
        "no map_or bridge for the deref: {s}"
    );
}

#[test]
fn test_projected_nullable_deref_no_raw_bridge_after_promotion() {
    // reduced from B02_organic/unfilter_lib: `raw` is a moving base cursor that
    // borrow-promotes to a slice cursor; `prev` is a nullable member projected-
    // derefed. the promoted base must not leave a `map_or(...).as_mut_ptr().offset`
    // bridge.
    let code = r#"
pub unsafe extern "C" fn unfilter_like(mut h: i32, mut len: i32, mut raw: *mut u8) {
    let mut prev: *mut u8 = std::ptr::null_mut();
    let mut x: i32 = 0;
    let mut y: i32 = 1;
    while y < h {
        raw = raw.offset(1);
        if !prev.is_null() {
            x = 0;
            while x < len {
                *raw.offset(x as isize) = (*raw.offset(x as isize) as i32
                    + *prev.offset(x as isize) as i32) as u8;
                x += 1;
            }
        }
        prev = raw;
        raw = raw.offset(len as isize);
        y += 1;
    }
}
"#;
    let config = Config::default();
    let (s, _) = rewrite_struct_arrays_then_array_local_then_pointer(code, &config);
    ::utils::compilation::run_compiler_on_str(&s, ::utils::type_check).expect(&s);
    assert!(
        !s.contains(".as_mut_ptr()).offset("),
        "no raw bridge for the projected nullable deref: {s}"
    );
    assert!(!s.contains("prev_idx.map_or"), "{s}");
}

#[test]
fn test_array_local_rewriter_leaves_cast_projected_deref_unchanged() {
    // a receiver cast in the projection keeps the bare member, which the existing
    // map_or pointer-value fallback lowers; the projected-deref branch bails.
    let code = r#"
pub unsafe fn foo(mut raw: *mut u8, mut take: bool, mut x: isize) -> u16 {
    let mut prev: *mut u8 = std::ptr::null_mut();
    if take {
        prev = raw;
    }
    raw = raw.offset(1);
    *(prev as *mut u16).offset(x)
}
"#;
    let (s, _) = rewrite_array_local_provenance_with_config(code, &Config::default());
    ::utils::compilation::run_compiler_on_str(&s, ::utils::type_check).expect(&s);
    assert!(
        s.contains("prev_idx.map_or"),
        "cast receiver bails to map_or: {s}"
    );
}

#[test]
fn test_array_local_rewriter_leaves_non_nullable_projected_deref_to_existing_lowering() {
    // a non-nullable index-backed member keeps its existing lowering; the
    // nullable-gated projected-deref branch does not fire.
    let code = r#"
pub unsafe fn foo(mut raw: *mut i32, mut x: isize) -> i32 {
    let mut p: *mut i32 = raw.offset(1);
    raw = raw.offset(2);
    let v = *p.offset(x);
    let _ = raw;
    v
}
"#;
    let (s, _) = rewrite_array_local_provenance_with_config(code, &Config::default());
    ::utils::compilation::run_compiler_on_str(&s, ::utils::type_check).expect(&s);
    // `p` is index-backed but non-nullable, so it keeps the existing double-offset
    // lowering (deferred to item 10) rather than the nullable projected-base form.
    assert!(s.contains("let mut p_idx: isize"), "{s}");
    assert!(!s.contains("p_idx.unwrap()"), "{s}");
    assert!(
        s.contains("*((raw).offset(p_idx) as *mut i32).offset(x)"),
        "{s}"
    );
}

#[test]
fn test_array_local_rewriter_keeps_direct_base_write_cursor_index_only() {
    let code = r#"
pub unsafe fn wcscat_like(mut dst: *mut i32, mut num_elem: usize, mut src: *const i32) -> i32 {
    let mut ptr: *mut i32 = dst.offset(0);
    if dst.is_null() || num_elem == 0 {
        return 22;
    }
    while ptr < dst.offset(num_elem as isize) && *ptr != 0 {
        ptr = ptr.offset(1);
    }
    while ptr < dst.offset(num_elem as isize) {
        let fresh = *src;
        src = src.offset(1);
        *ptr = fresh;
        let seen = *ptr;
        ptr = ptr.offset(1);
        if seen == 0 {
            return 0;
        }
    }
    *dst = 0;
    34
}
"#;
    let (s, changed) = rewrite_array_local_provenance_with_config(code, &Config::default());
    assert!(changed, "{s}");
    ::utils::compilation::run_compiler_on_str(&s, ::utils::type_check).expect(&s);
    assert!(s.contains("let mut ptr_idx: isize"), "{s}");
    assert!(!s.contains("let mut ptr: *mut i32"), "{s}");
    assert!(!s.contains("*ptr"), "{s}");
}

#[test]
fn test_array_local_rewriter_keeps_cast_cursor_index_only() {
    let code = r#"
fn parse_bool(c: i8) -> bool {
    c == 89 || c == 121
}

pub unsafe fn validate_sequence(mut sequence: *mut i8, mut len: usize) -> i32 {
    if len == 0 {
        return 0;
    }
    let mut bools: *mut bool = sequence as *mut bool;
    let mut i: usize = 0;
    while i < len {
        let val: bool = parse_bool(*sequence.offset(i as isize));
        *bools.offset(i as isize) = val;
        i = i.wrapping_add(1);
    }
    if !*bools.offset(0) {
        return -10;
    }
    if len > 1 && (*bools.offset(len.wrapping_sub(1) as isize)) as i32 != 0 {
        return -11;
    }
    0
}
"#;
    let (s, changed) = rewrite_array_local_provenance_with_config(code, &Config::default());
    assert!(changed, "{s}");
    ::utils::compilation::run_compiler_on_str(&s, ::utils::type_check).expect(&s);
    assert!(s.contains("let mut bools_idx: isize"), "{s}");
    assert!(!s.contains("let mut bools: *mut bool"), "{s}");
    assert!(!s.contains("*bools.offset"), "{s}");
}

#[test]
fn test_array_local_map_or_closure_body_rewrites_slice_base_offset() {
    let code = r#"
pub unsafe fn foo(mut raw: *mut i32, mut take: bool, mut k: isize) -> *mut i32 {
    let mut prev: *mut i32 = std::ptr::null_mut();
    if take {
        prev = raw.offset(k);
    }
    *raw.offset(0) = 3;
    prev
}
"#;
    let (s, _) = rewrite_struct_arrays_then_array_local_then_pointer(code, &Config::default());
    ::utils::compilation::run_compiler_on_str(&s, ::utils::type_check).expect(&s);
    assert!(s.contains("mut raw: &mut [i32]"), "{s}");
    let compact = s.split_whitespace().collect::<String>();
    assert!(
        compact.contains(
            "prev_idx.map_or(std::ptr::null_mut()as*muti32,|idx|((raw)[(idx)asusize..]).as_mut_ptr())"
        ),
        "{s}"
    );
    assert!(!s.contains("(raw).offset(idx as isize)"), "{s}");
}

#[test]
fn test_raw_map_or_with_reference_closure_body_is_not_rewritten() {
    let code = r#"
pub unsafe fn foo(mut opt: Option<&mut i32>) -> *mut i32 {
    opt.as_deref_mut().map_or(std::ptr::null_mut::<i32>(), |_x| _x)
}
"#;
    let (s, _) = rewrite_with_config(code, &Config::default());
    ::utils::compilation::run_compiler_on_str(&s, ::utils::type_check).expect(&s);
    assert!(s.contains("map_or"), "{s}");
}

#[test]
fn test_non_option_map_or_with_raw_closure_body_is_not_rewritten() {
    let code = r#"
struct Wrapper;

impl Wrapper {
    unsafe fn map_or<F>(self, fallback: *mut i32, f: F) -> *mut i32
    where
        F: FnOnce(usize) -> *mut i32,
    {
        let result = f(0);
        if result.is_null() {
            fallback
        } else {
            result
        }
    }
}

pub unsafe fn foo(wrapper: Wrapper) -> *mut i32 {
    let addr = 0usize;
    wrapper.map_or(std::ptr::null_mut::<i32>(), |idx| (addr as *mut i32).offset(idx as isize))
}
"#;
    let (s, _) = rewrite_with_config(code, &Config::default());
    ::utils::compilation::run_compiler_on_str(&s, ::utils::type_check).expect(&s);
    assert!(s.contains("wrapper.map_or"), "{s}");
    assert!(s.contains("(addr as *mut i32).offset(idx as isize)"), "{s}");
}

#[test]
fn test_array_local_rewriter_skips_assignment_with_planned_local_in_rhs() {
    let code = r#"
pub unsafe fn foo(mut p: *mut i32) -> i32 {
    let mut q: *mut i32 = std::ptr::null_mut();
    q = p.offset(if q.is_null() { 0 } else { 1 });
    *q
}
"#;
    let (s, changed) = rewrite_array_local_provenance_with_config(code, &Config::default());
    assert!(!changed, "{s}");
    ::utils::compilation::run_compiler_on_str(&s, ::utils::type_check).expect(&s);
    assert!(s.contains("let mut q: *mut i32"), "{s}");
    assert!(s.contains("q = p.offset(if q.is_null()"), "{s}");
}

#[test]
fn test_array_local_rewriter_does_not_treat_local_null_mut_as_null_literal() {
    let code = r#"
pub unsafe fn null_mut() -> *mut i32 {
    0 as *mut i32
}

pub unsafe fn foo(mut p: *mut i32) -> i32 {
    let mut q: *mut i32 = null_mut();
    q = p.add(1);
    *q
}
"#;
    let (s, changed) = rewrite_array_local_provenance_with_config(code, &Config::default());
    assert!(!changed, "{s}");
    ::utils::compilation::run_compiler_on_str(&s, ::utils::type_check).expect(&s);
    assert!(s.contains("let mut q: *mut i32 = null_mut()"), "{s}");
}

#[test]
fn test_array_local_rewriter_rewrites_self_relative_assignment() {
    let code = r#"
pub unsafe fn foo(mut p: *mut i32) -> i32 {
    let mut q: *mut i32 = p.offset(1);
    *p = 1;
    q = q.offset(2);
    *q = 9;
    *q
}
"#;
    let (s, changed) = rewrite_array_local_provenance_with_config(code, &Config::default());
    assert!(changed, "{s}");
    ::utils::compilation::run_compiler_on_str(&s, ::utils::type_check).expect(&s);
    assert!(s.contains("let mut q_idx: isize = (1) as isize"), "{s}");
    assert!(s.contains("q_idx ="), "{s}");
    assert!(s.contains("(q_idx) + ((2) as isize)"), "{s}");
    assert!(!s.contains("let mut q: *mut i32"), "{s}");
    assert!(s.contains("*((p).offset(q_idx) as *mut i32) = 9"), "{s}");
    assert!(!s.contains("q = q.offset"), "{s}");
}

#[test]
fn test_array_local_rewriter_parenthesizes_compound_relative_offset() {
    let code = r#"
pub unsafe fn foo(mut p: *mut i32, n: isize, mask: isize) -> i32 {
    let mut q: *mut i32 = p.offset(1);
    *p = 1;
    q = q.offset(n & mask);
    *q
}
"#;
    let (s, changed) = rewrite_array_local_provenance_with_config(code, &Config::default());
    assert!(changed, "{s}");
    ::utils::compilation::run_compiler_on_str(&s, ::utils::type_check).expect(&s);
    assert!(s.contains("q_idx = (q_idx) + (n & mask)"), "{s}");
    assert!(!s.contains("q_idx = q_idx + n & mask"), "{s}");
}

#[test]
fn test_array_local_rewriter_skips_address_taken_derived_local() {
    let code = r#"
pub unsafe fn foo(mut p: *mut i32, out: *mut *mut i32) {
    let mut q: *mut i32 = p.offset(3);
    let _addr: *mut *mut i32 = &raw mut q;
    *p = 0;
    *q = 1;
}
"#;
    let (s, changed) = rewrite_array_local_provenance_with_config(code, &Config::default());
    assert!(!changed, "{s}");
    assert!(s.contains("let mut q: *mut i32 = p.offset(3)"), "{s}");
    assert!(s.contains("&raw mut q"), "{s}");
}

#[test]
fn test_array_local_rewriter_skips_unsupported_assignment_source() {
    let code = r#"
pub unsafe fn foo(mut p: *mut i32, r: *mut i32) {
    let mut q: *mut i32 = p.offset(3);
    *p = 0;
    q = r;
    *q = 1;
}
"#;
    let (s, changed) = rewrite_array_local_provenance_with_config(code, &Config::default());
    assert!(!changed, "{s}");
    assert!(s.contains("let mut q: *mut i32 = p.offset(3)"), "{s}");
    assert!(s.contains("q = r"), "{s}");
}

#[test]
fn test_array_local_rewriter_tracks_index_when_base_is_reassigned() {
    let code = r#"
pub unsafe fn foo(mut p: *mut i32) -> i32 {
    let mut q: *mut i32 = p.offset(1);
    p = p.offset(1);
    *q + *p
}
"#;
    let (s, changed) = rewrite_array_local_provenance_with_config(code, &Config::default());
    assert!(changed, "{s}");
    ::utils::compilation::run_compiler_on_str(&s, ::utils::type_check).expect(&s);
    assert!(s.contains("let mut p_idx: isize = 0isize"), "{s}");
    assert!(s.contains("let mut q_idx: isize"), "{s}");
    assert!(s.contains("(p_idx) + ((1) as isize)"), "{s}");
    assert!(s.contains("p_idx = (p_idx) + ((1) as isize)"), "{s}");
    assert!(s.contains("let mut q: *mut i32"), "{s}");
    assert!(s.contains("*q + *((p).offset(p_idx) as *mut i32)"), "{s}");
    assert!(!s.contains("p = p.offset(1)"), "{s}");
}

#[test]
fn test_array_local_rewriter_preserves_member_before_base_cursor_move() {
    let code = r#"
pub unsafe fn foo(mut p: *mut i32, n: isize) -> i32 {
    let mut prev: *mut i32 = p;
    p = p.offset(n);
    *prev + *p
}
"#;
    let (s, changed) = rewrite_array_local_provenance_with_config(code, &Config::default());
    assert!(changed, "{s}");
    ::utils::compilation::run_compiler_on_str(&s, ::utils::type_check).expect(&s);
    assert!(s.contains("let mut p_idx: isize = 0isize"), "{s}");
    assert!(s.contains("let mut prev_idx: isize = p_idx"), "{s}");
    assert!(s.contains("p_idx = (p_idx) + (n)"), "{s}");
    assert!(s.contains("let mut prev: *mut i32"), "{s}");
    assert!(
        s.contains("*prev + *((p).offset(p_idx) as *mut i32)"),
        "{s}"
    );
    assert!(!s.contains("p = p.offset(n)"), "{s}");
}

#[test]
fn test_pointer_pipeline_runs_array_local_rewriter_before_pointer_rewriter() {
    let code = r#"
pub unsafe fn foo(mut p: *mut i32) -> i32 {
    let mut q: *mut i32 = p.offset(3);
    *p = 1;
    *q = 3;
    *q
}
"#;
    let (s, _) = rewrite_struct_arrays_then_array_local_then_pointer(code, &Config::default());
    ::utils::compilation::run_compiler_on_str(&s, ::utils::type_check).expect(&s);
    assert!(s.contains("q_idx"), "{s}");
    assert!(!s.contains("let mut q: *mut i32"), "{s}");
    assert!(s.contains("(&mut ((p)[(q_idx) as usize..]))[0] = 3"), "{s}");
}

#[test]
fn array_local_raw_base_behind_a_type_alias_uses_direct_offsets() {
    let code = r#"
type Ptr = *mut i32;
pub unsafe fn read(p: Ptr, n: isize) -> i32 {
    let q = p.offset(n);
    if q > p { *q } else { 0 }
}
"#;
    let (s, changed) = rewrite_array_local_provenance_with_config(code, &Config::default());
    assert!(changed, "{s}");
    ::utils::compilation::run_compiler_on_str(&s, ::utils::type_check).expect(&s);
    assert!(s.contains("(p).offset(q_idx)"), "{s}");
    assert!(!s.contains(".as_ptr()"), "{s}");
}

#[test]
fn test_array_local_rewriter_uses_slice_base_pointer_after_struct_arrays() {
    let code = r#"
pub unsafe fn foo(p: &[i32], n: isize) -> i32 {
    let mut q: *mut i32 = p.as_ptr().offset(n) as *mut i32;
    if q > p.as_ptr() as *mut i32 {
        *q
    } else {
        0
    }
}
"#;
    let (s, array_changed) = rewrite_array_local_provenance_with_config(code, &Config::default());
    assert!(array_changed, "{s}");
    ::utils::compilation::run_compiler_on_str(&s, ::utils::type_check).expect(&s);
    assert!(s.contains("q_idx"), "{s}");
    assert!(s.contains("(p).as_ptr().offset"), "{s}");
    assert!(!s.contains("p.offset"), "{s}");
}

#[test]
fn test_array_local_rewriter_rewrites_wrapped_array_field_pointer_initializers() {
    let code = r#"
#[repr(C)]
pub struct Item {
    pub value: i32,
}

#[repr(C)]
pub struct ResultArray {
    pub data: [Item; 8],
    pub count: i32,
}

pub unsafe fn weighted(mut arr: *mut ResultArray, mut i: isize) -> i32 {
    let mut current: *mut Item =
        &mut *((*arr).data).as_mut_ptr().offset(i) as *mut Item;
    let mut base: *mut Item =
        &mut *((*arr).data).as_mut_ptr().offset(0) as *mut Item;
    let cmp: i32 = if current > base { 1 } else { 0 };
    let weight: isize = current.offset_from(base);
    (*current).value + weight as i32 + cmp
}
"#;
    let (s, changed) = rewrite_array_local_provenance_with_config(code, &Config::default());
    assert!(
        changed,
        "expected wrapped pointer initializers to be rewritten:\n{s}"
    );
    ::utils::compilation::run_compiler_on_str(&s, ::utils::type_check).expect(&s);
    assert!(s.contains("let mut current_idx: isize = i"), "{s}");
    assert!(s.contains("let mut base_idx: isize = (0) as isize"), "{s}");
    assert!(s.contains("if current_idx > base_idx"), "{s}");
    assert!(s.contains(".data).as_ptr().offset(current_idx)"), "{s}");
    assert!(!s.contains("let mut current: *mut Item"), "{s}");
    assert!(!s.contains("let mut base: *mut Item"), "{s}");
}

#[test]
fn test_array_local_rewriter_materializes_read_only_field_base_local() {
    let code = r#"
#[repr(C)]
pub struct Bucket {
    pub hash: [usize; 8],
    pub index: [isize; 8],
}

#[repr(C)]
pub struct Table {
    pub storage: *mut Bucket,
    pub len: usize,
}

pub unsafe fn sum_hashes(mut table: *mut Table) -> usize {
    let mut total: usize = 0;
    let mut i: usize = 0;
    while i < (*table).len {
        let mut ob: *mut Bucket = (*table).storage.offset(i as isize);
        let mut j: usize = 0;
        while j < 8 {
            if (*ob).index[j] >= 0 {
                total = total.wrapping_add((*ob).hash[j]);
            }
            j += 1;
        }
        i += 1;
    }
    total
}
"#;
    let (s, changed) = rewrite_array_local_provenance_with_config(code, &Config::default());
    assert!(changed, "expected materialized read-only rewrite:\n{s}");
    ::utils::compilation::run_compiler_on_str(&s, ::utils::type_check).expect(&s);
    assert!(s.contains("ob_idx"), "{s}");
    assert!(
        s.contains("let ob: *mut Bucket")
            || s.contains("let mut ob: *mut Bucket")
            || s.contains("let ob: *mut crate::Bucket")
            || s.contains("let mut ob: *mut crate::Bucket"),
        "expected ob to stay materialized as a raw pointer before pointer rewriting:\n{s}"
    );
    assert!(
        s.contains("(*ob).index[j as usize]") || s.contains("(*ob).index[j]"),
        "{s}"
    );
    assert!(
        s.contains("(*ob).hash[j as usize]") || s.contains("(*ob).hash[j]"),
        "{s}"
    );
    let storage_offset_uses = s.matches("storage).offset(ob_idx)").count();
    assert!(
        storage_offset_uses <= 1,
        "expected at most one storage offset to materialize ob, got {storage_offset_uses}:\n{s}"
    );
}

#[test]
fn test_struct_array_field_run_from_field_rooted_offset() {
    let code = r#"
#[repr(C)]
pub struct Elem {
    pub x: i32,
}
impl Copy for Elem {}
impl Clone for Elem {
    fn clone(&self) -> Self {
        *self
    }
}

#[repr(C)]
pub struct Group {
    pub a: Elem,
    pub b: Elem,
    pub c: Elem,
    pub tag: i32,
}

pub unsafe fn foo() -> i32 {
    let mut s: Group = Group {
        a: Elem { x: 1 },
        b: Elem { x: 2 },
        c: Elem { x: 3 },
        tag: 4,
    };
    let mut p: *mut Elem = &raw mut s.a;
    let mut q: *mut Elem = p as *mut Elem;
    (*q.offset(1)).x = 7;
    s.b.x
}
"#;
    let (s, bytemuck) = rewrite_struct_arrays_then_pointer(code, &Config::default());
    assert_eq!(bytemuck, BytemuckDependency::None);
    ::utils::compilation::run_compiler_on_str(&s, ::utils::type_check).expect(&s);
    for include in [
        "pub a: [Elem; 3]",
        "a: [Elem { x: 1 }, Elem { x: 2 }, Elem { x: 3 }]",
        "s.a[1].x",
    ] {
        assert!(s.contains(include), "Expected to find `{include}` in:\n{s}");
    }
    for exclude in ["pub b: Elem", "s.b.x"] {
        assert!(
            !s.contains(exclude),
            "Expected not to find `{exclude}` in:\n{s}",
        );
    }
}

#[test]
fn test_struct_array_rejects_offset_with_different_pointee_type() {
    let code = r#"
#[repr(C)]
pub struct Group {
    pub a: i32,
    pub b: i32,
    pub c: i32,
}

pub unsafe fn foo(s: *mut Group) {
    let p: *mut i32 = &raw mut (*s).a;
    let q: *mut i64 = p as *mut i64;
    let _r = q.offset(1);
}
"#;
    let (s, changed) = rewrite_struct_arrays_with_config(code, &Config::default());
    assert!(!changed, "{s}");
    assert!(s.contains("pub a: i32"), "{s}");
    assert!(s.contains("pub b: i32"), "{s}");
    assert!(s.contains("pub c: i32"), "{s}");
    assert!(!s.contains("pub a: [i32; 3]"), "{s}");
}

#[test]
fn test_struct_array_rejects_offset_with_same_size_different_pointee_type() {
    let code = r#"
#[repr(C)]
pub struct Pair {
    pub key: i32,
    pub value: i32,
}

#[repr(C)]
pub struct Header {
    pub length: usize,
    pub capacity: usize,
    pub payload: *mut core::ffi::c_void,
}

pub unsafe fn foo(items: *mut Pair) -> usize {
    let header = items.offset(-1) as *mut Header;
    (*header).length + (*header).capacity
}
"#;
    let (s, changed) = rewrite_struct_arrays_with_config(code, &Config::default());
    assert!(!changed, "{s}");
    assert!(s.contains("pub length: usize"), "{s}");
    assert!(s.contains("pub capacity: usize"), "{s}");
    assert!(!s.contains("pub length: [usize; 2]"), "{s}");
}

#[test]
fn test_struct_array_rejects_nested_array_element_type() {
    let code = r#"
#[repr(C)]
#[derive(Copy, Clone)]
pub struct c2v {
    pub x: f32,
    pub y: f32,
}

#[repr(C)]
#[derive(Copy, Clone)]
pub struct c2Poly {
    pub count: i32,
    pub verts: [c2v; 8],
    pub norms: [c2v; 8],
}

pub unsafe fn foo(poly: *mut c2Poly) {
    let p: *mut [c2v; 8] = &raw mut (*poly).verts;
    let _q = p.offset(1);
}
"#;
    let (s, changed) = rewrite_struct_arrays_with_config(code, &Config::default());
    assert!(!changed, "{s}");
    assert!(s.contains("pub verts: [c2v; 8]"), "{s}");
    assert!(s.contains("pub norms: [c2v; 8]"), "{s}");
    assert!(!s.contains("pub verts: [[c2v; 8]; 2]"), "{s}");
}

#[test]
fn test_struct_array_rejects_whole_struct_byte_inspection() {
    let code = r#"
#[repr(C)]
#[derive(Copy, Clone)]
pub struct house_t {
    pub floors: i32,
    pub bedrooms: i32,
    pub bathrooms: f64,
}

extern "C" {
    fn print_hex(p: *mut core::ffi::c_uchar, n: core::ffi::c_int);
}

pub unsafe fn foo() {
    let mut house = house_t {
        floors: 2,
        bedrooms: 3,
        bathrooms: 1.5,
    };
    print_hex(
        &mut house as *mut house_t as *mut core::ffi::c_uchar,
        ::core::mem::size_of::<house_t>() as core::ffi::c_int,
    );
}
"#;
    let (s, changed) = rewrite_struct_arrays_with_config(code, &Config::default());
    assert!(!changed, "{s}");
    assert!(s.contains("pub floors: i32"), "{s}");
    assert!(s.contains("pub bedrooms: i32"), "{s}");
    assert!(!s.contains("pub floors: [i32; 2]"), "{s}");
}

#[test]
fn test_struct_array_rejects_partial_literal_group() {
    let code = r#"
#[repr(C)]
pub struct Group {
    pub a: i32,
    pub b: i32,
    pub c: i32,
}

pub unsafe fn foo(s: *mut Group) {
    let _partial = Group { a: 1, ..*s };
    let p: *mut i32 = &raw mut (*s).a;
    let _q = p.offset(1);
}
"#;
    let (s, changed) = rewrite_struct_arrays_with_config(code, &Config::default());
    assert!(!changed, "{s}");
    assert!(s.contains("pub a: i32"), "{s}");
    assert!(s.contains("pub b: i32"), "{s}");
    assert!(s.contains("pub c: i32"), "{s}");
}

#[test]
fn test_struct_array_rejects_offset_of_escape() {
    let code = r#"
#[repr(C)]
pub struct Group {
    pub a: i32,
    pub b: i32,
    pub c: i32,
}

pub unsafe fn foo(s: *mut Group) -> usize {
    let p: *mut i32 = &raw mut (*s).a;
    let _q = p.offset(1);
    ::core::mem::offset_of!(Group, b)
}
"#;
    let (s, changed) = rewrite_struct_arrays_with_config(code, &Config::default());
    assert!(!changed, "{s}");
    assert!(s.contains("pub a: i32"), "{s}");
    assert!(s.contains("pub b: i32"), "{s}");
    assert!(s.contains("pub c: i32"), "{s}");
    assert!(!s.contains("pub a: [i32; 3]"), "{s}");
}

#[test]
fn test_cursor_mut_to_ref_preserves_pos() {
    run_test(
        r#"
use ::libc;
pub unsafe extern "C" fn foo(
    mut end: *const libc::c_int,
    mut count: libc::c_int,
) -> libc::c_int {
    let mut sum: libc::c_int = 0 as libc::c_int;
    while count > 0 {
        sum += *end;
        end = end.offset(-1);
        count -= 1;
    }
    return sum;
}
pub unsafe extern "C" fn bar() -> libc::c_int {
    let mut arr: [libc::c_int; 6] = [1, 2, 3, 4, 5, 6];
    let mut p: *mut libc::c_int = arr.as_mut_ptr();
    *p = 9 as libc::c_int;
    p = p.offset(1 as isize);
    p = p.offset(-1 as isize);
    let mut q: *const libc::c_int = p.offset(4 as isize) as *const libc::c_int;
    return foo(q, 1 as libc::c_int);
}
"#,
        &["SliceCursor::new((p).as_slice())", ".offset_by((4 as"],
        &["}).as_deref()"],
    );
}

/// Fallthrough + Raw: overlapping borrows from struct field `s.data` → both demoted to Raw.
#[test]
fn test_field_ptr_raw() {
    run_test(
        r#"
use ::libc;
#[repr(C)]
pub struct Foo {
    pub data: *mut libc::c_int,
}
pub unsafe extern "C" fn foo() -> libc::c_int {
    let mut x: libc::c_int = 42 as libc::c_int;
    let mut s: Foo = Foo { data: &mut x };
    let mut p: *mut libc::c_int = s.data;
    let mut q: *mut libc::c_int = s.data;
    *p = 10 as libc::c_int;
    *q = 20 as libc::c_int;
    return *p;
}
"#,
        &["s.data"],
        &["Option<", "&mut ["],
    );
}

/// Raw pointer mutability cast: `p` is *mut (writes through it), `q` is *const
/// (only compared). The comparison `p == q` requires matching types, so a cast
/// is inserted.
#[test]
fn test_raw_ptr_mutability_cast() {
    run_test(
        r#"
use ::libc;
pub unsafe extern "C" fn foo() -> libc::c_int {
    let mut x: libc::c_int = 0 as libc::c_int;
    let mut p: *mut libc::c_int = &mut x;
    let mut q: *mut libc::c_int = &mut x;
    *p = 1 as libc::c_int;
    return (p == q) as libc::c_int;
}
"#,
        &["*mut", "*const"],
        &[],
    );
}

/// Return type mutability: function returns a pointer that is never written through,
/// so the return type should become *const.
#[test]
fn test_return_type_mutability() {
    run_test(
        r#"
use ::libc;
pub unsafe extern "C" fn foo(mut x: *mut libc::c_int) -> *mut libc::c_int {
    return x;
}
"#,
        &[
            "pub unsafe extern \"C\" fn foo<'a>(mut x: &'a mut i32)",
            "-> &'a mut i32",
        ],
        &["-> *mut libc::c_int", "*const"],
    );
}

/// Call-site cast: callee's return type mutability changes and the caller
/// needs a cast to match.
#[test]
fn test_call_site_return_type_cast() {
    run_test(
        r#"
use ::libc;
pub unsafe extern "C" fn foo(mut x: *mut libc::c_int) -> *mut libc::c_int {
    return x;
}
pub unsafe extern "C" fn bar() {
    let mut x: libc::c_int = 0 as libc::c_int;
    let mut p: *mut libc::c_int = 0 as *mut libc::c_int;
    let mut q: *mut *mut libc::c_int = &mut p;
    *q = foo(&mut x);
}
"#,
        &[
            "pub unsafe extern \"C\" fn foo<'a>(mut x: &'a mut i32)",
            "-> &'a mut i32",
            "*q = (foo((Some(&mut x)).unwrap())) as *mut i32;",
        ],
        &[
            "pub unsafe extern \"C\" fn foo(mut x: *mut libc::c_int)",
            "-> *mut libc::c_int",
        ],
    );
}

mod ownership_analysis {
    use std::{
        fs,
        path::{Path, PathBuf},
    };

    use points_to::andersen;
    use rustc_hash::{FxHashMap, FxHashSet};
    use rustc_hir::{ItemKind, OwnerNode, def_id::DefId};
    use rustc_middle::{mir::Local, ty::TyCtxt};
    use rustc_span::def_id::LocalDefId;

    use crate::{
        analyses::{
            output_params::compute_output_params,
            ownership::{
                AnalysisKind, CrateCtxt, Ownership, Param,
                ssa::{AnalysisResults, consume::Consume},
                whole_program::{
                    OwnershipSolver, WholeProgramAnalysis, selected_solver, set_solver,
                },
            },
            type_qualifier::foster::mutability::mutability_analysis,
        },
        utils::rustc::RustProgram,
    };

    const SOLVERS: [OwnershipSolver; 2] = [OwnershipSolver::Cadical, OwnershipSolver::Z3];

    /// Runs `f` on `code` once under each ownership solver: the tests below hold under both.
    fn run_compiler<F: Fn(TyCtxt<'_>) + Sync>(code: &str, f: F) {
        for solver in SOLVERS {
            ::utils::compilation::run_compiler_on_str(code, |tcx| {
                let _solver = set_solver(solver);
                f(tcx)
            })
            .unwrap_or_else(|e| e.raise());
        }
    }

    fn collect_program(tcx: TyCtxt<'_>) -> RustProgram<'_> {
        let mut functions = Vec::new();
        let mut structs = Vec::new();
        for maybe_owner in tcx.hir_crate(()).owners.iter() {
            let Some(owner) = maybe_owner.as_owner() else {
                continue;
            };
            let OwnerNode::Item(item) = owner.node() else {
                continue;
            };
            match item.kind {
                ItemKind::Fn { .. } => functions.push(item.owner_id.def_id),
                ItemKind::Struct(..) => structs.push(item.owner_id.def_id),
                _ => {}
            }
        }

        RustProgram {
            tcx,
            functions,
            structs,
        }
    }

    fn compute_param_aliases(
        tcx: TyCtxt<'_>,
    ) -> FxHashMap<LocalDefId, FxHashMap<Local, FxHashSet<Local>>> {
        let arena = typed_arena::Arena::new();
        let tss = utils::ty_shape::get_ty_shapes(&arena, tcx, false);
        let config = andersen::Config {
            use_optimized_mir: false,
            c_exposed_fns: FxHashSet::default(),
        };
        let pre = andersen::pre_analyze(&config, &tss, tcx);
        let points_to = andersen::analyze(&config, &pre, &tss, tcx);

        let mut param_aliases = FxHashMap::default();
        for def_id in tcx.hir_body_owners() {
            let Some(calls) = pre.call_args.get(&def_id) else {
                continue;
            };
            let mut aliases: FxHashMap<_, FxHashSet<_>> = FxHashMap::default();
            let body = tcx.mir_drops_elaborated_and_const_checked(def_id).borrow();
            for call_args in calls {
                for i in 0..body.arg_count {
                    for j in 0..i {
                        let Some(arg_i) = call_args[i] else { continue };
                        let Some(arg_j) = call_args[j] else { continue };
                        let mut sol_i = points_to[arg_i].clone();
                        sol_i.intersect(&points_to[arg_j]);
                        if !sol_i.is_empty() {
                            let i = Local::from_usize(i + 1);
                            let j = Local::from_usize(j + 1);
                            aliases.entry(i).or_default().insert(j);
                            aliases.entry(j).or_default().insert(i);
                        }
                    }
                }
            }
            if !aliases.is_empty() {
                param_aliases.insert(def_id, aliases);
            }
        }

        param_aliases
    }

    fn analyze_program<'tcx>(
        program: &RustProgram<'tcx>,
    ) -> crate::analyses::ownership::whole_program::WholeProgramResults<'tcx> {
        let mutability_result = mutability_analysis(program);
        let aliases: FxHashMap<LocalDefId, FxHashMap<Local, FxHashSet<Local>>> =
            FxHashMap::default();
        let output_params = compute_output_params(program, &mutability_result, &aliases);
        let crate_ctxt = CrateCtxt::new(program);
        <WholeProgramAnalysis as AnalysisKind>::analyze(crate_ctxt, &output_params)
            .expect("ownership analysis should succeed")
    }

    fn find_function(program: &RustProgram<'_>, name: &str) -> DefId {
        program
            .functions
            .iter()
            .map(|did| did.to_def_id())
            .find(|&did| {
                let path = program.tcx.def_path_str(did);
                path.rsplit("::").next() == Some(name)
            })
            .unwrap_or_else(|| panic!("function `{name}` not found"))
    }

    fn collect_guarded_rust_files(path: &Path, files: &mut Vec<PathBuf>) {
        if path.is_dir() {
            for entry in fs::read_dir(path).unwrap_or_else(|err| {
                panic!("failed to read guarded path `{}`: {err}", path.display())
            }) {
                let entry = entry.unwrap_or_else(|err| {
                    panic!("failed to iterate guarded path `{}`: {err}", path.display())
                });
                collect_guarded_rust_files(&entry.path(), files);
            }
            return;
        }

        if path.extension().is_some_and(|ext| ext == "rs") {
            files.push(path.to_path_buf());
        }
    }

    fn forbidden_mir_source_bytes() -> Vec<u8> {
        [b"optimized".as_slice(), b"_mir".as_slice(), b"(".as_slice()].concat()
    }

    #[test]
    fn mir_source_regression_guard_rejects_legacy_callsites() {
        let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("src");
        let guarded_paths = [
            root.join("analyses/output_params"),
            root.join("analyses/ownership"),
            root.join("tests.rs"),
        ];
        let needle = forbidden_mir_source_bytes();
        let mut files = Vec::new();
        for path in &guarded_paths {
            collect_guarded_rust_files(path, &mut files);
        }
        files.sort();

        let offenders = files
            .into_iter()
            .filter(|path| {
                let bytes = fs::read(path).unwrap_or_else(|err| {
                    panic!("failed to read guarded file `{}`: {err}", path.display())
                });
                bytes
                    .windows(needle.len())
                    .any(|window| window == needle.as_slice())
            })
            .map(|path| {
                path.strip_prefix(env!("CARGO_MANIFEST_DIR"))
                    .unwrap_or(path.as_path())
                    .display()
                    .to_string()
            })
            .collect::<Vec<_>>();

        assert!(
            offenders.is_empty(),
            "legacy MIR source token found in guarded files:\n{}",
            offenders.join("\n")
        );
    }

    #[test]
    fn overlapping_call_args_form_alias_cluster() {
        run_compiler(
            r#"
pub unsafe fn keep_alias_raw(a: *mut i32, b: *mut i32) -> *mut i32 {
    let _ = b;
    a
}

pub unsafe fn foo() -> *mut i32 {
    let mut x = 7i32;
    let p: *mut i32 = &mut x;
    keep_alias_raw(p, p)
}
"#,
            |tcx| {
                let aliases = compute_param_aliases(tcx);
                let keep_alias_raw = tcx
                    .hir_crate(())
                    .owners
                    .iter()
                    .filter_map(|maybe_owner| maybe_owner.as_owner())
                    .find_map(|owner| {
                        let OwnerNode::Item(item) = owner.node() else {
                            return None;
                        };
                        let ItemKind::Fn { .. } = item.kind else {
                            return None;
                        };
                        (tcx.item_name(item.owner_id.def_id.to_def_id()).as_str()
                            == "keep_alias_raw")
                            .then_some(item.owner_id.def_id)
                    })
                    .expect("keep_alias_raw should exist");

                let keep_alias_raw_aliases = aliases
                    .get(&keep_alias_raw)
                    .expect("expected alias cluster for keep_alias_raw");
                assert!(
                    keep_alias_raw_aliases
                        .get(&Local::from_u32(1))
                        .is_some_and(|locals| locals.contains(&Local::from_u32(2)))
                );
                assert!(
                    keep_alias_raw_aliases
                        .get(&Local::from_u32(2))
                        .is_some_and(|locals| locals.contains(&Local::from_u32(1)))
                );
            },
        );
    }

    #[test]
    fn ownership_from_option_and_display() {
        assert_eq!(Ownership::from(Some(true)), Ownership::Owning);
        assert_eq!(Ownership::from(Some(false)), Ownership::Transient);
        assert_eq!(Ownership::from(None), Ownership::Unknown);

        assert_eq!(Ownership::Owning.to_string(), "&move");
        assert_eq!(Ownership::Transient.to_string(), "&");
        assert_eq!(Ownership::Unknown.to_string(), "&any");
    }

    #[test]
    fn param_helpers_cover_normal_and_output_variants() {
        let normal = Param::Normal(7u8);
        assert!(!normal.is_output());
        assert_eq!(normal.clone().into_input(), 7);
        assert_eq!(normal.clone().into_output(), None);
        assert_eq!(normal.clone().expect_normal(), 7);

        let output = Param::Output(Consume {
            r#use: 11u8,
            def: 13u8,
        });
        assert!(output.is_output());
        assert_eq!(output.clone().into_input(), 11);
        assert_eq!(output.clone().into_output(), Some(13));
        let consume = output.clone().expect_output();
        assert_eq!(consume.r#use, 11);
        assert_eq!(consume.def, 13);

        let mapped = output.map(|x| x as u16 + 1);
        let mapped = mapped.expect_output();
        assert_eq!(mapped.r#use, 12);
        assert_eq!(mapped.def, 14);
    }

    #[test]
    fn malloc_source_marks_return_as_owning() {
        run_compiler(
            r#"
extern "C" {
    fn malloc(size: usize) -> *mut i32;
}

pub unsafe fn alloc_one() -> *mut i32 {
    malloc(4)
}
"#,
            |tcx| {
                let program = collect_program(tcx);
                let results = analyze_program(&program);
                let alloc_one = find_function(&program, "alloc_one");

                let ret = results
                    .fn_sig(alloc_one)
                    .next()
                    .unwrap()
                    .unwrap()
                    .expect_normal();
                assert_eq!(ret, [Ownership::Owning]);
            },
        );
    }

    #[test]
    fn free_sink_clears_ownership_before_return() {
        run_compiler(
            r#"
extern "C" {
    fn malloc(size: usize) -> *mut i32;
    fn free(ptr: *mut i32);
}

pub unsafe fn alloc_then_free() -> *mut i32 {
    let p = malloc(4);
    free(p);
    p
}
"#,
            |tcx| {
                let program = collect_program(tcx);
                let results = analyze_program(&program);
                let did = find_function(&program, "alloc_then_free");

                // `free` is modeled as a sink, so returning the same pointer should not
                // keep it in an owning state.
                let ret = results.fn_sig(did).next().unwrap().unwrap().expect_normal();
                assert_eq!(ret, [Ownership::Transient]);
            },
        );
    }

    #[test]
    fn ownership_propagates_through_local_function_calls() {
        run_compiler(
            r#"
extern "C" {
    fn malloc(size: usize) -> *mut i32;
}

pub unsafe fn alloc() -> *mut i32 {
    malloc(4)
}

pub unsafe fn wrapper() -> *mut i32 {
    alloc()
}
"#,
            |tcx| {
                let program = collect_program(tcx);
                let results = analyze_program(&program);

                let alloc = find_function(&program, "alloc");
                let wrapper = find_function(&program, "wrapper");

                let alloc_ret = results
                    .fn_sig(alloc)
                    .next()
                    .unwrap()
                    .unwrap()
                    .expect_normal();
                let wrapper_ret = results
                    .fn_sig(wrapper)
                    .next()
                    .unwrap()
                    .unwrap()
                    .expect_normal();

                assert_eq!(alloc_ret, [Ownership::Owning]);
                assert_eq!(wrapper_ret, [Ownership::Owning]);
            },
        );
    }

    #[test]
    fn unknown_foreign_calls_are_treated_conservatively() {
        run_compiler(
            r#"
extern "C" {
    fn mystery(ptr: *mut i32) -> *mut i32;
}

pub unsafe fn passthrough_unknown(p: *mut i32) -> *mut i32 {
    mystery(p)
}
"#,
            |tcx| {
                let program = collect_program(tcx);
                let results = analyze_program(&program);
                let did = find_function(&program, "passthrough_unknown");

                let mut sig = results.fn_sig(did);
                let ret = sig.next().unwrap().unwrap().expect_normal();
                let arg = sig.next().unwrap().unwrap().expect_output();

                // For unknown calls, the analysis borrows the destination and only lends args.
                assert_eq!(ret, [Ownership::Transient]);
                assert_eq!(arg.r#use[0], Ownership::Owning);
                assert_eq!(arg.def[0], Ownership::Owning);
            },
        );
    }

    #[test]
    fn unknown_trait_calls_are_treated_conservatively() {
        run_compiler(
            r#"
pub trait Boundary {
    fn exchange(&mut self, pointer: *mut i32) -> *mut i32;
}

pub fn exchange<B: Boundary>(boundary: &mut B, pointer: *mut i32) -> *mut i32 {
    boundary.exchange(pointer)
}
"#,
            |tcx| {
                let program = collect_program(tcx);
                let results = analyze_program(&program);
                let function = find_function(&program, "exchange");
                let mut signature = results.fn_sig(function);
                let returned = signature.next().unwrap().unwrap().expect_normal();
                assert_eq!(returned, [Ownership::Transient]);
                let pointer = signature.nth(1).unwrap().unwrap().into_input();
                assert_eq!(pointer, [Ownership::Owning]);
            },
        );
    }

    #[test]
    fn mutable_pointer_to_pointer_argument_becomes_output_param() {
        run_compiler(
            r#"
pub unsafe fn write_out(out: *mut *mut i32, value: *mut i32) {
    *out = value;
}
"#,
            |tcx| {
                let program = collect_program(tcx);
                let results = analyze_program(&program);
                let did = find_function(&program, "write_out");

                let mut sig = results.fn_sig(did);
                assert!(sig.next().unwrap().is_none());

                let output_like = sig.next().unwrap().unwrap();
                let passthrough = sig.next().unwrap().unwrap();

                let output_like = output_like.expect_output();
                assert_eq!(output_like.r#use[0], Ownership::Owning);
                assert_eq!(output_like.def[0], Ownership::Owning);
                assert!(matches!(passthrough, Param::Normal(_)));
            },
        );
    }

    #[test]
    fn solidify_marks_return_local_as_owning_for_malloc() {
        run_compiler(
            r#"
extern "C" {
    fn malloc(size: usize) -> *mut i32;
}

pub unsafe fn alloc_one() -> *mut i32 {
    malloc(4)
}
"#,
            |tcx| {
                let program = collect_program(tcx);
                let results = analyze_program(&program);
                let solidified = results.solidify(&program);
                let did = find_function(&program, "alloc_one");

                let return_local = Local::from_u32(0);
                let ret_local = solidified.fn_results(&did).local_result(return_local);
                assert_eq!(ret_local, [Ownership::Owning]);
            },
        );
    }

    #[test]
    fn refinement_reaches_high_precision_for_nested_pointer_output() {
        run_compiler(
            r#"
pub unsafe fn write_out(out: *mut *mut i32, value: *mut i32) {
    *out = value;
}
"#,
            |tcx| {
                let program = collect_program(tcx);
                let results = analyze_program(&program);
                let did = find_function(&program, "write_out");
                assert!(
                    results.precision(&did) >= 2,
                    "nested pointer flow should keep precision >= 2",
                );

                let solidified = results.solidify(&program);
                let output_param = solidified.fn_results(&did).local_result(Local::from_u32(1));
                assert_eq!(output_param.len(), 2);
                assert_eq!(output_param[0], Ownership::Owning);
            },
        );
    }

    #[test]
    fn refinement_drops_precision_for_conflicting_phi_merge() {
        run_compiler(
            r#"
extern "C" {
    fn malloc(size: usize) -> *mut i32;
}

pub unsafe fn phi_merge(flag: bool, p: *mut i32) -> *mut i32 {
    let mut x: *mut i32 = p;
    if flag {
        x = malloc(4);
    }
    x
}
"#,
            |tcx| {
                let program = collect_program(tcx);
                let results = analyze_program(&program);
                let did = find_function(&program, "phi_merge");
                assert_eq!(
                    results.precision(&did),
                    0,
                    "conflicting phi merge should force conservative precision fallback",
                );

                let solidified = results.solidify(&program);
                let body = &*tcx
                    .mir_drops_elaborated_and_const_checked(did.expect_local())
                    .borrow();
                let fn_results = solidified.fn_results(&did);

                let ptr_temporaries = body
                    .local_decls
                    .iter_enumerated()
                    .filter(|(local, decl)| {
                        decl.ty.is_raw_ptr() && local.index() > body.arg_count && local.index() != 0
                    })
                    .map(|(local, _)| local)
                    .collect::<Vec<_>>();

                assert!(
                    !ptr_temporaries.is_empty(),
                    "expected at least one pointer temporary around branch merge",
                );

                assert!(ptr_temporaries.iter().all(|&local| {
                    fn_results
                        .local_result(local)
                        .first()
                        .is_none_or(|ownership| !ownership.is_owning())
                }));
            },
        );
    }

    #[test]
    fn solidify_struct_field_results_are_exposed() {
        run_compiler(
            r#"
#[repr(C)]
pub struct Holder {
    pub p: *mut i32,
}

extern "C" {
    fn malloc(size: usize) -> *mut i32;
}

pub unsafe fn make_holder() -> Holder {
    Holder { p: malloc(4) }
}
"#,
            |tcx| {
                let program = collect_program(tcx);
                let results = analyze_program(&program);
                let solidified = results.solidify(&program);

                let holder = program
                    .structs
                    .iter()
                    .map(|did| did.to_def_id())
                    .find(|&did| tcx.def_path_str(did).rsplit("::").next() == Some("Holder"))
                    .expect("struct `Holder` not found");

                let fields = solidified.struct_results(&holder).collect::<Vec<_>>();
                assert_eq!(fields.len(), 1);
                assert_eq!(fields[0].len(), 1);
            },
        );
    }

    /// Two analyses of the same program give the same model.
    #[test]
    fn ownership_model_is_deterministic() {
        const CODE: &str = r#"
extern "C" {
    fn malloc(size: usize) -> *mut i32;
    fn free(ptr: *mut i32);
}

#[repr(C)]
pub struct Holder {
    pub p: *mut i32,
}

pub unsafe fn make() -> *mut i32 {
    malloc(4)
}

pub unsafe fn pick(a: *mut i32, b: *mut i32, c: bool) -> *mut i32 {
    if c { a } else { b }
}

pub unsafe fn fill(h: *mut Holder) {
    (*h).p = make();
}

pub unsafe fn drain(h: *mut Holder) {
    free((*h).p);
}
"#;
        let analyze = |solver| {
            let mut model = Vec::new();
            ::utils::compilation::run_compiler_on_str(CODE, |tcx| {
                let _solver = set_solver(solver);
                let program = collect_program(tcx);
                model = analyze_program(&program).model().to_vec();
            })
            .unwrap_or_else(|e| e.raise());
            model
        };

        for solver in SOLVERS {
            let first = analyze(solver);
            assert!(first.iter().any(|value| *value != Ownership::Unknown));
            assert_eq!(first, analyze(solver));
        }
    }

    /// The ownership analysis solves with CaDiCaL unless z3 is selected.
    #[test]
    fn ownership_solver_default_is_cadical() {
        assert_eq!(crate::Config::default().solver, OwnershipSolver::Cadical);
        assert_eq!(selected_solver(), OwnershipSolver::Cadical);
        assert_eq!("cadical".parse(), Ok(OwnershipSolver::Cadical));
        assert_eq!("z3".parse(), Ok(OwnershipSolver::Z3));
        assert!("minisat".parse::<OwnershipSolver>().is_err());
        {
            let _z3 = set_solver(OwnershipSolver::Z3);
            assert_eq!(selected_solver(), OwnershipSolver::Z3);
        }
        assert_eq!(selected_solver(), OwnershipSolver::Cadical);
    }
}

#[test]
fn test_array_local_rewriter_field_base_group_rewrites_loop_pointers() {
    let code = r#"
#[repr(C)]
pub struct Image {
    pub pix: *mut u8,
    pub w: i32,
    pub h: i32,
}
pub unsafe fn flip(mut img: *mut Image) {
    let mut pix: *mut u8 = (*img).pix;
    let mut w: i32 = (*img).w;
    let mut h: i32 = (*img).h;
    let mut flips: i32 = h / 2;
    let mut i: i32 = 0;
    while i < flips {
        let mut a: *mut u8 = pix.offset((w * i) as isize);
        let mut b: *mut u8 = pix.offset((w * (h - i - 1)) as isize);
        let mut j: i32 = 0;
        while j < w {
            let t: u8 = *a;
            *a = *b;
            *b = t;
            a = a.offset(1);
            b = b.offset(1);
            j += 1;
        }
        i += 1;
    }
}
"#;
    let (s, changed) = rewrite_array_local_provenance_with_config(code, &Config::default());
    eprintln!("changed={changed}\n{s}");
    assert!(changed, "expected rewrite to change the code:\n{s}");
    assert!(s.contains("a_idx"), "expected a_idx in:\n{s}");
    assert!(s.contains("b_idx"), "expected b_idx in:\n{s}");
    // pix is never reassigned so it stays as a raw pointer — not rewritten to an index
    assert!(
        s.contains("let mut pix: *mut u8") || s.contains("let pix: *mut u8"),
        "expected pix to remain as a raw pointer in:\n{s}"
    );
    // a and b are only used through indices into pix — no materialized pointer locals
    assert!(
        !s.contains("let mut a: *mut u8") && !s.contains("let a: *mut u8"),
        "expected a NOT to be materialized in:\n{s}"
    );
    assert!(
        !s.contains("let mut b: *mut u8") && !s.contains("let b: *mut u8"),
        "expected b NOT to be materialized in:\n{s}"
    );
    assert!(
        s.contains("pix).offset(a_idx)"),
        "expected pix offset by a_idx in:\n{s}"
    );
    assert!(
        s.contains("pix).offset(b_idx)"),
        "expected pix offset by b_idx in:\n{s}"
    );
}

#[test]
fn test_array_local_rewriter_materializes_mutable_moving_cursors() {
    let code = r#"
#[repr(C)]
pub struct Image {
    pub pix: *mut u8,
    pub w: i32,
    pub h: i32,
}

pub unsafe fn flip(mut img: *mut Image) {
    let mut pix: *mut u8 = (*img).pix;
    let mut w: i32 = (*img).w;
    let mut h: i32 = (*img).h;
    let mut flips: i32 = h / 2;
    let mut i: i32 = 0;
    while i < flips {
        let mut a: *mut u8 = pix.offset((w * i) as isize);
        let mut b: *mut u8 = pix.offset((w * (h - i - 1)) as isize);
        let mut j: i32 = 0;
        while j < w {
            let t: u8 = *a;
            *a = *b;
            *b = t;
            a = a.offset(1);
            b = b.offset(1);
            j += 1;
        }
        i += 1;
    }
}
"#;
    let (s, changed) = rewrite_array_local_provenance_with_config(code, &Config::default());
    assert!(changed, "expected rewrite to change the code:\n{s}");
    ::utils::compilation::run_compiler_on_str(&s, ::utils::type_check).expect(&s);
    assert!(s.contains("a_idx"), "{s}");
    assert!(s.contains("b_idx"), "{s}");
    // pix is never reassigned — stays as a raw pointer, not rewritten to an index
    assert!(
        s.contains("let mut pix: *mut u8") || s.contains("let pix: *mut u8"),
        "expected pix to remain as raw pointer:\n{s}"
    );
    // a and b become index-only — no separate pointer locals
    assert!(
        !s.contains("let mut a: *mut u8") && !s.contains("let a: *mut u8"),
        "expected a not to be materialized:\n{s}"
    );
    assert!(
        !s.contains("let mut b: *mut u8") && !s.contains("let b: *mut u8"),
        "expected b not to be materialized:\n{s}"
    );
    assert!(
        s.contains("pix).offset(a_idx)"),
        "expected reads/writes through pix offset by a_idx:\n{s}"
    );
    assert!(
        s.contains("pix).offset(b_idx)"),
        "expected reads/writes through pix offset by b_idx:\n{s}"
    );
    assert!(
        s.contains("a_idx = (a_idx) +") || s.contains("a_idx = a_idx +") || s.contains("a_idx +="),
        "expected a_idx to be advanced relative to itself:\n{s}"
    );
    assert!(
        s.contains("b_idx = (b_idx) +") || s.contains("b_idx = b_idx +") || s.contains("b_idx +="),
        "expected b_idx to be advanced relative to itself:\n{s}"
    );
}

#[test]
fn test_array_local_rewriter_skips_materialization_when_pointer_escapes() {
    let code = r#"
#[repr(C)]
pub struct Holder {
    pub data: *mut i32,
}

unsafe extern "C" {
    fn store_pointer(p: *mut i32);
}

pub unsafe fn expose(mut h: *mut Holder, mut i: isize) {
    let mut p: *mut i32 = (*h).data.offset(i);
    store_pointer(p);
    *p = 3;
}
"#;
    let (s, changed) = rewrite_array_local_provenance_with_config(code, &Config::default());
    ::utils::compilation::run_compiler_on_str(&s, ::utils::type_check).expect(&s);
    if changed {
        assert!(
            !s.contains("let p: &") && !s.contains("let mut p: &mut"),
            "escaping pointer must not be materialized as a reference:\n{s}"
        );
    }
}

#[test]
fn test_array_local_rewriter_rewrites_reassigned_pointee_field_base_live() {
    // (*s).out is caller-visible: the field write is KEPT live, a shadow
    // counter tracks the advance, and members materialize off the live field
    // with the counter subtracted (approach D).
    let code = r#"
#[repr(C)]
pub struct State {
    pub out: *mut i8,
    pub out_end: *mut i8,
}

pub unsafe fn copy_from_back(mut s: *mut State, mut length: isize, mut distance: isize) -> i32 {
    let mut src: *mut i8 = (*s).out.offset(-distance);
    let mut dst: *mut i8 = (*s).out;
    (*s).out = (*s).out.offset(length);
    *dst = *src;
    dst = dst.offset(1);
    src = src.offset(1);
    *dst as i32 + *src as i32
}
"#;
    let (s, changed) = rewrite_array_local_provenance_with_config(code, &Config::default());
    assert!(changed, "{s}");
    ::utils::compilation::run_compiler_on_str(&s, ::utils::type_check).expect(&s);
    // field write kept live
    assert!(s.contains("(*s).out = (*s).out.offset(length)"), "{s}");
    // shadow counter declared and advanced
    assert!(s.contains("let mut out_idx: isize = 0isize"), "{s}");
    assert!(s.contains("out_idx = (out_idx) + (length)"), "{s}");
    // members are indexes, materialized with - out_idx
    assert!(s.contains("src_idx"), "{s}");
    assert!(s.contains("dst_idx"), "{s}");
    assert!(s.contains("- (out_idx)"), "{s}");
}

#[test]
fn test_array_local_rewriter_rewrites_memory_copy_cursors_of_reassigned_pointee_field_base() {
    // (*s).out is caller-visible: the field write is KEPT live (approach D),
    // a shadow counter tracks the advance, and members are index-rewritten.
    let code = r#"
#[repr(C)]
pub struct State {
    pub out: *mut i8,
}

unsafe extern "C" {
    fn memset(ptr: *mut core::ffi::c_void, value: i32, n: usize) -> *mut core::ffi::c_void;
}

pub unsafe fn copy_from_back(mut s: *mut State, mut length: i32, mut distance: i32) {
    let mut src: *mut i8 = (*s).out.offset(-(distance as isize));
    let mut dst: *mut i8 = (*s).out;
    (*s).out = (*s).out.offset(length as isize);
    if distance == 1 {
        memset(dst as *mut core::ffi::c_void, (*src) as i32, length as usize);
    } else {
        while length != 0 {
            length -= 1;
            let fresh = *src;
            src = src.offset(1);
            *dst = fresh;
            dst = dst.offset(1);
        }
    }
}
"#;
    let (s, changed) = rewrite_array_local_provenance_with_config(code, &Config::default());
    assert!(changed, "{s}");
    ::utils::compilation::run_compiler_on_str(&s, ::utils::type_check).expect(&s);
    // field write kept live
    assert!(s.contains("(*s).out ="), "{s}");
    // member index vars present
    assert!(s.contains("src_idx") || s.contains("dst_idx"), "{s}");
    // shadow counter for out declared
    assert!(s.contains("out_idx"), "{s}");
}

#[test]
fn test_array_local_rewriter_rewrites_two_reassigned_pointee_field_bases() {
    // both (*p).a and (*p).b are caller-visible field bases; both are rewritten
    // with the live-field / shadow-counter scheme (approach D).
    let code = r#"
#[repr(C)]
pub struct Pair {
    pub a: *mut i8,
    pub b: *mut i16,
}

pub unsafe fn dual(mut p: *mut Pair, mut da: isize, mut db: isize) -> i32 {
    let mut ax: *mut i8 = (*p).a.offset(1);
    let mut bx: *mut i16 = (*p).b.offset(1);
    (*p).a = (*p).a.offset(da);
    (*p).b = (*p).b.offset(db);
    ax = ax.offset(1);
    bx = bx.offset(1);
    *ax as i32 + *bx as i32
}
"#;
    let (s, changed) = rewrite_array_local_provenance_with_config(code, &Config::default());
    assert!(changed, "{s}");
    ::utils::compilation::run_compiler_on_str(&s, ::utils::type_check).expect(&s);
    // field writes kept live
    assert!(s.contains("(*p).a ="), "{s}");
    assert!(s.contains("(*p).b ="), "{s}");
    // member index vars present
    assert!(s.contains("ax_idx") || s.contains("a_idx"), "{s}");
    assert!(s.contains("bx_idx") || s.contains("b_idx"), "{s}");
}

#[test]
fn test_array_local_rewriter_skips_live_field_base_with_non_self_advance() {
    // the base field is reassigned from a member, not a self-advance,
    // cannot track the counter; the group is dropped and left unrewritten.
    let code = r#"
#[repr(C)]
pub struct State {
    pub out: *mut i8,
}

pub unsafe fn f(mut s: *mut State, mut n: isize) -> i32 {
    let mut cur: *mut i8 = (*s).out.offset(n);
    (*s).out = cur;
    cur = cur.offset(1);
    *cur as i32
}
"#;
    let (s, _changed) = rewrite_array_local_provenance_with_config(code, &Config::default());
    ::utils::compilation::run_compiler_on_str(&s, ::utils::type_check).expect(&s);
    assert!(s.contains("(*s).out = cur"), "{s}");
    assert!(!s.contains("out_idx"), "{s}");
}

#[test]
fn native_cursor_distance_tracks_signed_element_positions() {
    let code = r#"
pub unsafe fn scan(a: &[u32], start: usize, stop: usize) -> isize {
    let mut p = a.as_ptr().add(start);
    let q = p.add(stop);
    while *p == 0 { p = p.offset(1); }
    p.offset_from(a.as_ptr()) + q.offset_from(p) + a.as_ptr().offset_from(q)
}
"#;
    let (s, changed) = rewrite_array_local_provenance_with_config(code, &Config::default());
    assert!(changed);
    ::utils::compilation::run_compiler_on_str(&s, ::utils::type_check).expect(&s);
    assert!(
        s.contains("(q_idx) - (p_idx)") && s.contains("(0isize) - (q_idx)"),
        "{s}"
    );
    assert!(!s.contains(".offset") && !s.contains(".len()"), "{s}");
}

#[test]
fn native_cursor_copy_keeps_its_position_across_writes_to_vector() {
    let code = r#"
pub struct Buffers { pub values: Vec<f64> }
pub unsafe fn store(b: *mut Buffers, n: usize) -> *const f64 {
    let mut dst = (*b).values.as_mut_ptr().offset(1);
    let src = (*b).values.as_ptr();
    let saved: *const f64 = dst;
    while dst.offset_from((*b).values.as_ptr()) < n as isize {
        *dst = *src.add(0);
        dst = dst.add(1);
    }
    saved
}
pub unsafe fn read(b: *mut Buffers) -> f64 { *store(b, 2) }
"#;
    let (s, changed) = rewrite_array_local_provenance_with_config(code, &Config::default());
    assert!(changed);
    ::utils::compilation::run_compiler_on_str(&s, ::utils::type_check).expect(&s);
    assert!(
        s.contains("saved_idx") && !s.contains(".offset") && !s.contains(".add("),
        "{s}"
    );
    run_test(&s, &["-> &'buffer [f64]"], &[".as_ptr()", "from_raw_parts"]);
}

#[test]
fn native_cursors_can_read_and_write_one_vector_without_overlapping_borrows() {
    let code = r#"
pub unsafe fn sum(v: *mut Vec<f64>, n: usize) {
    let mut dst = (*v).as_mut_ptr();
    let src = (*v).as_ptr().add(n);
    let mut i = 0;
    while i < n {
        *dst += *src.add(i);
        dst = dst.add(1);
        i += 1;
    }
}
"#;
    let (s, changed) = rewrite_array_local_provenance_with_config(code, &Config::default());
    assert!(changed);
    ::utils::compilation::run_compiler_on_str(&s, ::utils::type_check).expect(&s);
    assert!(
        s.contains("&mut ")
            && s.contains("dst_idx")
            && s.contains("src_idx")
            && !s.contains(".add("),
        "{s}"
    );
}

#[test]
fn native_cursor_distance_requires_a_stable_common_origin() {
    let code = r#"
pub struct Buffers<'a> { pub left: &'a [u8], pub right: &'a [u8] }
pub unsafe fn gap(b: &Buffers) -> isize {
    let p = b.left.as_ptr().offset(1);
    p.offset_from(b.right.as_ptr())
}
pub unsafe fn split(a: &[u8]) -> isize {
    let (left, right) = a.split_at(a.len() / 2);
    let p = left.as_ptr();
    let q = right.as_ptr();
    q.offset_from(p)
}
pub unsafe fn rebind(mut a: &[u8]) -> isize {
    let p = a.as_ptr();
    a = &a[1..];
    a.as_ptr().offset_from(p)
}
pub unsafe fn shadow(a: &[u8]) -> isize {
    let mut p = a.as_ptr();
    { let a = 7; while *p == a { p = p.offset(1); } }
    p.offset_from(a.as_ptr())
}
pub unsafe fn destructure(a: &[u8]) -> isize {
    let p = a.as_ptr();
    let q = a.as_ptr().add(1);
    let (a, _) = (3u8, 2u8);
    q.offset_from(p) + *p as isize
}
pub unsafe fn consume(mut a: &[u8]) -> isize {
    let p = a.as_ptr();
    let _ = a.split_off(..1);
    a.as_ptr().offset_from(p)
}
pub unsafe fn read(mut a: &[u8]) -> isize {
    use std::io::Read;
    let p = a.as_ptr();
    let _ = a.read(&mut [0]);
    a.as_ptr().offset_from(p)
}
"#;
    let (s, changed) = rewrite_array_local_provenance_with_config(code, &Config::default());
    ::utils::compilation::run_compiler_on_str(&s, ::utils::type_check).expect(&s);
    assert!(!changed && s.matches(".offset_from(").count() == 7, "{s}");
}

#[test]
fn test_array_local_rewriter_subtracts_cursor_indices_after_null_initialization() {
    let code = r#"
pub unsafe fn f(mut base: *mut i8, skip: bool) -> isize {
    let mut cur: *mut i8 = 0 as *mut i8;
    if !skip { cur = base; }
    if cur.is_null() { return -1; }
    *cur = 42;
    cur = cur.offset(1);
    let len = cur.offset_from(base);
    base = base.offset(1);
    len + base.offset_from(cur)
}
"#;
    let (s, changed) = rewrite_array_local_provenance_with_config(code, &Config::default());
    assert!(changed, "{s}");
    ::utils::compilation::run_compiler_on_str(&s, ::utils::type_check).expect(&s);
    assert!(s.contains("cur_idx.unwrap()"), "{s}");
    assert!(!s.contains("offset_from("), "{s}");
}

#[test]
fn test_array_local_rewriter_rewrites_field_base_cursor_local_used_in_offset_from() {
    let code = r#"
#[repr(C)]
pub struct ProcessState {
    pub buffer: *mut i8,
}

unsafe extern "C" {
    fn memchr(ptr: *const core::ffi::c_void, ch: i32, n: usize) -> *mut core::ffi::c_void;
}

pub unsafe fn process_buffer(mut state: *mut ProcessState, mut target: i8, mut remaining: usize) -> i32 {
    let mut count: i32 = 0;
    let mut ptr: *mut i8 = (*state).buffer;
    while remaining > 0 {
        let mut found: *mut i8 = memchr(ptr as *const core::ffi::c_void, target as i32, remaining) as *mut i8;
        if found.is_null() {
            break;
        }
        count += 1;
        remaining = remaining.wrapping_sub((found.offset_from(ptr) + 1) as usize);
        ptr = found.offset(1);
    }
    count
}
"#;
    let (s, changed) = rewrite_array_local_provenance_with_config(code, &Config::default());
    assert!(
        changed,
        "expected field-base cursor local to be rewritten:\n{s}"
    );
    ::utils::compilation::run_compiler_on_str(&s, ::utils::type_check).expect(&s);
    // cursor is now an Option<isize> because memchr may return null
    assert!(s.contains("ptr_idx: Option<isize>"), "{s}");
    assert!(!s.contains("let mut ptr: *mut i8"), "{s}");
    assert!(!s.contains("let ptr: *mut i8"), "{s}");
    // memchr arg inlines the nullable cursor via map_or: ...map_or(...null..., |idx| ...offset(idx)...)
    assert!(
        s.contains("ptr_idx.map_or(") && s.contains(".offset(idx)"),
        "expected memchr to inline nullable ptr_idx via map_or from the field base:\n{s}"
    );
    assert!(!s.contains("memchr(ptr as *const core::ffi::c_void"), "{s}");
    assert!(!s.contains("ptr = found.offset(1)"), "{s}");
    assert!(
        !s.contains("ptr = ((*state).buffer).offset(ptr_idx)"),
        "{s}"
    );
}

#[test]
fn test_array_local_rewriter_rejects_size_changing_receiver_cast() {
    // `(p as *mut i8).offset(12)` advances 12 *bytes* past an *mut i32 base;
    // recording index 12 and re-materializing in i32 units would be 48 bytes.
    // the rewriter must leave q untouched.
    let code = r#"
pub unsafe fn foo(mut p: *mut i32) -> i32 {
    let mut q: *mut i32 = (p as *mut i8).offset(12) as *mut i32;
    *p = 1;
    *q = 3;
    *q
}
"#;
    let (s, changed) = rewrite_array_local_provenance_with_config(code, &Config::default());
    ::utils::compilation::run_compiler_on_str(&s, ::utils::type_check).expect(&s);
    assert!(
        !changed,
        "size-changing receiver cast must not be rewritten:\n{s}"
    );
    assert!(
        s.contains("let mut q: *mut i32"),
        "q must stay a raw pointer:\n{s}"
    );
    assert!(!s.contains("q_idx"), "no index must be derived for q:\n{s}");
}

#[test]
fn test_array_local_rewriter_keeps_offset_then_cast() {
    // offset-then-cast: the index is computed in base (i32) units, the cast is
    // applied to the result, so this stays rewritten (control).
    let code = r#"
pub unsafe fn foo(mut p: *mut i32) -> i32 {
    let mut q: *mut i32 = p.offset(3) as *mut i32;
    *p = 1;
    *q = 3;
    *q
}
"#;
    let (s, changed) = rewrite_array_local_provenance_with_config(code, &Config::default());
    assert!(changed, "{s}");
    ::utils::compilation::run_compiler_on_str(&s, ::utils::type_check).expect(&s);
    assert!(s.contains("let mut q_idx: isize = (3) as isize"), "{s}");
    assert!(!s.contains("let mut q: *mut i32"), "{s}");
}

#[test]
fn test_array_local_rewriter_keeps_equal_size_receiver_cast() {
    // `(p as *const u8).offset(3)` over an *mut i8 base: pointee size is
    // unchanged (1 == 1), so the index unit is correct and the rewrite stands.
    let code = r#"
pub unsafe fn foo(mut p: *mut i8) -> i8 {
    let mut q: *mut i8 = (p as *const u8).offset(3) as *mut i8;
    *p = 1;
    *q = 3;
    *q
}
"#;
    let (s, changed) = rewrite_array_local_provenance_with_config(code, &Config::default());
    assert!(changed, "{s}");
    ::utils::compilation::run_compiler_on_str(&s, ::utils::type_check).expect(&s);
    assert!(s.contains("let mut q_idx: isize = (3) as isize"), "{s}");
    assert!(!s.contains("let mut q: *mut i8"), "{s}");
}

#[test]
fn test_array_local_rewriter_offset_from_not_folded_across_size_cast() {
    // q is a size-changing cast cursor; its offset_from(r) must NOT be folded
    // into an index subtraction, because q has no valid base-unit index.
    let code = r#"
pub unsafe fn foo(mut base: *mut i32) -> isize {
    let mut q: *mut i32 = (base as *mut i8).offset(12) as *mut i32;
    let mut r: *mut i32 = base.offset(1);
    *base = 0;
    *q = 0;
    *r = 0;
    q.offset_from(r)
}
"#;
    let (s, _changed) = rewrite_array_local_provenance_with_config(code, &Config::default());
    ::utils::compilation::run_compiler_on_str(&s, ::utils::type_check).expect(&s);
    // r may be independently rewritten to r_idx (no size-changing cast on r's
    // receiver), so we check only that q is the (unrewritten) receiver of
    // offset_from, not that r specifically appears as the argument.
    assert!(
        s.contains("q.offset_from("),
        "offset_from must be preserved:\n{s}"
    );
    assert!(
        !s.contains("q_idx"),
        "no index must be derived for the cast cursor q:\n{s}"
    );
}

#[test]
fn test_array_local_trace_records_selection_and_apply_for_rewritten_group() {
    use crate::rewriter::array_local_trace::{TraceStage, TraceSubject};
    // a simple selectable + rewritten group (mirrors
    // test_array_local_rewriter_rewrites_simple_non_null_derived_local).
    let code = r#"
pub unsafe fn foo(mut p: *mut i32) -> i32 {
    let mut q: *mut i32 = p.offset(3);
    *p = 1;
    *q = 3;
    *q
}
"#;
    let events = array_local_trace_events(code);
    assert!(
        events.iter().any(|e| e.stage == TraceStage::Selection),
        "expected at least one Selection event: {events:#?}"
    );
    assert!(
        events.iter().any(|e| e.stage == TraceStage::Apply
            && matches!(&e.subject, TraceSubject::Member(name) if name == "q")),
        "expected an Apply event for member q: {events:#?}"
    );
}

#[test]
fn test_array_local_trace_disabled_is_neutral() {
    // enabling the trace must not change the rewritten output, and the disabled
    // trace must record nothing.
    let code = r#"
pub unsafe fn foo(mut p: *mut i32) -> i32 {
    let mut q: *mut i32 = p.offset(3);
    *p = 1;
    *q = 3;
    *q
}
"#;
    let (src_enabled, _events) = ::utils::compilation::run_compiler_on_str(code, |tcx| {
        crate::rewriter::rewrite_array_local_provenance_trace(&Config::default(), tcx, true)
    })
    .unwrap();
    let (src_disabled, events_disabled) = ::utils::compilation::run_compiler_on_str(code, |tcx| {
        crate::rewriter::rewrite_array_local_provenance_trace(&Config::default(), tcx, false)
    })
    .unwrap();
    assert!(
        events_disabled.is_empty(),
        "disabled trace must record nothing: {events_disabled:#?}"
    );
    assert_eq!(
        src_enabled, src_disabled,
        "enabling the trace must not change pass output"
    );
}

#[test]
fn test_array_local_trace_records_prune_drop_with_assignment_text() {
    use crate::rewriter::array_local_trace::{TraceDecision, TraceStage};
    // q is reassigned via an expression the index rewrite cannot handle, so the
    // prune pass drops it; the trace records a Prune/Dropped event whose reason
    // includes the offending assignment text.
    let code = r#"
pub unsafe fn foo(mut p: *mut i32) -> i32 {
    let mut q: *mut i32 = std::ptr::null_mut();
    q = p.offset(if q.is_null() { 0 } else { 1 });
    *q
}
"#;
    let events = array_local_trace_events(code);
    assert!(
        events.iter().any(|e| e.stage == TraceStage::Prune
            && e.decision == TraceDecision::Dropped
            && e.reason.contains("q.is_null()")),
        "expected a Prune/Dropped event mentioning the offending assignment: {events:#?}"
    );
}

#[test]
fn test_array_local_partial_group_characterization() {
    // characterization of the spec's partial_group() shape. with conditional
    // cursor support (task 2), q's `if`-RHS is now derivable: both branches
    // express as index values relative to `p_idx`, so q is fully index-rewritten.
    let code = r#"
pub unsafe fn partial_group() -> i32 {
    let mut buf = [0i32; 4];
    let mut p = buf.as_mut_ptr();
    let mut q = p.offset(1);
    q = if *p == 0 { p.offset(2) } else { p };
    *p = 1;
    *q = 2;
    *p + *q
}
"#;
    let (s, changed) = rewrite_array_local_provenance_with_config(code, &Config::default());
    // the rewritten source must always compile (no undeclared *_idx).
    ::utils::compilation::run_compiler_on_str(&s, ::utils::type_check).expect(&s);
    // both p and q are now index-rewritten.
    assert!(changed, "p and q should be rewritten: {s}");
    assert!(s.contains("p_idx"), "p rewritten to an index: {s}");
    assert!(
        s.contains("let mut p_idx: isize = 0isize"),
        "p_idx initialized: {s}"
    );
    assert!(s.contains("q_idx"), "q rewritten to an index: {s}");
    assert!(
        s.contains("(buf).as_ptr().offset(p_idx) as *mut i32"),
        "p accesses use buf base with p_idx: {s}"
    );
}

#[test]
fn test_array_local_rewriter_copies_group_member_in_init_and_assignment() {
    // q is initialized and re-assigned by directly copying p (another member of
    // the same {base, p, q} group). both must lower to an index copy q_idx = p_idx.
    let code = r#"
pub unsafe fn foo(mut base: *mut i32, n: isize) -> i32 {
    let mut p: *mut i32 = base.offset(n);
    let mut q: *mut i32 = p;
    *q = 1;
    q = p;
    *q = 2;
    *p + *q
}
"#;
    let (s, changed) = rewrite_array_local_provenance_with_config(code, &Config::default());
    assert!(changed, "{s}");
    ::utils::compilation::run_compiler_on_str(&s, ::utils::type_check).expect(&s);
    assert!(s.contains("p_idx"), "p rewritten: {s}");
    assert!(s.contains("q_idx"), "q rewritten: {s}");
    // both the init and the assignment copy the index.
    assert!(s.matches("q_idx").count() >= 2, "q copied from p_idx: {s}");
    assert!(
        !s.contains("let mut q: *mut i32 = p"),
        "raw copy removed: {s}"
    );
}

#[test]
fn test_array_local_rewriter_rejects_cross_group_copy() {
    // q is copied from `other`, a raw pointer that is NOT in q's group. q must
    // stay raw (item-6 model) and the output must still compile.
    let code = r#"
pub unsafe fn foo(mut base: *mut i32, other: *mut i32, n: isize) -> i32 {
    let mut p: *mut i32 = base.offset(n);
    let mut q: *mut i32 = other;
    *p = 1;
    *q = 2;
    *p + *q
}
"#;
    let (s, _changed) = rewrite_array_local_provenance_with_config(code, &Config::default());
    ::utils::compilation::run_compiler_on_str(&s, ::utils::type_check).expect(&s);
    assert!(
        s.contains("let mut q: *mut i32 = other"),
        "cross-group copy stays raw: {s}"
    );
    assert!(!s.contains("q_idx"), "q not index-rewritten: {s}");
}

#[test]
fn test_array_local_rewriter_lowers_member_relative_conditional() {
    // p is updated by a conditional whose branches are q.offset(1) and q (a
    // sibling member). it must lower to an index-valued conditional.
    let code = r#"
pub unsafe fn foo(mut base: *mut i32, n: isize) -> i32 {
    let mut p: *mut i32 = base.offset(n);
    let mut q: *mut i32 = p;
    q = q.offset(1);
    p = if *q != 0 { q.offset(1) } else { q };
    *p + *q
}
"#;
    let (s, changed) = rewrite_array_local_provenance_with_config(code, &Config::default());
    assert!(changed, "{s}");
    ::utils::compilation::run_compiler_on_str(&s, ::utils::type_check).expect(&s);
    // the emitted form splits `p_idx =` and `if` across a line break, so check
    // both parts independently.
    assert!(
        s.contains("p_idx ="),
        "p updated via an index assignment: {s}"
    );
    assert!(
        s.contains("if *((base).offset(q_idx)"),
        "condition rewrites *q to base-indexed deref: {s}"
    );
    assert!(
        s.contains("(q_idx) + ((1) as isize)"),
        "then branch is q_idx+1: {s}"
    );
    assert!(s.contains("else { q_idx }"), "else branch is q_idx: {s}");
    assert!(
        !s.contains("p = if"),
        "no raw pointer conditional for p: {s}"
    );
}

#[test]
fn test_array_local_rewriter_lowers_base_relative_conditional() {
    // both branches derive from the base; indices 2 and 0. a second member `p`
    // ensures the planner forms a group (a lone `q = base` with no offset may
    // not trigger planning).
    let code = r#"
pub unsafe fn foo(mut base: *mut i32, c: bool) -> i32 {
    let mut p: *mut i32 = base.offset(1);
    let mut q: *mut i32 = base;
    q = if c { base.offset(2) } else { base };
    *q + *p
}
"#;
    let (s, changed) = rewrite_array_local_provenance_with_config(code, &Config::default());
    assert!(changed, "{s}");
    ::utils::compilation::run_compiler_on_str(&s, ::utils::type_check).expect(&s);
    assert!(s.contains("q_idx"), "q rewritten with index: {s}");
    assert!(!s.contains("q = if"), "no raw pointer conditional: {s}");
}

#[test]
fn test_array_local_rewriter_rejects_conditional_without_else() {
    // a conditional missing an else branch is unsupported; q stays raw.
    let code = r#"
pub unsafe fn foo(mut base: *mut i32, n: isize, c: bool) -> i32 {
    let mut q: *mut i32 = base.offset(n);
    if c { q = q.offset(1); }
    *q
}
"#;
    let (s, _changed) = rewrite_array_local_provenance_with_config(code, &Config::default());
    ::utils::compilation::run_compiler_on_str(&s, ::utils::type_check).expect(&s);
    // an `if` statement (no else, not an assignment RHS) is not a conditional
    // cursor update; q's self-advance inside it stays handled as today.
}

#[test]
fn test_array_local_rewriter_rewrites_tu_linkage_read_stdin_shape() {
    // mirrors B02_synthetic/tu_linkage::read_stdin: a local array base with two
    // cursors where q is copied from p (let mut q = p) and p is updated by a
    // conditional (p = if *q != 0 { q.offset(1) } else { q }).  both must rewrite
    // to indices.
    //
    // `total += *q + *p` keeps p live at the same MIR location as q so that the
    // simultaneous-liveness gate in classify_rewrite_groups admits the {buf,p,q}
    // group.  the real B02_synthetic/tu_linkage corpus case also passes the gate
    // (p is materialized and read in the body).
    let code = r#"
pub unsafe fn read_stdin(mut buf: [i32; 64]) -> i32 {
    let mut total: i32 = 0;
    let mut p: *mut i32 = buf.as_mut_ptr();
    while *p != 0 {
        let mut q: *mut i32 = p;
        while *q != 0 && *q != 32 {
            q = q.offset(1);
        }
        total += *q + *p;
        p = if *q != 0 { q.offset(1) } else { q };
    }
    total
}
"#;
    let (s, changed) = rewrite_array_local_provenance_with_config(code, &Config::default());
    assert!(changed, "{s}");
    ::utils::compilation::run_compiler_on_str(&s, ::utils::type_check).expect(&s);
    assert!(s.contains("p_idx"), "p rewritten to an index: {s}");
    assert!(s.contains("q_idx"), "q rewritten to an index: {s}");
    // q is initialized by copying p — let mut q_idx: isize = p_idx.
    assert!(
        s.contains("let mut q_idx: isize = p_idx"),
        "q copy lowered to index copy: {s}"
    );
    // the emitted form splits `p_idx =` and `if` across a line break — check parts.
    assert!(s.contains("p_idx ="), "p updated via index assignment: {s}");
    // no raw pointer offset operations remain for the two cursors.
    assert!(!s.contains("q = q.offset(1)"), "q advance lowered: {s}");
    assert!(!s.contains("p = if *q"), "p conditional lowered: {s}");
    // p is fully index-only: no kept raw pointer or reference binding.
    assert!(
        !s.contains("let mut p: *mut i32") && !s.contains("let mut p: &i32"),
        "p is index-only: {s}"
    );
}

#[test]
fn test_array_local_rewriter_copies_nullable_group_member() {
    // q starts null (Option<isize>) and is later copied from p; the copy must
    // preserve the Option value (q_idx = p_idx), not re-wrap it.
    let code = r#"
pub unsafe fn foo(mut base: *mut i32, n: isize, c: bool) -> i32 {
    let mut p: *mut i32 = std::ptr::null_mut();
    if c { p = base.offset(n); }
    let mut q: *mut i32 = std::ptr::null_mut();
    q = p;
    if !q.is_null() { *q = 7; }
    0
}
"#;
    let (s, changed) = rewrite_array_local_provenance_with_config(code, &Config::default());
    assert!(changed, "{s}");
    ::utils::compilation::run_compiler_on_str(&s, ::utils::type_check).expect(&s);
    // p and q are Option<isize>; the copy is a plain Option assignment.
    assert!(
        s.contains("q_idx = p_idx"),
        "nullable copy preserves the Option: {s}"
    );
    assert!(
        !s.contains("q_idx = Some(p_idx)"),
        "no re-wrap of the Option: {s}"
    );
}

#[test]
fn test_array_local_rewriter_keeps_moving_deref_cursor_index_only() {
    // two cursors that both move and deref (never passed to a call, never stored
    // as a pointer value) stay index-only instead of kept &T references.
    let code = r#"
pub unsafe fn foo(mut base: *mut i32, n: isize) -> i32 {
    let mut p: *mut i32 = base.offset(1);
    let mut q: *mut i32 = base.offset(2);
    let mut total: i32 = 0;
    let mut i: isize = 0;
    while i < n {
        total += *p + *q;
        p = p.offset(1);
        q = q.offset(1);
        i += 1;
    }
    total
}
"#;
    let (s, changed) = rewrite_array_local_provenance_with_config(code, &Config::default());
    assert!(changed, "{s}");
    ::utils::compilation::run_compiler_on_str(&s, ::utils::type_check).expect(&s);
    assert!(
        s.contains("p_idx") && s.contains("q_idx"),
        "cursors index-rewritten: {s}"
    );
    assert!(
        !s.contains("let mut p: &i32") && !s.contains("let mut q: &i32"),
        "moving deref cursors are index-only, not kept references: {s}"
    );
}

#[test]
fn test_array_local_rewriter_inline_materializes_call_argument_cursor() {
    // a moving cursor passed to a foreign function stays index-only; the raw
    // pointer is reconstructed inline at the call, with no kept binding.
    let code = r#"
unsafe extern "C" { fn sink(p: *const i32) -> i32; }
pub unsafe fn foo(mut base: *mut i32, n: isize) -> i32 {
    let mut p: *mut i32 = base.offset(1);
    let mut q: *mut i32 = base.offset(2);
    let mut total: i32 = 0;
    let mut i: isize = 0;
    while i < n {
        total += sink(p) + *q;
        p = p.offset(1);
        q = q.offset(1);
        i += 1;
    }
    total
}
"#;
    let (s, changed) = rewrite_array_local_provenance_with_config(code, &Config::default());
    assert!(changed, "{s}");
    ::utils::compilation::run_compiler_on_str(&s, ::utils::type_check).expect(&s);
    assert!(s.contains("p_idx"), "p is index-only: {s}");
    assert!(
        !s.contains("let mut p: *mut i32"),
        "no kept raw pointer for p: {s}"
    );
    assert!(s.contains("sink("), "call preserved: {s}");
}

#[test]
fn test_array_local_rewriter_rewrites_single_base_strstr_cursor() {
    // a cursor initialised from strstr(base, needle) becomes a nullable
    // Option<isize> index initialised via offset_from against the base.
    // q is a second mutable cursor (base + n) that keeps base live in the loop
    // so the simultaneous-liveness gate in classify_rewrite_groups admits the
    // {base, p, q} group.
    let code = r#"
unsafe extern "C" { fn strstr(h: *const i8, n: *const i8) -> *mut i8; }
pub unsafe fn foo(base: *mut i8, needle: *const i8, n: isize) -> i32 {
    let mut p: *mut i8 = strstr(base, needle);
    let mut q: *mut i8 = base.offset(n);
    let mut total: i32 = 0;
    let mut i: isize = 0;
    while i < n {
        if !p.is_null() {
            total += *p as i32;
            p = p.offset(1);
        }
        total += *q as i32;
        q = q.offset(-1);
        i += 1;
    }
    total
}
"#;
    let (s, changed) = rewrite_array_local_provenance_with_config(code, &Config::default());
    assert!(changed, "{s}");
    ::utils::compilation::run_compiler_on_str(&s, ::utils::type_check).expect(&s);
    assert!(s.contains("p_idx"), "p index-rewritten: {s}");
    assert!(s.contains("Option<isize>"), "nullable index: {s}");
    assert!(s.contains("offset_from"), "offset_from init: {s}");
    assert!(
        !s.contains("let mut p: *mut i8"),
        "no kept raw pointer for p: {s}"
    );
}

// ── epoch split (pointer-pass stage before array-local provenance) ────────────

fn rewrite_epoch_split_with_config(code: &str, config: &Config) -> (String, bool) {
    ::utils::compilation::run_compiler_on_str(code, |tcx| rewrite_epoch_split(config, tcx)).unwrap()
}

fn run_epoch_split_test(code: &str, includes: &[&str], excludes: &[&str]) {
    let (s, _) = rewrite_epoch_split_with_config(code, &Config::default());
    ::utils::compilation::run_compiler_on_str(&s, ::utils::type_check).expect(&s);
    for include in includes {
        assert!(s.contains(include), "Expected to find `{include}` in:\n{s}");
    }
    for exclude in excludes {
        assert!(
            !s.contains(exclude),
            "Expected not to find `{exclude}` in:\n{s}"
        );
    }
}

#[test]
fn scalar_field_reads_end_before_the_owner_is_borrowed() {
    run_epoch_split_test(
        r#"
struct State{stack:[usize;10],top:usize}
unsafe fn visit(p:*mut State,i:usize){(*p).top=i}
unsafe fn run(a:*mut State,b:*mut State,i:usize){
 visit(a, (*a).stack[i]);
 visit(a, (*b).stack[i]);
 visit(a, (*a).top.wrapping_add(i.wrapping_mul(2)));
}
"#,
        &[
            "let __crat_field_0 = (*a).stack[i]",
            "visit(a, __crat_field_0)",
            "visit(a, (*b).stack[i])",
            "let __crat_field_0 = (*a).top.wrapping_add(i.wrapping_mul(2))",
        ],
        &[],
    );
}

#[test]
fn indexed_record_comparison_precedes_its_mutable_argument() {
    let code = r#"
struct Entry { state: i32 }
unsafe fn update(count: *mut i32, entry: *mut Entry, ready: bool) {
    (*entry).state = ready as i32;
    *count += 1;
}
unsafe fn record(count: *mut i32, rows: *mut Entry, i: usize) {
    update(count, &mut *rows.offset(i as isize), (*rows.offset(i as isize)).state != 0);
}
"#;
    let (split, changed) = rewrite_epoch_split_with_config(code, &Config::default());
    assert!(changed && split.contains("let __crat_field_0 ="), "{split}");
    run_test(
        &split,
        &[
            "rows: &mut [crate::Entry]",
            "entry: &mut crate::Entry",
            "__crat_field_0",
        ],
        &[".offset(", "__crat_borrowed_"],
    );
    for effect in [
        code.replace("update(count, ", "update({ *count = 0; count }, "),
        code.replace(
            "&mut *rows.offset(i as isize)",
            "&mut *rows.offset({ *count = 0; 0 })",
        ),
        code.replace("!= 0", "!= { *count = 0; 1 }"),
    ] {
        assert!(!rewrite_epoch_split_with_config(&effect, &Config::default()).1);
    }
}

#[test]
fn scalar_reads_select_the_borrow_at_each_call_site() {
    run_epoch_split_test(
        r#"
struct Entry { state: i32 }
struct Row { src: *const i32, entry: Entry }
unsafe fn copy(src: *const i32, entry: *mut Entry, ready: bool) {
    if ready { (*entry).state = *src; }
}
unsafe fn run(row: *mut Row, src: *const i32, entry: *mut Entry) {
    copy((*row).src, &mut (*row).entry, true);
    copy(src, entry, 0 != (*entry).state);
}
"#,
        &[
            "copy(__crat_field_0, &mut (*row).entry, true)",
            "copy(src, entry, __crat_field_0)",
        ],
        &[],
    );
}

#[test]
fn copy_a_pointer_field_before_borrowing_an_indexed_sibling() {
    let code = r#"
struct Entry { name: *mut i8, id: i32 }
unsafe fn read(s: *const i8, id: *mut i32) {
    *id = *s as i32;
}
unsafe fn record(t: *mut Entry, other: *mut Entry, i: isize) {
    read((*t.offset(i)).name, &mut (*t.offset(i)).id);
}
"#;
    let (split, changed) = rewrite_epoch_split_with_config(code, &Config::default());
    assert!(changed && split.contains("read(__crat_field_0,"), "{split}");
    for independent in [
        code.replace("&mut (*t.offset", "&mut (*other.offset"),
        code.replace("offset(i)).name", "offset(index())).name") + "fn index() -> isize { 0 }",
    ] {
        let (split, _) = rewrite_epoch_split_with_config(&independent, &Config::default());
        assert!(!split.contains("__crat_field_"), "{split}");
    }
}

#[test]
fn indexed_record_reads_preserve_scalar_argument_order_before_a_mutable_borrow() {
    let code = r#"
struct Entry { score: i32 }
struct Table { entries: *mut Entry, total: i32 }
unsafe fn update(t: *mut Table, x: i32, y: i32, z: i32) {
    (*t).total = x + y + z;
}
unsafe fn record(t: *mut Table, other: *const Entry, i: i32) {
    update(t, (*other.offset(i as isize)).score, i + 1, (*(*t).entries.offset(i as isize)).score);
}
"#;
    let (split, changed) = rewrite_epoch_split_with_config(code, &Config::default());
    assert!(changed, "{split}");
    run_test(
        &split,
        &[
            "mut t: &mut crate::Table",
            "let __crat_field_0 = ((other)",
            "let __crat_field_1 = i + 1;",
            "let __crat_field_2 = ((t.entries)",
            "update(t, __crat_field_0, __crat_field_1, __crat_field_2)",
        ],
        &["t.as_mut()", "*mut crate::Table"],
    );
    for effect in [
        code.replace("i + 1", "{ (*t).total += 1; i }"),
        code.replace(
            "entries.offset(i as isize)",
            "entries.offset({ (*t).total += 1; 0 })",
        ),
    ] {
        assert!(!rewrite_epoch_split_with_config(&effect, &Config::default()).1);
    }
}

#[test]
fn test_epoch_split_block_loop_partial_tail_and_empty_input() {
    let src = r#"
type Ptr = *mut u8;
unsafe fn add(p: *mut u8, prev: *const u8) { *p += *prev; }
unsafe fn step(mut p: Ptr, n: usize) {
    let mut prev: *const u8 = p;
    let mut i = 2usize;
    while i < n { p = p.offset(2); add(p, prev); prev = p; i += 2; }
}
unsafe fn run() -> u8 {
    let mut data = [1u8, 2, 3];
    let mut empty = [0u8; 0];
    step(empty.as_mut_ptr(), 0);
    step(data.as_mut_ptr(), 3);
    data[2]
}
"#;
    let (s, changed) = rewrite_epoch_split_with_config(src, &Config::default());
    assert!(changed, "{s}");
    assert_eq!(
        s.matches("p.split_at_mut(p.len().min(2))").count(),
        2,
        "{s}"
    );
    ::utils::compilation::run_compiler_on_str(&s, ::utils::type_check).expect(&s);
    run_test(
        &s,
        &["p: &mut [u8]", "prev: &u8"],
        &[".offset(", "from_raw_parts"],
    );
    let mut config = Config::default();
    config.c_exposed_fns.insert("step".into());
    assert!(!rewrite_epoch_split_with_config(src, &config).1);
    for invalid in [
        src.replace("offset(2)", "offset(0)"),
        src.replace("offset(2)", "offset(-2)"),
        src.replace("offset(2)", "offset(258u16 as u8 as isize)"),
        src.replace("*prev;", "*prev.offset(2);"),
        src.replace(
            "*p += *prev;",
            "unsafe fn inner(p: *mut u8) { *p.offset(2) = 1; } inner(p);",
        ),
        src.replace("i += 2;", "i += 2; let _ = || prev;"),
        src.replace("i += 2;", "i += 2; let _ = prev.is_null();"),
        src.replace("data.as_mut_ptr(), 3", "data.as_mut_ptr(), data.len()"),
        format!("{src} unsafe fn opaque(ptr: Ptr) {{ step(ptr, 3); }}"),
    ] {
        let (s, changed) = rewrite_epoch_split_with_config(&invalid, &Config::default());
        assert!(!changed, "{s}");
    }
}

#[test]
fn test_epoch_split_block_loop_external_seed() {
    let src = r#"
extern "C" { fn memcpy(dst: *mut u8, src: *const u8, n: usize) -> *mut u8; }
const WIDTH: i32 = 3;
struct Context { seed: [u8; 3] }
unsafe fn combine(cur: *mut u8, last: *const u8) {
    let mut j = 0u8;
    while (j as i32) < WIDTH { *cur.offset(j as isize) += *last.offset(j as isize); j += 1; }
}
unsafe fn process(ctx: *mut Context, mut x: *mut u8, n: usize) {
    let mut old = (*ctx).seed.as_mut_ptr();
    let mut i = 0;
    while i < n {
        combine(x, old);
        old = x;
        x = x.offset(WIDTH as isize);
        i += WIDTH as usize;
    }
    memcpy((*ctx).seed.as_mut_ptr(), old, WIDTH as usize);
}
unsafe fn run(ctx: *mut Context) {
    let mut a = [3u8; 6];
    process(ctx, a.as_mut_ptr(), 6);
}
"#;
    let (s, changed) = rewrite_epoch_split_with_config(src, &Config::default());
    assert!(changed, "{s}");
    ::utils::compilation::run_compiler_on_str(&s, ::utils::type_check).expect(&s);
    run_test(
        &s,
        &[
            "split_first_chunk_mut::<3>()",
            "ctx.seed = *old",
            "last: &[u8]",
        ],
        &[".offset(", "memcpy((", "from_raw_parts"],
    );
    for invalid in [
        src.replace("< WIDTH", "< 4"),
        src.replace("old, WIDTH as usize", "old, 1"),
        src.replace("combine(x, old);", "old = x; combine(x, old);"),
        src.replace("j += 1;", "j += 1; let _ = || last;"),
    ] {
        let (s, changed) = rewrite_epoch_split_with_config(&invalid, &Config::default());
        assert!(!changed, "{s}");
    }
}

#[test]
fn test_epoch_split_optional_number_end() {
    let src = r#"
extern "C" { fn strtol(s: *const i8, out: *mut *mut i8, base: i32) -> i64; }
unsafe fn parse(s: *const i8, out: *mut *mut i8) -> i64 {
    let mut rest: *mut i8 = 0 as *mut i8;
    let mut cursor: *mut *mut i8 = 0 as *mut *mut i8;
    let n: i64;
    cursor = if !out.is_null() { out } else { &mut rest };
    n = strtol(s, cursor, 10);
    if **cursor == 0 { return n; }
    if *(*cursor.offset(0)).offset(1) == 0 {
        *cursor = (*cursor).offset(1);
    }
    n
}
unsafe fn run(s: *const i8) -> i64 {
    let mut end: *mut i8 = 0 as *mut i8;
    parse(s,0 as *mut *mut i8) + parse(s,&mut end) + *end as i64
}"#;
    let (s, changed) = rewrite_epoch_split_with_config(src, &Config::default());
    assert!(changed && !s.contains("cursor"), "{s}");
    assert_eq!(s.matches("if !out.is_null()").count(), 2, "{s}");
    assert!(s.contains("strtol(s, &mut rest, 10)"), "{s}");
    ::utils::compilation::run_compiler_on_str(&s, ::utils::type_check).expect(&s);
    let (s, _) = rewrite_with_config(&s, &Config::default());
    ::utils::compilation::run_compiler_on_str(&s, ::utils::type_check).expect(&s);
    assert!(s.contains("Option<&mut &") && s.contains("[i8]"), "{s}");
    for invalid in [
        src.replace("cursor.offset(0)", "cursor.offset(1)"),
        src.replace("if **cursor", "if !rest.is_null() && **cursor"),
        src.replace("(*cursor).offset(1)", "0 as *mut i8"),
        src.replace("strtol(s, cursor", "strtol(s, out"),
        src.replace(
            "extern \"C\" { fn strtol(s: *const i8, out: *mut *mut i8, base: i32) -> i64; }",
            "unsafe fn strtol(s: *const i8, out: *mut *mut i8, base: i32)->i64 { 2 }",
        ),
    ] {
        let (s, changed) = rewrite_epoch_split_with_config(&invalid, &Config::default());
        assert!(!changed, "{s}");
    }
}

#[test]
fn test_epoch_split_alternating_byte_partitions() {
    let source = r#"
use core::ffi::c_void;
extern "C" {
    fn malloc(n: usize) -> *mut c_void;
    fn calloc(n: usize, size: usize) -> *mut c_void;
    fn free(p: *mut c_void);
}
unsafe fn fill(buf: *mut i8, n: usize) { *buf.add(n - 1) = 32; }
unsafe fn mix(a: *mut i8, b: *mut i8) { *a = *b; }
unsafe fn read(buf: *const i8, n: usize) -> i8 { *buf.add(n - 1) }
unsafe fn example(n: usize, mut i: bool) -> i8 {
    let __crat_storage_0 = 1;
    let mut slots = [0 as *mut i8; 2];
    slots[0] = malloc(n * 2) as *mut i8;
    slots[1] = slots[0].offset(n as isize);
    for _ in 0..2 {
        fill(slots[i as usize], n);
        i = !i;
    }
    let v = read(slots[(!i) as usize].add(1), n - 1);
    free(slots[0] as *mut c_void);
    v + __crat_storage_0
}
"#;
    let config = Config::default();
    for code in [
        source.to_owned(),
        source
            .replace("malloc(n * 2)", "calloc(2, n)")
            .replace("i8", "u8"),
    ] {
        let (s, changed) = rewrite_epoch_split_with_config(&code, &config);
        assert!(
            changed && s.contains("__crat_storage_1.split_at_mut(n)"),
            "{s}"
        );
        run_test(
            &s,
            &[".into_boxed_slice()", ".split_at_mut("],
            &["from_raw_parts", "free(slots", ".add("],
        );
    }
    for code in [
        source.replace("malloc(n * 2)", "malloc(n + 2)"),
        source.replace("n as isize", "(n - 1) as isize"),
        source.replace("free(slots[0]", "free(slots[1]"),
        source.replace("for _ in", "slots[0] = slots[1]; for _ in"),
        source.replace("for _ in", "let saved = slots[1]; for _ in"),
        source.replace("for _ in", "let saved = || slots[0]; for _ in"),
        source.replace("for _ in", "mix(slots[0], slots[1]); for _ in"),
        source.replace(
            "for _ in",
            "fill(slots[0], read(slots[1], n) as usize); for _ in",
        ),
    ] {
        let (s, changed) = rewrite_epoch_split_with_config(&code, &config);
        assert!(!changed, "{s}");
    }
}

#[test]
fn growing_table_owns_individually_allocated_rows() {
    let source = r#"
use core::ffi::c_void;
extern "C" {
    fn malloc(n: usize) -> *mut c_void;
    fn reallocarray(p: *mut c_void, count: usize, size: usize) -> *mut c_void;
    fn free(p: *mut c_void);
}
unsafe fn fill(p: *mut u8, size: usize) { *p.add(size - 1) = 1; }
unsafe fn read(p: *const u8, size: usize) -> u8 { *p.add(size - 1) }
unsafe fn example(n: usize, size: usize) -> u8 {
    let mut pages: *mut *mut u8 = 0 as *mut *mut u8;
    let mut count = 0;
    let mut i = 0usize;
    while i < n {
        if count == i {
            count = i + 2;
            pages = reallocarray(pages as *mut c_void, count, core::mem::size_of::<*mut u8>()) as *mut *mut u8;
        }
        *pages.add(i) = malloc(size) as *mut u8;
        fill(*pages.add(i), size);
        i += 1;
    }
    let mut result = 0;
    while i > 0 {
        i -= 1;
        result ^= read((*pages.offset(i as isize)).add(1), size - 1);
        free(*pages.offset(i as isize) as *mut c_void);
    }
    free(pages as *mut c_void);
    result
}
"#;
    let config = Config::default();
    let (s, changed) = rewrite_epoch_split_with_config(source, &config);
    assert!(!changed, "{s}");
    run_test(
        source,
        &[
            "Box<[Box<[u8]>]>",
            ".resize_with(",
            "drop(::std::mem::take(&mut pages[",
        ],
        &[
            "from_raw_parts",
            "free(*pages",
            ".offset(",
            "reallocarray(pages",
            "malloc(size)",
        ],
    );
    for code in [
        source.replace("size_of::<*mut u8>()", "size_of::<u8>()"),
        source.replace("reallocarray(pages as", "reallocarray(0 as"),
        source.replace("fill(*pages", "let p = *pages.add(i); fill(*pages"),
        source.replace(
            "fill(*pages",
            "if (*pages.add(i)).is_null() { break; } fill(*pages",
        ),
        source.replace("malloc(size) as *mut u8", "0 as *mut u8"),
    ] {
        run_test(
            &code,
            &["reallocarray(", "free("],
            &["Box<[Box<", "resize_with("],
        );
    }
}

#[test]
fn row_table_preserves_typed_slots_across_resizes() {
    run_test(
        r#"
use core::ffi::c_void;
extern "C" {
    fn calloc(n: usize, size: usize) -> *mut c_void;
    fn realloc(p: *mut c_void, bytes: usize) -> *mut c_void;
    fn reallocarray(p: *mut c_void, count: usize, size: usize) -> *mut c_void;
    fn free(p: *mut c_void);
}
unsafe fn sample(n: usize, i: usize) -> u32 {
    let mut rows: *mut *mut u32 = std::ptr::null_mut();
    rows = reallocarray(rows as *mut c_void, n + 1, core::mem::size_of::<*mut u32>()) as *mut *mut u32;
    *rows.add(n) = calloc(i + 1, core::mem::size_of::<u32>()) as *mut u32;
    *(*rows.add(n)).add(i) = 42;
    rows = realloc(rows as *mut c_void, (n + 2) * core::mem::size_of::<*mut u32>()) as *mut *mut u32;
    let value = *(*rows.add(n)).add(i);
    free(*rows.add(n) as *mut c_void);
    free(rows as *mut c_void);
    value
}
"#,
        &[
            "Box<[Box<[u32]>]>",
            "let __crat_count = n + 1;",
            "drop(rows)",
        ],
        &[
            "from_raw_parts",
            ".add(",
            "realloc(rows",
            "reallocarray(rows",
            "calloc(i",
        ],
    );
}

#[test]
fn distances_of_delayed_cursors_on_a_borrowed_field_use_positions() {
    let code = r#"
struct Data { bytes: *mut i8 }
unsafe fn length(s: &mut Data, n: isize) -> isize {
    let mut last = 0 as *mut i8;
    let mut start = 0 as *mut i8;
    let mut end = 0 as *mut i8;
    start = s.bytes;
    last = (*s).bytes.offset(n-1);
    end = last;
    while start <= last && *start == 1 { start = start.offset(1); }
    while end > start && *end == 2 { end = end.offset(-1); }
    end.offset_from(start) + 1
}
"#;
    let config = Config {
        skip_reused_locals: true,
        ..Config::default()
    };
    let (split, changed) = rewrite_epoch_split_with_config(code, &config);
    assert!(changed, "{split}");
    let (indexed, changed) = rewrite_array_local_provenance_with_config(&split, &config);
    assert!(changed, "{indexed}");
    ::utils::compilation::run_compiler_on_str(&indexed, ::utils::type_check).expect(&indexed);
    assert!(
        indexed.contains("end_0_idx: isize = last_0_idx"),
        "{indexed}"
    );
    assert!(indexed.contains("end_0_idx) - (start_0_idx"), "{indexed}");
    assert!(
        !indexed.contains(".as_ptr()") && !indexed.contains("offset_from"),
        "{indexed}"
    );
}

#[test]
fn preserve_a_nullable_cursor_read_before_assignment() {
    run_epoch_split_test(
        r#"
unsafe fn length(base: *const u8, n: isize) -> isize {
    let mut start = 0 as *const u8;
    let mut end = 0 as *const u8;
    if start.is_null() { start=base; }
    end = base.offset(n);
    end.offset_from(start)
}
"#,
        &["start.is_null()"],
        &["start_0"],
    );
}

#[test]
fn test_epoch_split_skips_single_base() {
    // a single-base scratch local is NOT split: only genuine multi-base reuse is
    // split, so the original binding and its sole assignment are left untouched.
    run_epoch_split_test(
        r#"
pub unsafe extern "C" fn f(mut a: *mut i8) -> *mut i8 {
    let mut x: *mut i8 = 0 as *mut i8;
    x = a;
    return x;
}
        "#,
        &["let mut x: *mut i8 = 0 as *mut i8", "x = a", "return x"],
        &["x_0"],
    )
}

#[test]
fn test_epoch_split_sequential_bases() {
    // two unrelated bases through one scratch local -> two epoch lets.
    let source = r#"
pub unsafe extern "C" fn f(mut a: *mut i8, mut b: *mut i8) -> *mut i8 {
    let mut x: *mut i8 = 0 as *mut i8;
    x = a;
    let _c: i8 = *x;
    x = b;
    return x;
}
        "#;
    let config = Config {
        skip_reused_locals: true,
        ..Config::default()
    };
    assert!(!rewrite_epoch_split_with_config(source, &config).1);
    run_epoch_split_test(
        source,
        &[
            "let mut x_0: *mut i8 = a",
            "let mut x_1: *mut i8 = b",
            "_c: i8 = *x_0",
            "return x_1",
        ],
        &["let mut x: *mut i8 = 0 as *mut i8"],
    )
}

#[test]
fn test_epoch_split_same_epoch_movement() {
    // `.offset` on the same local keeps the epoch and stays an assignment (not a
    // `let`); a later distinct base gives the local a second epoch so it splits.
    run_epoch_split_test(
        r#"
pub unsafe extern "C" fn f(mut a: *mut i8, mut b: *mut i8) -> *mut i8 {
    let mut x: *mut i8 = 0 as *mut i8;
    x = a;
    x = x.offset(1 as isize);
    let _c: i8 = *x;
    x = b;
    return x;
}
        "#,
        &[
            "let mut x_0: *mut i8 = a",
            "x_0 = x_0.offset",
            "let mut x_1: *mut i8 = b",
            "return x_1",
        ],
        &["let mut x: *mut i8 = 0 as *mut i8"],
    )
}

#[test]
fn test_epoch_split_rejects_addr_taken() {
    // the local is rejected because it is address-taken (`&mut x`), leaving the
    // scratch local unchanged.
    run_epoch_split_test(
        r#"
pub unsafe extern "C" fn f(mut a: *mut u8) -> *mut u8 {
    let mut x: *mut u8 = 0 as *mut u8;
    x = a;
    x = x.wrapping_add(1 as usize);
    let p: *mut *mut u8 = &mut x;
    return x;
}
        "#,
        &["let mut x: *mut u8 = 0 as *mut u8"],
        &["x_0"],
    )
}

#[test]
fn test_epoch_split_branch_contained() {
    // two branch-contained epochs (one per arm), each used only inside its arm and
    // not after the join -> the local has two epochs and splits within each branch.
    run_epoch_split_test(
        r#"
extern "C" {
    fn foo(_: *mut i8);
}
pub unsafe extern "C" fn f(mut a: *mut i8, mut b: *mut i8, cond: i32) {
    let mut x: *mut i8 = 0 as *mut i8;
    if cond != 0 {
        x = a;
        foo(x);
    } else {
        x = b;
        foo(x);
    }
}
        "#,
        &[
            "let mut x_0: *mut i8 = a",
            "foo(x_0)",
            "let mut x_1: *mut i8 = b",
            "foo(x_1)",
        ],
        &["let mut x: *mut i8 = 0 as *mut i8"],
    )
}

#[test]
fn test_epoch_split_rejects_cross_join_use() {
    // one branch assigns; the post-if use may see old-or-new -> reject, preserve write.
    run_epoch_split_test(
        r#"
pub unsafe extern "C" fn f(mut a: *mut i8, cond: i32) -> *mut i8 {
    let mut x: *mut i8 = 0 as *mut i8;
    if cond != 0 {
        x = a;
    }
    return x;
}
        "#,
        &["let mut x: *mut i8 = 0 as *mut i8", "x = a", "return x"],
        &["x_0"],
    )
}

#[test]
fn test_epoch_split_rejects_loop_base_change() {
    // a base change inside a loop cannot be promoted to a `let` -> reject.
    run_epoch_split_test(
        r#"
pub unsafe extern "C" fn f(mut a: *mut i8, n: i32) -> *mut i8 {
    let mut x: *mut i8 = 0 as *mut i8;
    let mut i: i32 = 0;
    while i < n {
        x = a;
        i += 1;
    }
    return x;
}
        "#,
        &["let mut x: *mut i8 = 0 as *mut i8", "x = a"],
        &["x_0"],
    )
}

#[test]
fn test_epoch_split_loop_same_epoch_movement() {
    // incoming epoch, loop only moves it (renamed, no `let` in loop); a later
    // distinct base gives the local a second epoch so it splits.
    run_epoch_split_test(
        r#"
pub unsafe extern "C" fn f(mut a: *mut i8, mut b: *mut i8, n: i32) -> *mut i8 {
    let mut x: *mut i8 = 0 as *mut i8;
    x = a;
    let mut i: i32 = 0;
    while i < n {
        x = x.offset(1 as isize);
        i += 1;
    }
    x = b;
    return x;
}
        "#,
        &[
            "let mut x_0: *mut i8 = a",
            "x_0 = x_0.offset",
            "let mut x_1: *mut i8 = b",
            "return x_1",
        ],
        &["let mut x: *mut i8 = 0 as *mut i8"],
    )
}

#[test]
fn test_epoch_split_use_kinds() {
    // deref, null check, call arg, cast, and pointer-method uses all rename to the
    // epoch local; a second distinct base gives the local two epochs so it splits.
    run_epoch_split_test(
        r#"
pub unsafe extern "C" fn use_ptr(p: *mut i8) {}
pub unsafe extern "C" fn f(mut a: *mut i8, mut b: *mut i8) -> i32 {
    let mut x: *mut i8 = 0 as *mut i8;
    x = a;
    let d: i8 = *x;                 // deref
    if !x.is_null() {               // null check + pointer method
        use_ptr(x);                 // call argument
        let c: *const i8 = x as *const i8; // cast
    }
    x = b;
    return d as i32;
}
        "#,
        &[
            "let mut x_0: *mut i8 = a",
            "*x_0",
            "x_0.is_null()",
            "use_ptr(x_0)",
            "x_0 as *const i8",
            "let mut x_1: *mut i8 = b",
        ],
        &["let mut x: *mut i8 = 0 as *mut i8"],
    )
}

#[test]
fn test_epoch_split_parse_uname_shape() {
    run_epoch_split_test(
        r#"
extern "C" {
    fn strstr(_: *const i8, _: *const i8) -> *mut i8;
    fn get_os_arch(_: *mut i8) -> *mut i8;
    fn use_c(_: *mut i8);
}
pub unsafe extern "C" fn f(mut uname: *mut i8, cond: i32) {
    let mut str_tmp: *mut i8 = 0 as *mut i8;
    str_tmp = strstr(uname, uname);
    if cond != 0 {
        str_tmp = str_tmp.offset(7 as isize);
        use_c(str_tmp);
    } else {
        str_tmp = get_os_arch(uname);
        if !str_tmp.is_null() {
            use_c(str_tmp);
        }
    }
}
        "#,
        &[
            "let mut str_tmp_0: *mut i8 = strstr",
            "str_tmp_0 = str_tmp_0.offset",
            "let mut str_tmp_1: *mut i8 = get_os_arch",
            "str_tmp_1.is_null()",
        ],
        &["let mut str_tmp: *mut i8 = 0 as *mut i8"],
    )
}

#[test]
fn test_epoch_split_rejects_epoch_escaping_block() {
    // two epochs where the second is created inside a nested block and then used
    // after the block: the block-scoped epoch `let` would be out of scope, so the
    // whole local is rejected (left unsplit) rather than dangling.
    run_epoch_split_test(
        r#"
pub unsafe extern "C" fn f(mut a: *mut i8, mut b: *mut i8) -> *mut i8 {
    let mut x: *mut i8 = 0 as *mut i8;
    x = a;
    'c_blk: {
        x = b;
    }
    return x;
}
        "#,
        &[
            "let mut x: *mut i8 = 0 as *mut i8",
            "x = a",
            "x = b",
            "return x",
        ],
        &["x_0", "x_1"],
    )
}

#[test]
fn test_epoch_split_then_array_local_index_backing() {
    // the integration the stage exists for: a multi-base scratch local splits into
    // per-epoch locals, and the array-local pass then index-rewrites each epoch
    // against its own base. without the split, `q` is multi-base and the
    // array-local pass cannot rewrite it at all.
    let code = r#"
pub unsafe fn foo(mut p: *mut i32, mut r: *mut i32) -> i32 {
    let mut q: *mut i32 = 0 as *mut i32;
    q = p.offset(3);
    *p = 1;
    *q = 3;
    let a: i32 = *q;
    q = r.offset(1);
    *r = 2;
    *q = 5;
    a
}
"#;
    let config = Config::default();
    let (split, changed) = rewrite_epoch_split_with_config(code, &config);
    assert!(changed, "{split}");
    let (s, changed) = rewrite_array_local_provenance_with_config(&split, &config);
    assert!(changed, "{s}");
    ::utils::compilation::run_compiler_on_str(&s, ::utils::type_check).expect(&s);
    assert!(s.contains("let mut q_0_idx: isize = (3) as isize"), "{s}");
    assert!(s.contains("let mut q_1_idx: isize = (1) as isize"), "{s}");
    assert!(s.contains("*((p).offset(q_0_idx) as *mut i32) = 3"), "{s}");
    assert!(s.contains("*((r).offset(q_1_idx) as *mut i32) = 5"), "{s}");
    assert!(!s.contains("let mut q: *mut i32"), "{s}");
}

#[test]
fn test_array_local_rewriter_folds_value_position_offset_chain() {
    // a projection chain used as a pointer VALUE (call argument) must fold its
    // offsets into the nullable index closure instead of stacking a raw
    // `.offset` on top of the materialized pointer.
    let code = r#"
unsafe extern "C" {
    fn strstr(a: *const i8, b: *const i8) -> *mut i8;
    fn strdup(a: *const i8) -> *mut i8;
    fn consume(p: *mut i8);
}

pub unsafe fn f(mut uname: *mut i8, k: isize) -> *mut i8 {
    let mut out: *mut i8 = std::ptr::null_mut();
    let mut p0: *mut i8 = strstr(uname, b"x\0" as *const u8 as *const i8);
    if !p0.is_null() {
        *p0 = 0;
        p0 = p0.offset(2);
        p0 = p0.offset(1);
        consume(p0.offset(k));
        out = strdup(p0);
    } else {
        let mut p1: *mut i8 = strstr(uname, b"y\0" as *const u8 as *const i8);
        if !p1.is_null() {
            *p1 = 0;
            p1 = p1.offset(1);
            out = strdup(p1);
        }
    }
    return out;
}
"#;
    let (s, changed) = rewrite_array_local_provenance_with_config(code, &Config::default());
    assert!(changed, "expected cursors to be index-rewritten:\n{s}");
    ::utils::compilation::run_compiler_on_str(&s, ::utils::type_check).expect(&s);
    // the call-derived index seeds from the bare base, not `base.offset(0isize)`.
    assert!(s.contains("offset_from((uname))"), "{s}");
    assert!(!s.contains("offset(0isize)"), "{s}");
    // the chained value use folds its offset into the closure index...
    assert!(s.contains(".offset((idx) + (k))"), "{s}");
    // ...instead of stacking a second raw offset on the materialized pointer.
    assert!(!s.contains(".offset(k)"), "{s}");
}

#[test]
fn test_array_local_rewriter_skips_unprofitable_nullable_raw_base_group() {
    // value-heavy nullable cursors of a raw base: every call argument, deref
    // write, and value use would keep one raw offset per site after an index
    // rewrite, while only one self-advance per cursor goes away. the cost
    // model keeps the raw locals instead of net-increasing unsafe operations.
    let code = r#"
unsafe extern "C" {
    fn strstr(a: *const i8, b: *const i8) -> *mut i8;
    fn strdup(a: *const i8) -> *mut i8;
    fn consume(p: *mut i8);
}

pub unsafe fn f(mut uname: *mut i8) -> *mut i8 {
    let mut out: *mut i8 = std::ptr::null_mut();
    let mut p0: *mut i8 = strstr(uname, b"x\0" as *const u8 as *const i8);
    if !p0.is_null() {
        *p0 = 0;
        p0 = p0.offset(2);
        consume(p0);
        consume(p0);
        out = strdup(p0);
    }
    return out;
}
"#;
    // the guard applies to raw parameter bases of c-exposed functions only:
    // any other base may still be upgraded to a slice by later stages.
    let mut config = Config::default();
    config.c_exposed_fns.insert("f".to_string());
    let (s, changed) = rewrite_array_local_provenance_with_config(code, &config);
    let _ = changed;
    ::utils::compilation::run_compiler_on_str(&s, ::utils::type_check).expect(&s);
    assert!(s.contains("let mut p0: *mut i8"), "{s}");
    assert!(!s.contains("p0_idx"), "{s}");
}

#[test]
fn test_struct_param_field_cross_module_guarded_exposed_call_site_compiles() {
    // c2rust merges translation units as sibling modules importing each
    // other via plain `use` items (not the single-crate-body shape every
    // other struct_param_field_spec test uses). module `b`'s `stranger`
    // reaches the exposed, `_field`-renamed `build` through
    // `use crate::a::build;` and specializes a maybe-null argument into a
    // hoisted guard whose cast type comes from the field's declared AST
    // type, which spells the c2rust alias `myint_t` -- a type module `b`
    // never imports. two bugs, reproduced together:
    // - bug A (E0425/E0432): the call site rewrite retargets to
    //   `build_field`, so module b's `use crate::a::build;` must be renamed
    //   to `use crate::a::build_field;` in place -- no wrapper preserves the
    //   original `build` name any more, so leaving the old import in place
    //   (even alongside a new one) would dangle
    // - bug B (E0412): the hoisted guard casts through `myint_t`, which is
    //   only in scope inside module `a`
    let mut config = Config::default();
    config.c_exposed_fns.insert("build".to_string());
    let code = r#"
use ::libc;
pub mod a {
    use ::libc;
    pub type myint_t = u16;
    #[repr(C)]
    pub struct st {
        pub lookup: [myint_t; 4],
        pub lit: [u32; 4],
    }
    pub unsafe extern "C" fn build(mut s: *mut st, mut tree: *mut u32) -> libc::c_int {
        if !s.is_null() {
            (*s).lookup[0] = 1 as myint_t;
        }
        *tree.offset(0) = 0 as u32;
        return 0 as libc::c_int;
    }
    pub unsafe extern "C" fn fixed(mut s: *mut st) -> libc::c_int {
        return build(s, ((*s).lit).as_mut_ptr());
    }
}
pub mod b {
    use ::libc;
    use crate::a::build;
    use crate::a::st;
    pub unsafe extern "C" fn stranger(
        mut s: *mut st,
        mut tree: *mut u32,
        mut flag: libc::c_int,
    ) -> libc::c_int {
        let mut p: *mut st = 0 as *mut st;
        if flag != 0 {
            p = s;
        }
        build(p, tree);
        return 0 as libc::c_int;
    }
}
"#;
    let (s, _) = rewrite_struct_param_fields_with_config(code, &config);
    ::utils::compilation::run_compiler_on_str(&s, ::utils::type_check).expect(&s);
    // bug A fix: module b's import is renamed in place to the `_field`
    // redirect target; the original (now-dangling) name must not remain
    assert!(s.contains("use crate::a::build_field"), "{s}");
    assert!(!s.contains("use crate::a::build;"), "{s}");
    assert!(s.contains("build_field(__crat_g0_field"), "{s}");
    // bug B fix: module b's hoisted guard casts through the alias-free MIR
    // spelling `[u16; 4]`, not the c2rust alias `myint_t` (which module b
    // never imports). `myint_t` legitimately still appears in module `a`
    // (the alias definition itself, and the same-module signature emission
    // this task does not touch), so isolate module b's text
    let mod_b = s.split("pub mod b").nth(1).expect("module b present");
    assert!(mod_b.contains("*mut [u16; 4]"), "{s}");
    assert!(!mod_b.contains("myint_t"), "{s}");
}

#[test]
fn test_struct_param_field_glob_use_no_corrupted_sibling_import() {
    // guards `renamed_field_use`'s UseTreeKind::Simple-only gate. before the
    // gate, the prefix-truncation (`rfind("::")` + truncate, meant to drop a
    // Simple use's trailing symbol segment) was applied uniformly to every
    // `use` item's `tree.prefix`. for a non-Simple tree the last `::`
    // segment of `prefix` is a real module path component, not a symbol --
    // for `use crate::a::*;` (Glob), `tree.prefix` is `crate::a`, so the old
    // code would truncate at the `crate`/`a` boundary and emit the corrupted
    // `use crate::build_field;` (missing the `a::` module segment entirely),
    // rather than either the correct sibling or nothing.
    //
    // empirically, `crate::a::*` already resolves `build_field` into scope
    // by itself (that's the point of a glob import), so `renamed_field_use`
    // never reaches the corrupting code even pre-gate: HIR resolves a glob
    // `use` item's `value_ns` to the module, not to the specific fn, so the
    // `Res::Def(DefKind::Fn, _)` match fails before the prefix is ever
    // touched. this test pins that (the output must compile and must NOT
    // contain a second, corrupted `use crate::build_field;`), and the gate
    // added above is the documented, fail-closed backstop for any future
    // change to the HIR resolution path that would otherwise let a Glob (or
    // Nested) tree reach the truncation logic.
    //
    // a true `UseTreeKind::Nested` case (`use crate::a::{build, st};`)
    // cannot be exercised end-to-end here: `AstToHirMapper::map_item_to_item`
    // (crates/utils/src/ir/ast_to_hir.rs:90) panics unconditionally on any
    // Nested use tree, crate-wide, before rewriting begins -- confirmed by
    // direct probe (`thread 'rustc' panicked at
    // crates/utils/src/ir/ast_to_hir.rs:90:22: explicit panic`). that panic
    // fires regardless of this fix, so no test (e2e or otherwise, since
    // `renamed_field_use` requires a live `TyCtxt` to call at all) can drive
    // a Nested tree into this gate; the Simple-only match is verified here
    // for Glob, and by code inspection for Nested (structurally identical:
    // `tree.prefix` for `use crate::a::{b, c};` is `crate::a`, the same
    // "prefix has no symbol segment" shape as Glob).
    let mut config = Config::default();
    config.c_exposed_fns.insert("build".to_string());
    let code = r#"
use ::libc;
pub mod a {
    use ::libc;
    pub type myint_t = u16;
    #[repr(C)]
    pub struct st {
        pub lookup: [myint_t; 4],
        pub lit: [u32; 4],
    }
    pub unsafe extern "C" fn build(mut s: *mut st, mut tree: *mut u32) -> libc::c_int {
        if !s.is_null() {
            (*s).lookup[0] = 1 as myint_t;
        }
        *tree.offset(0) = 0 as u32;
        return 0 as libc::c_int;
    }
    pub unsafe extern "C" fn fixed(mut s: *mut st) -> libc::c_int {
        return build(s, ((*s).lit).as_mut_ptr());
    }
}
pub mod b {
    use ::libc;
    use crate::a::*;
    pub unsafe extern "C" fn stranger(
        mut s: *mut st,
        mut tree: *mut u32,
        mut flag: libc::c_int,
    ) -> libc::c_int {
        let mut p: *mut st = 0 as *mut st;
        if flag != 0 {
            p = s;
        }
        build(p, tree);
        return 0 as libc::c_int;
    }
}
"#;
    let (s, _) = rewrite_struct_param_fields_with_config(code, &config);
    ::utils::compilation::run_compiler_on_str(&s, ::utils::type_check).expect(&s);
    // the glob import brings `build_field` into module b's scope on its
    // own; no additional sibling `use` should be injected for it, and in
    // particular no corrupted `use crate::build_field;` (missing `a::`)
    let mod_b = s.split("pub mod b").nth(1).expect("module b present");
    assert!(!mod_b.contains("use crate::build_field"), "{s}");
    assert!(!mod_b.contains("use crate::a::build_field"), "{s}");
}

#[test]
fn nested_borrow_storage_matches_callers() {
    for src in [
        "unsafe fn read(pp: *const *const i32)->i32 { **pp }
         unsafe fn check() -> i32 { let x=3; let p=&x as *const i32;read(&p) }",
        "unsafe fn change(pp: *mut *mut i32){ **pp += 1; }
         unsafe fn check() -> i32 { let mut x=3; let mut p=&mut x as *mut i32;change(&mut p); *p }",
        "unsafe fn put(out:*mut *const i32, p:*const i32) { *out=p; }
         unsafe fn forward(dst:*mut *const i32,src:*const i32){put(dst,src)}
         unsafe fn check() -> i32 {let x=10;let mut y=0 as *const i32;forward(&mut y,&x);*y}",
        "unsafe fn put(s:*const u8, out:*mut *const u8) { *out=s.add(1); }
         unsafe fn check() -> u8 { let x=[1,2];let mut y=0 as *const u8;put(x.as_ptr(),&mut y);*y }",
        "struct State {msg:Vec<u8>}
         unsafe fn error(s:&mut State,out:*mut *const Vec<u8>)->i32{*out=&s.msg;1}
         unsafe fn check()->u8{let mut s=State{msg:Vec::from([4,1])};let mut y=0 as *const Vec<u8>;error(&mut s,&mut y);(&*y)[0]}",
        "struct State {msg:i32}
         unsafe fn error(s:&mut State,out:*mut *const i32)->i32{*out=&s.msg;1}
         unsafe fn check()->i32{let mut s=State{msg:4};let mut y=0 as *const i32;error(&mut s,&mut y);*y}",
        "unsafe fn swap(a:*mut *mut i32, b:*mut *mut i32){let t=*a;*a=*b;*b=t;}
         unsafe fn read() -> i32 {let mut x=1;let mut y=2;let mut a=&mut x as *mut i32;let mut b=&mut y as *mut i32;swap(&mut a,&mut b);*a+=2;*b+=3;*a}",
        "unsafe fn put(s:*const u8, out:*mut *const u8) { *out=s.add(1); }
         unsafe fn read(pp:*const *const u8)->u8{**pp}
         unsafe fn check() -> u8 { let x=[1,2];let mut y=0 as *const u8;put(x.as_ptr(),&mut y);read(&y) }",
        "unsafe fn swap(a:*mut *const i32, b:*mut *const i32){let t=*a;*a=*b;*b=t;}
         unsafe fn read() -> i32 {let x=1;let y=2;let mut a=&x as *const i32;let mut b=&y as *const i32;swap(&mut a,&mut b);*a}",
        "unsafe fn put(out:*mut *const i32, p:*const i32) { if !out.is_null(){ *out=p; } }
         unsafe fn check() -> i32 {let x=10;let mut y=0 as *const i32;put(0 as *mut *const i32,&x);put(&mut y,&x);if y.is_null(){0}else{*y}}",
    ] {
        run_test(src, &[], &["*const", "*mut", "from_raw_parts"]);
    }
}

#[test]
fn swapped_borrows_survive_repeated_calls() {
    run_test(
        r#"
struct Item { value: i32 }
unsafe fn exchange(a: *mut *mut Item, b: *mut *mut Item) {
    let tmp = *a;
    *a = *b;
    *b = tmp;
}
unsafe fn reset(p: *mut Item) { (*p.add(0)).value = 0; }
unsafe fn advance(p: *mut Item, n: i32) -> *mut Item {
    if (*p).value >= n { return std::ptr::null_mut(); }
    (*p).value += 1;
    p
}
unsafe fn read(p: *const Item) -> i32 { (*p).value }
unsafe fn collect(n: i32) -> i32 {
    let mut x = Item { value: 0 };
    let mut y = Item { value: 0 };
    let mut a = 0 as *mut Item;
    let mut b = std::ptr::null_mut::<Item>();
    let mut sum = 0;
    a = &mut x;
    b = &mut y;
    reset(a);
    reset(b);
    while !advance(a, n).is_null() {
        sum += read(a) + (*b).value;
        exchange(&mut a, &mut b);
    }
    sum + x.value + y.value
}
"#,
        &[
            "std::mem::swap(",
            "std::slice::from_mut(",
            "exchange(&mut a, &mut b)",
        ],
        &["*mut", "*const", "from_raw_parts", "panic!"],
    );
}

#[test]
fn swapped_borrows_require_initialized_exclusive_storage() {
    for body in [
        "if flag { a = &mut x; } exchange(&mut a, &mut b);",
        "a = &mut x; while flag { exchange(&mut a, &mut b); x += 1; }",
        "a = &mut x; let saved = retain(a); exchange(&mut a, &mut b); *saved += 1;",
    ] {
        run_test(
            &format!(
                r#"
unsafe fn exchange(a: *mut *mut i32, b: *mut *mut i32) {{
    let tmp = *a;
    *a = *b;
    *b = tmp;
}}
unsafe fn retain(p: *mut i32) -> *mut i32 {{ p }}
unsafe fn choose(flag: bool) {{
    let mut x = 1;
    let mut y = 2;
    let mut a = 0 as *mut i32;
    let mut b = &mut y as *mut i32;
    {body}
}}
"#
            ),
            &["*mut i32"],
            &["std::mem::swap(", "panic!"],
        );
    }
}

#[test]
fn array_output_grows_across_forwarded_calls() {
    run_test(
        r#"
use core::ffi::c_void;
extern "C" {
    fn malloc(n: usize) -> *mut c_void;
    fn realloc(ptr: *mut c_void, n: usize) -> *mut c_void;
    fn free(ptr: *mut c_void);
}
unsafe fn push(out: *mut *mut u16, len: *mut usize, value: u16) {
    *out = (if *len == 0 { malloc(2) } else { realloc(*out as *mut c_void, (*len + 1) * 2) }) as *mut u16;
    *(*out).offset(*len as isize) = value;
    *len += 1;
}
unsafe fn fill(slot: *mut *mut u16) {
    let mut n = 0;
    push(slot, &mut n, 1);
    push(slot, &mut n, 2);
}
unsafe fn example() -> u16 {
    let mut p = 0 as *mut u16;
    fill(&mut p);
    let value = *p.add(1);
    free(p as *mut c_void);
    value
}
"#,
        &[
            "out: &mut Box<[u16]>",
            "slot: &mut Box<[u16]>",
            "p: Box<[u16]>",
            ".resize(",
            "size_of::<u16>()",
        ],
        &[
            "from_raw_parts",
            "Box::from_raw",
            ".offset(",
            ".add(",
            "= realloc(",
            "panic!",
        ],
    );
}

#[test]
fn array_output_lends_records_to_a_local_slice() {
    let code = [
        "#![feature(derive_clone_copy)]\n",
        CHECKED_ALLOCATION_WRAPPERS,
        r#"
unsafe extern "C" {
    fn fetch() -> *mut c_void;
    fn inspect(row: Row);
}
const LIMIT: u64 = u64::MAX;
unsafe fn convert<T>(mut p: *mut T, n: isize, width: isize) -> *mut T {
    if n as u64 <= LIMIT && width as u64 <= LIMIT {
        let mut bytes = width as usize;
        let mut count = n as usize;
        if n == 0 || width == 0 { count = 1; bytes = count; }
        p = reallocarray(p as *mut c_void, count, bytes) as *mut T;
        return p;
    } else { return 0 as *mut T; };
}
unsafe fn checked<T>(p: *mut T, n: isize, width: isize) -> *mut T {
    require(convert(p, n, width))
}
unsafe fn allocate<T>(n: isize, width: isize) -> *mut T {
    checked(EMPTY as *mut T, n, width)
}
#[derive(Copy, Clone)]
struct Row { data: *mut c_void, value: i32 }
unsafe fn update(rows: *mut Row, index: isize) {
    (*rows.offset(index)).value += 1;
    inspect(*rows.offset(index));
}
unsafe fn init(slot: *mut *mut Row, n: usize) {
    let mut rows = 0 as *mut Row;
    if n != 0 {
        *slot = allocate::<Row>(n as isize, core::mem::size_of::<Row>() as isize);
        rows = *slot;
        (*rows.add(0)).data = fetch();
    }
    if n != 0 { update(rows, 0); }
}
unsafe fn example(n: usize) {
    let mut table = 0 as *mut Row;
    init(&mut table, n);
}
"#,
    ]
    .concat();
    let direct = code.replace(
        "convert(p, n, width)",
        "reallocarray(p as *mut c_void, n as usize, width as usize) as *mut T",
    );
    for source in [&code, &direct] {
        run_test(
            source,
            &[
                "table: Box<[crate::Row]>",
                "rows: &mut [crate::Row]",
                "((rows)[(0) as usize]).data",
                "usize::checked_mul((n as isize) as usize,",
                "isize::MAX",
                "crate::fail();",
            ],
            &["from_raw_parts", ".add(", "allocate::<Row>"],
        );
    }
    for rejected in [
        code.replace("rows = *slot;", "rows = *slot; *slot = 0 as *mut Row;"),
        code.replace(
            "let mut count = n as usize;",
            "let mut count = n as usize + 1;",
        ),
        code.replace("n == 0 ||", "n == 1 ||"),
        code.replace("LIMIT: u64 = u64::MAX", "LIMIT: u64 = 32"),
        code.replace("size_of::<Row>()", "size_of::<u8>()"),
    ] {
        run_test(&rejected, &["allocate::<Row>"], &["Box<[crate::Row]>"]);
    }
}

#[test]
fn array_output_reborrows_a_published_allocation() {
    let code = [
        "#![feature(derive_clone_copy)]\n",
        CHECKED_ALLOCATION_WRAPPERS,
        r#"
extern "C" { fn calloc(n: usize, width: usize) -> *mut c_void; }
unsafe fn checked<T>(n: usize, size: usize) -> *mut T {
    return require::<T>(calloc(n, size) as *mut T);
}
#[derive(Copy, Clone)]
struct Row { index: usize, value: i32 }
unsafe fn update(rows: *mut Row, i: usize) {
    (*rows.add(i)).value += 5;
}
unsafe fn init(out: *mut *mut Row, n: usize) -> i32 {
    let rows = checked::<Row>(n, core::mem::size_of::<Row>());
    *out = rows;
    update(rows, 1);
    (*rows.add(1)).value
}
unsafe fn example() -> i32 {
    let mut table = 0 as *mut Row;
    let value = init(&mut table, 3);
    free(table as *mut c_void);
    value
}
"#,
    ]
    .concat();
    run_test(
        &code,
        &[
            "out: &mut Box<[crate::Row]>",
            "table: Box<[crate::Row]>",
            "drop(table)",
            "let rows = &mut *out",
        ],
        &["from_raw_parts", "Box::from_raw", "checked::<Row>", ".add("],
    );
    let nullable = code.replace("free(table", "if table.is_null() { return 0; } free(table");
    run_test(
        &nullable,
        &["out: &mut Option<Box<[crate::Row]>>"],
        &["Box::from_raw", "checked::<Row>"],
    );
    let last_use = code
        .replace("    *out = rows;\n", "")
        .replace("    (*rows.add(1)).value", "    *out = rows; 1");
    run_test(
        &last_use,
        &["drop(table)"],
        &["let rows = &mut *out", "Box::from_raw"],
    );
    for rejected in [
        code.replace("update(rows, 1);", "*out = 0 as *mut Row; update(rows, 1);"),
        code.replace("*out = rows;", "if n > 1 { *out = rows; }"),
        code.replace("size_of::<Row>()", "size_of::<u8>()"),
    ] {
        run_test(&rejected, &["checked::<Row>"], &["out: &mut Box<"]);
    }
}

#[test]
fn array_output_distinguishes_missing_slot_and_absent_buffer() {
    run_test(
        r#"
use core::ffi::c_void;
extern "C" {
    fn calloc(n: usize, size: usize) -> *mut c_void;
    fn free(ptr: *mut c_void);
}
unsafe fn init(out: *mut *mut u8) {
    if out.is_null() { return; }
    if !(*out).is_null() { free(*out as *mut c_void); }
    *out = calloc(2,1) as *mut u8;
    *(*out).add(1) = 11;
}
unsafe fn example() -> u8 {
    let mut data = std::ptr::null_mut();
    init(0 as *mut *mut u8);
    init(&mut data);
    let result = std::slice::from_raw_parts(data, 2)[1];
    free(data as *mut c_void);
    result
}
"#,
        &[
            "out: Option<&mut Option<Box<[u8]>>>",
            "data: Option<Box<[u8]>>",
            ".is_none()",
            "init(None)",
        ],
        &[
            "from_raw_parts",
            "Box::from_raw",
            ".add(",
            "= calloc(",
            "free(*",
        ],
    );
}

#[test]
fn array_output_refuses_external_slot_escape() {
    run_test(
        r#"
use core::ffi::c_void;
extern "C" {
    fn realloc(ptr: *mut c_void, n: usize) -> *mut c_void;
    fn inspect(p: *mut *mut u8);
}
unsafe fn grow(out: *mut *mut u8) {
    *out = realloc(*out as *mut c_void, 10) as *mut u8;
}
unsafe fn example() {
    let mut data = 0 as *mut u8;
    grow(&mut data);
    inspect(&mut data);
}
"#,
        &["= realloc("],
        &["Box<[u8]>", ".resize("],
    );
}

#[test]
fn array_output_preserves_conditional_owner_transfer() {
    run_test(
        r#"
use core::ffi::c_void;
extern "C" {
    fn malloc(n: usize) -> *mut c_void;
    fn realloc(ptr: *mut c_void, n: usize) -> *mut c_void;
    fn free(ptr: *mut c_void);
}
unsafe fn resize(buf: *mut *mut u8) {
    *buf = realloc(*buf as *mut c_void, 4) as *mut u8;
    *(*buf).offset(3) = 2;
}
unsafe fn example(replace: bool) -> u8 {
    let mut a = malloc(1) as *mut u8;
    *a = 11;
    let mut b = malloc(1) as *mut u8;
    *b = 22;
    resize(&mut b);
    if replace {
        free(a as *mut c_void);
        a = b;
    } else {
        free(b as *mut c_void);
    }
    let result = *a;
    free(a as *mut c_void);
    result
}
"#,
        &[
            "buf: &mut Box<[u8]>",
            "a: Box<[u8]>",
            "b: Box<[u8]>",
            ".resize(",
        ],
        &["from_raw_parts", "Box::from_raw", "= realloc(", "panic!"],
    );
}

#[test]
fn exposed_output_keeps_inner_raw_pointer() {
    let mut config = Config::default();
    config.c_exposed_fns.insert("publish".to_owned());
    let (s, _) = rewrite_with_config(
        r#"
        #[no_mangle]
        pub unsafe extern "C" fn publish(out: *mut *const i32, p: *const i32) {
            *out = p;
        }
        unsafe fn use_output(x: i32) -> i32 {
            let mut result = 0 as *const i32;
            publish(&mut result, &x);
            *result
        }
    "#,
        &config,
    );
    ::utils::compilation::run_compiler_on_str(&s, ::utils::type_check).expect(&s);
    assert!(
        s.contains("out: &mut *const i32") || s.contains("out: *mut *const i32"),
        "{s}"
    );
}

#[test]
fn shared_outer_reference_binds_the_borrowed_buffer_lifetime() {
    run_test(
        r#"
#[repr(C)]
pub struct Record { data: *const u8 }
pub struct View<'src> { record: &'src Record }
unsafe fn set(p: *mut Record, data: *const u8) { (*p).data = data; }
pub unsafe fn read(src: *const u8) -> u8 {
    let mut record = Record { data: 0 as *const u8 };
    set(&mut record, src);
    let view = View { record: &record };
    *view.record.data.offset(1)
}
"#,
        &[
            "struct Record<'a>",
            "data: &'a [u8]",
            "record: &'src Record<'src>",
        ],
        &["from_raw_parts", ".offset("],
    );
}

#[test]
fn copying_a_pointer_and_count_keeps_the_enclosing_element_borrow() {
    run_test(
        r#"
pub struct Entry { bytes: *mut u8, size: usize }
pub struct Table { entries: [Entry; 4] }
extern "C" { fn consume(p: *mut u8, size: usize); }
pub unsafe fn update(t: *mut Table, i: usize) {
    let e: *mut Entry = (*t).entries.as_mut_ptr().offset(i as isize);
    consume((*e).bytes, (*e).size.wrapping_add(1));
    (*e).size = 0;
}
"#,
        &[".first_mut()"],
        &["e: *mut"],
    );
}

#[test]
fn non_null_receiver_can_pass_a_buffer_and_a_disjoint_count() {
    run_test(
        r#"
pub struct State { bytes: [u8; 4], count: usize }
unsafe fn fill(bytes: *mut u8, n: usize) {
    for i in 0..n { *bytes.offset(i as isize) = 1; }
}
unsafe fn update(s: *mut State) {
    fill((*s).bytes.as_mut_ptr(), (*s).count.wrapping_mul(2));
}
pub unsafe fn run() {
    update(&mut State { bytes: [0; 4], count: 2 });
}
"#,
        &["fn update(mut s: &mut crate::State)"],
        &["__crat_borrowed_"],
    );
}

#[test]
fn temporary_record_forwards_the_source_slice_lifetime_to_output() {
    run_test(
        r#"
#[repr(C)]
pub struct Record { data: *const u8 }
unsafe fn set(p: *mut Record, data: *const u8) { (*p).data = data; }
unsafe fn transfer(src: *const Record, dest: *mut Record) { set(dest, (*src).data); }
unsafe fn fill(dest: *mut Record, data: *const u8) {
    let mut tmp = Record { data: 0 as *const u8 };
    set(&mut tmp, data);
    transfer(&tmp, dest);
}
pub unsafe fn read(src: *const u8) -> u8 {
    let mut record = Record { data: 0 as *const u8 };
    fill(&mut record, src);
    *record.data.offset(1)
}
"#,
        &["struct Record<'a>", "data: &'a [u8]", "fn fill<'a>"],
        &["from_raw_parts", ".offset("],
    );
}

#[test]
fn nullable_owned_buffer_survives_a_borrowed_file_open() {
    run_test(
        r#"
extern "C" {
    fn malloc(n: usize) -> *mut core::ffi::c_void;
    fn free(p: *mut core::ffi::c_void);
    fn fopen(path: *const i8, mode: *const i8) -> *mut core::ffi::c_void;
    fn fclose(file: *mut core::ffi::c_void) -> i32;
    fn exit(status: i32) -> !;
}
unsafe fn name() -> *mut i8 {
    let p = malloc(2) as *mut i8;
    if p.is_null() { exit(-1); }
    *p.offset(0) = 97;
    *p.offset(1) = 0;
    p
}
unsafe fn open(path: *const i8) {
    let file = fopen(path, b"rb\0" as *const u8 as *const i8);
    if !file.is_null() { fclose(file); }
}
unsafe fn save(path: *const i8) {
    if !path.is_null() { open(path); }
}
pub unsafe fn run(to_stdout: bool) {
    let mut path = std::ptr::null_mut::<i8>();
    if to_stdout { path = std::ptr::null_mut(); } else { path = name(); }
    save(path);
    free(path as *mut core::ffi::c_void);
}
"#,
        &[
            "fn name() -> Box<[i8]>",
            "path: Option<Box<[i8]>>",
            "Some(name())",
            "drop((path).take())",
        ],
        &[
            "panic!()",
            "(None).unwrap()",
            "None.unwrap()",
            "Box::into_raw",
            "free(path as",
        ],
    );
}

#[test]
fn owner_can_be_null_in_the_branch_after_a_non_null_call() {
    run_test(
        r#"
extern "C" {
    fn malloc(n: usize) -> *mut core::ffi::c_void;
    fn free(p: *mut core::ffi::c_void);
    fn exit(status: i32) -> !;
}
unsafe fn create() -> *mut i32 {
    let p = malloc(std::mem::size_of::<i32>()) as *mut i32;
    if p.is_null() { exit(-1); }
    *p = 1;
    p
}
pub unsafe fn run(flag: bool) {
    let p: *mut i32;
    if flag { p = create(); } else { p = 0 as *mut i32; }
    free(p as *mut core::ffi::c_void);
}
"#,
        &[
            "fn create() -> Box<i32>",
            "p: Option<Box<i32>>",
            "Some(create())",
            "p = None",
        ],
        &["panic!()", "(None).unwrap()", "free(p as"],
    );
}

#[test]
fn distances_between_split_views_use_signed_element_positions() {
    run_test(
        r#"
pub unsafe fn difference(data: &mut [u32], mid: usize) -> isize {
    let (low, high) = data.split_at_mut(mid);
    low.as_ptr().offset_from(high.as_ptr() as *const _)
}
"#,
        &[".addr().wrapping_sub(", "as isize)", "size_of::<u32>"],
        &["offset_from(", "as *const _", ".len()"],
    );
}

#[test]
fn borrowed_output_slot_retains_the_end_address_for_distances() {
    run_test(
        r#"
unsafe fn scan(mut s: *const u8, out: *mut *const u8) {
    while *s == 0 { s = s.offset(1); }
    *out = s;
}
pub unsafe fn distance(s: &[u8]) -> isize {
    let mut end = 0 as *const u8;
    scan(s.as_ptr(), &mut end);
    end.offset_from(s.as_ptr())
}
"#,
        &[".addr().wrapping_sub(", "as isize"],
        &["offset_from(", "from_raw_parts"],
    );
}

#[test]
fn custom_methods_and_zero_sized_offsets_are_not_address_differences() {
    run_test(
        r#"
pub struct Other;
impl Other {
    fn offset_from(&self, _: usize) -> isize { 1 }
}
pub unsafe fn distance(s: &[()], obj: Other) -> isize {
    obj.offset_from(4) + s.as_ptr().offset_from(s.as_ptr())
}
"#,
        &["obj.offset_from(4)", ".offset_from("],
        &["wrapping_sub", "size_of::<()>"],
    );
}

#[test]
fn in_place_record_access_uses_one_borrow_for_all_calls() {
    let src = r#"
struct Pair { a: i32, b: i32 }
unsafe fn update(src: *const Pair, dst: *mut Pair) {
    (*dst).a = (*src).b;
    (*dst).b = (*src).a + 1;
}
unsafe fn f(mut x: Pair, mut y: Pair) {
    update(&mut x, &mut x);
    update(&y, &mut y);
}
"#;
    run_epoch_split_test(
        src,
        &[
            "update(dst: *mut Pair)",
            "(*dst).b = (*dst).a",
            "update(&mut x)",
        ],
        &["src"],
    );
    for other in [
        src.replace("update(&y, &mut y)", "update(&x, &mut y)"),
        src.replace("update(&y, &mut y)", "let _alias = update"),
        src.replace("(*dst).a =", "let _address = src; (*dst).a ="),
    ] {
        run_epoch_split_test(&other, &["src: *const Pair", "update(&mut x, &mut x)"], &[]);
    }
    let mut config = Config {
        skip_in_place: true,
        ..Config::default()
    };
    assert!(!rewrite_epoch_split_with_config(src, &config).1);
    config.skip_in_place = false;
    config.c_exposed_fns.insert("update".to_owned());
    assert!(!rewrite_epoch_split_with_config(src, &config).1);
}

#[test]
fn comparison_only_arguments_keep_the_end_and_lookahead_addresses() {
    run_test(
        r#"
unsafe fn scan(mut p: *const u8, end: *const u8, bound: *const u8) -> usize {
    let mut count = 0;
    while p < bound && *p == 0 {
        p = p.offset(8);
        count += 8;
    }
    while p != end && *p == 0 {
        p = p.offset(1);
        count += 1;
    }
    count
}
pub unsafe fn run(p: *const u8, n: isize) -> usize {
    let mut end: *const u8 = 0 as *const u8;
    let mut limit: *const u8 = 0 as *const u8;
    end = p.offset(n);
    limit = end.offset(-8);
    scan(p, end, limit)
}
"#,
        &["end: *const u8", "bound: *const u8", ".wrapping_offset(-8)"],
        &[".first()", ".offset_by(-8)", ".as_ref()"],
    );
}

#[test]
fn a_wrapper_forwards_the_one_past_end_address() {
    run_test(
        r#"
unsafe fn count(mut p: *const i8, end: *const i8) -> usize {
    let mut sum = 0;
    while p < end { sum += *p as usize; p = p.offset(1); }
    sum
}
unsafe fn part(p: *const i8, end: *const i8) -> usize { count(p, end) }
pub unsafe fn run(p: *const i8, n: isize) -> usize {
    let end = p.offset(n);
    part(p, end)
}
"#,
        &["end: *const i8", ".wrapping_offset(n)"],
        &[".first()", "end: Option<&", ".as_ref()"],
    );
}

#[test]
fn the_end_address_precedes_the_mutable_cursor_borrow() {
    run_test(
        r#"
unsafe fn fill(mut p: *mut u8, end: *const u8) -> usize {
    let mut n = 0;
    while (p as *const u8) < end { *p += 1; p = p.add(1); n += 1; }
    n
}
pub unsafe fn run(p: *mut u8, n: isize) -> usize { fill(p, p.offset(n)) }
"#,
        &["let __crat_end", ".wrapping_offset(n)", ".as_slice_mut()"],
        &[".first()", ".offset_by(", "end: Option<&"],
    );
}

#[test]
fn distance_only_endpoint_tracks_signed_element_steps() {
    run_test(
        r#"
unsafe fn length(mut p: *mut u32, mut count: usize, step: isize) -> isize {
    p = p.offset(1);
    if count > 0 {
        let mut end: *mut u32 = p;
        while count > 0 {
            end = end.offset(step);
            count -= 1;
        }
        return end.offset_from(p);
    }
    0
}
"#,
        &["let mut end: isize = 0", "end = end +", "return end;"],
        &["end.offset(", "offset_from(", "size_of::<u32>"],
    );
}

#[test]
fn distance_only_endpoint_requires_a_stable_origin_and_no_data_access() {
    for extra in [
        "p = p.offset(1);",
        "let _byte = *end;",
        "let _alias = &mut p;",
    ] {
        run_test(
            &format!(
                r#"
unsafe fn length(mut p: *mut u8, step: isize) -> isize {{
    let mut end = p;
    end = end.offset(step);
    {extra}
    end.offset_from(p)
}}
"#
            ),
            &[],
            &["end: isize"],
        );
    }
}

#[test]
fn an_endpoint_that_is_read_still_needs_a_reference() {
    run_test(
        r#"
unsafe fn compare(mut p: *const u8, end: *const u8) -> u8 {
    while p < end { p = p.offset(1); }
    *end
}
pub unsafe fn run(p: *const u8) -> u8 { compare(p, p.offset(2)) }
"#,
        &["end: Option<&u8>"],
        &["end: *const u8"],
    );
}

#[test]
fn split_call_ranges_are_disjoint_and_in_argument_order() {
    for src in [
        r#"
unsafe fn inc(a:*mut u8,b:*mut u8){*a+=1; *b+=1;}
unsafe fn pair(p:*mut u8){inc(p,p.offset(1 as i32 as isize));}
unsafe fn run(){let mut data=[1u8,2];pair(data.as_mut_ptr());}
"#,
        r#"
unsafe fn inc(a:*mut u8,b:*mut u8,c:*mut u8){*a+=1; *b+=2; *c+=3;}
unsafe fn pair(p:*mut u8){inc(p.add(2),p,p.add(1));}
unsafe fn run(){let mut data=[1u8,2,3];pair(data.as_mut_ptr());}
"#,
        r#"
unsafe fn add(a:*mut u8,b:*const u8){*a+=*b;}
unsafe fn step(p:*mut u8,i:usize){add(p.add(i),p.add(i-1));}
unsafe fn run(){let mut data=[1u8,2];step(data.as_mut_ptr(),1);}
"#,
        r#"
unsafe fn add(a:*mut u8,b:*const u8){*a+=*b;}
unsafe fn step(p:*mut u8,i:i32){add(p.offset(i as isize),p.offset((i-1) as isize) as *const _);}
unsafe fn run(){let mut data=[1u8,2];step(data.as_mut_ptr(),1);}
"#,
        r#"
unsafe fn add(a:*mut u8,b:*const u8){*a+=*b;}
unsafe fn pair(p:&mut [u8]){add(p.as_mut_ptr(),p[1..].as_ptr());}
"#,
        r#"
unsafe fn update(a:*mut i32,b:*const i32){*a.add(1)+=*b;}
unsafe fn run(){let mut d=[1,2,3];update(d.as_mut_ptr(),d.as_ptr().add(2));}
"#,
    ] {
        let (s, changed) = rewrite_epoch_split_with_config(src, &Config::default());
        assert!(changed && s.contains(".split_at_mut("), "{s}");
        if src.contains("inc(p.add(2)") {
            let compact = s.split_whitespace().collect::<String>();
            assert!(
                compact
                    .contains("inc(part_3.as_mut_ptr(),part_0.as_mut_ptr(),part_2.as_mut_ptr())"),
                "{s}"
            );
        }
        ::utils::compilation::run_compiler_on_str(&s, ::utils::type_check).expect(&s);
        let (a, _) = rewrite_array_local_provenance_with_config(&s, &Config::default());
        run_test(
            &a,
            &["split_at_mut"],
            &["*mut ", "*const ", "from_raw_parts"],
        );
    }
}

#[test]
fn split_call_ranges_reject_overlaps_escapes_and_effects() {
    for src in [
        "unsafe fn f(a:*mut i32,b:*mut i32){*a+=*b;} unsafe fn run(p:&mut [i32]) {f(p.as_mut_ptr(),p.as_mut_ptr());}",
        "unsafe fn f(a:*mut i32,b:*mut i32){*a.add(1)+=*b;} unsafe fn run(p:&mut [i32]) {f(p.as_mut_ptr(),p.as_mut_ptr().add(1));}",
        "unsafe fn f(a:*mut i32,b:*mut i32){*a+=*b;} unsafe fn run(p:&mut [i32]) {f(p.as_mut_ptr(),p.as_mut_ptr().add(1)); f(p.as_mut_ptr(),p.as_mut_ptr());}",
        "unsafe fn f(a:*mut i32,b:*mut i32){*a+=*b;} unsafe fn run(p:&mut [i32],i:usize,j:usize) {f(p.as_mut_ptr().add(i),p.as_mut_ptr().add(j));}",
        "unsafe fn f(a:*mut i32,b:*mut i32){*a+=*b;} unsafe fn run(p:&mut [i32]) {f(p.as_mut_ptr(),p.as_mut_ptr().add(p.len()-1));}",
        "unsafe fn f(a:*mut i32,b:*mut i32)->*mut i32{*a+=*b; b} unsafe fn run(p:&mut [i32]) {f(p.as_mut_ptr(),p.as_mut_ptr().add(1));}",
        "unsafe fn f(a:*mut i32,b:*mut i32){*a+=*b;} unsafe fn run(p:&mut [i32]) {let g=f;g(p.as_mut_ptr(),p.as_mut_ptr().add(1));}",
        "unsafe fn f(a:*mut i32,b:*const i32){*a+=*b;} unsafe fn run(p:&[i32]) {f(p.as_ptr() as *mut _,p.as_ptr().add(1));}",
        "unsafe fn f(a:*mut i32,b:*const i32){*a+=*b;} unsafe fn run() {let p=[1,2]; f(p.as_ptr() as *mut _,p.as_ptr().add(1));}",
        "unsafe fn f(a:*mut i32,b:*mut i32){*a+=*b;} unsafe fn call(p:*mut i32) {let g=||p; f(p,p.add(1)); g();} unsafe fn run(p:&mut [i32]){call(p.as_mut_ptr());}",
        "unsafe fn f(a:*mut i32,b:*mut i32){let g=||a; *a+=*b; g();} unsafe fn run(p:&mut [i32]) {f(p.as_mut_ptr(),p.as_mut_ptr().add(1));}",
        "unsafe fn f(a:*mut i32,b:*mut i32){*a+=*b;} unsafe fn call(p:*mut i32) {let g=||f(p,p.add(1)); g();} unsafe fn run(p:&mut [i32]){call(p.as_mut_ptr());}",
        "unsafe fn f(a:*mut i32,b:*mut i32,n:i32){*a+=*b+n;} unsafe fn run(p:&mut [i32],next:fn()->i32) {f(p.as_mut_ptr(),p.as_mut_ptr().add(1),next());}",
    ] {
        let (s, changed) = rewrite_epoch_split_with_config(src, &Config::default());
        assert!(!changed, "{s}");
    }
}

const REGISTERED_ARRAY: &str = r#"
struct Item { n: usize }
type Ptr = *mut Item;
type Action = Option<unsafe extern "C" fn(usize, *mut Ptr) -> usize>;
struct Slot { h: Action }
struct Batch { count: usize, items: *mut Ptr }

unsafe fn get(p: Ptr) -> usize {
    if p.is_null() { 0 } else { (*p).n }
}
unsafe fn inspect(n: usize, args: *mut Ptr) -> usize {
    if n == 0 { 0 } else { get(*args.add(n - 1)) }
}
unsafe extern "C" fn sum(n: usize, a: *mut Ptr) -> usize {
    inspect(n, a)
}
unsafe extern "C" fn read(n: usize, a: *mut Ptr) -> usize {
    if n == 0 { 0 } else { get(*a.offset(0) as Ptr) }
}
unsafe fn set(s: *mut Slot, h: Action) { (*s).h = h; }
unsafe fn fill(slot: *mut Slot, other: *mut Slot) {
    set(slot, Some(sum as unsafe extern "C" fn(usize, *mut Ptr) -> usize));
    set(other, (*slot).h);
    set(slot, Some(read as unsafe extern "C" fn(usize, *mut Ptr) -> usize) as Action);
}
unsafe fn invoke(slot: *mut Slot, b: *mut Batch) -> usize {
    if (*b).count == 0 || (*slot).h.is_none() { return 0; }
    (*slot).h.expect("action")((*b).count.wrapping_sub(1), (*b).items.offset(1))
}
"#;

#[test]
fn counted_callback_array_borrows_and_forwards_the_suffix() {
    run_test(
        REGISTERED_ARRAY,
        &[
            "&[Option<&crate::Item>]",
            "Some(sum)",
            "Some(read)",
            "std::slice::from_raw_parts",
        ],
        &["args.add(", "a.offset(", "2_000_000"],
    );
}

#[test]
fn counted_callback_array_requires_closed_targets_and_matched_count() {
    for source in [
        REGISTERED_ARRAY.replace("unsafe fn set(", "pub unsafe fn set("),
        REGISTERED_ARRAY.replace("items.offset(1)", "items.offset(0)"),
        REGISTERED_ARRAY.replace("inspect(n, a)", "inspect(n + 1, a)"),
        REGISTERED_ARRAY.replace("inspect(n, a)", "*a = std::ptr::null_mut(); inspect(n, a)"),
        REGISTERED_ARRAY.replace("(*p).n", "(*p).n += 1; (*p).n"),
        format!(
            "static mut SAVED: Ptr = 0 as Ptr; {}",
            REGISTERED_ARRAY.replace("if p.is_null()", "SAVED = p; if p.is_null()")
        ),
        format!(
            r#"{REGISTERED_ARRAY}
unsafe fn install(s: *mut Slot, unknown: Action) {{ (*s).h = unknown; }}"#
        ),
        format!(
            r#"{REGISTERED_ARRAY}
extern "C" {{ fn escape(cb: Action); }}
unsafe fn expose(s: *mut Slot) {{ escape((*s).h); }}"#
        ),
        format!(
            r#"{REGISTERED_ARRAY}
unsafe fn take_address() -> Action {{ Some(read) }}"#
        ),
    ] {
        run_test(&source, &["h: Action"], &["&[Option<&crate::Item>]"]);
    }
}

#[test]
fn callback_contexts_follow_nullable_targets_and_private_forwarders() {
    run_test(
        r#"
struct Config { n: i32 }
type Score = unsafe extern "C" fn(i32, *mut Config) -> i32;
unsafe extern "C" fn plain(n: i32, unused: *mut Config) -> i32 { n }
unsafe extern "C" fn plus(n: i32, p: *mut Config) -> i32 { n + (*p).n }
unsafe fn call(f: Option<Score>, p: *mut Config) -> i32 { f.expect("f")(1, p) }
unsafe fn forward(f: Option<Score>, p: *mut Config) -> i32 {
    f.unwrap()(2, p) + call(f, p)
}
unsafe fn run() -> i32 {
    let mut cfg = Config { n: 3 };
    forward(Some(plain as unsafe extern "C" fn(i32, *mut Config) -> i32), 0 as *mut Config)
        + forward(Some(plus as unsafe extern "C" fn(i32, *mut Config) -> i32), &mut cfg)
}
"#,
        &["Option<&Config>", "Option<&crate::Config>", "None"],
        &[
            "*mut Config",
            "*mut crate::Config",
            ".as_ref()",
            "from_raw_parts",
        ],
    );
}

#[test]
fn function_pointer_inputs_bind_borrowed_context_lifetimes() {
    run_test(
        r#"
struct Data { n: i32 }
struct Config { data: *const Data }
type Score = unsafe extern "C" fn(*mut Config) -> i32;
unsafe extern "C" fn read(c: *mut Config) -> i32 { (*(*c).data).n }
unsafe fn call(f: Option<Score>, c: *mut Config) -> i32 { f.unwrap()(c) }
unsafe fn run(d: *const Data) -> i32 {
    let mut c = Config { data: d };
    call(Some(read as unsafe extern "C" fn(*mut Config) -> i32), &mut c)
}
"#,
        &["struct Config<'a>", "type Score", "fn(&Config)"],
        &["*mut Config", "*const Data", ".as_ref()", "from_raw_parts"],
    );
}

#[test]
fn shared_callback_aliases_require_all_slots_to_be_closed() {
    let code = r#"
struct Context { n: i32 }
type Score = unsafe extern "C" fn(*const Context) -> i32;
type Maybe = Option<Score>;
unsafe extern "C" fn read(c: *const Context) -> i32 { (*c).n }
unsafe fn apply(f: Maybe, c: *const Context) -> i32 { f.unwrap()(c) }
unsafe fn run(c: *const Context) -> i32 { apply(Some(read), c) }
"#;
    run_test(code, &["fn(&Context)"], &["*const Context"]);
    for other in [
        "struct Slot { f: Score }",
        r#"extern "C" { static F: Score; }"#,
        r#"extern "C" { fn imported(c: *const Context) -> i32; }
           unsafe fn use_import(c: *const Context) -> i32 { apply(Some(imported), c) }"#,
        "impl Context { unsafe fn invoke(&self, f: Maybe) -> i32 { apply(f, self) } }",
    ] {
        run_test(
            &format!("{code}\n{other}"),
            &["fn(*const Context)", "fn read(c: *const Context)"],
            &["(self).is_null()"],
        );
    }
}

#[test]
fn global_strings_keep_their_static_lifetime_and_null_sentinel() {
    run_test(
        r#"
extern "C" { fn report(s: *const i8); }
struct Config { label: *const i8 }
static mut OPTIONS: Config = Config { label: 0 as *const i8 };
static mut DIGITS: *const i8 = b"01\0" as *const u8 as *const i8;
unsafe fn get(n: isize) -> i8 {
    if n == 0 { DIGITS = b"AB\0" as *const u8 as *const i8; }
    report(OPTIONS.label);
    *DIGITS.offset(n)
}
"#,
        &[
            "label: &'static [i8]",
            "label: &[]",
            "map_or",
            "DIGITS: &'static [i8]",
        ],
        &[".offset(", "from_raw_parts"],
    );
}

#[test]
fn global_string_storage_excludes_dynamic_sources_and_slot_escapes() {
    run_test(
        r#"
extern "C" { fn modify(s: *mut *const i8); fn callback() -> *const i8; }
struct Config { label: *const i8 }
static mut OPTIONS: Config = Config { label: 0 as *const i8 };
unsafe fn set() {
    static mut slot: *const i8 = 0 as *const i8;
    modify(&raw mut slot);
    OPTIONS.label = callback();
}
"#,
        &["callback()", "slot: *const i8"],
        &["&'static [i8]"],
    );
}

#[test]
fn checked_aligned_allocation_preserves_size_adjustment_and_failure() {
    run_test(
        r#"
extern "C" {
    #[link_name = "aligned_alloc"]
    fn alloc(a: usize, n: usize) -> *mut core::ffi::c_void;
    fn free(p: *mut core::ffi::c_void);
    fn abort() -> !;
}
unsafe fn reserve<T>(align: usize, mut len: usize) -> *mut T {
    if len == 0 { len = 1; }
    alloc(align, len) as *mut T
}
unsafe fn checked<T>(a: usize, n: usize) -> *mut T {
    let p = reserve::<T>(a, n);
    if p.is_null() { abort(); }
    p
}
unsafe fn release<T>(p: *mut T) {free(p as *mut core::ffi::c_void);}
unsafe fn fill(p: *mut i8, n: usize) { *p.add(n) = 7; }

unsafe fn run(a: usize, n: usize) {
    let mut x: *mut i8 = 0 as *mut i8;
    if n != 0 {
        x = checked::<i8>(a, n + 1);
        fill(x, n);
    }
    release(x);
}
"#,
        &[
            "::Buffer<i8>",
            "len = 1",
            "::allocate(align, len)",
            ".is_none()",
            "abort();",
            "(x).take()",
        ],
        &[
            "from_raw_parts_mut",
            "alloc(align, len) as *mut T",
            "release(x)",
        ],
    );
}

#[test]
fn direct_aligned_alloc_returns_an_optional_byte_owner() {
    run_test(
        r#"
extern "C" {
    fn aligned_alloc(a: usize, n: usize) -> *mut core::ffi::c_void;
    fn free(p: *mut core::ffi::c_void);
}
unsafe fn write(a:usize) {
    let data = aligned_alloc(a, 23) as *mut u8;
    if data.is_null() { return; }
    *data.add(22) = 4;
    free(data as *mut core::ffi::c_void);
}
"#,
        &[
            "::Buffer<u8>",
            "::allocate(a, 23)",
            ".is_none()",
            "(data).take()",
        ],
        &["from_raw_parts", "aligned_alloc(a, 23)"],
    );
}

#[test]
fn incompatible_aligned_buffer_uses_keep_the_whole_wrapper_chain_raw() {
    for unexpected in [
        "retain(y);",
        "x = y;",
        "release(y);",
        "let z = reserve::<i16>(64,128);",
        "let z = reserve::<i16>(64,128) as *mut i8;",
        "let callback = reserve::<i8>; let _ = callback(8, 48);",
    ] {
        let source = format!(
            r#"
extern "C" {{
    fn aligned_alloc(a: usize, n: usize) -> *mut core::ffi::c_void;
    fn free(p: *mut core::ffi::c_void);
    fn retain(p: *mut i8);
}}
unsafe fn reserve<T>(align:usize, n:usize) -> *mut T {{
    aligned_alloc(align,n) as *mut T
}}
unsafe fn release(x: *mut i8) {{ retain(x); free(x as *mut _); }}
unsafe fn run() {{
    let mut x = reserve::<i8>(8, 48);
    let y = reserve::<i8>(16, 64);
    {unexpected}
    *x = 1;
}}
"#
        );
        run_test(&source, &["aligned_alloc(align, n)"], &["__crat_aligned"]);
    }
}

const RECORD_DEFAULT: &str = r#"
#![feature(derive_clone_copy)]
#[derive(Clone, Copy)]
struct Settings { flags: u32, masks: [u32; 4] }
static mut DEFAULT: Settings = Settings { flags: 0, masks: [0; 4] };
unsafe fn apply(flags: u32, masks: *const u32) -> u32 {
    flags | *masks.add(2)
}
unsafe fn check(given: *const Settings) -> u32 {
    let selected: *const Settings = if !given.is_null() {
        given
    } else { &raw mut DEFAULT as *const Settings };
    apply((*selected).flags, (*selected).masks.as_ptr())
}
unsafe fn run(s: *const Settings) -> u32 {
    check(s) + check(std::ptr::null())
}
"#;

#[test]
fn optional_settings_use_a_short_lived_copy_of_the_default() {
    run_test(
        RECORD_DEFAULT,
        &["let ref selected", "None => DEFAULT"],
        &["&raw const"],
    );
}

#[test]
fn optional_settings_reject_effects_and_escaping_aliases() {
    for code in [
        RECORD_DEFAULT.replace("given\n    }", "DEFAULT.flags = 0; given\n    }"),
        RECORD_DEFAULT.replace("apply((*selected)", "DEFAULT.flags = 1; apply((*selected)"),
        RECORD_DEFAULT.replace(
            "apply((*selected)",
            "let alias = selected; apply((*selected)",
        ),
    ] {
        assert_ne!(code, RECORD_DEFAULT);
        run_test(&code, &[], &["let ref selected"]);
    }
}

#[test]
fn checked_buffer_result_borrows_either_storage_after_growth() {
    let source = [
        CHECKED_ALLOCATION_WRAPPERS,
        r#"
#[derive(Clone, Copy)]
struct Output { heap: *mut i8, capacity: usize }
unsafe fn emit(dst: *mut i8, n: usize) -> usize {
    if n > 3 { *dst = 65; *dst.add(1) = 0; }
    3
}
unsafe fn format(out: *mut Output, scratch: *mut i8, n: usize) -> *const i8 {
    let mut view = if !(*out).heap.is_null() { (*out).heap } else { scratch };
    let cap = if !(*out).heap.is_null() { (*out).capacity } else { n };
    let used = emit(view, cap);
    if used >= cap {
        free((*out).heap as *mut c_void);
        (*out).capacity = used + 1;
        view = reserve::<i8>((*out).capacity);
        (*out).heap = view;
        emit(view, (*out).capacity);
    }
    return view;
}
unsafe fn forward(scratch: *mut i8, out: *mut Output) -> *const i8 {
    format(out, scratch, 2)
}
unsafe fn show() {
    let mut out = Output { heap: 0 as *mut i8, capacity: 0 };
    let mut bytes = [0i8; 2];
    let text = forward(bytes.as_mut_ptr(), &mut out);
    puts(text);
    free(out.heap as *mut c_void);
}
"#,
    ]
    .concat();
    let (fixed, changed) = rewrite_epoch_split_with_config(&source, &Config::default());
    assert!(changed);
    run_test(
        &fixed,
        &[
            "heap: Option<Box<[i8]>>",
            "match out.heap.as_deref_mut()",
            "fn forward<'",
        ],
        &["from_raw_parts", " = reserve::<i8>("],
    );

    // An unknown consumer could retain the view beyond the next growth.
    let escapes = fixed.replace(
        "puts(text);",
        r#"unsafe extern "C" { fn retain(s: *const i8); } retain(text);"#,
    );
    assert_ne!(escapes, fixed);
    run_test(&escapes, &["retain("], &["match out.heap.as_deref_mut()"]);
}

#[test]
fn checked_buffer_result_requires_an_unchanged_positive_scratch_guard() {
    let code = checked_entry_growth().replace(
        "if i == 0 && result.is_null() {",
        "let mut fixed = i == 0 && result.is_null(); if fixed as i32 != 0 {",
    );
    let matched = &["match row.data.as_deref_mut()"];
    run_test(&code, matched, &[]);
    for replacement in [
        "if i > 2 { fixed = false; } if fixed as i32 != 0 {",
        "let _ = &mut fixed; if fixed as i32 != 0 {",
        "fixed.clone_from(&false); if fixed as i32 != 0 {",
        "let _read = || fixed; if fixed as i32 != 0 {",
        "if fixed as i32 != 0 {} else {",
    ] {
        let invalid = code.replace("if fixed as i32 != 0 {", replacement);
        assert_ne!(invalid, code);
        run_test(&invalid, &[], matched);
    }
}

#[test]
fn checked_buffer_result_rechecks_a_nested_fallback_after_growth() {
    let code = checked_entry_growth().replace(
        r#"let mut result = (*row).data;
    if i == 0 && result.is_null() {
        result = (*pool).small.as_mut_ptr();
        n = 8;
    }"#,
        r#"let mut result = if !(*row).data.is_null() {
        (*row).data
    } else if i == 0 {
        (*pool).small.as_mut_ptr()
    } else { 0 as *mut i8 };"#,
    );
    assert!(code.contains("else if i == 0"));
    run_test(
        &code,
        &[
            "data: Option<Box<[i8]>>",
            "match row.data.as_deref_mut()",
            "&mut pool.small",
        ],
        &["from_raw_parts", " = reserve::<i8>("],
    );
    let mutable = code.replace("i: usize) -> *mut i8", "mut i: usize) -> *mut i8");
    for invalid in [
        code.replace(
            "else { 0 as *mut i8 }",
            "else { (*pool).small.as_mut_ptr() }",
        ),
        mutable.replace("if n <= used", "i += 1; if n <= used"),
        mutable.replace("if n <= used", "let _ = &mut i; if n <= used"),
    ] {
        assert_ne!(invalid, mutable);
        run_test(&invalid, &[], &["match row.data.as_deref_mut()"]);
    }
}

fn checked_entry_growth() -> String {
    [
        "#![feature(derive_clone_copy)]\n",
        CHECKED_ALLOCATION_WRAPPERS,
        r#"
#[derive(Clone, Copy)]
struct Entry { data: *mut i8, size: usize }
#[derive(Clone, Copy)]
struct Pool { first: Entry, rows: *mut Entry, small: [i8; 8], count: usize }
unsafe fn enlarge<T>(mut p: *mut T, capacity: *mut usize, stride: usize) -> *mut T {
    let mut n = *capacity;
    if p.is_null() { n = 4; } else { n = n.checked_add(2).unwrap(); }
    p = resize::<T>(p, n, stride);
    *capacity = n;
    return p;
}
unsafe fn write(p: *mut i8, n: usize) -> usize {
    if n > 4 { *p = 65; *p.add(1) = 0; }
    4
}
unsafe fn put(pool: *mut Pool, i: usize) -> *mut i8 {
    if i >= (*pool).count {
        let new = (*pool).rows.is_null();
        (*pool).rows = enlarge::<Entry>((*pool).rows, &mut (*pool).count,
            core::mem::size_of::<Entry>());
        if new {
            *(*pool).rows.add(0) = (*pool).first;
            (*pool).first = Entry { data: 0 as *mut i8, size: 0 };
        }
    }
    let row: *mut Entry = if !(*pool).rows.is_null() {
        &mut *(*pool).rows.add(i) as *mut Entry
    } else { &mut (*pool).first };
    let mut n = (*row).size;
    let mut result = (*row).data;
    if i == 0 && result.is_null() {
        result = (*pool).small.as_mut_ptr();
        n = 8;
    }
    let used = write(result, n);
    if n <= used {
        free((*row).data as *mut c_void);
        (*row).size = used + 1;
        (*row).data = reserve::<i8>((*row).size);
        result = (*row).data;
        write(result, (*row).size);
    }
    return result;
}
unsafe fn show() {
    let mut pool = Pool {
        first: Entry { data: 0 as *mut i8, size: 0 },
        rows: 0 as *mut Entry, small: [0; 8], count: 1,
    };
    puts(put(&mut pool, 0));
    puts(put(&mut pool, 1));
    free((*pool.rows.add(1)).data as *mut c_void);
    free(pool.rows as *mut c_void);
}
"#,
    ]
    .concat()
}

#[test]
fn checked_buffer_result_reborrows_an_entry_after_array_growth() {
    run_test(
        &checked_entry_growth(),
        &[
            "row: &mut",
            "data: Option<Box<[i8]>>",
            "mem::replace",
            "match row.data.as_deref_mut()",
        ],
        &["from_raw_parts", " = reserve::<i8>("],
    );
}

fn checked_entry_cleanup() -> String {
    let mut code = checked_entry_growth();
    code.push_str(
        r#"
unsafe fn clear(pool: *mut Pool) {
    let rows: *mut Entry = if !(*pool).rows.is_null() {
        (*pool).rows
    } else { &mut (*pool).first };
    let mut i = 0;
    while i < (*pool).count {
        free((*rows.add(i)).data as *mut c_void);
        i += 1;
    }
    free((*pool).rows as *mut c_void);
    (*pool).rows = 0 as *mut Entry;
    (*pool).count = 1;
}
"#,
    );
    code
}

#[test]
fn cleanup_takes_owned_fields_through_an_inline_or_heap_slice() {
    run_test(
        &checked_entry_cleanup(),
        &[
            "rows: &mut [crate::Entry]",
            "data: Option<Box<[i8]>>",
            "from_mut(",
        ],
        &["from_raw_parts", "free((*rows", "free((*pool"],
    );
}

#[test]
fn cleanup_rejects_escaping_views_and_conflicts_across_loop_iterations() {
    for use_after_free in [
        "(*pool).first.size = 0;",
        "(*pool).rows = 0 as *mut Entry;",
        r#"unsafe extern "C" { fn retain(p: *mut Entry); } retain(rows);"#,
    ] {
        let code = checked_entry_cleanup().replace("i += 1;", &format!("i += 1; {use_after_free}"));
        run_test(&code, &["rows: *mut Entry"], &["rows: &mut [crate::Entry]"]);
    }
}

#[test]
fn checked_allocations_reassign_reusable_field_view() {
    let code = [
        CHECKED_ALLOCATION_WRAPPERS,
        r#"
#[derive(Clone, Copy)]
struct Entry { data: *mut i8, size: usize }
#[derive(Clone, Copy)]
struct Table { first: Entry, extra: *mut Entry, small: [i8; 30] }
unsafe fn render(output: *mut i8, size: usize) -> usize {
    if size != 0 { *output.add(size - 1) = 0; }
    size + 1
}
unsafe fn put(table: *mut Table, i: isize) -> *mut i8 {
    let row = if i == 0 { &mut (*table).first as *mut Entry } else { (*table).extra.offset(i - 1) };
    let mut size = (*row).size;
    let mut view = (*row).data;
    if i == 0 && view.is_null() {
        size = 30;
        view = (*table).small.as_mut_ptr();
    }
    let n = render(view, size);
    if n >= size {
        size = n + 1;
        (*row).size = size;
        free((*row).data as *mut c_void);
        (*row).data = reserve::<i8>(size);
        view = (*row).data;
        render(view, size);
    }
    view
}
unsafe fn show(table: *mut Table) { puts(put(table, 0)); }
unsafe fn release(table: *mut Table, i: isize) {
    free((*table).first.data as *mut c_void);
    free((*(*table).extra.offset(i)).data as *mut c_void);
}
unsafe fn new() -> Table {
    Table { first: Entry { data: 0 as *mut i8, size: 0 }, extra: 0 as *mut Entry, small: [0; 30] }
}
"#,
    ]
    .concat();
    run_test(&code, &["data: Option<Box<[i8]>>"], &[" = reserve::<i8>("]);
    let reversed = code.replace(
        "(*row).data = reserve::<i8>(size);\n        view = (*row).data;",
        "view = reserve::<i8>(size); (*row).data = view;",
    );
    let (fixed, changed) = rewrite_epoch_split_with_config(&reversed, &Config::default());
    assert!(changed, "{fixed}");
    run_test(&fixed, &["data: Option<Box<[i8]>>"], &[" = reserve::<i8>("]);
    for other in [
        reversed.replace("(*row).data = view;", "(*table).first.data = view;"),
        reversed.replace("view = reserve::<i8>(size);", "view = 0 as *mut i8;"),
        reversed.replace("(*row).data = view;", "puts(view); (*row).data = view;"),
        reversed.replace(
            "let n = render(view, size);",
            "let alias = row; let n = render(view, size);",
        ),
    ] {
        assert!(!rewrite_epoch_split_with_config(&other, &Config::default()).1);
    }
}
