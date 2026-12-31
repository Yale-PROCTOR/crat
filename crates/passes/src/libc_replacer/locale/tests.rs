use super::super::tests::run_test;

const APIS: &str = r#"
extern "C" {
    fn setlocale(category: i32, name: *const i8) -> *mut i8;
    fn nl_langinfo(item: i32) -> *mut i8;
    fn __ctype_get_mb_cur_max() -> usize;
    fn iswprint(wc: u32) -> i32;
    #[link_name = "iswblank"] fn blank(wc: u32) -> i32;
}
"#;

#[test]
fn character_queries_without_initialization_use_c() {
    run_test(
        &format!(
            "{APIS}{}",
            r#"
unsafe fn test(wc: u32) -> bool {
    __ctype_get_mb_cur_max() == 1 && iswprint(wc) != 0 && blank(wc) == 0
}
unsafe fn codeset() -> *const i8 { nl_langinfo(14) }
unsafe fn name() -> *mut i8 { setlocale(5, std::ptr::null()) }
"#
        ),
        &[
            "CharacterMode::C.mb_cur_max()",
            "CharacterMode::C.codeset()",
            "CharacterMode::C.iswprint(",
            "CharacterMode::C.iswblank(",
            "b'C' as i8",
        ],
        &[
            "from_env",
            "locale_name",
            "setlocale(5,",
            "nl_langinfo(14)",
            "OnceLock",
        ],
    );
}

#[test]
fn environment_selection_uses_only_initialized_categories() {
    let template = format!(
        "{APIS}{}",
        r#"
unsafe fn run() -> bool {
    setlocale(6, b"\0" as *const u8 as *const i8);
    let messages = setlocale(5, std::ptr::null());
    let charset = setlocale(0, std::ptr::null());
    !messages.is_null() && !charset.is_null() && __ctype_get_mb_cur_max() > 1
}
"#
    );
    run_test(
        &template,
        &[
            "::proctor_libc::locale_name(\"LC_CTYPE\")",
            "::proctor_libc::locale_name(\"LC_MESSAGES\")",
            "CharacterMode::from_env",
            "mb_cur_max()",
            "unwrap_or_default()",
            "Vec::as_slice",
        ],
        &["setlocale(6,", "setlocale(5,", "setlocale(0,"],
    );
    run_test(
        &template.replace("setlocale(6,", "setlocale(0,"),
        &["locale_name(\"LC_CTYPE\")", "CharacterMode::from_env"],
        &["locale_name(\"LC_MESSAGES\")", "setlocale(0,"],
    );
    run_test(
        &template.replace("setlocale(6,", "setlocale(5,"),
        &[
            "locale_name(\"LC_MESSAGES\")",
            "CharacterMode::C.mb_cur_max()",
        ],
        &[
            "CharacterMode::from_env",
            "locale_name(\"LC_CTYPE\")",
            "setlocale(5,",
        ],
    );
}

#[test]
fn forwarded_name_queries_copy_only_the_requested_bytes() {
    run_test(
        &format!(
            "{APIS}{}",
            r#"
const CTYPE: i32 = 0;
extern "C" {
    fn strlen(value: *const i8) -> usize;
    fn memcpy(out: *mut core::ffi::c_void, src: *const core::ffi::c_void, count: usize) -> *mut core::ffi::c_void;
}
unsafe fn query(category: i32) -> *const i8 {
    let name: *const i8 = setlocale(category, std::ptr::null());
    return name;
}
unsafe fn copy(category: i32, buf: &mut [i8]) -> usize {
    let name: *const i8 = query(category);
    if name.is_null() { return 0; }
    let n = strlen(name);
    if n < buf.len() {
        memcpy(buf.as_mut_ptr() as *mut _, name as *const _, n + 1);
    }
    n
}
unsafe fn entry(buf: &mut [i8]) -> usize {
    setlocale(6, b"\0".as_ptr() as *const i8);
    copy(CTYPE, buf)
}
"#
        ),
        &[
            "locale_name(\"LC_CTYPE\")",
            "&'static [i8]",
            "copy_from_slice",
            "from_bytes_until_nul",
        ],
        &[
            "setlocale(category,",
            "setlocale(6,",
            "memcpy(buf",
            "strlen(name",
            "from_ptr(",
            "name.is_null()",
        ],
    );
}

#[test]
fn borrowed_codesets_keep_the_real_length_across_helpers() {
    run_test(
        &format!(
            "{APIS}{}",
            r#"
const CHARSET: u32 = 14;
unsafe fn encoding() -> *const i8 {
    let mut data: &[i8] = &[];
    data = {
        let ptr = nl_langinfo(CHARSET as i32);
        if ptr.is_null() { &[] } else { std::slice::from_raw_parts(ptr, 2_000_000) }
    };
    if data.is_empty() { data = bytemuck::cast_slice(b"ASCII\0"); }
    return data.as_ptr();
}
unsafe fn entry() -> bool {
    setlocale(6, b"\0".as_ptr() as *const i8);
    let mut p: *const i8 = std::ptr::null();
    p = encoding();
    let a: &[i8] = if p.is_null() { &[] } else { std::slice::from_raw_parts(p, 2_000_000) };
    let b: &[i8] = {
        let ptr = encoding();
        if ptr.is_null() { &[] } else { std::slice::from_raw_parts(ptr, 2_000_000) }
    };
    a == b
}
"#
        ),
        &[
            ".codeset()",
            "CharacterMode::from_env",
            "ASCII",
            "&'static [i8]",
        ],
        &[
            "from_raw_parts",
            "nl_langinfo(CHARSET",
            "setlocale(6,",
            ".is_null()",
        ],
    );
}

#[test]
fn unsupported_or_indirect_operations_keep_native_state() {
    for body in [
        "let _ = nl_langinfo(3);",
        "let _ = setlocale(5, other);",
        "setlocale(0, b\"C\\0\".as_ptr() as *const i8);",
        "let _ = setlocale(6, std::ptr::null());",
        "setlocale(6, b\"\\0\".as_ptr() as *const i8);",
        "let _ = setlocale as unsafe extern \"C\" fn(i32, *const i8) -> *mut i8;",
        "let _ = blank as unsafe extern \"C\" fn(u32) -> i32;",
        "extern \"C\" { fn iswalpha(wc: u32) -> i32; } iswalpha(10);",
        "extern \"C\" { fn mblen(s: *const i8, n: usize) -> i32; } mblen(other, 1);",
        "fn decode() -> u32 { 32 } iswprint(decode());",
        "extern \"C\" { fn localeconv() -> *mut i8; } localeconv();",
    ] {
        run_test(
            &format!(
                r#"{APIS}
unsafe fn run(other: *const i8) -> i32 {{
    setlocale(6, b"\0".as_ptr() as *const i8);
    {body}
    iswprint(42)
}}"#
            ),
            &["setlocale(6,", "iswprint(42)"],
            &["::proctor_libc::", "OnceLock"],
        );
    }
}

#[test]
fn user_defined_names_are_untouched() {
    run_test(
        r#"
fn setlocale(category: i32, name: *const i8) {}
fn iswprint(wc: u32) -> i32 { 0 }
fn run() -> i32 {
    setlocale(6, b"\0".as_ptr() as *const i8);
    iswprint(42)
}
"#,
        &["setlocale(6,", "iswprint(42)"],
        &["::proctor_libc::"],
    );
}
