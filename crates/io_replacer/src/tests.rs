use lazy_static::lazy_static;
use utils::compilation;

pub(super) fn run_test(s: &str, includes: &[&str], excludes: &[&str]) {
    let mut code = PREAMBLE.to_string();
    code.push_str(s);
    let res = compilation::run_compiler_on_str(&code, super::replace_io).unwrap();
    assert_eq!(
        res.dependencies.proctor_libc.get(),
        res.code.contains("::proctor_libc::")
    );
    assert_eq!(
        res.dependencies.xj_scanf.get(),
        res.code.contains("::xj_scanf::")
    );
    assert_eq!(
        res.dependencies.dns_lookup.get(),
        res.code.contains("::dns_lookup::")
    );
    let stripped = res
        .code
        .strip_prefix(FORMATTED_PREAMBLE.as_str())
        .unwrap()
        .to_string();
    compilation::run_compiler_on_str(&res.code, utils::type_check).expect(&stripped);
    for s in includes {
        assert!(stripped.contains(s), "{stripped}\nmust contain {s}");
    }
    for s in excludes {
        assert!(!stripped.contains(s), "{stripped}\nmust not contain {s}");
    }
}

#[test]
fn io_result_used_as_match_arm() {
    run_test(
        r#"
unsafe fn read(enabled: bool) -> i32 {
    match enabled {
        true => fgetc(stdin),
        false => -1,
    }
}
"#,
        &["::proctor_libc::fgetc"],
        &[],
    );
}

#[test]
fn inherent_method_return_keeps_its_function_context() {
    run_test(
        r#"
struct Reader;
impl Reader {
    unsafe fn read(&self, enabled: bool) -> i32 {
        if !enabled { return -1; }
        return fgetc(stdin);
    }
}
"#,
        &["return -1", "::proctor_libc::fgetc"],
        &[],
    );
}

#[test]
fn local_constructor_keeps_its_rewritten_io_argument() {
    run_test(
        "enum Input { Byte(i32) } unsafe fn read() -> Input { Input::Byte(fgetc(stdin)) }",
        &["Input::Byte(", "::proctor_libc::fgetc", "std::io::stdin"],
        &[],
    );
}

#[test]
fn rust_stream_bindings_keep_their_original_owner() {
    run_test(
        r#"
mod local {
    use std::os::fd::AsFd;
    pub fn borrow() {
        let stdin = std::io::stdin();
        let fd = stdin.as_fd();
        let _ = fd;
    }
    pub fn add(stdout: i32, stderr: i32) -> i32 { stdout + stderr }
}
"#,
        &["stdin.as_fd()", "stdout + stderr"],
        &["std::io::stdin().as_fd()"],
    );
}

#[test]
fn test_stdin() {
    run_test(
        "unsafe fn f() { fgetc(stdin); }",
        &[
            "::proctor_libc::fgetc",
            "IsTerminal::is_terminal",
            "Write::flush",
        ],
        &[],
    );
}

#[test]
fn test_stdout() {
    run_test(
        "unsafe fn f() { fputc('a' as i32, stdout); }",
        &["::proctor_libc::fputc", "std::io::stdout"],
        &[],
    );
}

#[test]
fn test_stdout_var() {
    run_test(
        "
unsafe fn f() {
    let mut stream: *mut FILE = stdout;
    fputc('a' as i32, stream);
    fputc('b' as i32, stream);
}",
        &["::proctor_libc::fputc", "std::io::stdout"],
        &["FILE"],
    );
}

#[test]
fn test_stdout_var_assign() {
    run_test(
        "
unsafe fn f() {
    let mut stream: *mut FILE = 0 as *mut FILE;
    stream = stdout;
    fputc('a' as i32, stream);
    fputc('b' as i32, stream);
}",
        &["::proctor_libc::fputc", "std::io::stdout"],
        &["FILE"],
    );
}

#[test]
fn test_stderr() {
    run_test(
        "unsafe fn f() { fputc('a' as i32, stderr); }",
        &["::proctor_libc::fputc", "std::io::stderr"],
        &[],
    );
}

#[test]
fn test_file_read() {
    run_test(
        r#"
unsafe fn f() {
    let mut stream: *mut FILE = fopen(
        b"a\0" as *const u8 as *const libc::c_char,
        b"r\0" as *const u8 as *const libc::c_char,
    );
    fgetc(stream);
    fclose(stream);
}"#,
        &["::proctor_libc::fgetc", "drop"],
        &["FILE", "fopen", "fclose"],
    );
}

#[test]
fn test_fopen_slice_path() {
    run_test(
        r#"
unsafe fn f(filename: &[libc::c_char]) {
    let mut stream: *mut FILE = fopen(
        filename.as_ptr(),
        b"r\0" as *const u8 as *const libc::c_char,
    );
    fgetc(stream);
    fclose(stream);
}"#,
        &[
            "std::ffi::CStr::from_bytes_until_nul",
            "bytemuck::cast_slice(&(filename))",
            "OsStrExt>::from_bytes",
            "std::fs::File::open",
            "::proctor_libc::fgetc",
            "drop",
        ],
        &["std::ffi::CStr::from_ptr", ".to_str()", "fopen", "fclose"],
    );
}

#[test]
fn fopen_reuses_borrowed_and_owned_c_strings() {
    run_test(
        r#"
unsafe fn f(path: &std::ffi::CStr, owned: std::ffi::CString) {
    let first = fopen(path.as_ptr(), b"r\0" as *const u8 as *const i8);
    fgetc(first);
    fclose(first);
    let second = fopen(owned.as_ptr(), b"w\0" as *const u8 as *const i8);
    fputc(10, second);
    fclose(second);
}"#,
        &[
            "(path).to_bytes()",
            "(owned).to_bytes()",
            "OsStrExt>::from_bytes",
        ],
        &["from_ptr", ".to_str()", "fopen", "fclose"],
    );
}

#[test]
fn test_fopen_u8_array_path() {
    run_test(
        r#"
unsafe fn f() {
    let filename = [0xffu8, 0];
    let mut stream: *mut FILE = fopen(
        filename.as_ptr() as *const libc::c_char,
        b"w\0" as *const u8 as *const libc::c_char,
    );
    fputc('a' as i32, stream);
    fclose(stream);
}"#,
        &[
            "std::ffi::CStr::from_bytes_until_nul(&(filename))",
            "OsStrExt>::from_bytes",
            "std::fs::File::create",
            "::proctor_libc::fputc",
            "drop",
        ],
        &[
            "std::ffi::CStr::from_ptr",
            ".to_str()",
            "bytemuck::cast_slice",
            "fopen",
            "fclose",
        ],
    );
}

#[test]
fn test_remove_slice_path() {
    run_test(
        r#"
unsafe fn f(path: &mut [libc::c_char]) -> libc::c_int {
    remove(path.as_mut_ptr())
}"#,
        &["::proctor_libc::remove", "&(path)"],
        &["std::ffi::CStr::from_ptr", "mod c_lib", ".to_str()"],
    );
}

#[test]
fn test_remove_raw_path_fallback() {
    run_test(
        r#"
unsafe fn f(path: *mut libc::c_char) -> libc::c_int {
    remove(path)
}"#,
        &[
            "::proctor_libc::remove",
            "std::ffi::CStr::from_ptr((path)",
            ".to_bytes_with_nul()",
        ],
        &["mod c_lib", ".to_str()"],
    );
}

#[test]
fn test_rename_slice_paths() {
    run_test(
        r#"
unsafe fn f(old_path: &mut [libc::c_char], new_path: &mut [libc::c_char]) -> libc::c_int {
    rename(old_path.as_mut_ptr(), new_path.as_mut_ptr())
}"#,
        &["::proctor_libc::rename", "&(old_path)", "&(new_path)"],
        &["std::ffi::CStr::from_ptr", "mod c_lib", ".to_str()"],
    );
}

#[test]
fn test_file_buf_read() {
    run_test(
        r#"
unsafe fn f() {
    let mut stream: *mut FILE = fopen(
        b"a\0" as *const u8 as *const libc::c_char,
        b"r\0" as *const u8 as *const libc::c_char,
    );
    let mut buf: [libc::c_char; 1024] = [0; 1024];
    fgets(
        buf.as_mut_ptr(),
        ::std::mem::size_of::<[libc::c_char; 1024]>() as libc::c_ulong as libc::c_int,
        stream,
    );
    fclose(stream);
}"#,
        &["::proctor_libc::fgets", "drop"],
        &["FILE", "fopen", "fclose"],
    );
}

#[test]
fn test_file_write() {
    run_test(
        r#"
unsafe fn f() {
    let mut stream: *mut FILE = fopen(
        b"a\0" as *const u8 as *const libc::c_char,
        b"w\0" as *const u8 as *const libc::c_char,
    );
    fputc('a' as i32, stream);
    fclose(stream);
}"#,
        &["::proctor_libc::fputc", "drop"],
        &["FILE", "fopen", "fclose"],
    );
}

#[test]
fn test_file_seek() {
    run_test(
        r#"
unsafe fn f() {
    let mut stream: *mut FILE = fopen(
        b"a\0" as *const u8 as *const libc::c_char,
        b"r\0" as *const u8 as *const libc::c_char,
    );
    rewind(stream);
    fclose(stream);
}"#,
        &["::proctor_libc::rewind", "drop"],
        &["FILE", "fopen", "fclose"],
    );
}

#[test]
fn pipe_commands_borrow_nul_terminated_bytes() {
    run_test(
        r#"
unsafe fn f(cmd: &[u8]) {
    let mut f: *mut FILE = popen(cmd.as_ptr() as *const i8, b"r\0" as *const u8 as *const i8);
    fgetc(f);
    pclose(f);
}"#,
        &["Command", "OsStrExt", "from_bytes_until_nul"],
        &["from_ptr", "to_str()", "popen("],
    );
}

#[test]
fn test_pipe_read() {
    run_test(
        r#"
unsafe fn f() {
    let mut f: *mut FILE = popen(
        b"ls\0" as *const u8 as *const libc::c_char,
        b"r\0" as *const u8 as *const libc::c_char,
    );
    fgetc(f);
    pclose(f);
}"#,
        &["Command", "Child", "close", "drop"],
        &["FILE", "popen", "pclose"],
    );
}

#[test]
fn test_pipe_write() {
    run_test(
        r#"
unsafe fn f() {
    let mut f: *mut FILE = popen(
        b"/bin/bash\0" as *const u8 as *const libc::c_char,
        b"w\0" as *const u8 as *const libc::c_char,
    );
    fputs(b"echo hello\n\0" as *const u8 as *const libc::c_char, f);
    pclose(f);
}"#,
        &["Command", "Child", "close", "drop"],
        &["FILE", "popen", "pclose"],
    );
}

#[test]
fn test_scanf() {
    run_test(
        r#"
unsafe fn f() -> libc::c_int {
    let mut x: libc::c_int = 0;
    scanf(b"%d\0" as *const u8 as *const libc::c_char, &mut x as *mut libc::c_int);
    return x;
}"#,
        &["stdin", "::xj_scanf::brscanf(", "b\"%d\"", "&mut (x)"],
        &["mod c_lib", "scanf!"],
    );
}

#[test]
fn test_scanf_bounded_c_buffer() {
    run_test(
        r#"
unsafe fn f() -> i32 {
    let mut word = [0i8; 101];
    scanf(b"%100s\0" as *const u8 as *const i8, word.as_mut_ptr())
}"#,
        &[
            "::xj_scanf::brscanf(",
            "stdin()",
            ".lock()",
            "%100s",
            "bytemuck::cast_slice_mut",
        ],
        &["mod c_lib", "Vec::new", "from_raw_parts", "scanf!"],
    );
}

#[test]
fn test_fscanf_float_pointer() {
    run_test(
        r#"
unsafe fn f(mut stream: *mut FILE, dst: *mut f64, i: isize) -> i32 {
    fscanf(stream, b" %le\0".as_ptr() as *const i8, dst.offset(i))
}"#,
        &["::xj_scanf::brscanf(", " %le", "&mut *(dst.offset(i))"],
        &["FILE", "mod c_lib", "num_traits"],
    );
}

#[test]
fn fscanf_reuses_mutable_reference_with_matching_pointee() {
    run_test(
        r#"
unsafe fn read(stream: *mut FILE, values: &mut [f64]) {
    for value in values {
        fscanf(stream, b" %le\0".as_ptr() as *const i8, value as *mut f64);
    }
}"#,
        &["::xj_scanf::brscanf(", "&mut [value]"],
        &["*mut f64", "&mut *"],
    );
}

#[test]
fn fscanf_retains_cast_to_a_different_pointee() {
    run_test(
        r#"
unsafe fn read(stream: *mut FILE, bits: &mut u64) -> i32 {
    fscanf(stream, b" %le\0".as_ptr() as *const i8, bits as *mut u64 as *mut f64)
}"#,
        &[
            "::xj_scanf::brscanf(",
            "&mut *(bits as *mut u64 as *mut f64)",
        ],
        &[],
    );
}

#[test]
fn test_sscanf_literals_and_bytes() {
    run_test(
        r#"
unsafe fn f(input: *const i8) -> i32 {
    let mut n = 0i32;
    let mut word = [0u8; 10];
    let mut pair = [0u8; 2];
    sscanf(input, b"%d%%:%9[a-z]%2c\0" as *const u8 as *const i8,
        &raw mut n, word.as_mut_ptr(), pair.as_mut_ptr())
}"#,
        &[
            "::xj_scanf::sscanf(",
            "CStr::from_ptr",
            "%d%%:%9[a-z]%2c",
            "&mut (n)",
            "word",
            "pair",
        ],
        &["mod c_lib", "scanf!", "bytemuck"],
    );
}

#[test]
fn test_fscanf_preserves_observed_stream_indicators() {
    run_test(
        r#"
unsafe fn f(mut stream: *mut FILE) -> i32 {
    let mut n = 0i32;
    let alias = stream;
    fscanf(stream, b"%d\0" as *const u8 as *const i8, &raw mut n);
    feof(alias) + ferror(stream)
}"#,
        &["fscanf(stream,", "feof(alias)", "ferror(stream)", "FILE"],
        &["xj_scanf", "mod c_lib"],
    );
}

#[test]
fn test_fscanf_keeps_dynamic_format_and_other_reads_native() {
    run_test(
        r#"
unsafe fn f(mut stream: *mut FILE, fmt: *const i8) -> i32 {
    let mut n = 0i32;
    fscanf(stream, fmt, &raw mut n);
    fgetc(stream)
}"#,
        &["fscanf(stream, fmt", "fgetc(stream)", "FILE"],
        &["xj_scanf", "BufRead", "proctor_libc"],
    );
}

#[test]
fn memory_streams_keep_native_operations_and_leave_other_streams_independent() {
    run_test(
        r#"
unsafe fn open_output(out: *mut *mut i8, len: *mut size_t) -> *mut FILE {
    open_memstream(out, len)
}
unsafe fn collect(out: *mut *mut i8, len: *mut size_t) {
    let stream = open_output(out, len);
    fputc(65, stream);
    fclose(stream);
    putchar(66);
}
unsafe fn consume(data: *mut libc::c_void, len: size_t) {
    let input = fmemopen(data, len, b"r\0".as_ptr() as *const i8);
    fgetc(input);
    fclose(input);
}"#,
        &[
            "open_memstream(",
            "fputc(",
            "fclose(stream)",
            "fmemopen(",
            "fgetc(input)",
        ],
        &["putchar("],
    );
}

#[test]
fn test_scanf_keeps_unsupported_stdin_native() {
    run_test(
        r#"
unsafe fn f(p: *mut *mut u8) -> i32 {
    scanf(b"%p\0" as *const u8 as *const i8, p);
    getchar()
}"#,
        &["scanf(", "getchar()"],
        &["xj_scanf", "std::io::stdin", "proctor_libc"],
    );
}

#[test]
fn sscanf_accepts_compatible_forwarded_formats_and_bounded_vectors() {
    let code = r#"
unsafe fn part(input: &[i8], fmt: &[i8]) -> i32 {
    let mut out = Vec::from([0i8; 32]);
    sscanf(input.as_ptr(), fmt.as_ptr(), out.as_mut_ptr())
}
unsafe fn parse(input: &[i8]) -> i32 {
    part(input, bytemuck::cast_slice(b"%[^,]\0")) +
        part(input, bytemuck::cast_slice(b":%s\0"))
}"#;
    run_test(
        code,
        &[
            "::xj_scanf::sscanf(",
            "bytemuck::cast_slice::<i8, u8>(fmt)",
            "cast_slice_mut::<i8, u8>",
        ],
        &["sscanf(input.as_ptr()"],
    );
    for other in [r#"bytemuck::cast_slice(b"%hhd\0")"#, "input"] {
        run_test(
            &code.replace(r#"bytemuck::cast_slice(b":%s\0")"#, other),
            &["sscanf(input.as_ptr()"],
            &["::xj_scanf::sscanf("],
        );
    }
}

#[test]
fn test_sscanf_rejects_unbounded_or_invalid_targets() {
    run_test(
        r#"
unsafe fn f(input: *const i8, p: *mut i8) {
    let mut n = 0i32;
    sscanf(input, b"%s\0" as *const u8 as *const i8, p);
    sscanf(input, b"%d%d\0" as *const u8 as *const i8, &raw mut n, &raw mut n);
    sscanf(input, b"%ld\0" as *const u8 as *const i8, &raw mut n);
    sscanf(input, b"%d\0" as *const u8 as *const i8);
    sscanf(input, b"%d%p\0" as *const u8 as *const i8, &raw mut n);
}"#,
        &["sscanf(input,"],
        &["xj_scanf", "from_raw_parts"],
    );
}

#[test]
fn test_vfscanf() {
    run_test(
        r#"
unsafe extern "C" fn f(mut stream: *mut FILE, fmt: *const i8, mut args: ...) {
    vfscanf(stream, fmt, args.as_va_list());
}"#,
        &["vfscanf(stream, fmt, args.as_va_list())", "FILE"],
        &["xj_scanf", "BufRead"],
    );
}

#[test]
fn test_scanf_num_conversion() {
    run_test(
        r#"
unsafe fn f() -> libc::c_int {
    let mut x: libc::c_int = 0;
    let mut n: size_t = 0;
    let r = scanf(
        b"%d%zn\0" as *const u8 as *const libc::c_char,
        &mut x as *mut libc::c_int,
        &mut n as *mut size_t,
    );
    return r + x + n as libc::c_int;
}"#,
        &["stdin", "::xj_scanf::brscanf(", "%d%zn", "&mut (n)"],
        &["mod c_lib", "CountingBufRead"],
    );
}

#[test]
fn test_fscanf_numbers() {
    run_test(
        r#"
unsafe fn f(mut stream: *mut FILE) -> libc::c_int {
    let mut a: libc::c_int = 0;
    let mut b: libc::c_short = 0;
    let mut c: libc::c_long = 0;
    let mut d: libc::c_uint = 0;
    let mut e: libc::c_ushort = 0;
    let mut f_0: libc::c_ulong = 0;
    let mut g: libc::c_float = 0.;
    let mut h: libc::c_double = 0.;
    return fscanf(
        stream,
        b"%d %hd %ld %u %hu %lu %g %lg\0" as *const u8 as *const libc::c_char,
        &mut a as *mut libc::c_int,
        &mut b as *mut libc::c_short,
        &mut c as *mut libc::c_long,
        &mut d as *mut libc::c_uint,
        &mut e as *mut libc::c_ushort,
        &mut f_0 as *mut libc::c_ulong,
        &mut g as *mut libc::c_float,
        &mut h as *mut libc::c_double,
    );
}"#,
        &[
            "BufRead",
            "::xj_scanf::brscanf(",
            "%d %hd %ld %u %hu %lu %g %lg",
            "TT",
        ],
        &["FILE", "fscanf"],
    );
}

#[test]
fn test_fscanf_leading_num_conversion() {
    run_test(
        r#"
unsafe fn f(mut stream: *mut FILE) -> libc::c_int {
    let mut consumed: libc::c_int = 0;
    let mut x: libc::c_int = 0;
    return fscanf(
        stream,
        b"%n%d\0" as *const u8 as *const libc::c_char,
        &mut consumed as *mut libc::c_int,
        &mut x as *mut libc::c_int,
    );
}"#,
        &["BufRead", "::xj_scanf::brscanf(", "%n%d", "&mut (consumed)"],
        &["FILE", "fscanf"],
    );
}

#[test]
fn test_fscanf_strings() {
    run_test(
        r#"
unsafe fn f(mut stream: *mut FILE) -> libc::c_int {
    let mut buf1: [libc::c_char; 1024] = [0; 1024];
    let mut buf2: [libc::c_char; 1024] = [0; 1024];
    return fscanf(
        stream,
        b"%*s %s %10s\0" as *const u8 as *const libc::c_char,
        buf1.as_mut_ptr(),
        buf2.as_mut_ptr(),
    );
}"#,
        &[
            "BufRead",
            "::xj_scanf::brscanf(",
            "%*s %s %10s",
            "bytemuck::cast_slice_mut",
            "TT",
        ],
        &["FILE", "fscanf"],
    );
}

#[test]
fn test_fscanf_scan_set() {
    run_test(
        r#"
unsafe fn f(mut stream: *mut FILE) -> libc::c_int {
    return fscanf(stream, b"%*[^\n]\0" as *const u8 as *const libc::c_char);
}"#,
        &["BufRead", "::xj_scanf::brscanf(", "%*[^", "&mut []", "TT"],
        &["FILE", "fscanf"],
    );
}

#[test]
fn test_fscanf_char() {
    run_test(
        r#"
unsafe fn f(mut stream: *mut FILE) -> libc::c_char {
    let mut x: libc::c_char = 0;
    fscanf(
        stream,
        b"%c\0" as *const u8 as *const libc::c_char,
        &mut x as *mut libc::c_char,
    );
    return x;
}"#,
        &["BufRead", "::xj_scanf::brscanf(", "%c", "TT"],
        &["FILE", "fscanf"],
    );
}

#[test]
fn test_fgetc() {
    run_test(
        "
unsafe fn f(mut stream: *mut FILE) -> libc::c_int {
    fgetc(stream);
    return fgetc(stream);
}",
        &["::proctor_libc::fgetc", "TT", "Read"],
        &["FILE"],
    );
}

#[test]
fn test_getc() {
    run_test(
        "
unsafe fn f(mut stream: *mut FILE) -> libc::c_int {
    getc(stream);
    return getc(stream);
}",
        &["::proctor_libc::fgetc", "TT", "Read"],
        &["FILE"],
    );
}

#[test]
fn test_getchar() {
    run_test(
        "
unsafe fn f() -> libc::c_int {
    getchar();
    return getchar();
}",
        &["::proctor_libc::fgetc"],
        &["getchar"],
    );
}

#[test]
fn test_fgets() {
    run_test(
        "
unsafe fn f(mut stream: *mut FILE) {
    let mut buf1: [libc::c_char; 1024] = [0; 1024];
    let mut buf2: [libc::c_char; 1024] = [0; 1024];
    fgets(
        buf1.as_mut_ptr(),
        ::std::mem::size_of::<[libc::c_char; 1024]>() as libc::c_ulong as libc::c_int,
        stream,
    );
    fgets(
        buf2.as_mut_ptr(),
        ::std::mem::size_of::<[libc::c_char; 1024]>() as libc::c_ulong as libc::c_int,
        stream,
    );
}",
        &[
            "::proctor_libc::fgets",
            "TT",
            "Read",
            ".map_or(std::ptr::null_mut()",
            "s.as_mut_ptr()",
        ],
        &["FILE", "IsTerminal", "Write::flush"],
    );
}

#[test]
fn unbuffered_standard_outputs_flush_prompts_before_blocking_reads() {
    let code = r#"
const _IONBF: i32 = 2;
unsafe fn prompt() -> i32 {
    setvbuf(stdout, std::ptr::null_mut(), _IONBF, 0);
    setvbuf(stderr, std::ptr::null_mut(), _IONBF, 0);
    putchar(62);
    getchar()
}
"#;
    run_test(
        code,
        &["fputc", "let ___result", "Write::flush", "fgetc"],
        &["setvbuf("],
    );
    run_test(
        &code.replace("_IONBF", "_IOLBF"),
        &[
            "setvbuf(stdout",
            "setvbuf(stderr",
            "IsTerminal::is_terminal",
        ],
        &["let ___result"],
    );
}

#[test]
fn fgets_borrows_the_first_byte_for_a_nullable_result() {
    run_test(
        r#"unsafe fn read(buf: &mut [i8]) -> bool {
            let first: Option<&mut i8> = (fgets(buf.as_mut_ptr(), 8, stdin)).as_mut();
            first.is_some()
        }"#,
        &["::proctor_libc::fgets", "first_mut()"],
        &["null_mut", ".as_mut()", "as_mut_ptr()"],
    );
}

#[test]
fn format_os_error_as_a_nul_terminated_string() {
    run_test(
        r#"extern "C" { fn strerror(code: i32) -> *mut i8; }
        unsafe fn print(code: i32) {
            fprintf(stderr, b"%d %s\n\0" as *const u8 as *const i8, code, strerror(code));
        }"#,
        &["from_raw_os_error(code)", "as_bytes_with_nul"],
        &["from_ptr", "strerror(code)"],
    );
}

#[test]
fn resolver_status_uses_gai_error_text_instead_of_errno() {
    run_test(
        r#"extern "C" { fn gai_strerror(code: i32) -> *const i8; }
        unsafe fn print(code: i32) {
            fprintf(stderr, b"%d %s\n\0" as *const u8 as *const i8, code, gai_strerror(code));
        }"#,
        &["::dns_lookup::LookupError::new(code)", "as_bytes_with_nul"],
        &["from_ptr", "gai_strerror(code)", "from_raw_os_error"],
    );
}

#[test]
fn test_fgets_stdin() {
    run_test(
        "
unsafe fn f() {
    let mut buf1: [libc::c_char; 1024] = [0; 1024];
    let mut buf2: [libc::c_char; 1024] = [0; 1024];
    fgets(
        buf1.as_mut_ptr(),
        ::std::mem::size_of::<[libc::c_char; 1024]>() as libc::c_ulong as libc::c_int,
        stdin,
    );
    fgets(
        buf2.as_mut_ptr(),
        ::std::mem::size_of::<[libc::c_char; 1024]>() as libc::c_ulong as libc::c_int,
        stdin,
    );
}",
        &[
            "::proctor_libc::fgets",
            "lock",
            "IsTerminal::is_terminal(&std::io::stdin())",
            "IsTerminal::is_terminal(&std::io::stdout())",
            "Write::flush",
        ],
        &["FILE"],
    );
}

#[test]
fn test_fread() {
    run_test(
        "
unsafe fn f(mut stream: *mut FILE) {
    let mut buf1: [libc::c_char; 16] = [0; 16];
    let mut buf2: [libc::c_char; 16] = [0; 16];
    fread(
        buf1.as_mut_ptr() as *mut libc::c_void,
        1 as libc::c_int as libc::c_ulong,
        16 as libc::c_int as libc::c_ulong,
        stream,
    );
    fread(
        buf2.as_mut_ptr() as *mut libc::c_void,
        1 as libc::c_int as libc::c_ulong,
        16 as libc::c_int as libc::c_ulong,
        stream,
    );
}",
        &["::proctor_libc::fread", "TT", "Read"],
        &["FILE"],
    );
}

#[test]
fn test_fread_stdin() {
    run_test(
        "
unsafe fn f() {
    let mut buf1: [libc::c_char; 16] = [0; 16];
    let mut buf2: [libc::c_char; 16] = [0; 16];
    fread(
        buf1.as_mut_ptr() as *mut libc::c_void,
        1 as libc::c_int as libc::c_ulong,
        16 as libc::c_int as libc::c_ulong,
        stdin,
    );
    fread(
        buf2.as_mut_ptr() as *mut libc::c_void,
        1 as libc::c_int as libc::c_ulong,
        16 as libc::c_int as libc::c_ulong,
        stdin,
    );
}",
        &["::proctor_libc::fread"],
        &[],
    );
}

#[test]
fn test_fprintf() {
    run_test(
        r#"
unsafe fn f(mut stream: *mut FILE) {
    fprintf(stream, b"%d\0" as *const u8 as *const libc::c_char, 0 as libc::c_int);
}"#,
        &["write!", "i32", "TT", "Write"],
        &["fprintf", "%d"],
    );
}

#[test]
fn test_printf_struct_string_key() {
    run_test(
        r#"
#[repr(C)]
#[derive(Clone, Copy)]
struct Entry {
    key: *mut libc::c_char,
    value: libc::c_int,
}
unsafe fn f(mut entry: Entry) {
    printf(
        b"%s %d\0" as *const u8 as *const libc::c_char,
        entry,
        entry.value,
    );
}"#,
        &[
            "std::ffi::CStr::from_ptr((entry).key",
            ".to_bytes_with_nul()",
            "::proctor_libc::printf",
            "Argument::String",
            "Argument::Int",
        ],
        &[".to_str()", "write!"],
    );
}

#[test]
fn rust_printf_does_not_block_stdout_conversion() {
    run_test(
        r#"
unsafe fn show(fmt: &[i8], args: &[proctor_libc::Argument<'_>]) {
    proctor_libc::printf(fmt, args);
    printf(b"%s\0" as *const u8 as *const i8, b"ok\0" as *const u8 as *const i8);
}"#,
        &["proctor_libc::printf(fmt, args)", "::proctor_libc::printf("],
        &["printf(b\"%s"],
    );
}

#[test]
fn printf_borrows_an_offset_in_a_byte_string() {
    run_test(
        r#"
unsafe fn show(i: i64) {
    printf(b"%5.3s\0" as *const u8 as *const i8,
        &*(b"one,two,\0" as *const u8 as *const i8).offset((4*i) as isize) as *const i8);
    printf(b"%s\0" as *const u8 as *const i8,
        (b"abc\0" as *const u8 as *const i8).add(1));
}"#,
        &[
            "cast_slice(&b\"one,two,",
            "cast_slice(&b\"abc",
            "as usize..",
        ],
        &["from_raw_parts", "from_ptr", ".offset(", ".add("],
    );
}

#[test]
fn printf_borrows_nested_conditional_strings() {
    run_test(
        r#"
unsafe fn f(a: bool, b: bool) {
    printf(b"%s\0" as *const u8 as *const i8, if a {
        if b { b"both\0" as *const u8 as *const i8 }
        else { b"first\0" as *const u8 as *const i8 }
    } else { b"no\0" as *const u8 as *const i8 });
}"#,
        &[
            "Argument::String(if a",
            "if b",
            "cast_slice(b\"both",
            "cast_slice(b\"first",
            "cast_slice(b\"no",
        ],
        &["CStr::from_ptr"],
    );
}

#[test]
fn test_printf_local_array_string() {
    run_test(
        r#"
unsafe fn f() {
    let mut buf: [libc::c_char; 10] = [0; 10];
    printf(
        b"%s\n\0" as *const u8 as *const libc::c_char,
        buf.as_mut_ptr(),
    );
}"#,
        &["::proctor_libc::printf(", "Argument::String(&(buf))"],
        &[
            "std::ffi::CStr::from_ptr",
            ".to_str()",
            "write!",
            "mod c_lib",
        ],
    );
}

#[test]
fn test_fprintf_local_array_string() {
    run_test(
        r#"
unsafe fn f(stream: *mut FILE) {
    let mut buf: [libc::c_char; 10] = [0; 10];
    fprintf(
        stream,
        b"%s\n\0" as *const u8 as *const libc::c_char,
        buf.as_mut_ptr(),
    );
}"#,
        &["::proctor_libc::fprintf(", "Argument::String(&(buf))"],
        &[
            "std::ffi::CStr::from_ptr",
            ".to_str()",
            "write!",
            "mod c_lib",
        ],
    );
}

#[test]
fn test_printf_non_utf8_string_and_integer_result() {
    run_test(
        r#"
unsafe fn f() -> i32 {
    printf(b"%s %u\0" as *const u8 as *const i8, b"\xff\0" as *const u8 as *const i8, 3u32)
}"#,
        &[
            "::proctor_libc::printf(",
            "Argument::String",
            r#"b"\xff\0""#,
            "Argument::UInt",
            ".0",
        ],
        &[".to_str()", ".to_string()", "write!", "from_utf8"],
    );
}

#[test]
fn test_fprintf_static_string_format_with_error_indicator() {
    run_test(
        r#"
static mut FORMAT: *const i8 = b"%s\0" as *const u8 as *const i8;
unsafe fn f(mut stream: *mut FILE, s: *const i8) -> i32 {
    let n = fprintf(stream, FORMAT, s);
    if ferror(stream) != 0 { return -1; }
    n
}"#,
        &[
            "::proctor_libc::fprintf(",
            "Argument::String",
            ".to_bytes_with_nul()",
            "___status.is_err()",
        ],
        &[".to_str()", ".to_string()", "write!", "ferror("],
    );
}

#[test]
fn test_printf_literal_percent_and_numbers_stay_in_rust() {
    run_test(
        r#"
unsafe fn f(n: i32) {
    printf(b"%%s %%ls %d\n\0" as *const u8 as *const i8, n);
}"#,
        &["write!", "%s %ls {}"],
        &["proctor_libc", "CStr", ".to_str()"],
    );
}

#[test]
fn test_fprintf_mixed_wide_and_byte_strings_keeps_stream_native() {
    run_test(
        r#"
unsafe fn f(mut stream: *mut FILE, s: *const i8, w: *const wchar_t) {
    fprintf(stream, b"%s %ls\0" as *const u8 as *const i8, s, w);
    fclose(stream);
}"#,
        &["FILE", "fprintf(stream", "fclose(stream)"],
        &["proctor_libc", ".to_str()", "write!"],
    );
}

#[test]
fn test_printf_positional_wide_string_stays_native() {
    run_test(
        r#"
unsafe fn f(s: *const wchar_t) {
    printf(b"%1$10ls\0" as *const u8 as *const i8, s);
}"#,
        &["printf("],
        &["proctor_libc", "write!"],
    );
}

#[test]
fn test_wprintf_wide_string_preserves_character_count() {
    run_test(
        r#"
unsafe fn f(s: *const wchar_t) -> i32 {
    wprintf(
        (*::std::mem::transmute::<&[u8; 16], &[i32; 4]>(b"%\0\0\0l\0\0\0s\0\0\0\0\0\0\0")).as_ptr(),
        s,
    )
}"#,
        &["wprintf("],
        &["proctor_libc", "write!"],
    );
}

#[test]
fn test_wprintf_narrow_string_keeps_locale_conversion_native() {
    run_test(
        r#"
unsafe fn f(s: *const i8) {
    wprintf(
        (*::std::mem::transmute::<&[u8; 12], &[i32; 3]>(b"%\0\0\0s\0\0\0\0\0\0\0")).as_ptr(),
        s,
    );
}"#,
        &["wprintf("],
        &["proctor_libc", ".to_str()", "write!"],
    );
}

#[test]
fn test_wprintf_dynamic_format_stays_native() {
    run_test(
        r#"
unsafe fn f(fmt: *const wchar_t, s: *const i8) -> i32 {
    wprintf(fmt, s)
}"#,
        &["wprintf(fmt, s)"],
        &["proctor_libc", "write!"],
    );
}

#[test]
fn test_fwprintf_keeps_the_stream_native() {
    run_test(
        r#"
extern "C" { fn fwprintf(stream: *mut FILE, fmt: *const wchar_t, ...) -> i32; }
unsafe fn f(mut stream: *mut FILE, fmt: *const wchar_t, s: *const i8) {
    fwprintf(stream, fmt, s);
    fclose(stream);
}"#,
        &["fwprintf(stream, fmt, s)", "fclose(stream)"],
        &["proctor_libc", "write!"],
    );
}

#[test]
fn test_vfprintf() {
    run_test(
        r#"
unsafe extern "C" fn f(
    mut stream: *mut FILE,
    mut fmt: *const libc::c_char,
    mut args: ...
) {
    let mut args_0: ::std::ffi::VaListImpl;
    args_0 = args.clone();
    vfprintf(stream, fmt, args_0.as_va_list());
}"#,
        &["vfprintf(stream, fmt, args_0.as_va_list())", "FILE"],
        &["mod c_lib", "proctor_libc", "std::io::Write"],
    );
}

#[test]
fn test_vprintf() {
    run_test(
        r#"
unsafe extern "C" fn f(mut fmt: *const libc::c_char, mut args: ...) {
    let mut args_0: ::std::ffi::VaListImpl;
    args_0 = args.clone();
    vprintf(fmt, args_0.as_va_list());
}"#,
        &["vprintf(fmt, args_0.as_va_list())"],
        &["mod c_lib", "proctor_libc", "std::io::stdout"],
    );
}

#[test]
fn test_printf_static() {
    run_test(
        r#"
static mut fmt1: [libc::c_char; 4] = unsafe {
    *::std::mem::transmute::<&[u8; 4], &[libc::c_char; 4]>(b"%d\n\0")
};
static mut fmt2: *const libc::c_char = b"%d\n\0" as *const u8 as *const libc::c_char;
unsafe fn f() {
    printf(fmt1.as_ptr(), 1 as libc::c_int);
    printf(fmt2, 1 as libc::c_int);
}"#,
        &["write!"],
        &["printf"],
    );
}

#[test]
fn test_wprintf() {
    run_test(
        r#"
unsafe fn f() {
    let mut s: *const wchar_t = (*::std::mem::transmute::<
        &[u8; 12],
        &[libc::c_int; 3],
    >(b"H\xC5\0\0U\xB1\0\0\0\0\0\0"))
        .as_ptr();
    wprintf(
        (*::std::mem::transmute::<
            &[u8; 20],
            &[libc::c_int; 5],
        >(b"%\0\0\0l\0\0\0s\0\0\0\n\0\0\0\0\0\0\0"))
            .as_ptr(),
        s,
    );
}"#,
        &["write!"],
        &["wprintf"],
    );
}

#[test]
fn test_fprintf_unknown() {
    run_test(
        r#"
static mut s1: *const libc::c_char = b"%d\0" as *const u8 as *const libc::c_char;
unsafe fn f(mut s2: *const libc::c_char) {
    fprintf(stdout, s1, 0 as libc::c_int);
    fprintf(stderr, s2, 0 as libc::c_int);
}"#,
        &["write!", "::proctor_libc::fprintf"],
        &[],
    );
}

#[test]
fn test_printf_unknown() {
    run_test(
        r#"
static mut s1: *const libc::c_char = b"%d\0" as *const u8 as *const libc::c_char;
unsafe fn f(mut s2: *const libc::c_char) {
    printf(s1, 0 as libc::c_int);
    printf(s2, 0 as libc::c_int);
}"#,
        &["write!", "::proctor_libc::printf"],
        &[],
    );
}

#[test]
fn test_printf_typed_arguments() {
    run_test(
        r#"
unsafe fn f(fmt: *const libc::c_char, s: *const i8, p: *mut libc::c_void) -> i32 {
    printf(fmt, -1i32, 2u32, -3i64, 4u64, 5.0f64, s, p)
}"#,
        &[
            "::proctor_libc::printf",
            "Argument::Int(",
            "Argument::UInt(",
            "Argument::Long(",
            "Argument::ULong(",
            "Argument::Double(",
            "Argument::String(",
            "Argument::Pointer(",
            ".to_bytes_with_nul()",
        ],
        &["mod c_lib", "formatting_options", "VaList", ".to_str()"],
    );
}

#[test]
fn test_fprintf_byte_and_pointer_formats() {
    run_test(
        r#"
unsafe fn f(mut stream: *mut FILE, p: *const i8, c: i32) -> i32 {
    fprintf(stream, b"%p %c %.2x\0" as *const u8 as *const i8, p, c, 4u32)
}"#,
        &[
            "::proctor_libc::fprintf",
            "Argument::Pointer",
            "Argument::Int",
            "Argument::UInt",
        ],
        &["mod c_lib", "Argument::String", "as char", "FILE"],
    );
}

#[test]
fn test_printf_integer_derived_format_keeps_native_stream() {
    run_test(
        r#"
unsafe fn f(words: *const i64) {
    printf(*words as *const i8, *words.add(1));
    fputc(10, stdout);
}"#,
        &["printf(*words as *const i8", "fputc(10, stdout)"],
        &["proctor_libc", "std::io::stdout", "mod c_lib", "CStr"],
    );
}

#[test]
fn printf_format_lookup_and_arguments_share_a_word_buffer() {
    run_test(
        r#"
extern "C" { fn lookup(key: usize) -> *const u8; }
unsafe fn f(words: *const i64) {
    printf(lookup(*words.offset(1) as usize) as *const i8, *words.offset(2));
    printf(b"done\n\0" as *const u8 as *const i8);
    fflush(stdout);
}"#,
        &["printf(lookup(", "printf(b\"done", "fflush(stdout)"],
        &["proctor_libc", "std::io::stdout", "CStr"],
    );
}

#[test]
fn fprintf_keeps_wrapped_words_on_their_native_stream() {
    run_test(
        r#"
extern "C" {
    fn lookup(key: usize) -> *const i8;
    fn decode(key: usize) -> usize;
}
unsafe fn f(stream: *mut FILE, words: &[usize]) {
    fprintf(stream, lookup((&words[1..])[0]), decode((&words[2..])[0]));
    fclose(stream);
    printf(b"done\n\0" as *const u8 as *const i8);
}"#,
        &["fprintf(stream, lookup(", "fclose(stream)", "write!"],
        &["::proctor_libc::fprintf", "CStr"],
    );
}

#[test]
fn printf_keeps_words_assigned_through_locals_native() {
    run_test(
        r#"
extern "C" { fn resolve(key: usize) -> *const i8; }
unsafe fn f(words: &[usize], string_arg: bool) -> i32 {
    let mut fmt = std::ptr::null();
    fmt = resolve(words[0]);
    let mut value = words[1];
    if string_arg { value = resolve(value) as usize; }
    printf(fmt, value)
}"#,
        &["printf(fmt, value)"],
        &["proctor_libc", "std::io::stdout", "CStr"],
    );
}

#[test]
fn printf_format_lookup_uses_a_block_local_key() {
    run_test(
        r#"
extern "C" { fn lookup(key: usize) -> *const i8; }
unsafe fn f(words: &[usize]) -> i32 {
    printf({ let key = words[0]; lookup(key) }, words[1])
}"#,
        &["printf({", "lookup(key)"],
        &["proctor_libc", "std::io::stdout", "CStr"],
    );
}

#[test]
fn printf_format_lookup_keeps_typed_arguments() {
    run_test(
        r#"
extern "C" { fn lookup(key: usize) -> *const i8; }
unsafe fn f(keys: &[usize], values: &[usize]) {
    printf(lookup(keys[0]), values[1], keys[2] as i32, 3i64);
}"#,
        &[
            "::proctor_libc::printf",
            "Argument::ULong",
            "Argument::Int",
            "Argument::Long",
        ],
        &["printf(lookup("],
    );
}

#[test]
fn test_printf_precision_bounded_array_without_nul() {
    run_test(
        r#"
unsafe fn f() -> i32 {
    let bytes: [i8; 3] = [65, 66, 67];
    printf(b"%.*s\0" as *const u8 as *const i8, 3i32, bytes.as_ptr())
}"#,
        &["::proctor_libc::printf", "Argument::String(&(bytes))"],
        &["CStr", "from_raw_parts", "mod c_lib"],
    );
}

#[test]
fn test_printf_nested_stream_call() {
    run_test(
        r#"
unsafe fn f(fmt: *const i8) -> i32 {
    printf(fmt, fgetc(stdin))
}"#,
        &[
            "::proctor_libc::printf",
            "Argument::Int",
            "::proctor_libc::fgetc",
        ],
        &["mod c_lib"],
    );
}

#[test]
fn test_printf_width_precision() {
    run_test(
        r#"
unsafe fn f() {
    let mut s: *const libc::c_char = b"hello\0" as *const u8 as *const libc::c_char;
    printf(
        b"%s %2s %.1s %2.1s %*s %.*s %*.1s %2.*s %*.*s %-s %-2s %-.1s %-2.1s %-*s %-.*s %-*.1s %-2.*s %-*.*s\0"
            as *const u8 as *const libc::c_char,
        s,
        s,
        s,
        s,
        2 as libc::c_int,
        s,
        1 as libc::c_int,
        s,
        2 as libc::c_int,
        s,
        1 as libc::c_int,
        s,
        2 as libc::c_int,
        1 as libc::c_int,
        s,
        s,
        s,
        s,
        s,
        2 as libc::c_int,
        s,
        1 as libc::c_int,
        s,
        2 as libc::c_int,
        s,
        1 as libc::c_int,
        s,
        2 as libc::c_int,
        1 as libc::c_int,
        s,
    );
}"#,
        &[
            "::proctor_libc::printf",
            "Argument::Int",
            "Argument::String",
            "___precision_",
        ],
        &["mod c_lib", "std::ffi::CStr::from_bytes_until_nul"],
    );
}

#[test]
fn test_printf_and_fputs_slice_cursor_offset_by_string() {
    run_test(
        r#"
pub mod slice_cursor {
    pub struct SliceCursorMut<'a, T> {
        base: &'a mut [T],
        pos: usize,
    }

    pub struct SliceCursor<'a, T> {
        base: &'a [T],
        pos: usize,
    }

    impl<'a, T> Copy for SliceCursor<'a, T> {}

    impl<'a, T> Clone for SliceCursor<'a, T> {
        fn clone(&self) -> Self {
            *self
        }
    }

    impl<'a, T> SliceCursorMut<'a, T> {
        pub fn offset_by(mut self, offset: isize) -> Self {
            self.pos = self.pos.wrapping_add_signed(offset);
            self
        }

        pub fn as_ptr(&self) -> *const T {
            self.base[self.pos..].as_ptr()
        }

        pub fn as_deref(self) -> SliceCursor<'a, T> {
            SliceCursor { base: self.base, pos: self.pos }
        }

        pub fn as_slice(&self) -> &[T] {
            &self.base[self.pos..]
        }
    }

    impl<'a, T> SliceCursor<'a, T> {
        pub fn offset_by(mut self, offset: isize) -> Self {
            self.pos = self.pos.wrapping_add_signed(offset);
            self
        }

        pub fn as_ptr(&self) -> *const T {
            self.base[self.pos..].as_ptr()
        }

        pub fn as_slice(&self) -> &'a [T] {
            &self.base[self.pos..]
        }
    }
}

unsafe fn f(
    cursor: crate::slice_cursor::SliceCursor<'_, libc::c_char>,
    mut_cursor: crate::slice_cursor::SliceCursorMut<'_, libc::c_char>,
    start: isize,
) {
    printf(
        b"%s %s %.2s\0" as *const u8 as *const libc::c_char,
        cursor.offset_by(start).as_ptr(),
        mut_cursor.offset_by(start).as_ptr(),
        cursor.offset_by(start).as_ptr(),
    );
    fputs(cursor.offset_by(start).as_ptr(), stdout);
}"#,
        &[
            "Argument::String",
            "(cursor.offset_by(start)).as_slice()",
            "(mut_cursor.offset_by(start)).as_deref().as_slice()",
            "::proctor_libc::fputs",
        ],
        &["std::ffi::CStr::from_ptr"],
    );
}

#[test]
fn test_printf_result() {
    run_test(
        r#"
unsafe fn g(mut x: libc::c_int) {}
unsafe fn f() {
    g(printf(b"a\0" as *const u8 as *const libc::c_char));
    printf(b"a\0" as *const u8 as *const libc::c_char);
}"#,
        &["write!"],
        &["printf"],
    );
}

#[test]
fn test_perror() {
    run_test(
        r#"
unsafe fn f() {
    perror(b"a\0" as *const u8 as *const libc::c_char);
}"#,
        &["perror("],
        &["mod c_lib", "rs_perror", "proctor_libc"],
    );
}

#[test]
fn test_fputc() {
    run_test(
        "
unsafe fn f(mut stream: *mut FILE) -> libc::c_int {
    fputc('a' as i32, stream);
    return fputc('b' as i32, stream);
}",
        &["::proctor_libc::fputc", "TT", "Write"],
        &["FILE"],
    );
}

#[test]
fn test_putc() {
    run_test(
        "
unsafe fn f(mut stream: *mut FILE) -> libc::c_int {
    putc('a' as i32, stream);
    return putc('b' as i32, stream);
}",
        &["::proctor_libc::fputc", "TT", "Write"],
        &["FILE"],
    );
}

#[test]
fn test_putchar() {
    run_test(
        "
unsafe fn f() -> libc::c_int {
    putchar('a' as i32);
    return putchar('b' as i32);
}",
        &["::proctor_libc::fputc"],
        &["putchar"],
    );
}

#[test]
fn test_fputs() {
    run_test(
        r#"
unsafe fn f(mut stream: *mut FILE) -> libc::c_int {
    fputs(b"a\0" as *const u8 as *const libc::c_char, stream);
    return fputs(b"b\0" as *const u8 as *const libc::c_char, stream);
}"#,
        &["::proctor_libc::fputs", "TT", "Write"],
        &["FILE"],
    );
}

#[test]
fn test_puts() {
    run_test(
        r#"
unsafe fn f() -> libc::c_int {
    let mut c: [libc::c_char; 2] = [
        'a' as i32 as libc::c_char,
        0 as libc::c_int as libc::c_char,
    ];
    puts(c.as_mut_ptr());
    puts(b"a\0" as *const u8 as *const libc::c_char);
    return puts(c.as_mut_ptr()) + puts(b"b\0" as *const u8 as *const libc::c_char);
}"#,
        &["::proctor_libc::puts"],
        &[],
    );
}

#[test]
fn test_fwrite() {
    run_test(
        r#"
unsafe fn f(mut stream: *mut FILE) {
    fwrite(
        b"a\0" as *const u8 as *const libc::c_char as *const libc::c_void,
        1 as libc::c_int as libc::c_ulong,
        1 as libc::c_int as libc::c_ulong,
        stream,
    );
    fwrite(
        b"b\0" as *const u8 as *const libc::c_char as *const libc::c_void,
        1 as libc::c_int as libc::c_ulong,
        1 as libc::c_int as libc::c_ulong,
        stream,
    );
}"#,
        &["::proctor_libc::fwrite", "TT", "Write"],
        &["FILE"],
    );
}

#[test]
fn test_fwrite_stdout() {
    run_test(
        r#"
unsafe fn f() {
    fwrite(
        b"a\0" as *const u8 as *const libc::c_char as *const libc::c_void,
        1 as libc::c_int as libc::c_ulong,
        1 as libc::c_int as libc::c_ulong,
        stdout,
    );
    fwrite(
        b"b\0" as *const u8 as *const libc::c_char as *const libc::c_void,
        1 as libc::c_int as libc::c_ulong,
        1 as libc::c_int as libc::c_ulong,
        stdout,
    );
}"#,
        &["::proctor_libc::fwrite"],
        &[],
    );
}

#[test]
fn test_fflush() {
    run_test(
        "
unsafe fn f(mut stream: *mut FILE) -> libc::c_int {
    fflush(stream);
    return fflush(stream);
}",
        &["std::io::Write::flush", "TT", "Write"],
        &["FILE"],
    );
}

#[test]
fn test_binary_transfers_check_the_actual_slice_length() {
    run_test(
        r#"
unsafe fn transfer(buf: &mut [i8], n: usize) -> usize {
    let got = fread(buf.as_mut_ptr() as *mut libc::c_void, 1, n as libc::c_ulong, stdin);
    fwrite(buf.as_ptr() as *const libc::c_void, 1, got, stdout) as usize
}"#,
        &[
            "saturating_mul",
            "get_mut(..___len)",
            "get(..___len)",
            "ErrorKind::InvalidInput",
        ],
        &["from_raw_parts", "[..___len]"],
    );
}

#[test]
fn test_binary_element_counts_and_indicators() {
    run_test(
        r#"
unsafe fn f(mut stream: *mut FILE, buf: *mut libc::c_void, size: usize, n: usize) -> bool {
    let read = fread(buf, size as libc::c_ulong, n as libc::c_ulong, stream);
    let eof = feof(stream);
    let error = ferror(stream);
    let written = fwrite(buf, size as libc::c_ulong, read, stdout);
    written == read && error == 0 && eof == 0
}"#,
        &[
            "::proctor_libc::fread",
            "::proctor_libc::fwrite",
            "___v < ___len",
            "___status.is_ok()",
            "___status.is_err()",
            "checked_div(___size).unwrap_or(0) as u64",
            "___len == 0",
        ],
        &["mod c_lib", "FILE"],
    );
}

#[test]
fn test_fgets_eof_on_partial_line() {
    run_test(
        r#"
unsafe fn f(mut stream: *mut FILE) -> i32 {
    let mut buf: [i8; 12] = [0; 12];
    fgets(buf.as_mut_ptr(), 12, stream);
    feof(stream)
}"#,
        &[
            "::proctor_libc::fgets",
            "___reader.limit()",
            "___status.is_ok()",
            "_eof = 1",
        ],
        &["mod c_lib", "FILE"],
    );
}

#[test]
fn test_exit_flushes_rust_stdout_after_status_evaluation() {
    run_test(
        r#"
extern "C" { fn exit(status: i32) -> !; }
unsafe fn status() -> i32 { putchar(65) }
unsafe fn f() -> ! { exit(status()) }
"#,
        &[
            "let ___status = status();",
            "std::io::Write::flush(&mut std::io::stdout())",
            "exit(___status)",
        ],
        &["mod c_lib", "rs_fflush", "std::process::exit"],
    );
}

#[test]
fn test_immediate_exit_and_user_function_do_not_flush() {
    run_test(
        r#"
extern "C" { fn _exit(status: i32) -> !; }
fn exit(status: i32) {}
unsafe fn f() -> ! {
    putchar(65);
    exit(1);
    _exit(2)
}
"#,
        &["exit(1)", "_exit(2)"],
        &["Write::flush", "rs_fflush"],
    );
}

#[test]
fn test_fflush_null_includes_native_streams() {
    run_test(
        r#"
unsafe fn f() -> i32 {
    fflush(0 as *mut FILE);
    fflush(std::ptr::null_mut())
}"#,
        &[
            "Write::flush",
            "std::io::stdout()",
            "std::io::stderr()",
            "fflush(std::ptr::null_mut())",
        ],
        &["rs_fflush", "mod c_lib", "proctor_libc"],
    );
}

#[test]
fn test_clearerr_resets_stdout_error_seen_by_native_stream() {
    run_test(
        r#"
unsafe fn check(mut stream: *mut FILE) -> i32 {
    ferror(stream)
}
unsafe fn output() {
    fputc(1, stdout);
    clearerr(stdout);
}
unsafe fn report() -> i32 {
    check(stdout)
}"#,
        &[
            "STDOUT_ERROR = 1",
            "STDOUT_ERROR = 0",
            "crate::c_lib::STDOUT_ERROR",
        ],
        &["rs_fputc"],
    );
}

#[test]
fn test_fflush_error_indicator() {
    run_test(
        r#"
unsafe fn f(mut stream: *mut FILE) -> i32 {
    if fflush(stream) == 0 { return 0; }
    ferror(stream)
}"#,
        &["std::io::Write::flush", "_error = 1", "-1"],
        &["mod c_lib", "rs_fflush", "proctor_libc"],
    );
}

#[test]
fn test_fseek_returns_status() {
    run_test(
        r#"
unsafe fn f(mut stream: *mut FILE, offset: libc::c_long, whence: i32) -> i32 {
    fseek(stream, offset, whence)
}"#,
        &[
            "::proctor_libc::fseek",
            "SeekFrom::Start",
            "SeekFrom::End",
            "SeekFrom::Current",
            "_ => -1",
        ],
        &["mod c_lib", "FILE"],
    );
}

#[test]
fn test_ftell() {
    run_test(
        "
unsafe fn f(mut stream: *mut FILE) -> libc::c_long {
    ftell(stream);
    return ftell(stream);
}",
        &["::proctor_libc::ftell", "TT", "Seek"],
        &["FILE"],
    );
}

#[test]
fn test_ftello() {
    run_test(
        "
unsafe fn f(mut stream: *mut FILE) -> libc::c_long {
    ftello(stream);
    return ftello(stream);
}",
        &["::proctor_libc::ftell", "TT", "Seek"],
        &["FILE", "ftello"],
    );
}

#[test]
fn test_rewind() {
    run_test(
        "
unsafe fn f(mut stream: *mut FILE) {
    rewind(stream);
    rewind(stream);
}",
        &["::proctor_libc::rewind", "TT", "Seek"],
        &["FILE"],
    );
}

#[test]
fn test_fileno() {
    run_test(
        "
unsafe fn f(mut stream: *mut FILE) -> libc::c_int {
    fileno(stream);
    return fileno(stream);
}",
        &["AsRawFd", "as_raw_fd", "TT"],
        &["FILE", "fileno"],
    );
}

#[test]
fn test_fileno_call() {
    run_test(
        r#"
unsafe fn g(mut stream: *mut FILE) {
    fileno(stream);
}
unsafe fn f() {
    g(stdin);
    g(stdout);
    g(stderr);
    let mut stream0: *mut FILE = fopen(
        b"a\0" as *const u8 as *const libc::c_char,
        b"r\0" as *const u8 as *const libc::c_char,
    );
    g(stream0);
    fclose(stream0);
    let mut stream1: *mut FILE = popen(
        b"ls\0" as *const u8 as *const libc::c_char,
        b"r\0" as *const u8 as *const libc::c_char,
    );
    g(stream1);
    pclose(stream1);
    let mut stream2: *mut FILE = popen(
        b"cat\0" as *const u8 as *const libc::c_char,
        b"w\0" as *const u8 as *const libc::c_char,
    );
    g(stream2);
    pclose(stream2);
}"#,
        &["AsRawFd", "as_raw_fd"],
        &["FILE", "fileno"],
    );
}

#[test]
fn test_fileno_read_call() {
    run_test(
        r#"
unsafe fn g(mut stream: *mut FILE) {
    fileno(stream);
    fgetc(stream);
}
unsafe fn f() {
    g(stdin);
    let mut stream1: *mut FILE = popen(
        b"ls\0" as *const u8 as *const libc::c_char,
        b"r\0" as *const u8 as *const libc::c_char,
    );
    g(stream1);
    g(stream1);
    pclose(stream1);
    let mut stream2: *mut FILE = fopen(
        b"a\0" as *const u8 as *const libc::c_char,
        b"r\0" as *const u8 as *const libc::c_char,
    );
    g(stream2);
    g(stream2);
    fclose(stream2);
}"#,
        &["AsRawFd", "as_raw_fd", "::proctor_libc::fgetc"],
        &["FILE", "fileno"],
    );
}

#[test]
fn test_null_arg() {
    run_test(
        "
unsafe fn g(mut f: *mut FILE) {
    if !f.is_null() {
        fputc('a' as i32, f);
    }
}
unsafe fn f() {
    g(0 as *mut FILE);
}",
        &["None", "is_none"],
        &["0 as", "is_null"],
    );
}

#[test]
fn test_null_mut_arg_infers_stream_type() {
    run_test(
        r#"
unsafe fn close_stream(mut fp: *mut FILE) {
    if !fp.is_null() {
        fclose(fp);
    }
}
unsafe fn f() {
    close_stream(std::ptr::null_mut());
}"#,
        &["close_stream::<std::fs::File>(None)"],
        &["FILE", "null_mut", "fclose"],
    );
}

#[test]
fn test_second_arg() {
    run_test(
        "
unsafe fn f(mut c: libc::c_int, mut stream: *mut FILE) {
    fputc(c, stream);
}",
        &["Write", "TT", "::proctor_libc::fputc"],
        &["FILE"],
    );
}

#[test]
fn test_file_to_void() {
    run_test(
        "
unsafe fn f(mut stream: *mut FILE) {
    let mut p: *mut libc::c_void = stream as *mut libc::c_void;
    fputc('a' as i32, stream);
    putchar('a' as i32);
}",
        &["::proctor_libc::fputc", "FILE"],
        &[],
    );
}

#[test]
fn test_void_to_file() {
    run_test(
        "
unsafe fn f(mut p: *mut libc::c_void) {
    let mut stream: *mut FILE = p as *mut FILE;
    fputc('a' as i32, stream);
    putchar('a' as i32);
}",
        &["::proctor_libc::fputc", "FILE"],
        &[],
    );
}

#[test]
fn test_void_open_1() {
    run_test(
        r#"
unsafe fn g(mut p: *mut libc::c_void) {}
unsafe fn f() {
    let mut stream: *mut FILE = fopen(
        b"a\0" as *const u8 as *const libc::c_char,
        b"w\0" as *const u8 as *const libc::c_char,
    );
    g(stream as *mut libc::c_void);
    fputc('a' as i32, stream);
    putchar('a' as i32);
    fclose(stream);
}"#,
        &["::proctor_libc::fputc", "FILE"],
        &[],
    );
}

#[test]
fn test_void_open_2() {
    run_test(
        r#"
unsafe fn g(mut p: *mut libc::c_void) {}
unsafe fn f() {
    let mut stream: *mut FILE = 0 as *mut FILE;
    g(stream as *mut libc::c_void);
    stream = fopen(
        b"a\0" as *const u8 as *const libc::c_char,
        b"w\0" as *const u8 as *const libc::c_char,
    );
    fputc('a' as i32, stream);
    putchar('a' as i32);
    fclose(stream);
}"#,
        &["::proctor_libc::fputc", "FILE"],
        &[],
    );
}

#[test]
fn test_void_is_null() {
    run_test(
        r#"
unsafe fn f(mut p: *mut libc::c_void) {
    let mut stream: *mut FILE = p as *mut FILE;
    if stream.is_null() {
        return;
    }
    fputc('a' as i32, stream);
    putchar('a' as i32);
}"#,
        &["::proctor_libc::fputc", "FILE"],
        &[],
    );
}

#[test]
fn test_static_void() {
    run_test(
        r#"
static mut stream: *mut FILE = 0 as *const FILE as *mut FILE;
unsafe fn f(mut p: *mut libc::c_void) {
    stream = p as *mut FILE;
    fputc('a' as i32, stream);
    putchar('a' as i32);
}"#,
        &["::proctor_libc::fputc", "FILE"],
        &[],
    );
}

#[test]
fn test_field_void() {
    run_test(
        r#"
#[derive(Copy, Clone)]
#[repr(C)]
struct s {
    stream: *mut FILE,
}
unsafe fn f(mut p: *mut libc::c_void) {
    let mut s: s = s { stream: 0 as *mut FILE };
    s.stream = p as *mut FILE;
    s
        .stream = fopen(
        b"a\0" as *const u8 as *const libc::c_char,
        b"r\0" as *const u8 as *const libc::c_char,
    );
    fgetc(s.stream);
    fclose(s.stream);
    fgetc(stdin);
}"#,
        &["::proctor_libc::fgetc", "FILE"],
        &[],
    );
}

#[test]
fn test_return_void() {
    run_test(
        r#"
unsafe fn f(mut p: *mut libc::c_void) -> *mut FILE {
    getchar();
    let mut stream: *mut FILE = p as *mut FILE;
    return stream;
}"#,
        &["::proctor_libc::fgetc", "FILE"],
        &[],
    );
}

#[test]
fn test_bin_op() {
    run_test(
        r#"
unsafe fn f(mut stream: *mut FILE) {
    if stream == stdout {
        getchar();
        return;
    }
    fputc('a' as i32, stream);
}"#,
        &["::proctor_libc::fgetc", "FILE"],
        &[],
    );
}

#[test]
fn test_vararg_param() {
    run_test(
        r#"
unsafe extern "C" fn f(mut x: libc::c_int, mut args: ...) {
    let mut args_0: ::std::ffi::VaListImpl;
    args_0 = args.clone();
    let mut stream: *mut FILE = args_0.arg::<*mut FILE>();
    fputc(x, stream);
    fputc(x, stdout);
}"#,
        &["::proctor_libc::fputc", "FILE"],
        &[],
    );
}

#[test]
fn test_vararg_call() {
    run_test(
        r#"
unsafe extern "C" fn g(mut x: libc::c_int, mut args: ...) {}
unsafe fn f() {
    let mut stream: *mut FILE = fopen(
        b"a\0" as *const u8 as *const libc::c_char,
        b"r\0" as *const u8 as *const libc::c_char,
    );
    g(0 as libc::c_int, stream);
    fgetc(stream);
    fclose(stream);
    fgetc(stdin);
}"#,
        &["::proctor_libc::fgetc", "FILE"],
        &[],
    );
}

#[test]
fn test_field() {
    run_test(
        r#"
#[derive(Copy, Clone)]
#[repr(C)]
struct s {
    f: *mut FILE,
}
unsafe fn f() {
    let mut s: s = s { f: 0 as *mut FILE };
    s
        .f = fopen(
        b"a\0" as *const u8 as *const libc::c_char,
        b"r\0" as *const u8 as *const libc::c_char,
    );
    fgetc(s.f);
    fgetc(s.f);
    fclose(s.f);
}"#,
        &["File", "open", "::proctor_libc::fgetc", "drop"],
        &["FILE", "fopen", "fclose"],
    );
}

#[test]
fn test_init_stream_field_in_raw_storage() {
    run_test(
        r#"
#[repr(C)]
struct Output {
    stream: *mut FILE,
}
unsafe fn f(outputs: *mut Output, i: isize) {
    (*outputs.offset(i)).stream = std::ptr::null_mut();
    (*outputs.offset(i)).stream = fopen(
        b"a\0" as *const u8 as *const libc::c_char,
        b"w\0" as *const u8 as *const libc::c_char,
    );
    fputc(65, (*outputs.offset(i)).stream);
    fclose((*outputs.offset(i)).stream);
}"#,
        &[
            "BufWriter",
            "std::ptr::write(&raw mut",
            "(*outputs.offset(i)).stream =",
            ".take()",
        ],
        &["FILE", "ptr::write(&mut", ".stream = None"],
    );
}

#[test]
fn test_null_stream_field_through_reference_uses_assignment() {
    run_test(
        r#"
#[repr(C)]
struct Output {
    stream: *mut FILE,
}
unsafe fn f(output: &mut Output) {
    (*output).stream = std::ptr::null_mut();
    (*output).stream = fopen(
        b"a\0" as *const u8 as *const libc::c_char,
        b"w\0" as *const u8 as *const libc::c_char,
    );
    fclose((*output).stream);
}"#,
        &[".stream = None", ".take()"],
        &["FILE", "ptr::write"],
    );
}

#[test]
fn test_field_autoderef_borrowed() {
    run_test(
        r#"
#[derive(Copy, Clone)]
#[repr(C)]
struct s {
    f: *mut FILE,
}
unsafe fn f(mut p: *mut s) {
    let borrowed = p.as_mut().unwrap();
    borrowed.f = fopen(
        b"a\0" as *const u8 as *const libc::c_char,
        b"r\0" as *const u8 as *const libc::c_char,
    );
    if !(borrowed.f).is_null() {
        fgetc(borrowed.f);
        fclose(borrowed.f);
        borrowed.f = std::ptr::null_mut();
    }
}"#,
        &[
            "std::fs::File::open",
            "::proctor_libc::fgetc",
            "drop",
            "is_none",
        ],
        &["FILE", "fopen", "fclose", "is_null"],
    );
}

#[test]
fn test_field_autoderef_borrowed_user_fn() {
    run_test(
        r#"
#[derive(Copy, Clone)]
#[repr(C)]
struct s {
    f: *mut FILE,
}
unsafe fn g(mut stream: *mut FILE) {
    fgetc(stream);
}
unsafe fn f(mut p: *mut s) {
    let borrowed = p.as_mut().unwrap();
    borrowed.f = fopen(
        b"a\0" as *const u8 as *const libc::c_char,
        b"r\0" as *const u8 as *const libc::c_char,
    );
    if !(borrowed.f).is_null() {
        g(borrowed.f);
        g(borrowed.f);
        fclose(borrowed.f);
    }
}"#,
        &["std::fs::File::open", "::proctor_libc::fgetc", "drop"],
        &["FILE", "fopen", "fclose"],
    );
}

#[test]
fn test_field_borrowed() {
    run_test(
        r#"
#[derive(Copy, Clone)]
#[repr(C)]
struct s {
    f: *mut FILE,
}
unsafe fn g(mut s: *mut s) {
    fgetc((*s).f);
    fgetc((*s).f);
}
unsafe fn f() {
    let mut stream: *mut FILE = fopen(
        b"a\0" as *const u8 as *const libc::c_char,
        b"r\0" as *const u8 as *const libc::c_char,
    );
    let mut s: s = s { f: 0 as *mut FILE };
    s.f = stream;
    g(&mut s);
    g(&mut s);
    fclose(stream);
}"#,
        &["File", "open", "::proctor_libc::fgetc", "drop"],
        &["FILE", "fopen", "fclose"],
    );
}

#[test]
fn test_field_borrowed_init() {
    run_test(
        r#"
#[derive(Copy, Clone)]
#[repr(C)]
struct s {
    f: *mut FILE,
}
unsafe fn g(mut s: *mut s) {
    fgetc((*s).f);
    fgetc((*s).f);
}
unsafe fn f() {
    let mut stream: *mut FILE = fopen(
        b"a\0" as *const u8 as *const libc::c_char,
        b"r\0" as *const u8 as *const libc::c_char,
    );
    let mut s: s = {
        let mut init = s { f: stream };
        init
    };
    g(&mut s);
    g(&mut s);
    fclose(stream);
}"#,
        &["File", "open", "::proctor_libc::fgetc", "drop"],
        &["FILE", "fopen", "fclose"],
    );
}

#[test]
fn test_param_arg() {
    run_test(
        r#"
unsafe fn g(mut stream: *mut FILE) {
    fputc('a' as i32, stream);
    fputc('a' as i32, stream);
}
unsafe fn f(mut stream: *mut FILE) {
    g(stream);
    g(stream);
}"#,
        &["::proctor_libc::fputc", "TT", "Write"],
        &["FILE"],
    );
}

#[test]
fn test_std_arg() {
    run_test(
        r#"
unsafe fn g(mut stream: *mut FILE) {
    fputc('a' as i32, stream);
    fputc('a' as i32, stream);
}
unsafe fn f() {
    g(stdout);
    g(stdout);
}"#,
        &["::proctor_libc::fputc", "TT", "Write"],
        &["FILE"],
    );
}

#[test]
fn borrowed_input_tracks_unlocked_indicators_through_read_and_close() {
    let code = r#"
extern "C" {
    fn feof_unlocked(input: *mut FILE) -> i32;
    fn ferror_unlocked(input: *mut FILE) -> i32;
}
unsafe fn rpl_fclose(input: *mut FILE) -> i32 { fclose(input) }
unsafe fn next_byte(input: *mut FILE) -> i32 {
    if feof_unlocked(input) != 0 { return -1; }
    getc_unlocked(input)
}
unsafe fn read() -> bool {
    while feof_unlocked(stdin) == 0 && next_byte(stdin) != -1 {}
    ferror_unlocked(stdin) != 0 || rpl_fclose(stdin) != 0
}
"#;
    run_test(
        code,
        &[
            "::proctor_libc::fgetc",
            "_error",
            "_eof",
            "F_GETFL",
            "Errno::EBADF",
        ],
        &[
            "ferror_unlocked(stdin)",
            "feof_unlocked(stdin)",
            "rpl_fclose(stdin)",
        ],
    );
    run_test(
        &code.replace("while feof", "ungetc(0, stdin); while feof"),
        &[
            "ferror_unlocked(stdin)",
            "feof_unlocked(stdin)",
            "rpl_fclose(stdin)",
        ],
        &["::proctor_libc::fgetc"],
    );
}

#[test]
fn stdin_errors_follow_implicit_and_explicit_reader_arguments() {
    run_test(
        r#"
unsafe fn next_byte(input: *mut FILE) -> i32 { getc_unlocked(input) }
unsafe fn read_byte() -> i32 { next_byte(stdin) }
unsafe fn read() -> bool {
    while read_byte() != -1 {}
    ferror(stdin) != 0
}
"#,
        &["fn read_byte() -> (i32, i32)", "F_GETFL", "_error = 1"],
        &["ferror(stdin)", "getc_unlocked(input)"],
    );
}

#[test]
fn checking_stdin_read_errors_does_not_require_eof_tracking() {
    for read in [
        "fgets(data.as_mut_ptr(), 8, stdin)",
        "fread(data.as_mut_ptr() as *mut libc::c_void, 1, 8, stdin)",
    ] {
        run_test(
            &format!(
                "unsafe fn read() -> i32 {{
                let mut data = [0i8; 8];
                {read};
                ferror(stdin)
            }}"
            ),
            &["F_GETFL", "Errno::EBADF"],
            &["___reader.limit()", "ferror(stdin)"],
        );
    }
}

#[test]
fn test_ferror() {
    run_test(
        r#"
unsafe fn f() {
    let mut stream: *mut FILE = fopen(
        b"a\0" as *const u8 as *const libc::c_char,
        b"r\0" as *const u8 as *const libc::c_char,
    );
    fgetc(stream);
    if ferror(stream) != 0 {
        clearerr(stream);
    }
    fclose(stream);
}"#,
        &["::proctor_libc::fgetc", "_error ="],
        &["FILE", "ferror", "F_GETFL"],
    );
}

#[test]
fn test_feof() {
    run_test(
        r#"
unsafe fn f() {
    let mut stream: *mut FILE = fopen(
        b"a\0" as *const u8 as *const libc::c_char,
        b"r\0" as *const u8 as *const libc::c_char,
    );
    fgetc(stream);
    if feof(stream) != 0 {
        clearerr(stream);
    }
    fclose(stream);
}"#,
        &["::proctor_libc::fgetc", "_eof ="],
        &["FILE", "feof"],
    );
}

#[test]
fn test_ferror_return() {
    run_test(
        r#"
unsafe fn g(mut stream: *mut FILE) {
    if fgetc(stream) != 0 {
        return;
    }
    fgetc(stream);
}
unsafe fn f() {
    let mut stream: *mut FILE = fopen(
        b"a\0" as *const u8 as *const libc::c_char,
        b"r\0" as *const u8 as *const libc::c_char,
    );
    g(stream);
    if ferror(stream) != 0 {
        clearerr(stream);
    }
    fclose(stream);
}"#,
        &["::proctor_libc::fgetc", "_error ="],
        &["FILE", "ferror"],
    );
}

#[test]
fn test_ferror_feof_return() {
    run_test(
        r#"
unsafe fn g(mut stream: *mut FILE) {
    if fgetc(stream) != 0 {
        return;
    }
    fgetc(stream);
}
unsafe fn f() {
    let mut stream: *mut FILE = fopen(
        b"a\0" as *const u8 as *const libc::c_char,
        b"r\0" as *const u8 as *const libc::c_char,
    );
    g(stream);
    if ferror(stream) != 0 {
        clearerr(stream);
    }
    if feof(stream) != 0 {
        clearerr(stream);
    }
    fclose(stream);
}"#,
        &["::proctor_libc::fgetc", "_error =", "_eof ="],
        &["FILE", "ferror", "feof"],
    );
}

#[test]
fn test_ferror_feof_orig_return() {
    run_test(
        r#"
unsafe fn h(mut x: libc::c_int) {}
unsafe fn g(mut stream: *mut FILE) -> libc::c_int {
    if fgetc(stream) != 0 {
        return 0 as libc::c_int;
    }
    fgetc(stream);
    return 1 as libc::c_int;
}
unsafe fn f() {
    let mut stream: *mut FILE = fopen(
        b"a\0" as *const u8 as *const libc::c_char,
        b"r\0" as *const u8 as *const libc::c_char,
    );
    let mut x: libc::c_int = g(stream);
    h(x);
    if ferror(stream) != 0 {
        clearerr(stream);
    }
    if feof(stream) != 0 {
        clearerr(stream);
    }
    fclose(stream);
}"#,
        &["::proctor_libc::fgetc", "_error =", "_eof ="],
        &["FILE", "ferror", "feof"],
    );
}

#[test]
fn test_ferror_param() {
    run_test(
        r#"
unsafe fn g(mut stream: *mut FILE) {
    if ferror(stream) != 0 {
        clearerr(stream);
    }
}
unsafe fn f() {
    let mut stream: *mut FILE = fopen(
        b"a\0" as *const u8 as *const libc::c_char,
        b"r\0" as *const u8 as *const libc::c_char,
    );
    fgetc(stream);
    g(stream);
    fclose(stream);
}"#,
        &["::proctor_libc::fgetc", "_error =", "_error: i32"],
        &["FILE", "ferror"],
    );
}

#[test]
fn test_ferror_feof_param() {
    run_test(
        r#"
unsafe fn g(mut stream: *mut FILE) {
    if ferror(stream) != 0 {
        clearerr(stream);
    } else if feof(stream) != 0 {
        clearerr(stream);
    }
}
unsafe fn f() {
    let mut stream: *mut FILE = fopen(
        b"a\0" as *const u8 as *const libc::c_char,
        b"r\0" as *const u8 as *const libc::c_char,
    );
    fgetc(stream);
    g(stream);
    fclose(stream);
}"#,
        &[
            "::proctor_libc::fgetc",
            "_error =",
            "_eof =",
            "_error: i32",
            "_eof: i32",
        ],
        &["FILE", "ferror", "feof"],
    );
}

#[test]
fn test_static() {
    run_test(
        r#"
static mut stream: *mut FILE = 0 as *const FILE as *mut FILE;
unsafe fn f() {
    stream = fopen(
        b"a\0" as *const u8 as *const libc::c_char,
        b"r\0" as *const u8 as *const libc::c_char,
    );
    fgetc(stream);
    fgetc(stream);
    fclose(stream);
}"#,
        &["::proctor_libc::fgetc", "drop"],
        &["FILE", "fclose"],
    );
}

#[test]
fn test_read_write() {
    run_test(
        r#"
unsafe fn f() {
    let mut stream: *mut FILE = fopen(
        b"a\0" as *const u8 as *const libc::c_char,
        b"w+\0" as *const u8 as *const libc::c_char,
    );
    let mut c: libc::c_int = fgetc(stream);
    fputc(c, stream);
    fclose(stream);
}"#,
        &[
            "File",
            "::proctor_libc::fgetc",
            "::proctor_libc::fputc",
            "drop",
        ],
        &["FILE", "fclose"],
    );
}

#[test]
fn test_read_box() {
    run_test(
        r#"
unsafe fn f(mut x: libc::c_int) {
    let mut stream: *mut FILE = 0 as *mut FILE;
    if x != 0 {
        stream = fopen(
            b"a\0" as *const u8 as *const libc::c_char,
            b"r\0" as *const u8 as *const libc::c_char,
        );
    } else {
        stream = popen(
            b"ls\0" as *const u8 as *const libc::c_char,
            b"r\0" as *const u8 as *const libc::c_char,
        );
    }
    fgetc(stream);
    fgetc(stream);
    if x != 0 {
        fclose(stream);
    } else {
        pclose(stream);
    }
}"#,
        &["Box", "::proctor_libc::fgetc", "drop"],
        &["FILE", "fopen", "popen", "fclose"],
    );
}

#[test]
fn test_buf_read_box() {
    run_test(
        r#"
unsafe fn f(mut x: libc::c_int) {
    let mut stream: *mut FILE = 0 as *mut FILE;
    if x != 0 {
        stream = stdin;
    } else {
        stream = fopen(
            b"a\0" as *const u8 as *const libc::c_char,
            b"r\0" as *const u8 as *const libc::c_char,
        );
    }
    fscanf(
        stream,
        b"%d\0" as *const u8 as *const libc::c_char,
        &mut x as *mut libc::c_int,
    );
    fscanf(
        stream,
        b"%d\0" as *const u8 as *const libc::c_char,
        &mut x as *mut libc::c_int,
    );
    fclose(stream);
}"#,
        &["Box", "BufRead", "drop"],
        &["FILE", "fopen", "fscanf", "fclose"],
    );
}

#[test]
fn test_read_fd_box() {
    run_test(
        r#"
unsafe fn f(mut x: libc::c_int) {
    let mut stream: *mut FILE = 0 as *mut FILE;
    if x != 0 {
        stream = fopen(
            b"a\0" as *const u8 as *const libc::c_char,
            b"r\0" as *const u8 as *const libc::c_char,
        );
    } else {
        stream = popen(
            b"ls\0" as *const u8 as *const libc::c_char,
            b"r\0" as *const u8 as *const libc::c_char,
        );
    }
    fgetc(stream);
    fgetc(stream);
    fileno(stream);
    fileno(stream);
    if x != 0 {
        fclose(stream);
    } else {
        pclose(stream);
    }
}"#,
        &["Box", "::proctor_libc::fgetc", "drop"],
        &["FILE", "fopen", "popen", "fileno", "fclose"],
    );
}

#[test]
fn local_writer_can_own_stderr_or_a_file_across_calls() {
    run_test(
        r#"
unsafe fn emit(stream: *mut FILE) { fputc(65, stream); }
unsafe fn write(path: *const i8, use_file: bool) {
    let mut out = stderr;
    if use_file {
        out = fopen(path, b"w\0".as_ptr() as *const i8);
        if out.is_null() { return; }
    }
    emit(out);
    fflush(out);
}
"#,
        &[
            "Box<dyn std::io::Write>",
            "(out).as_mut()",
            "std::io::Write::flush",
        ],
        &["Box::leak", "*mut dyn", "FILE"],
    );
}

#[test]
fn global_writer_borrows_across_calls() {
    run_test(
        r#"
static mut OUT: *mut FILE = 0 as *const FILE as *mut FILE;
unsafe fn setup(path: *const i8) {
    OUT = stderr;
    if !path.is_null() {
        OUT = fopen(path, b"w\0".as_ptr() as *const i8);
        if OUT.is_null() { return; }
    }
}
unsafe fn emit(stream: *mut FILE) { fputc(65, stream); }
unsafe fn write() {
    emit(OUT);
    fflush(OUT);
}
"#,
        &[
            "Option<Box<dyn std::io::Write>>",
            "(OUT).as_mut()",
            "std::io::Write::flush",
        ],
        &["Box::leak", "*mut dyn", "FILE"],
    );
}

#[test]
fn test_stdout_stderr() {
    run_test(
        r#"
unsafe fn f(mut x: libc::c_int) {
    let mut stream: *mut FILE = if x != 0 { stdout } else { stderr };
    fputc('a' as i32, stream);
    fputc('a' as i32, stream);
}"#,
        &["Box", "::proctor_libc::fputc"],
        &["FILE"],
    );
}

#[test]
fn test_fopen_non_lit_mode() {
    run_test(
        r#"
unsafe fn f(mut mode: *const libc::c_char) {
    let mut stream: *mut FILE = fopen(b"a\0" as *const u8 as *const libc::c_char, mode);
    fgetc(stream);
    fgetc(stream);
    fclose(stream);
}"#,
        &["::proctor_libc::fgetc", "crate::c_lib::rs_fopen", "drop"],
        &["FILE", "fclose"],
    );
}

#[test]
fn test_tmpfile() {
    run_test(
        r#"
unsafe fn f() {
    let mut stream: *mut FILE = tmpfile();
    fputc('a' as i32, stream);
    fputc('a' as i32, stream);
    fclose(stream);
}"#,
        &["tempfile", "::proctor_libc::fputc", "drop"],
        &["FILE", "tmpfile", "fclose"],
    );
}

#[test]
fn test_fdopen() {
    run_test(
        r#"
unsafe fn f() {
    let mut fd: libc::c_int = open(
        b"a\0" as *const u8 as *const libc::c_char,
        0 as libc::c_int,
    );
    let mut stream: *mut FILE = fdopen(fd, b"r\0" as *const u8 as *const libc::c_char);
    fgetc(stream);
    fgetc(stream);
    fclose(stream);
}"#,
        &[
            "::proctor_libc::fgetc",
            "drop",
            "::nix::fcntl::open",
            "fd.take()",
        ],
        &["FILE", "fdopen", "fclose", "from_raw_fd"],
    );
}

#[test]
fn test_fclose() {
    run_test(
        r#"
#[derive(Copy, Clone)]
#[repr(C)]
struct s {
    stream: *mut FILE,
}
static mut stream0: *mut FILE = 0 as *const FILE as *mut FILE;
unsafe fn f() {
    let mut stream0_0: *mut FILE = fopen(
        b"a\0" as *const u8 as *const libc::c_char,
        b"r\0" as *const u8 as *const libc::c_char,
    );
    fgetc(stream0_0);
    fgetc(stream0_0);
    fclose(stream0_0);
    let mut stream1: *mut FILE = fopen(
        b"a\0" as *const u8 as *const libc::c_char,
        b"r\0" as *const u8 as *const libc::c_char,
    );
    fgetc(stream1);
    fgetc(stream1);
    fclose(stream1);
    let mut s: *mut s = malloc(::std::mem::size_of::<s>() as libc::c_ulong) as *mut s;
    (*s)
        .stream = fopen(
        b"a\0" as *const u8 as *const libc::c_char,
        b"r\0" as *const u8 as *const libc::c_char,
    );
    fgetc((*s).stream);
    fgetc((*s).stream);
    fclose((*s).stream);
}"#,
        &["::proctor_libc::fgetc", "drop"],
        &["FILE", "fopen", "fclose"],
    );
}

#[test]
fn test_return_close() {
    run_test(
        r#"
unsafe fn g() -> *mut FILE {
    let mut stream: *mut FILE = fopen(
        b"a\0" as *const u8 as *const libc::c_char,
        b"r\0" as *const u8 as *const libc::c_char,
    );
    return stream;
}
unsafe fn f() {
    let mut stream: *mut FILE = g();
    fgetc(stream);
    fgetc(stream);
    fclose(stream);
}"#,
        &["::proctor_libc::fgetc", "drop"],
        &["FILE", "fopen", "fclose"],
    );
}

#[test]
fn test_return_read_close() {
    run_test(
        r#"
unsafe fn g() -> *mut FILE {
    let mut stream: *mut FILE = fopen(
        b"a\0" as *const u8 as *const libc::c_char,
        b"r\0" as *const u8 as *const libc::c_char,
    );
    fgetc(stream);
    return stream;
}
unsafe fn f() {
    let mut stream: *mut FILE = g();
    fclose(stream);
}"#,
        &["::proctor_libc::fgetc", "into_inner", "drop"],
        &["FILE", "fopen", "fclose"],
    );
}

#[test]
fn test_return_write_close() {
    run_test(
        r#"
unsafe fn g() -> *mut FILE {
    let mut stream: *mut FILE = fopen(
        b"a\0" as *const u8 as *const libc::c_char,
        b"w\0" as *const u8 as *const libc::c_char,
    );
    fputc(0, stream);
    return stream;
}
unsafe fn f() {
    let mut stream: *mut FILE = g();
    fclose(stream);
}"#,
        &["::proctor_libc::fputc", "into_inner", "drop"],
        &["FILE", "fopen", "fclose"],
    );
}

#[test]
fn test_return_box_close() {
    run_test(
        r#"
unsafe fn g(mut x: libc::c_int) -> *mut FILE {
    let mut stream: *mut FILE = if x != 0 {
        fopen(
            b"a\0" as *const u8 as *const libc::c_char,
            b"r\0" as *const u8 as *const libc::c_char,
        )
    } else {
        popen(
            b"ls\0" as *const u8 as *const libc::c_char,
            b"r\0" as *const u8 as *const libc::c_char,
        )
    };
    return stream;
}
unsafe fn f(mut x: libc::c_int) {
    let mut stream: *mut FILE = g(x);
    fgetc(stream);
    fgetc(stream);
    if x != 0 {
        fclose(stream);
    } else {
        pclose(stream);
    }
}"#,
        &["::proctor_libc::fgetc", "drop"],
        &["FILE", "fopen", "fclose"],
    );
}

#[test]
fn test_return_not_close() {
    run_test(
        r#"
unsafe fn f(mut x: libc::c_int) -> *mut FILE {
    let mut stream: *mut FILE = 0 as *mut FILE;
    if x != 0 {
        stream = stdin;
    } else {
        stream = fopen(
            b"a\0" as *const u8 as *const libc::c_char,
            b"r\0" as *const u8 as *const libc::c_char,
        );
    }
    return stream;
}"#,
        &["File", "std::io::stdin"],
        &["FILE", "fopen"],
    );
}

#[test]
fn test_return_static() {
    run_test(
        r#"
static mut stream: *mut FILE = 0 as *const FILE as *mut FILE;
unsafe fn g() -> *mut FILE {
    return stream;
}
unsafe fn f() {
    stream = stdout;
    fputc('a' as i32, stream);
    fputc('b' as i32, stream);
}"#,
        &["::proctor_libc::fputc"],
        &["FILE"],
    );
}

#[test]
fn test_param_static() {
    run_test(
        r#"
static mut stream: *mut FILE = 0 as *const FILE as *mut FILE;
unsafe fn g(mut s: *mut FILE) {
    stream = s;
}
unsafe fn f() {
    stream = stdout;
    fputc('a' as i32, stream);
}"#,
        &["::proctor_libc::fputc"],
        &["FILE"],
    );
}

#[test]
fn test_param_field() {
    run_test(
        r#"
#[derive(Copy, Clone)]
#[repr(C)]
struct s {
    stream: *mut FILE,
}
unsafe fn g(mut stream: *mut FILE) -> *mut s {
    let mut s: *mut s = malloc(::std::mem::size_of::<s>() as libc::c_ulong) as *mut s;
    (*s).stream = stream;
    return s;
}
unsafe fn f() {
    let mut stream: *mut FILE = fopen(
        b"a\0" as *const u8 as *const libc::c_char,
        b"w\0" as *const u8 as *const libc::c_char,
    );
    let mut s: *mut s = g(stream);
    fputc('a' as i32, (*s).stream);
    fputc('b' as i32, (*s).stream);
    fclose((*s).stream);
}"#,
        &["::proctor_libc::fputc"],
        &["FILE"],
    );
}

#[test]
fn test_param_field_std() {
    run_test(
        r#"
#[derive(Copy, Clone)]
#[repr(C)]
struct s {
    stream: *mut FILE,
}
unsafe fn g(mut s: *mut s, mut stream: *mut FILE) {
    (*s).stream = stream;
}
unsafe fn f() {
    let mut s: s = s { stream: 0 as *mut FILE };
    g(&mut s, stdout);
    fputc('a' as i32, s.stream);
    fputc('b' as i32, s.stream);
}"#,
        &["::proctor_libc::fputc"],
        &["FILE"],
    );
}

#[test]
fn test_param_ptr_field() {
    run_test(
        r#"
#[derive(Copy, Clone)]
#[repr(C)]
struct s {
    stream: *mut FILE,
}
unsafe fn g(mut stream: *mut FILE) -> *mut s {
    let mut s: *mut s = malloc(::std::mem::size_of::<s>() as libc::c_ulong) as *mut s;
    (*s).stream = stream;
    return s;
}
unsafe fn f() {
    let mut stream: *mut FILE = fopen(
        b"a\0" as *const u8 as *const libc::c_char,
        b"w\0" as *const u8 as *const libc::c_char,
    );
    let mut s: *mut s = g(stream);
    fputc('a' as i32, (*s).stream);
    fputc('b' as i32, (*s).stream);
    fclose(stream);
}"#,
        &["::proctor_libc::fputc"],
        &["FILE"],
    );
}

#[test]
fn test_param_box_dyn_field() {
    run_test(
        r#"
#[derive(Copy, Clone)]
#[repr(C)]
struct s {
    stream: *mut FILE,
}
unsafe fn g(mut s: *mut s, mut stream: *mut FILE) {
    (*s).stream = stream;
}
unsafe fn f() {
    let mut stream: *mut FILE = fopen(
        b"a\0" as *const u8 as *const libc::c_char,
        b"w\0" as *const u8 as *const libc::c_char,
    );
    let mut s: s = s { stream: 0 as *mut FILE };
    g(&mut s, stream);
    fputc('a' as i32, s.stream);
    fputc('b' as i32, s.stream);
    fclose(s.stream);
    g(&mut s, stdout);
    fputc('a' as i32, s.stream);
    fputc('b' as i32, s.stream);
}"#,
        &["::proctor_libc::fputc"],
        &["FILE"],
    );
}

#[test]
fn test_param_ptr_dyn_field() {
    run_test(
        r#"
#[derive(Copy, Clone)]
#[repr(C)]
struct s {
    stream: *mut FILE,
}
unsafe fn g(mut s: *mut s, mut stream: *mut FILE) {
    (*s).stream = stream;
}
unsafe fn f() {
    let mut stream: *mut FILE = fopen(
        b"a\0" as *const u8 as *const libc::c_char,
        b"w\0" as *const u8 as *const libc::c_char,
    );
    let mut s: s = s { stream: 0 as *mut FILE };
    g(&mut s, stream);
    fputc('a' as i32, s.stream);
    fputc('b' as i32, s.stream);
    fclose(stream);
    g(&mut s, stdout);
    fputc('a' as i32, s.stream);
    fputc('b' as i32, s.stream);
}"#,
        &["::proctor_libc::fputc"],
        &["FILE"],
    );
}

#[test]
fn test_param_ptr_dyn_field_box() {
    run_test(
        r#"
#[derive(Copy, Clone)]
#[repr(C)]
struct s {
    stream: *mut FILE,
}
unsafe fn g(mut s: *mut s, mut stream: *mut FILE) {
    (*s).stream = stream;
}
unsafe fn f(mut x: libc::c_int) {
    let mut stream: *mut FILE = 0 as *mut FILE;
    if x != 0 {
        stream = fopen(
            b"a\0" as *const u8 as *const libc::c_char,
            b"r\0" as *const u8 as *const libc::c_char,
        );
    } else {
        stream = stdin;
    }
    let mut s: s = s { stream: 0 as *mut FILE };
    g(&mut s, stream);
    fgetc(s.stream);
    fgetc(s.stream);
    fclose(stream);
}"#,
        &["::proctor_libc::fgetc"],
        &["FILE"],
    );
}

#[test]
fn test_assign_if_field() {
    run_test(
        r#"
#[derive(Copy, Clone)]
#[repr(C)]
struct s {
    stream: *mut FILE,
}
unsafe fn g(mut s: *mut s) {
    (*s).stream = stdout;
}
unsafe fn f(mut x: libc::c_int, mut s: *const s) {
    let mut stream: *mut FILE = if x != 0 { (*s).stream } else { stdout };
    fputc('a' as i32, stream);
    fputc('b' as i32, stream);
}"#,
        &["::proctor_libc::fputc"],
        &["FILE"],
    );
}

#[test]
fn test_copy() {
    run_test(
        r#"
#[derive(Copy, Clone)]
#[repr(C)]
struct s {
    stream: *mut FILE,
}
#[derive(Copy, Clone)]
#[repr(C)]
struct t {
    stream: *mut FILE,
}
unsafe fn f(mut x: libc::c_int) {
    let mut stream: *mut FILE = fopen(
        b"a\0" as *const u8 as *const libc::c_char,
        b"r\0" as *const u8 as *const libc::c_char,
    );
    let mut s: s = s { stream: 0 as *mut FILE };
    s.stream = stream;
    fgetc(s.stream);
    fgetc(s.stream);
    let mut t: t = t { stream: 0 as *mut FILE };
    t.stream = stream;
    fgetc(t.stream);
    fgetc(t.stream);
    fclose(t.stream);
}"#,
        &["::proctor_libc::fgetc", "Copy", "Clone"],
        &["FILE"],
    );
}

#[test]
fn test_copy_dependency() {
    run_test(
        r#"
#[derive(Copy, Clone)]
#[repr(C)]
struct s {
    stream: *mut FILE,
}
#[derive(Copy, Clone)]
#[repr(C)]
struct t {
    s: s,
}
#[derive(Copy, Clone)]
#[repr(C)]
struct r {
    t: *mut t,
}
unsafe fn f(mut x: libc::c_int) {
    let mut stream: *mut FILE = fopen(
        b"a\0" as *const u8 as *const libc::c_char,
        b"r\0" as *const u8 as *const libc::c_char,
    );
    let mut t: t = t {
        s: s { stream: 0 as *mut FILE },
    };
    let mut r: r = r { t: 0 as *mut t };
    r.t = &mut t;
    (*r.t).s.stream = stream;
    fgetc((*r.t).s.stream);
    fgetc((*r.t).s.stream);
    fclose((*r.t).s.stream);
}"#,
        &["::proctor_libc::fgetc", "Copy", "Clone"],
        &["FILE"],
    );
}

#[test]
fn test_bitfield() {
    run_test(
        r#"
#[derive(Copy, Clone)]
#[repr(C)]
struct s {
    x: [u8; 1],
    c2rust_padding: [u8; 7],
    stream: *mut FILE,
}
#[automatically_derived]
impl s {
    pub fn set_x(&mut self, int: libc::c_int) {
        use c2rust_bitfields::FieldType;
        let field = &mut self.x;
        let (lhs_bit, rhs_bit) = (0usize, 0usize);
        int.set_field(field, (lhs_bit, rhs_bit));
    }
    pub fn x(&self) -> libc::c_int {
        use c2rust_bitfields::FieldType;
        type IntType = libc::c_int;
        let field = &self.x;
        let (lhs_bit, rhs_bit) = (0usize, 0usize);
        <IntType as FieldType>::get_field(field, (lhs_bit, rhs_bit))
    }
}
unsafe fn f(mut x: libc::c_int) {
    let mut stream: *mut FILE = fopen(
        b"a\0" as *const u8 as *const libc::c_char,
        b"r\0" as *const u8 as *const libc::c_char,
    );
    let mut s: s = s {
        x: [0; 1],
        c2rust_padding: [0; 7],
        stream: 0 as *mut FILE,
    };
    s.stream = stream;
    fgetc(s.stream);
    fgetc(s.stream);
    fclose(s.stream);
}"#,
        &["::proctor_libc::fgetc"],
        &["FILE", "Copy", "Clone"],
    );
}

#[test]
fn test_union() {
    run_test(
        r#"
#[derive(Copy, Clone)]
#[repr(C)]
union u {
    x: libc::c_int,
    stream: *mut FILE,
}
unsafe fn f(mut x: libc::c_int) {
    let mut stream: *mut FILE = fopen(
        b"a\0" as *const u8 as *const libc::c_char,
        b"r\0" as *const u8 as *const libc::c_char,
    );
    let mut u: u = u { x: 0 };
    u.stream = stream;
    fgetc(u.stream);
    fgetc(u.stream);
    fclose(u.stream);
}"#,
        &["::proctor_libc::fgetc"],
        &["FILE"],
    );
}

#[test]
fn test_file_not_closed() {
    run_test(
        r#"
unsafe fn f() {
    let mut stream: *mut FILE = fopen(
        b"a\0" as *const u8 as *const libc::c_char,
        b"r\0" as *const u8 as *const libc::c_char,
    );
    fgetc(stream);
    fgetc(stream);
}"#,
        &["::proctor_libc::fgetc"],
        &["FILE"],
    );
}

#[test]
fn test_param_assign() {
    run_test(
        r#"
unsafe fn g(mut stream: *mut FILE) {
    if stream.is_null() {
        stream = fopen(
            b"a\0" as *const u8 as *const libc::c_char,
            b"r\0" as *const u8 as *const libc::c_char,
        );
    }
    fgetc(stream);
    fgetc(stream);
    fclose(stream);
}
unsafe fn f() {
    g(0 as *mut FILE);
    g(
        fopen(
            b"a\0" as *const u8 as *const libc::c_char,
            b"r\0" as *const u8 as *const libc::c_char,
        ),
    );
}"#,
        &["::proctor_libc::fgetc"],
        &["FILE"],
    );
}

#[test]
fn test_param_assign_std() {
    run_test(
        r#"
unsafe fn g(mut stream: *mut FILE) {
    if stream.is_null() {
        stream = stdin;
    }
    fgetc(stream);
    fgetc(stream);
}
unsafe fn f() {
    g(0 as *mut FILE);
    g(stdin);
}"#,
        &["::proctor_libc::fgetc"],
        &["FILE"],
    );
}

#[test]
fn test_param_assign_static() {
    run_test(
        r#"
static mut stream0: *mut FILE = 0 as *const FILE as *mut FILE;
unsafe fn g(mut stream: *mut FILE) {
    if stream.is_null() {
        stream = stream0;
    }
    fgetc(stream);
    fgetc(stream);
}
unsafe fn f() {
    stream0 = stdin;
    g(0 as *mut FILE);
}"#,
        &["::proctor_libc::fgetc"],
        &["FILE"],
    );
}

#[test]
fn test_static_consume() {
    run_test(
        r#"
static mut stream0: *mut FILE = 0 as *const FILE as *mut FILE;
unsafe fn g(mut stream: *mut FILE) {
    fclose(stream);
}
unsafe fn f() {
    stream0 = fopen(
        b"a\0" as *const u8 as *const libc::c_char,
        b"r\0" as *const u8 as *const libc::c_char,
    );
    fgetc(stream0);
    fgetc(stream0);
    g(stream0);
}"#,
        &["::proctor_libc::fgetc", "drop"],
        &["FILE", "fclose"],
    );
}

#[test]
fn test_buf_read_write() {
    run_test(
        r#"
unsafe fn g(mut mode: *const libc::c_char) -> *mut FILE {
    return fopen(b"a\0" as *const u8 as *const libc::c_char, mode);
}
unsafe fn f(mut x: libc::c_int) {
    if x != 0 {
        let mut stream0: *mut FILE = g(b"r\0" as *const u8 as *const libc::c_char);
        fscanf(
            stream0,
            b"%d\0" as *const u8 as *const libc::c_char,
            &mut x as *mut libc::c_int,
        );
        fscanf(
            stream0,
            b"%d\0" as *const u8 as *const libc::c_char,
            &mut x as *mut libc::c_int,
        );
        fclose(stream0);
    } else {
        let mut stream1: *mut FILE = g(b"w\0" as *const u8 as *const libc::c_char);
        fputc('a' as i32, stream1);
        fputc('a' as i32, stream1);
        fclose(stream1);
    };
}"#,
        &[
            "BufRead",
            "::xj_scanf::brscanf(",
            "::proctor_libc::fputc",
            "crate::c_lib::rs_fopen",
        ],
        &["FILE", "fscanf", "fclose"],
    );
}

#[test]
fn test_fn_ptr_void_arg() {
    run_test(
        r#"
static mut h: Option::<unsafe fn(*mut FILE) -> ()> = None;
unsafe fn g(mut stream: *mut FILE) {
    fgetc(stream);
    getchar();
}
unsafe fn f(mut p: *mut libc::c_void) {
    h = Some(g as unsafe fn(*mut FILE) -> ());
    let mut stream: *mut FILE = p as *mut FILE;
    h.unwrap()(p as *mut FILE);
}"#,
        &["::proctor_libc::fgetc", "FILE"],
        &["getchar"],
    );
}

#[test]
fn test_api_fn_ptr() {
    run_test(
        r#"
unsafe fn f() {
    let mut stream: *mut FILE = fopen(
        b"a\0" as *const u8 as *const libc::c_char,
        b"r\0" as *const u8 as *const libc::c_char,
    );
    let mut g: Option::<unsafe extern "C" fn(*mut FILE) -> libc::c_int> = Some(
        fgetc as unsafe extern "C" fn(*mut FILE) -> libc::c_int,
    );
    g.unwrap()(stream);
    fclose(stream);
    getchar();
}"#,
        &["::proctor_libc::fgetc", "FILE"],
        &["getchar"],
    );
}

#[test]
fn test_flockfile_file() {
    run_test(
        r#"
unsafe fn f() {
    let mut stream: *mut FILE = fopen(
        b"a\0" as *const u8 as *const libc::c_char,
        b"w\0" as *const u8 as *const libc::c_char,
    );
    flockfile(stream);
    fputc('a' as i32, stream);
    fputc('b' as i32, stream);
    funlockfile(stream);
    fclose(stream);
}"#,
        &["::proctor_libc::fputc", "lock", "unlock"],
        &["flockfile", "funlockfile"],
    );
}

#[test]
fn test_flockfile_std() {
    run_test(
        r#"
unsafe fn f() {
    flockfile(stderr);
    fputc('a' as i32, stderr);
    fputc('b' as i32, stderr);
    funlockfile(stderr);
}"#,
        &["::proctor_libc::fputc", "lock", "drop"],
        &["flockfile", "funlockfile"],
    );
}

#[test]
fn test_flockfile_box() {
    run_test(
        r#"
unsafe fn f(mut x: libc::c_int) {
    let mut stream: *mut FILE = if x != 0 { stdout } else { stderr };
    flockfile(stream);
    fputc('a' as i32, stream);
    fputc('b' as i32, stream);
    funlockfile(stream);
}"#,
        &["::proctor_libc::fputc", "lock", "drop"],
        &["flockfile", "funlockfile"],
    );
}

#[test]
fn test_union_struct() {
    run_test(
        r#"
#[derive(Copy, Clone)]
#[repr(C)]
struct s {
    x: libc::c_int,
    stream: *mut FILE,
}
#[derive(Copy, Clone)]
#[repr(C)]
union u {
    x: libc::c_int,
    y: s,
}
unsafe fn f() {
    let mut u: u = u { x: 0 };
    u.y.x = 0 as libc::c_int;
    u
        .y
        .stream = fopen(
        b"a\0" as *const u8 as *const libc::c_char,
        b"r\0" as *const u8 as *const libc::c_char,
    );
    fgetc(u.y.stream);
    fgetc(u.y.stream);
    fclose(u.y.stream);
}"#,
        &[
            "::proctor_libc::fgetc",
            "File",
            "ManuallyDrop",
            "ptr::write",
        ],
        &["FILE"],
    );
}

#[test]
fn test_unsupported_array() {
    run_test(
        r#"
unsafe fn f() {
    let mut stream: [*mut FILE; 1] = [0 as *mut FILE; 1];
    stream[0 as libc::c_int as usize] = stdin;
    fflush(stream[0 as libc::c_int as usize]);
    putchar('a' as i32);
}"#,
        &["::proctor_libc::fputc", "FILE", "fflush"],
        &["putchar"],
    );
}

#[test]
fn test_file_ptr_ptr() {
    run_test(
        r#"
unsafe fn g(mut stream: *mut *mut FILE) {
    *stream = fopen(
        b"a\0" as *const u8 as *const libc::c_char,
        b"r\0" as *const u8 as *const libc::c_char,
    );
    if (*stream).is_null() {
        *stream = fopen(
            b"b\0" as *const u8 as *const libc::c_char,
            b"r\0" as *const u8 as *const libc::c_char,
        );
    }
}
unsafe fn f() {
    let mut stream: *mut FILE = 0 as *mut FILE;
    g(&mut stream);
    fgetc(stream);
    fgetc(stream);
    fclose(stream);
}"#,
        &["::proctor_libc::fgetc", "drop", "File"],
        &["fopen", "fclose", "FILE"],
    );
}

#[test]
fn test_raw_mut_file_ptr_ptr() {
    run_test(
        r#"
unsafe fn open_temp(out: *mut *mut FILE) {
    *out = tmpfile();
}
unsafe fn f() {
    let mut stream: *mut FILE = std::ptr::null_mut();
    open_temp(&raw mut (stream));
    fputc(42, stream);
    fclose(stream);
}"#,
        &[
            "open_temp(&raw mut",
            "tempfile",
            "::proctor_libc::fputc",
            "drop",
        ],
        &["FILE", "tmpfile", "fclose"],
    );
}

#[test]
fn test_unsupported_file_ptr_ptr() {
    run_test(
        r#"
unsafe fn g(mut stream: *mut *mut FILE, mut x: libc::c_int) {
    *stream = if x != 0 {
        fopen(
            b"a\0" as *const u8 as *const libc::c_char,
            b"r\0" as *const u8 as *const libc::c_char,
        )
    } else {
        0 as *mut FILE
    };
}
unsafe fn f(mut fmt: *const libc::c_char) {
    let mut stream: *mut FILE = 0 as *mut FILE;
    g(&mut stream, 1 as libc::c_int);
    if stream == stdin {
        return;
    }
    fclose(stream);
    putchar('a' as i32);
}"#,
        &["::proctor_libc::fputc", "fopen", "fclose", "FILE"],
        &["putchar"],
    );
}

#[test]
fn test_fn_ptr_read() {
    run_test(
        r#"
unsafe extern "C" fn h1(mut stream: *mut FILE) {
    fgetc(stream);
}
unsafe extern "C" fn h2(mut stream: *mut FILE) {
    fgetc(stream);
    fgetc(stream);
}
unsafe fn g(mut func: Option::<unsafe extern "C" fn(*mut FILE) -> ()>) {
    let mut stream: *mut FILE = fopen(
        b"a\0" as *const u8 as *const libc::c_char,
        b"r\0" as *const u8 as *const libc::c_char,
    );
    func.unwrap()(stream);
    fclose(stream);
}
unsafe fn f() {
    g(Some(h1 as unsafe extern "C" fn(*mut FILE) -> ()));
    g(Some(h2 as unsafe extern "C" fn(*mut FILE) -> ()));
}"#,
        &["::proctor_libc::fgetc"],
        &["fopen", "fclose", "FILE", "TT"],
    );
}

#[test]
fn test_fn_ptr_write() {
    run_test(
        r#"
unsafe extern "C" fn h1(
    mut x: libc::c_int,
    mut stream: *mut FILE,
    mut y: libc::c_int,
) {
    fputc(x, stream);
    fputc(y, stream);
}
unsafe extern "C" fn h2(
    mut x: libc::c_int,
    mut stream: *mut FILE,
    mut y: libc::c_int,
) {
    fputc(y, stream);
    fputc(x, stream);
}
unsafe fn g(
    mut x: libc::c_int,
    mut func: Option::<unsafe extern "C" fn(libc::c_int, *mut FILE, libc::c_int) -> ()>,
    mut y: libc::c_int,
) {
    let mut stream: *mut FILE = fopen(
        b"a\0" as *const u8 as *const libc::c_char,
        b"w\0" as *const u8 as *const libc::c_char,
    );
    func.unwrap()(x, stream, y);
    fclose(stream);
}
unsafe fn f() {
    g(
        0 as libc::c_int,
        Some(h1 as unsafe extern "C" fn(libc::c_int, *mut FILE, libc::c_int) -> ()),
        1 as libc::c_int,
    );
    g(
        0 as libc::c_int,
        Some(h2 as unsafe extern "C" fn(libc::c_int, *mut FILE, libc::c_int) -> ()),
        1 as libc::c_int,
    );
}"#,
        &["::proctor_libc::fputc"],
        &["fopen", "fclose", "FILE", "TT"],
    );
}

#[test]
fn test_fn_ptr_none() {
    run_test(
        r#"
unsafe fn g(mut func: Option::<unsafe extern "C" fn(*mut FILE) -> ()>) {
    let mut stream: *mut FILE = fopen(
        b"a\0" as *const u8 as *const libc::c_char,
        b"w\0" as *const u8 as *const libc::c_char,
    );
    if func.is_some() {
        func.unwrap()(stream);
    }
    fclose(stream);
}
unsafe fn f() {
    g(None);
}"#,
        &["File"],
        &["fopen", "fclose", "FILE", "TT"],
    );
}

#[test]
fn test_fn_ptr_field() {
    run_test(
        r#"
#[derive(Copy, Clone)]
#[repr(C)]
struct s {
    func: Option::<unsafe extern "C" fn(*mut FILE) -> ()>,
}
unsafe extern "C" fn g(mut stream: *mut FILE) {
    fgetc(stream);
    fgetc(stream);
}
unsafe fn f() {
    let mut s: s = s { func: None };
    s.func = Some(g as unsafe extern "C" fn(*mut FILE) -> ());
    let mut stream: *mut FILE = fopen(
        b"a\0" as *const u8 as *const libc::c_char,
        b"r\0" as *const u8 as *const libc::c_char,
    );
    (s.func).unwrap()(stream);
    (s.func).unwrap()(stream);
    fclose(stream);
}"#,
        &["::proctor_libc::fgetc"],
        &["fopen", "fclose", "FILE"],
    );
}

#[test]
fn test_fn_ptr_arg_param() {
    run_test(
        r#"
unsafe extern "C" fn h(mut stream: *mut FILE) {
    fgetc(stream);
    fgetc(stream);
}
unsafe fn g(
    mut stream: *mut FILE,
    mut func: Option::<unsafe extern "C" fn(*mut FILE) -> ()>,
) {
    func.unwrap()(stream);
    func.unwrap()(stream);
}
unsafe fn f() {
    let mut stream: *mut FILE = fopen(
        b"test.txt\0" as *const u8 as *const libc::c_char,
        b"w\0" as *const u8 as *const libc::c_char,
    );
    g(stream, Some(h as unsafe extern "C" fn(*mut FILE) -> ()));
    g(stream, Some(h as unsafe extern "C" fn(*mut FILE) -> ()));
    fclose(stream);
}"#,
        &["::proctor_libc::fgetc"],
        &["fopen", "fclose", "FILE"],
    );
}

#[test]
fn test_non_generic_param_param() {
    run_test(
        r#"
unsafe extern "C" fn h(mut stream: *mut FILE) {
    fgetc(stream);
    fgetc(stream);
}
unsafe fn g(
    mut stream: *mut FILE,
    mut func: Option::<unsafe extern "C" fn(*mut FILE) -> ()>,
) {
    func.unwrap()(stream);
    func.unwrap()(stream);
}
unsafe fn f(mut stream: *mut FILE) {
    g(stream, Some(h as unsafe extern "C" fn(*mut FILE) -> ()));
    g(stream, Some(h as unsafe extern "C" fn(*mut FILE) -> ()));
}
unsafe fn e() {
    let mut stream: *mut FILE = fopen(
        b"a\0" as *const u8 as *const libc::c_char,
        b"r\0" as *const u8 as *const libc::c_char,
    );
    f(stream);
    f(stream);
    fclose(stream);
}"#,
        &["::proctor_libc::fgetc"],
        &["fopen", "fclose", "FILE"],
    );
}

#[test]
fn test_fn_ptr_unused_param() {
    run_test(
        r#"
unsafe extern "C" fn h0(mut stream: *mut FILE) {}
unsafe extern "C" fn h1(mut stream: *mut FILE) {
    fputc('a' as i32, stream);
}
unsafe fn g(
    mut stream: *mut FILE,
    mut func: Option::<unsafe extern "C" fn(*mut FILE) -> ()>,
) {
    func.unwrap()(stream);
    func.unwrap()(stream);
}
unsafe fn f() {
    let mut stream: *mut FILE = fopen(
        b"a\0" as *const u8 as *const libc::c_char,
        b"w\0" as *const u8 as *const libc::c_char,
    );
    g(stream, Some(h0 as unsafe extern "C" fn(*mut FILE) -> ()));
    g(stream, Some(h1 as unsafe extern "C" fn(*mut FILE) -> ()));
    fclose(stream);
}"#,
        &["::proctor_libc::fputc"],
        &["fopen", "fclose", "FILE"],
    );
}

#[test]
fn test_fn_ptr_stdout() {
    run_test(
        r#"
#[derive(Copy, Clone)]
#[repr(C)]
struct s {
    stream: *mut FILE,
}
static mut h: Option::<unsafe extern "C" fn(*mut FILE) -> ()> = None;
unsafe extern "C" fn g(mut stream: *mut FILE) {
    fputc('a' as i32, stream);
    fputc('b' as i32, stream);
}
unsafe fn f(mut s: *mut s) {
    h = Some(g as unsafe extern "C" fn(*mut FILE) -> ());
    (*s).stream = stdout;
    h.unwrap()((*s).stream);
    h.unwrap()((*s).stream);
}"#,
        &["::proctor_libc::fputc", "Stdout"],
        &["FILE"],
    );
}

#[test]
fn test_return_old_static() {
    run_test(
        r#"
static mut stream: *mut FILE = 0 as *const FILE as *mut FILE;
unsafe extern "C" fn f(mut new_stream: *mut FILE) -> *mut FILE {
    let mut previous_stream: *mut FILE = 0 as *mut FILE;
    if stream.is_null() {
        stream = stderr;
    }
    previous_stream = stream;
    stream = new_stream;
    return previous_stream;
}"#,
        &["Stderr"],
        &["FILE"],
    );
}

#[test]
fn test_no_origin() {
    run_test(
        r#"
#[derive(Copy, Clone)]
#[repr(C)]
pub struct s {
    pub stream: *mut FILE,
}
pub unsafe extern "C" fn f(mut x: libc::c_int, mut s: *mut s) {
    let mut stream: *mut FILE = if x != 0 { (*s).stream } else { stdout };
    fputc('a' as i32, stream);
    fputc('b' as i32, stream);
}"#,
        &["::proctor_libc::fputc"],
        &["FILE"],
    );
}

#[test]
fn test_no_origin_tmp_local() {
    run_test(
        r#"
#[derive(Copy, Clone)]
#[repr(C)]
pub struct s {
    pub stream: *mut FILE,
}
pub unsafe extern "C" fn f(mut x: libc::c_int, mut s: *mut s) {
    let mut tmp: *mut FILE = (*s).stream;
    if x - 1 as libc::c_int != 0 {
        let mut stream: *mut FILE = if x != 0 { tmp } else { stdout };
        fputc('a' as i32, stream);
        fputc('b' as i32, stream);
    }
}"#,
        &["::proctor_libc::fputc"],
        &["FILE"],
    );
}

#[test]
fn test_field_as_deref() {
    run_test(
        r#"
#[repr(C)]
struct s {
    f: *mut FILE,
    x: libc::c_int,
}
unsafe fn foo(mut s: Option<&mut s>) {
    fprintf(
        (*(s).as_deref().unwrap()).f,
        b"Hello, World!\n\0" as *const u8 as *const libc::c_char,
    );
}"#,
        &["write!", "as_deref_mut"],
        &["as_deref()"],
    );
}

#[test]
fn test_field_as_deref_user_fn() {
    run_test(
        r#"
#[repr(C)]
struct s {
    f: *mut FILE,
    x: libc::c_int,
}
unsafe fn bar(mut f: *mut FILE) {
    fprintf(f, b"Hello, World!\n\0" as *const u8 as *const libc::c_char);
}
unsafe fn foo(mut s: Option<&mut s>) {
    bar((*(s).as_deref().unwrap()).f);
}"#,
        &["as_deref_mut"],
        &["as_deref()"],
    );
}

const PREAMBLE: &str = r#"
#![feature(extern_types)]
#![feature(c_variadic)]
#![feature(derive_clone_copy)]
#[macro_use]
extern crate c2rust_bitfields;
use ::libc;
extern "C" {
    pub type _IO_wide_data;
    pub type _IO_codecvt;
    pub type _IO_marker;
    static mut stdin: *mut FILE;
    static mut stdout: *mut FILE;
    static mut stderr: *mut FILE;
    fn malloc(_: libc::c_ulong) -> *mut libc::c_void;
    fn open(__file: *const libc::c_char, __oflag: libc::c_int, _: ...) -> libc::c_int;
    fn remove(__filename: *const libc::c_char) -> libc::c_int;
    fn rename(__old: *const libc::c_char, __new: *const libc::c_char) -> libc::c_int;
    fn renameat(
        __oldfd: libc::c_int,
        __old: *const libc::c_char,
        __newfd: libc::c_int,
        __new: *const libc::c_char,
    ) -> libc::c_int;
    fn tmpfile() -> *mut FILE;
    fn tmpnam(__s: *mut libc::c_char) -> *mut libc::c_char;
    fn fclose(__stream: *mut FILE) -> libc::c_int;
    fn fflush(__stream: *mut FILE) -> libc::c_int;
    fn fopen(_: *const libc::c_char, _: *const libc::c_char) -> *mut FILE;
    fn freopen(
        __filename: *const libc::c_char,
        __modes: *const libc::c_char,
        __stream: *mut FILE,
    ) -> *mut FILE;
    fn fdopen(__fd: libc::c_int, __modes: *const libc::c_char) -> *mut FILE;
    fn fmemopen(
        __s: *mut libc::c_void,
        __len: size_t,
        __modes: *const libc::c_char,
    ) -> *mut FILE;
    fn open_memstream(
        __bufloc: *mut *mut libc::c_char,
        __sizeloc: *mut size_t,
    ) -> *mut FILE;
    fn setbuf(__stream: *mut FILE, __buf: *mut libc::c_char);
    fn setvbuf(
        __stream: *mut FILE,
        __buf: *mut libc::c_char,
        __modes: libc::c_int,
        __n: size_t,
    ) -> libc::c_int;
    fn fprintf(_: *mut FILE, _: *const libc::c_char, _: ...) -> libc::c_int;
    fn printf(_: *const libc::c_char, _: ...) -> libc::c_int;
    fn sprintf(_: *mut libc::c_char, _: *const libc::c_char, _: ...) -> libc::c_int;
    fn vfprintf(
        _: *mut FILE,
        _: *const libc::c_char,
        _: ::std::ffi::VaList,
    ) -> libc::c_int;
    fn vprintf(_: *const libc::c_char, _: ::std::ffi::VaList) -> libc::c_int;
    fn fscanf(_: *mut FILE, _: *const libc::c_char, _: ...) -> libc::c_int;
    fn dprintf(__fd: libc::c_int, __fmt: *const libc::c_char, _: ...) -> libc::c_int;
    fn vsprintf(
        _: *mut libc::c_char,
        _: *const libc::c_char,
        _: ::std::ffi::VaList,
    ) -> libc::c_int;
    fn snprintf(
        _: *mut libc::c_char,
        _: libc::c_ulong,
        _: *const libc::c_char,
        _: ...
    ) -> libc::c_int;
    fn vsnprintf(
        _: *mut libc::c_char,
        _: libc::c_ulong,
        _: *const libc::c_char,
        _: ::std::ffi::VaList,
    ) -> libc::c_int;
    fn vdprintf(
        __fd: libc::c_int,
        __fmt: *const libc::c_char,
        __arg: ::std::ffi::VaList,
    ) -> libc::c_int;
    fn fseek(
        __stream: *mut FILE,
        __off: libc::c_long,
        __whence: libc::c_int,
    ) -> libc::c_int;
    fn scanf(_: *const libc::c_char, _: ...) -> libc::c_int;
    fn sscanf(_: *const libc::c_char, _: *const libc::c_char, _: ...) -> libc::c_int;
    fn vfscanf(
        _: *mut FILE,
        _: *const libc::c_char,
        _: ::std::ffi::VaList,
    ) -> libc::c_int;
    fn vscanf(_: *const libc::c_char, _: ::std::ffi::VaList) -> libc::c_int;
    fn vsscanf(
        _: *const libc::c_char,
        _: *const libc::c_char,
        _: ::std::ffi::VaList,
    ) -> libc::c_int;
    fn fgetc(__stream: *mut FILE) -> libc::c_int;
    fn getc(__stream: *mut FILE) -> libc::c_int;
    fn getchar() -> libc::c_int;
    fn getc_unlocked(__stream: *mut FILE) -> libc::c_int;
    fn getchar_unlocked() -> libc::c_int;
    fn fputc(__c: libc::c_int, __stream: *mut FILE) -> libc::c_int;
    fn putc(__c: libc::c_int, __stream: *mut FILE) -> libc::c_int;
    fn putchar(__c: libc::c_int) -> libc::c_int;
    fn putc_unlocked(__c: libc::c_int, __stream: *mut FILE) -> libc::c_int;
    fn putchar_unlocked(__c: libc::c_int) -> libc::c_int;
    fn fgets(
        __s: *mut libc::c_char,
        __n: libc::c_int,
        __stream: *mut FILE,
    ) -> *mut libc::c_char;
    fn getdelim(
        __lineptr: *mut *mut libc::c_char,
        __n: *mut size_t,
        __delimiter: libc::c_int,
        __stream: *mut FILE,
    ) -> __ssize_t;
    fn getline(
        __lineptr: *mut *mut libc::c_char,
        __n: *mut size_t,
        __stream: *mut FILE,
    ) -> __ssize_t;
    fn fputs(__s: *const libc::c_char, __stream: *mut FILE) -> libc::c_int;
    fn puts(__s: *const libc::c_char) -> libc::c_int;
    fn ungetc(__c: libc::c_int, __stream: *mut FILE) -> libc::c_int;
    fn fread(
        _: *mut libc::c_void,
        _: libc::c_ulong,
        _: libc::c_ulong,
        _: *mut FILE,
    ) -> libc::c_ulong;
    fn fwrite(
        _: *const libc::c_void,
        _: libc::c_ulong,
        _: libc::c_ulong,
        _: *mut FILE,
    ) -> libc::c_ulong;
    fn ftell(__stream: *mut FILE) -> libc::c_long;
    fn rewind(__stream: *mut FILE);
    fn fseeko(__stream: *mut FILE, __off: __off_t, __whence: libc::c_int) -> libc::c_int;
    fn ftello(__stream: *mut FILE) -> __off_t;
    fn fgetpos(__stream: *mut FILE, __pos: *mut fpos_t) -> libc::c_int;
    fn fsetpos(__stream: *mut FILE, __pos: *const fpos_t) -> libc::c_int;
    fn clearerr(__stream: *mut FILE);
    fn feof(__stream: *mut FILE) -> libc::c_int;
    fn ferror(__stream: *mut FILE) -> libc::c_int;
    fn perror(__s: *const libc::c_char);
    fn fileno(__stream: *mut FILE) -> libc::c_int;
    fn popen(__command: *const libc::c_char, __modes: *const libc::c_char) -> *mut FILE;
    fn pclose(__stream: *mut FILE) -> libc::c_int;
    fn ctermid(__s: *mut libc::c_char) -> *mut libc::c_char;
    fn flockfile(__stream: *mut FILE);
    fn ftrylockfile(__stream: *mut FILE) -> libc::c_int;
    fn funlockfile(__stream: *mut FILE);
    fn wprintf(__format: *const wchar_t, _: ...) -> libc::c_int;
}
#[automatically_derived]
impl ::core::clone::Clone for __va_list_tag {
    #[inline] fn clone(&self) -> Self { *self }
}
#[automatically_derived]
impl ::core::marker::Copy for __va_list_tag { }
#[repr(C)]
pub struct __va_list_tag {
    pub gp_offset: libc::c_uint,
    pub fp_offset: libc::c_uint,
    pub overflow_arg_area: *mut libc::c_void,
    pub reg_save_area: *mut libc::c_void,
}
pub type size_t = libc::c_ulong;
pub type __off_t = libc::c_long;
pub type __off64_t = libc::c_long;
pub type __ssize_t = libc::c_long;
#[automatically_derived]
impl ::core::clone::Clone for __mbstate_t {
    #[inline] fn clone(&self) -> Self { *self }
}
#[automatically_derived]
impl ::core::marker::Copy for __mbstate_t { }
#[repr(C)]
pub struct __mbstate_t {
    pub __count: libc::c_int,
    pub __value: C2RustUnnamed,
}
#[automatically_derived]
impl ::core::clone::Clone for C2RustUnnamed {
    #[inline] fn clone(&self) -> Self { *self }
}
#[automatically_derived]
impl ::core::marker::Copy for C2RustUnnamed { }
#[repr(C)]
pub union C2RustUnnamed {
    pub __wch: libc::c_uint,
    pub __wchb: [libc::c_char; 4],
}
#[automatically_derived]
impl ::core::clone::Clone for _G_fpos_t {
    #[inline] fn clone(&self) -> Self { *self }
}
#[automatically_derived]
impl ::core::marker::Copy for _G_fpos_t { }
#[repr(C)]
pub struct _G_fpos_t {
    pub __pos: __off_t,
    pub __state: __mbstate_t,
}
pub type __fpos_t = _G_fpos_t;
#[automatically_derived]
impl ::core::clone::Clone for _IO_FILE {
    #[inline] fn clone(&self) -> Self { *self }
}
#[automatically_derived]
impl ::core::marker::Copy for _IO_FILE { }
#[repr(C)]
pub struct _IO_FILE {
    pub _flags: libc::c_int,
    pub _IO_read_ptr: *mut libc::c_char,
    pub _IO_read_end: *mut libc::c_char,
    pub _IO_read_base: *mut libc::c_char,
    pub _IO_write_base: *mut libc::c_char,
    pub _IO_write_ptr: *mut libc::c_char,
    pub _IO_write_end: *mut libc::c_char,
    pub _IO_buf_base: *mut libc::c_char,
    pub _IO_buf_end: *mut libc::c_char,
    pub _IO_save_base: *mut libc::c_char,
    pub _IO_backup_base: *mut libc::c_char,
    pub _IO_save_end: *mut libc::c_char,
    pub _markers: *mut _IO_marker,
    pub _chain: *mut _IO_FILE,
    pub _fileno: libc::c_int,
    pub _flags2: libc::c_int,
    pub _old_offset: __off_t,
    pub _cur_column: libc::c_ushort,
    pub _vtable_offset: libc::c_schar,
    pub _shortbuf: [libc::c_char; 1],
    pub _lock: *mut libc::c_void,
    pub _offset: __off64_t,
    pub _codecvt: *mut _IO_codecvt,
    pub _wide_data: *mut _IO_wide_data,
    pub _freeres_list: *mut _IO_FILE,
    pub _freeres_buf: *mut libc::c_void,
    pub __pad5: size_t,
    pub _mode: libc::c_int,
    pub _unused2: [libc::c_char; 20],
}
pub type _IO_lock_t = ();
pub type FILE = _IO_FILE;
pub type fpos_t = __fpos_t;
pub type wchar_t = libc::c_int;"#;

lazy_static! {
    static ref FORMATTED_PREAMBLE: String =
        utils::compilation::run_compiler_on_str(PREAMBLE, |tcx| {
            let mut krate = utils::ast::expanded_ast(tcx);
            utils::ast::remove_unnecessary_items_from_ast(&mut krate);
            rustc_ast_pretty::pprust::crate_to_string_for_macros(&krate)
        })
        .unwrap();
}

#[test]
fn fdopen_consumes_a_file_and_fileno_borrows_its_stream() {
    run_test(
        r#"
extern "C" { fn lseek(fd:i32,offset:i64,whence:i32)->i64; }
unsafe fn consume(path:&[i8])->i32 {
    let mut fd=open(path.as_ptr(),1);
    if fd<0 { return -1; }
    let mut fp: *mut FILE=fdopen(fd,b"w\0".as_ptr() as *const i8);
    if fp.is_null() { return -1; }
    fputc(65,fp);
    let _=lseek(fileno(fp),0,1);
    fclose(fp)
}
"#,
        &[
            "fd.take()",
            "::nix::unistd::lseek",
            ".get_ref()",
            "Write::flush",
            "::nix::unistd::close",
        ],
        &["from_raw_fd", "fdopen(", "fileno(", "fclose("],
    );
}

#[test]
fn local_fileno_view_must_end_before_mutating_the_stream() {
    let code = r#"
extern "C" { fn lseek(fd:i32,offset:i64,whence:i32)->i64; }
unsafe fn inspect()->i32 {
    let mut fp: *mut FILE=fopen(b"file\0".as_ptr() as *const _,b"r\0".as_ptr() as *const _);
    let fd=fileno(fp);
    let _=lseek(fd,0,1);
    fclose(fp)
}
"#;
    run_test(
        code,
        &[
            "::std::os::fd::BorrowedFd",
            "::nix::unistd::lseek",
            "::nix::unistd::close",
        ],
        &["from_raw_fd", "let _ = lseek(fd,"],
    );
    run_test(
        &code.replace("let _=lseek", "fgetc(fp); let _=lseek"),
        &["lseek(fd,"],
        &["BorrowedFd"],
    );
}

pub(super) const CHECKED_OUTPUTS: &str = r#"
extern "C" {
    fn __fpending(s: *mut FILE) -> usize;
    fn __errno_location() -> *mut i32;
    fn _exit(code: i32) -> !;
}
const EOF: i32 = -1;
const EBADF: i32 = 9;
unsafe fn finish(s: *mut FILE) -> i32 {
    let pending = __fpending(s) != 0;
    let failed = ferror(s) != 0;
    let closed = fclose(s) != 0;
    if failed || closed && (pending || *__errno_location() != EBADF) {
        if !closed { *__errno_location() = 0; }
        return EOF;
    }
    return 0;
}
unsafe fn report() {
    if finish(stdout) != 0 && *__errno_location() != 32 {
        fputc(33, stderr);
        _exit(2);
    }
    if finish(stderr) != 0 { _exit(3); }
}
static __CRAT_ATEXIT: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);
fn __crat_before_exit(status: i32) -> i32 {
    if __CRAT_ATEXIT.swap(false, std::sync::atomic::Ordering::Relaxed) {
        let _ = ::std::io::Write::flush(&mut ::std::io::stdout());
        unsafe { report() };
    }
    status
}
unsafe fn run() {
    putchar(65);
    ::std::process::exit(__crat_before_exit(0));
}
"#;

#[test]
fn checked_outputs_in_terminal_hook() {
    run_test(
        &(CHECKED_OUTPUTS.to_string() + "unsafe fn other() { finish(stdin); _exit(4); }"),
        &[
            "crate::c_lib::STDOUT_ERROR = 1",
            "crate::c_lib::STDERR_ERROR = 1",
            "let ___failed = crate::c_lib::STDOUT_ERROR != 0",
            "let ___failed = crate::c_lib::STDERR_ERROR != 0",
            "match ::std::io::Write::flush",
            "::nix::errno::Errno::set_raw(0)",
            "e.raw_os_error().unwrap_or(0)",
            "__errno_location() != 32",
            "::std::process::exit(2)",
            "::std::process::exit(3)",
            "_exit(4)",
            "finish(stdin)",
        ],
        &[
            "let _ = ::std::io::Write::flush",
            "finish(stdout)",
            "finish(stderr)",
            "_exit(2)",
            "_exit(3)",
        ],
    );
}

#[test]
fn terminal_output_failure_discards_a_pending_retry_only_on_the_failure_path() {
    let source = CHECKED_OUTPUTS.to_string()
        + r#"
extern "C" {
    fn __fpurge(s: *mut FILE);
    fn error(code: i32, err: i32, fmt: *const i8, ...);
}
unsafe fn discard(s: *mut FILE) -> i32 { __fpurge(s); return 0; }
unsafe fn failure() {
    fflush(stdout);
    discard(stdout);
    clearerr(stdout);
    {
        let status = 1;
        error(0, 5, b"failed\0".as_ptr().cast());
        if status != 0 { ::std::process::exit(__crat_before_exit(status)); }
    };
}
"#;
    for code in [
        source.clone(),
        source.replace(
            "discard(stdout);\n    clearerr(stdout);",
            "clearerr(stdout); discard(stdout);",
        ),
    ] {
        run_test(
            &code,
            &[
                "crate::c_lib::STDOUT_DISCARDED = true;",
                "if crate::c_lib::STDOUT_DISCARDED",
                "crate::c_lib::STDOUT_ERROR = 0;",
                "error(0, 5,",
                "__crat_before_exit(status)",
            ],
            &["discard(stdout);"],
        );
    }
    for code in [
        source.replace("let status = 1;", "let status = 0;"),
        source.replace("let status = 1;", "let mut status = 1; status = 0;"),
        source.replace("let status = 1;", "let status = 1; putchar(77);"),
        source.replace("clearerr(stdout);", "clearerr(stdout); putchar(77);"),
        source.replace("clearerr(stdout);", "clearerr(stderr);"),
    ] {
        run_test(&code, &["discard(stdout);"], &["STDOUT_DISCARDED"]);
    }
}

#[test]
fn only_acknowledge_a_short_stdout_write_before_a_fatal_report() {
    let source = CHECKED_OUTPUTS.to_string()
        + r#"
extern "C" { fn error(code: i32, err: i32, fmt: *const i8, ...); }
unsafe fn warn(mut status: i32) {
    error(0, 5, b"write\0".as_ptr().cast());
    if status != 0 { ::std::process::exit(__crat_before_exit(status)); }
}
unsafe fn send(data: *const libc::c_void, n: libc::c_ulong) {
    if n != 0 && fwrite(data, 1, n, stdout) < n {
        clearerr(stdout);
        warn(1);
    }
}
"#;
    run_test(&source, &["STDOUT_DISCARDED", "STDOUT_ERROR != 0"], &[]);
    for code in [
        source.replace("warn(1)", "warn(0)"),
        source.replace("1, n, stdout", "1, n, stderr"),
        source.replace("< n {", "< 100 {"),
        source.replace("error(0, 5,", "putchar(77); error(0, 5,"),
        source.replace("if status != 0", "status = 0; if status != 0"),
    ] {
        run_test(&code, &["warn("], &["STDOUT_DISCARDED"]);
    }
}

#[test]
fn checked_outputs_through_close_wrapper() {
    let source = CHECKED_OUTPUTS
        .replace(
            "unsafe fn report() {",
            r#"
struct State { data: [i8; 2], ptr: *mut i8 }
unsafe fn report() {
    let mut state = {
        let init = State { data: [0, 0], ptr: 0 as *mut i8 };
        init
    };"#,
        )
        .replace("fclose(s)", "rpl_fclose(s)")
        .replace("ferror(s)", "ferror_unlocked(s)")
        .replace(
            "if failed || closed && (pending ||",
            "if failed as i32 != 0 || closed as i32 != 0 && (pending as i32 != 0 ||",
        )
        .replace("if finish(stderr)", "if 0u32 as i32 == 0 && finish(stderr)")
        + r#"
extern "C" {
    fn ferror_unlocked(s: *mut FILE) -> i32;
    fn lseek(fd: i32, offset: i64, whence: i32) -> i64;
}
unsafe fn rpl_fclose(s: *mut FILE) -> i32 {
    let fd = fileno(s);
    if fd < 0 { return fclose(s); }
    if lseek(fd, 0, 1) != -1 { fflush(s); }
    fclose(s)
}
"#;
    run_test(
        &source,
        &["::std::process::exit(2)", "::std::process::exit(3)"],
        &["finish(stdout)", "finish(stderr)"],
    );
    for other in [
        source.replace("return fclose(s);", "return fclose(stdin);"),
        source.replace("fflush(s);", "putchar(1);"),
        source.replace("lseek(fd, 0, 1)", "lseek(fd, 10, 1)"),
        source.replace("let mut state =", "let c = putchar(1); let mut state ="),
    ] {
        run_test(
            &other,
            &["finish(stdout)", "finish(stderr)"],
            &["::std::process::exit(2)"],
        );
    }
}

#[test]
fn preserve_other_close_protocols_and_shared_handlers() {
    for source in [
        CHECKED_OUTPUTS.replace("failed || closed", "failed && closed"),
        CHECKED_OUTPUTS.replace("if !closed", "if closed"),
        CHECKED_OUTPUTS.replace("putchar(65);", "report();"),
        CHECKED_OUTPUTS.replace("swap(false,", "swap(true,"),
        CHECKED_OUTPUTS.replace("putchar(65);", "printf(42 as *const i8);"),
    ] {
        run_test(
            &source,
            &[
                "finish(stdout)",
                "finish(stderr)",
                "_exit(2)",
                "_exit(3)",
                "let _ = ::std::io::Write::flush",
            ],
            &["::std::process::exit(2)"],
        );
    }
}
