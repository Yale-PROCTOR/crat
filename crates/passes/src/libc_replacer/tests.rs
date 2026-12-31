pub(super) fn run_test(
    code: &str,
    includes: &[&str],
    excludes: &[&str],
) -> super::TransformationResult {
    let res = utils::compilation::run_compiler_on_str(code, super::replace_libc).unwrap();
    utils::compilation::run_compiler_on_str(&res.code, utils::type_check).expect(&res.code);
    assert_eq!(res.proctor_libc, res.code.contains("::proctor_libc::"));
    assert_eq!(res.xj_scanf, res.code.contains("::xj_scanf::"));
    assert_eq!(res.code.contains("mod c_lib"), code.contains("mod c_lib"));
    assert!(!res.code.contains("crate::c_lib::"));
    for include in includes {
        assert!(
            res.code.contains(include),
            "Expected to find `{include}` in:\n{}",
            res.code
        );
    }
    for exclude in excludes {
        assert!(
            !res.code.contains(exclude),
            "Expected not to find `{exclude}` in:\n{}",
            res.code
        );
    }
    res
}

#[test]
fn metadata_keeps_both_parts_of_the_modification_time() {
    let code = r#"
#[derive(Default)]
struct Timespec { tv_sec: i64, tv_nsec: i64 }
#[derive(Default)]
struct Info { st_mtim: Timespec, st_mode: u32 }
extern "C" {
    fn fstat(fd: i32, out: *mut Info) -> i32;
    fn lstat(path: *const i8, out: *mut Info) -> i32;
}
unsafe fn inspect(path: &std::ffi::CStr) -> bool {
    let mut a = Info::default();
    let mut b = Info::default();
    fstat(0, &mut a) == 0 && lstat(path.as_ptr(), &mut b) == 0 &&
        a.st_mtim.tv_sec == b.st_mtim.tv_sec && a.st_mtim.tv_nsec == b.st_mtim.tv_nsec
}
"#;
    let result = run_test(
        code,
        &[
            "fstat(0,",
            "::std::fs::symlink_metadata(",
            "MetadataExt::mtime(",
            "MetadataExt::mtime_nsec(",
        ],
        &["::std::fs::metadata(", ".st_mode =", "lstat(path.as_ptr()"],
    );
    assert!(!result.nix);
}

#[test]
fn signal_rewrites_only_cover_process_probes_and_broken_pipes() {
    let result = run_test(
        r#"
extern "C" {
    fn kill(pid: i32, signal: i32) -> i32;
    fn raise(signal: i32) -> i32;
    fn pause() -> i32;
}
unsafe fn probe(pid: i32, signal: i32) -> i32 {
    kill(pid, 0) + raise(13) + pause() + kill(pid, 1) + raise(signal)
}
"#,
        &[
            "Pid::from_raw(pid)",
            "Signal::SIGPIPE",
            "::nix::unistd::pause()",
            "kill(pid, 1)",
            "raise(signal)",
        ],
        &["kill(pid, 0)", "raise(13)"],
    );
    assert!(result.nix_signal);
}

#[test]
fn signal_dispositions_stay_in_the_platform_type_until_restored() {
    let input = r#"
type Handler = Option<unsafe extern "C" fn(i32)>;
type Saved = Option<unsafe extern "C" fn()>;
extern "C" { fn signal(n: i32, value: Handler) -> Handler; }
unsafe fn replace(n: i32) {
    let saved: Saved = std::mem::transmute::<Handler, Saved>(
        signal(n, std::mem::transmute::<isize, Handler>(1)));
    if saved != std::mem::transmute::<Handler, Saved>(std::mem::transmute::<isize, Handler>(1)) {
        signal(n, std::mem::transmute::<Saved, Handler>(saved));
    }
}
"#;
    let result = run_test(
        input,
        &[
            "saved: ::nix::libc::sighandler_t",
            "signal(n, ::nix::libc::SIG_IGN)",
            "signal(n, saved)",
        ],
        &["transmute"],
    );
    assert!(result.nix_signal);
    run_test(
        &input.replace("if saved", "saved.unwrap()(); if saved"),
        &["transmute", "saved.unwrap()"],
        &["sighandler_t"],
    );
}

#[test]
fn clock_query_reuses_the_nullable_record_borrow() {
    let code = r#"
#[repr(C)] struct timeval { tv_sec: i64, tv_usec: i64 }
extern "C" { fn gettimeofday(time: *mut timeval, zone: *mut i8) -> i32; }
unsafe fn sample(mut t: Option<&mut timeval>) {
    gettimeofday(t.as_deref_mut().map_or(std::ptr::null_mut(), |x| x), std::ptr::null_mut());
}
"#;
    run_test(
        code,
        &["ClockId::Realtime", "(*t.as_deref_mut().unwrap()).tv_sec"],
        &["gettimeofday(t."],
    );
    run_test(
        &code.replace("|x| x", "|_| std::ptr::null_mut()"),
        &["gettimeofday(t."],
        &["ClockId::Realtime"],
    );
}

#[test]
fn child_usage_query_and_named_timezone_constants() {
    let input = r#"
#[repr(C)] struct timeval { tv_sec: i64, tv_usec: i64 }
#[repr(C)] struct rusage { ru_utime: timeval, ru_minflt: i64 }
extern "C" {
    fn gettimeofday(time: *mut timeval, zone: *mut i8) -> i32;
    fn getrusage(who: i32, usage: *mut rusage) -> i32;
}
const CHILDREN: i32 = -1;
const ZONE: *mut i8 = 0 as *mut i8;
const ADDRESS: *mut i8 = 0x100000000_u64 as *mut i8;
unsafe fn sample(out: &mut rusage) -> i32 {
    gettimeofday(&raw mut out.ru_utime, ZONE);
    getrusage(CHILDREN, &raw mut *out)
}
unsafe fn other(out: &mut rusage) -> i32 {
    gettimeofday(&raw mut out.ru_utime, ADDRESS);
    getrusage(0, &raw mut *out)
}
"#;
    let result = run_test(
        input,
        &[
            "ClockId::Realtime",
            "getrusage(UsageWho::RUSAGE_CHILDREN)",
            "___usage.ru_minflt",
            "getrusage(0,",
            "out.ru_utime, ADDRESS)",
        ],
        &["getrusage(CHILDREN", "out.ru_utime, ZONE)"],
    );
    assert!(result.nix_resource);
}

#[test]
fn wait_copies_the_single_child_status_and_counters_to_nested_outputs() {
    let input = r#"
#[repr(C)] struct timeval { tv_sec: i64, tv_usec: i64 }
#[repr(C)] union Counter { ru_maxrss: i64, __ru_maxrss_word: i64 }
#[repr(C)] struct rusage { ru_utime: timeval, rss: Counter, ru_nvcsw: i64 }
struct Sample { usage: rusage, start: timeval }
extern "C" {
    fn gettimeofday(time: *mut timeval, zone: *mut i8) -> i32;
    fn wait3(status: *mut i32, flags: i32, out: *mut rusage) -> i32;
    fn memset(dest: *mut i8, value: i32, bytes: usize) -> *mut i8;
}
unsafe fn sample(out: &mut Sample) -> i64 {
    let mut code = 0;
    gettimeofday(&raw mut (*out).start, std::ptr::null_mut());
    memset(&raw mut (*out).usage as *mut i8, 0, std::mem::size_of::<rusage>());
    let pid = wait3(&mut code, 0, &raw mut (*out).usage);
    let c = Counter { __ru_maxrss_word: 1 };
    out.usage.rss.ru_maxrss + c.__ru_maxrss_word + (code + pid) as i64
}
"#;
    let result = run_test(
        input,
        &[
            "ClockId::Realtime",
            "struct Counter",
            "getrusage(UsageWho::RUSAGE_CHILDREN)",
            "code = ___state.as_raw()",
            "___usage.ru_maxrss",
            "___usage.ru_nvcsw",
        ],
        &[
            "__ru_maxrss_word",
            "wait3(&mut code",
            "memset(&raw",
            "gettimeofday(&raw",
        ],
    );
    assert!(result.nix_resource);
    assert_eq!(result.rustix_features, ["process", "time"]);
    run_test(
        &input.replace(
            "let pid = wait3",
            "wait3(&mut code, 0, &mut out.usage); let pid = wait3",
        ),
        &["wait3(&mut code"],
        &["RUSAGE_CHILDREN"],
    );
}

#[test]
fn group_lookups_preserve_the_callers_count_and_capacity() {
    let input = r#"
pub struct Account { pw_name: *mut i8 }
extern "C" {
    fn getpwuid(id: u32) -> *mut Account;
    fn getgrouplist(name: *const i8, gid: u32, buf: *mut u32, n: *mut i32) -> i32;
    fn setgroups(n: usize, buf: *const u32) -> i32;
}
pub unsafe fn groups(id: u32, gid: u32, out: &mut [u32], raw: *mut u32) -> i32 {
    let user: Option<&mut Account> = getpwuid(id).as_mut();
    let mut n = out.len() as i32;
    let status = getgrouplist((*user.as_deref().unwrap()).pw_name,
                              gid, out.as_mut_ptr(), &raw mut n);
    if status < 0 { return n; }
    setgroups(n as usize, out.as_ptr())
}
"#;
    run_test(
        input,
        &[
            "::nix::unistd::getgrouplist",
            "n = ___groups.len()",
            "___cap",
            "::nix::unistd::setgroups",
        ],
        &[".pw_name", "getpwuid(id).as_mut()"],
    );
    run_test(
        &input.replace("out.as_mut_ptr()", "raw"),
        &[".pw_name", "getpwuid(id).as_mut()"],
        &["::nix::unistd::getgrouplist"],
    );
}

#[test]
fn uname_copies_observed_fields_including_the_terminator() {
    let code = r#"
struct utsname { release: [i8; 65], machine: [u8; 65], version: [i8; 65] }
extern "C" { fn uname(info: *mut utsname) -> i32; }
unsafe fn version() -> i8 {
    let mut u = utsname { release: [0; 65], machine: [0; 65], version: [0; 65] };
    uname(&mut u);
    u.release[0] + u.machine[0] as i8
}
"#;
    let result = run_test(
        code,
        &[
            "::rustix::system::uname()",
            ".release().to_bytes_with_nul()",
            ".machine().to_bytes_with_nul()",
        ],
        &[".version().to_bytes_with_nul()", "uname(&mut u)"],
    );
    assert_eq!(result.rustix_features, ["system"]);
    run_test(
        &code.replace("uname(&mut u);", "uname(&mut u); let borrowed = &u;"),
        &["uname(&mut u)"],
        &["::rustix::system::uname()"],
    );
}

#[test]
fn process_cpu_clock_and_seeded_random_numbers() {
    let result = run_test(
        r#"
extern "C" { fn clock() -> i64; fn rand() -> i32; fn srand(seed: u32); }
pub unsafe fn sample(seed: u32) -> (i64, i32) {
    srand(seed);
    (clock(), rand())
}
"#,
        &[
            "ClockId::ProcessCPUTime",
            "1_000_000",
            "fastrand::seed",
            "fastrand::i32(0..=i32::MAX)",
        ],
        &["srand(seed)", "clock(), rand()"],
    );
    assert!(result.fastrand);
    assert_eq!(result.rustix_features, ["time"]);
}

#[test]
fn posix_clock_and_process_calls_copy_local_records() {
    let result = run_test(
        r#"
#[repr(C)]
struct timespec { tv_sec: i64, tv_nsec: i64 }
#[repr(C)]
struct timeval { tv_sec: i64, tv_usec: i64 }
const CLOCK_MONOTONIC: i32 = 1;
extern "C" {
    fn clock_gettime(id: i32, time: *mut timespec) -> i32;
    fn gettimeofday(time: *mut timeval, tz: *mut i8) -> i32;
    fn nanosleep(req: *const timespec, rem: *mut timespec) -> i32;
    fn getpagesize() -> i32;
    fn getpid() -> i32;
    fn getppid() -> i32;
}
unsafe fn sample(mut now: timespec, mut rem: timespec, mut start: timeval) -> i32 {
    if clock_gettime(CLOCK_MONOTONIC, &raw mut now) != 0 { return -1; }
    gettimeofday(&mut start, std::ptr::null_mut());
    let status = nanosleep(&raw const now, &mut rem);
    status + getpagesize() + getpid() + getppid()
}
unsafe fn other(mut t: timespec, tz: *mut i8, tv: *mut timeval, id: i32) {
    clock_gettime(id, &mut t);
    gettimeofday(tv, tz);
    nanosleep(&t, std::ptr::null_mut());
}
"#,
        &[
            "ClockId::Monotonic",
            "ClockId::Realtime",
            "start.tv_usec",
            "rem.tv_nsec",
            "Errno::EINTR",
            "page_size()",
            "process::id()",
            "Pid::as_raw",
            "clock_gettime(id, &mut t)",
            "gettimeofday(tv, tz)",
        ],
        &[
            "clock_gettime(CLOCK_MONOTONIC",
            "nanosleep(&raw const",
            "nanosleep(&t,",
        ],
    );
    assert!(result.nix);
    assert_eq!(
        result.rustix_features,
        ["param", "process", "thread", "time"]
    );
}

#[test]
fn print_reads_conditional_byte_strings_with_different_lengths() {
    run_test(
        r#"
extern "C" { fn error(code: i32, number: i32, fmt: *const i8, ...); }
unsafe fn report(active: bool, p: *const i8) {
    error(1, 0, b"%s\0" as *const u8 as *const i8,
        if active { b"msg\0" as *const u8 as *const i8 } else { b"\0" as *const u8 as *const i8 });
    error(0, 0, b"%s\0" as *const u8 as *const i8,
        if active { p } else { b"\0" as *const u8 as *const i8 });
}
"#,
        &["Argument::String", "if active", "error(0, 0,"],
        &["error(1, 0,", "from_ptr"],
    );
}

#[test]
fn print_uses_the_original_format_selection_for_compatible_slices() {
    let code = r#"
extern "C" { fn sprintf(dst: *mut i8, fmt: *const i8, ...) -> i32; }
unsafe fn print(dst: &mut [i8], mut flag: bool, value: i32) -> i32 {
    let mut fmt: &[i8] = if flag {
        bytemuck::cast_slice(b"%d\0")
    } else {
        bytemuck::cast_slice(b"v=%d\0")
    };
    flag = !flag;
    sprintf(dst.as_mut_ptr(), fmt.as_ptr(), value)
}
"#;
    run_test(
        code,
        &["Argument::Long", "let mut fmt", "&*(fmt)"],
        &["sprintf(dst."],
    );
    for unsupported in [
        code.replace("v=%d", "v=%s"),
        code.replace("flag = !flag;", r#"fmt = bytemuck::cast_slice(b"%s\0");"#),
    ] {
        run_test(&unsupported, &["sprintf(dst."], &["Argument::"]);
    }
}

#[test]
fn scan_allows_a_single_use_mutable_format_parameter() {
    let code = r#"
extern "C" { fn sscanf(input: *const i8, fmt: *const i8, ...) -> i32; }
unsafe fn scan(input: &[i8], mut fmt: &[i8], out: &mut [i8]) -> i32 {
    sscanf(input.as_ptr(), fmt.as_ptr(), out.as_mut_ptr())
}
pub unsafe fn run(input: &[i8], out: &mut [i8]) -> i32 {
    scan(input, bytemuck::cast_slice(b"%s\0"), out)
}
"#;
    run_test(code, &["::xj_scanf::sscanf("], &["sscanf(input."]);
    run_test(
        &code.replace(
            "    sscanf(",
            r#"    fmt = bytemuck::cast_slice(b"%d\0"); sscanf("#,
        ),
        &["sscanf(input."],
        &["::xj_scanf::sscanf("],
    );
    run_test(
        &code.replace(
            "    sscanf(",
            r#"    (|| fmt = bytemuck::cast_slice(b"%d\0"))(); sscanf("#,
        ),
        &["sscanf(input."],
        &["::xj_scanf::sscanf("],
    );
}

#[test]
fn conditional_message_formats_require_matching_arguments() {
    let code = r#"
    extern "C" { fn error(code:i32,num:i32,fmt:*const i8,...); }
    unsafe fn fail(pos:i32) {
        error(0,1,if pos==0 {b"seek %d\0" as *const u8 as *const i8}
                     else {b"relative seek %d\0" as *const u8 as *const i8},pos);
    }
    "#;
    run_test(code, &["Argument::Long", "if pos == 0"], &["error(0, 1,"]);
    run_test(
        &code.replace("relative seek %d", "relative seek %s"),
        &["error(0, 1,"],
        &["Argument::Long"],
    );
}

#[test]
fn gnu_error_keeps_status_and_explicit_errno() {
    run_test(
        r#"
extern "C" { fn error(code: i32, number: i32, fmt: *const i8, ...); }
unsafe fn report(path: &[i8], name: &std::ffi::CStr, errno: i32, fmt: *const i8) {
    error(0, 0, b"missing command\0" as *const u8 as *const i8);
    error(1, 0, b"%s: %s\0" as *const u8 as *const i8, name.as_ptr(), path.as_ptr().cast_mut());
    error(1, errno, b"cannot run %s\0" as *const u8 as *const i8, path.as_ptr());
    error(0, errno, b"bad %s\0" as *const u8 as *const i8, std::ffi::CString::new("name").unwrap().as_ptr());
    error(0, errno, fmt);
}
"#,
        &[
            "let ___status = 0",
            "let ___errnum = errno",
            "to_bytes_with_nul()",
            "as_bytes_with_nul()",
            "if ___errnum != 0",
            "from_raw_os_error",
            "if ___status != 0",
            "Argument::String",
            "error(0, errno, fmt)",
        ],
        &[
            "error(1, errno",
            "path.as_ptr().cast_mut()",
            "last_os_error()",
            "eprint!(",
            "eprintln!(",
        ],
    );
}

#[test]
fn gnu_error_records_failed_flushes_and_writes_for_tracked_streams() {
    let code = r#"
mod c_lib {
    pub static mut STDOUT_ERROR: i32 = 0;
    pub static mut STDERR_ERROR: i32 = 0;
    pub static mut STDOUT_DISCARDED: bool = false;
}
extern "C" { fn error(code: i32, number: i32, fmt: *const i8, ...); }
unsafe fn warn(number: i32) {
    error(0, number, b"failure %d\0" as *const u8 as *const i8, number);
}
"#;
    for (input, stdout, stderr, discarded) in [
        (code.to_owned(), true, true, true),
        (code.replace("STDOUT_ERROR", "OTHER"), false, true, false),
        (code.replace("STDOUT_DISCARDED", "OTHER"), true, true, false),
        (
            code.replace("mut STDERR_ERROR", "STDERR_ERROR"),
            true,
            false,
            true,
        ),
        (code.replace("mod c_lib", "mod user"), false, false, false),
    ] {
        let result = utils::compilation::run_compiler_on_str(&input, super::replace_libc).unwrap();
        let output = result.code;
        utils::compilation::run_compiler_on_str(&output, utils::type_check).expect(&output);
        assert!(output.contains("::proctor_libc::fprintf("));
        assert_eq!(output.contains("crate::c_lib::STDOUT_ERROR = 1"), stdout);
        assert_eq!(output.contains("crate::c_lib::STDERR_ERROR = 1"), stderr);
        assert_eq!(
            output.contains("!crate::c_lib::STDOUT_DISCARDED"),
            discarded
        );
        assert_eq!(
            output.matches("___failed |=").count(),
            if stderr { 6 } else { 0 }
        );
    }
}

#[test]
fn gnu_error_infers_string_arguments_through_private_format_helpers() {
    let code = r#"
extern "C" { fn error(code: i32, number: i32, fmt: *const i8, ...); }
unsafe fn report(status: i32, errno: i32, fmt: &[i8], a: &[i8], b: &[i8]) {
    error(status, errno, fmt.as_ptr(), a.as_ptr(), b.as_ptr());
}
unsafe fn relay(mut message: &[i8], x: &[i8], y: &[i8]) {
    report(1, 2, message, x, y);
}
unsafe fn call(x: &[i8], y: &[i8]) {
    relay(bytemuck::cast_slice(b"\xff%s %s\0"), x, y);
    report(0, 0, bytemuck::cast_slice(b"from %s to %s\0"), x, y);
}
"#;
    let result = run_test(
        code,
        &[
            "let ___status = status",
            "let ___errnum = errno",
            "::proctor_libc::fprintf",
            "&*(fmt)",
            "Argument::String(&*(a))",
            "Argument::String(&*(b))",
        ],
        &["error(status", "from_ptr", "strdup("],
    );
    assert_eq!(result.code.matches("::proctor_libc::fprintf").count(), 1);
    for changed in [
        code.replace("unsafe fn relay", "pub unsafe fn relay"),
        code.replace("report(1, 2", "message = &[0]; report(1, 2"),
        code.replace("relay(bytemuck", "let _alias = relay; relay(bytemuck"),
        code.replace(r#"bytemuck::cast_slice(b"\xff%s %s\0")"#, "x"),
        code.replace("%s %s", "%s %p"),
        code.replace("fn error(", r#"#[link_name = "other"] fn error("#),
    ] {
        run_test(&changed, &["error(status"], &["::proctor_libc::fprintf"]);
    }
    let exported = utils::compilation::run_compiler_on_str(code, |tcx| {
        super::replace_libc_with_exports(tcx, &["relay".into()])
    })
    .unwrap();
    assert!(!exported.proctor_libc);
}

#[test]
fn gnu_error_preserves_the_order_of_saved_string_borrows() {
    let code = r#"
extern "C" { fn error(status: i32, num: i32, fmt: *const i8, ...); }
fn render(buf: &mut [[i8; 2]; 2], index: usize) -> &[i8] { &buf[index] }
unsafe fn report(one: bool, other: &[i8]) {
    let fmt: &[i8] = if one { bytemuck::cast_slice(b"%s and %s\0") }
                     else { bytemuck::cast_slice(b"%s or %s\0") };
    let mut buf = [[65, 0], [66, 0]];
    let mut first: *const i8 = (render(Some(&mut buf).unwrap(), 0)).as_ptr();
    let second = render(&mut buf, 1).as_ptr();
    error(0, 0, fmt.as_ptr(), first, second);
}
"#;
    for input in [
        code.to_owned(),
        code.replace("let second = render(&mut buf, 1).as_ptr();", "")
            .replace(", second);", ", render(&mut buf, 1).as_ptr());"),
    ] {
        let result = run_test(
            &input,
            &["Argument::String", "&*(fmt)"],
            &["let mut first", "let second", "error(0,"],
        );
        assert_eq!(result.code.matches("::proctor_libc::strdup(").count(), 1);
        assert_eq!(result.code.matches("render(").count(), 3);
    }
    for input in [
        code.replace("first, second", "second, first"),
        code.replace("first, second", "first, first"),
        code.replace("let second", "let _copy = first; let second"),
        code.replace("error(0, 0", "error(0, std::process::id() as i32"),
        code.replace("fmt.as_ptr()", "other.as_ptr()"),
        code.replace("%s", "%.1s"),
    ] {
        run_test(&input, &["let mut first", "error(0,"], &["strdup("]);
    }
}

#[test]
fn formatting_releases_the_first_string_before_reusing_its_owner() {
    let code = r#"
extern "C" { fn error(status: i32, num: i32, fmt: *const i8, ...); }
fn render(buf: &mut [[i8; 2]; 2], index: usize) -> &[i8] {
    &buf[index]
}
unsafe fn report(other: &mut [[i8; 2]; 2]) {
    let mut buf = [[65, 0], [66, 0]];
    error(0, 0, b"%s and %s\0" as *const u8 as *const i8,
        render(Some(&mut buf).unwrap(), 0).as_ptr(), render(&mut buf, 1).as_ptr());
}
"#;
    let result = run_test(code, &["Argument::String"], &["error(0,"]);
    assert_eq!(result.code.matches("::proctor_libc::strdup(").count(), 1);
    assert_eq!(result.code.matches("render(").count(), 3);
    run_test(
        &code.replace("render(&mut buf, 1)", "render(other, 1)"),
        &["Argument::String"],
        &["error(0,", "strdup("],
    );
    run_test(
        &code
            .replace("-> &[i8]", "-> [i8; 2]")
            .replace("&buf[index]", "buf[index]"),
        &["Argument::String"],
        &["error(0,", "strdup("],
    );
}

#[test]
fn err_with_null_format_only_prints_the_program_and_errno() {
    run_test(
        r#"
extern "C" { fn err(code: i32, fmt: *const i8, ...) -> !; }
pub unsafe fn fail(code: i32) -> ! {
    if code == 1 { err(1, 0 as *const i8); }
    err(code, std::ptr::null())
}
"#,
        &["last_os_error", "eprintln!(\"{}\"", "::std::process::exit("],
        &["fprintf(", "err(code,", "err(1,", "eprintln!(\": "],
    );
}

#[test]
fn errx_exits_without_printing_an_os_error() {
    run_test(
        r#"
extern "C" { fn errx(code: i32, fmt: *const i8, ...) -> !; }
pub unsafe fn fail(code: i32) -> ! {
    errx(code, b"invalid %d\0" as *const u8 as *const i8, code)
}
"#,
        &[
            "::proctor_libc::fprintf(",
            "eprintln!()",
            "::std::process::exit(",
        ],
        &["last_os_error", "errx(code,", "os error "],
    );
}

#[test]
fn sort_recovers_an_owned_array_after_pointer_promotion() {
    let input = r#"
use core::ffi::c_void as V;
type Cmp = unsafe extern "C" fn(*const V, *const V) -> i32;
extern "C" { fn qsort(p: *mut V, n: usize, width: usize, cmp: Option<Cmp>); }
struct Entry { key: i32 }
unsafe extern "C" fn compare(a: *const V, b: *const V) -> i32 {
    (*(a as *const Entry)).key.wrapping_sub((*(b as *const Entry)).key)
}
unsafe fn reorder(mut data: Box<[Entry]>, used: usize) {
    qsort((&mut data[..]).as_mut_ptr() as *mut _, used,
        core::mem::size_of::<Entry>(), Some(compare as Cmp));
}
"#;
    run_test(
        input,
        &["sort_unstable_by", "let ___n = used", "a: &crate::Entry"],
        &["qsort(("],
    );
    for unsupported in [
        input.replace("data[..]", "data[1..]"),
        input.replace("size_of::<Entry>", "size_of::<i32>"),
        input.replace(
            "unsafe extern \"C\" fn compare",
            "#[no_mangle] unsafe extern \"C\" fn compare",
        ),
    ] {
        run_test(&unsupported, &["qsort(("], &["sort_unstable_by"]);
    }
}

#[test]
fn copy_selects_between_borrowed_bytes_and_an_owned_buffer() {
    let code = r#"
extern "C" { fn memcpy(out: *mut i8, src: *const i8, n: usize) -> *mut i8; }
unsafe fn copy(dst: &mut [i8], opt: Option<Box<[i8]>>, bytes: &[i8], n: usize) {
    memcpy(dst.as_mut_ptr(), if opt.is_some() {
        opt.as_deref().unwrap_or(&[]).as_ptr()
    } else { bytes.as_ptr() }, n);
}
"#;
    run_test(
        code,
        &["if opt.is_some()", "copy_from_slice"],
        &["memcpy(dst."],
    );
    for unsupported in [
        code.replace("bytes.as_ptr()", "dst.as_ptr()"),
        code.replace("memcpy(dst", "let address = memcpy(dst"),
    ] {
        run_test(&unsupported, &["memcpy(dst."], &["copy_from_slice"]);
    }
}

#[test]
fn memcpy_uses_the_current_part_of_each_slice_cursor() {
    run_test(
        r#"
extern "C" {
    fn memcpy(dst: *mut core::ffi::c_void, src: *const core::ffi::c_void, n: usize);
}
pub struct SliceCursorMut<'a, T>(&'a mut [T]);
impl<T> SliceCursorMut<'_, T> {
    pub fn as_mut_ptr(&mut self) -> *mut T { self.0.as_mut_ptr() }
    pub fn as_slice_mut(&mut self) -> &mut [T] { self.0 }
}
pub struct SliceCursor<'a, T>(&'a [T]);
impl<T> SliceCursor<'_, T> {
    pub fn as_ptr(&self) -> *const T { self.0.as_ptr() }
    pub fn as_slice(&self) -> &[T] { self.0 }
}
pub unsafe fn update(mut dst: SliceCursorMut<'_, u32>, src: SliceCursor<'_, u32>) {
    memcpy(dst.as_mut_ptr() as *mut _, src.as_ptr() as *const _, core::mem::size_of::<[u32; 4]>());
}
"#,
        &["as_slice_mut()", "as_slice()", "copy_from_slice"],
        &["memcpy(dst."],
    );
}

#[test]
fn copy_between_shifted_views_of_one_cursor_uses_a_single_borrow() {
    let input = r#"
extern "C" {
    fn memcpy(dst: *mut core::ffi::c_void, src: *const core::ffi::c_void, n: usize);
}
struct SliceCursorMut<'a, T>(&'a mut [T], usize);
impl<T> SliceCursorMut<'_, T> {
    fn as_mut_ptr(&mut self) -> *mut T { self.0[self.1..].as_mut_ptr() }
    fn as_slice(&self) -> &[T] { &self.0[self.1..] }
    fn as_slice_mut(&mut self) -> &mut [T] { &mut self.0[self.1..] }
    fn as_deref_mut(&mut self) -> SliceCursorMut<'_, T> {
        SliceCursorMut(self.0, self.1)
    }
    fn offset_by(mut self, n: isize) -> Self { self.1=self.1.wrapping_add_signed(n); self }
}
struct SliceCursor<'a, T>(&'a [T]);
impl<'a, T> SliceCursor<'a, T> {
    fn new(s: &'a [T]) -> Self { Self(s) }
    fn offset_by(self, n: isize) -> Self { Self(&self.0[n as usize..]) }
    fn as_ptr(&self) -> *const T { self.0.as_ptr() }
    fn as_slice(&self) -> &[T] { self.0 }
}
unsafe fn update(mut dst: SliceCursorMut<'_, i32>, src: &[i32], skip: isize, n: usize) {
    memcpy(dst.as_deref_mut().offset_by(-skip).as_mut_ptr() as *mut _,
        SliceCursor::new(dst.as_slice()).offset_by(skip).as_ptr() as *const _,
        n.wrapping_mul(core::mem::size_of::<i32>()));
}
"#;
    run_test(
        input,
        &[".min(___src)", ".offset_by(___start)", ".copy_within("],
        &[".to_vec()", "copy_from_slice"],
    );
    run_test(
        &input.replace("new(dst.as_slice())", "new(src)"),
        &["copy_from_slice"],
        &["copy_within"],
    );
}

#[test]
fn memory_calls_keep_the_cursor_base_across_an_errno_check() {
    let input = r#"
use core::ffi::c_void;
extern "C" {
    fn __errno_location() -> *mut i32;
    fn memmove(dst: *mut c_void, src: *const c_void, n: usize) -> *mut c_void;
    fn memcpy(dst: *mut c_void, src: *const c_void, n: usize) -> *mut c_void;
}
struct SliceCursorMut<'a, T>(&'a mut [T]);
impl<T> SliceCursorMut<'_, T> {
    fn as_mut_ptr(&mut self) -> *mut T { self.0.as_mut_ptr() }
    fn as_slice(&self) -> &[T] { self.0 }
    fn as_slice_mut(&mut self) -> &mut [T] { self.0 }
}
struct SliceCursor<'a, T>(&'a [T]);
impl<'a, T> SliceCursor<'a, T> {
    fn new(s: &'a [T]) -> Self { Self(s) }
    fn offset_by(self, n: isize) -> Self { Self(&self.0[n as usize..]) }
    fn as_ptr(&self) -> *const T { self.0.as_ptr() }
    fn as_slice(&self) -> &[T] { self.0 }
}
unsafe fn update(mut buf: SliceCursorMut<'_, i8>, src: &[i8], skip: isize, n: usize) {
    if *__errno_location() != 0 { return; }
    memmove(buf.as_mut_ptr() as *mut _,
        SliceCursor::new(buf.as_slice()).offset_by(skip).as_ptr() as *const _, n);
    memcpy(buf.as_mut_ptr() as *mut _, src.as_ptr() as *const _, n);
}
"#;
    run_test(
        input,
        &[
            "as_slice_mut()",
            "copy_within",
            "copy_from_slice",
            "Errno::last_raw()",
        ],
        &[".to_vec()", "memmove(buf.", "memcpy(buf."],
    );
    run_test(
        &input.replace("new(buf.as_slice())", "new(src)"),
        &["copy_from_slice"],
        &["copy_within"],
    );
}

#[test]
fn memory_calls_recover_cast_pointer_methods_on_byte_slices() {
    run_test(
        r#"
use core::ffi::c_void;
extern "C" {
    fn memcpy(dst: *mut c_void, src: *const c_void, len: usize) -> *mut c_void;
    fn memset(dst: *mut c_void, c: i32, len: usize) -> *mut c_void;
}
unsafe fn copy(dst: &mut [i8], src: &[u8]) {
    memcpy(dst.as_mut_ptr().cast(), src.as_ptr().cast(), src.len());
    memset(dst.as_mut_ptr().cast::<c_void>(), 0, 1);
}
"#,
        &["copy_from_slice", ".fill("],
        &["memcpy(dst.", "memset(dst."],
    );
}

#[test]
fn memcpy_reborrows_the_destination_through_a_mutable_reference() {
    run_test(
        r#"
extern "C" { fn memcpy(dst: *mut u8, src: *const u8, len: usize); }
pub unsafe fn copy(output: &mut Vec<u8>, input: &[u8]) {
    memcpy(output.as_mut_ptr(), input.as_ptr(), input.len());
}
"#,
        &["copy_from_slice", "&mut *(output)"],
        &["memcpy(output."],
    );
}

#[test]
fn test_memcpy_autoref() {
    run_test(
        r#"
extern "C" {
    fn memcpy(__dest: *mut core::ffi::c_void, __src: *const core::ffi::c_void, __n: usize) -> *mut core::ffi::c_void;
}
#[repr(C)]
pub struct s {
    pub buf: [core::ffi::c_uchar; 10],
}
pub unsafe extern "C" fn foo(mut p: *mut s, mut q: *mut s) {
    memcpy(
        ((*p).buf).as_mut_ptr() as *mut core::ffi::c_void,
        ((*q).buf).as_mut_ptr() as *const core::ffi::c_void,
        10,
    );
}
        "#,
        &["&mut", "&(", "copy_from_slice"],
        &[],
    );
}

#[test]
fn test_memcpy_from_int_object_to_byte_array() {
    let res = run_test(
        r#"
extern "C" {
    fn memcpy(__dest: *mut core::ffi::c_void, __src: *const core::ffi::c_void, __n: usize) -> *mut core::ffi::c_void;
}

pub unsafe fn foo(x: i32) {
    let mut raw = [0i8; 4];
    memcpy(
        raw.as_mut_ptr() as *mut _,
        &raw const x as *const std::ffi::c_void,
        ::core::mem::size_of::<i32>(),
    );
}
        "#,
        &[
            "let ___src = &(x)",
            "bytemuck::bytes_of(___src)",
            "bytemuck::cast_slice_mut::<_",
            "copy_from_slice(___src)",
        ],
        &["memcpy(raw.as_mut_ptr"],
    );
    assert!(res.bytemuck);
    assert!(!res.bytemuck_derive);
}

#[test]
fn memcpy_keeps_the_source_temporary_alive_through_the_copy() {
    run_test(
        r#"
extern "C" {
    fn memcpy(dst: *mut core::ffi::c_void, src: *const core::ffi::c_void, n: usize) -> *mut core::ffi::c_void;
}
pub unsafe fn emit(bytes: &mut [u8], n: usize) {
    memcpy(
        bytes.as_mut_ptr() as *mut _,
        &mut (n as i16) as *mut i16 as *const core::ffi::c_void,
        core::mem::size_of::<i16>(),
    );
}
"#,
        &["bytemuck::bytes_of", "copy_from_slice"],
        &["memcpy(bytes.as_mut_ptr"],
    );
}

#[test]
fn test_memcpy_from_float_object_to_byte_array() {
    let res = run_test(
        r#"
extern "C" {
    fn memcpy(__dest: *mut core::ffi::c_void, __src: *const core::ffi::c_void, __n: usize) -> *mut core::ffi::c_void;
}

pub unsafe fn foo(x: f32) {
    let mut raw = [0i8; 4];
    memcpy(
        raw.as_mut_ptr() as *mut _,
        &raw const x as *const std::ffi::c_void,
        ::core::mem::size_of::<f32>(),
    );
}
        "#,
        &[
            "let ___src = &(x)",
            "bytemuck::bytes_of(___src)",
            "copy_from_slice(___src)",
        ],
        &["memcpy(raw.as_mut_ptr"],
    );
    assert!(res.bytemuck);
    assert!(!res.bytemuck_derive);
}

#[test]
fn test_memcpy_from_no_uninit_struct_to_byte_array() {
    let res = run_test(
        r#"
extern "C" {
    fn memcpy(__dest: *mut core::ffi::c_void, __src: *const core::ffi::c_void, __n: usize) -> *mut core::ffi::c_void;
}

#[repr(C)]
pub struct House {
    pub floors: i32,
    pub bedrooms: i32,
    pub bathrooms: f64,
}

impl Copy for House {}
impl Clone for House {
    fn clone(&self) -> House {
        *self
    }
}

pub unsafe fn foo(floors: i32) {
    let mut house = House { floors, bedrooms: 3, bathrooms: 2.0 };
    let mut raw = [0i8; 16];
    memcpy(
        raw.as_mut_ptr() as *mut _,
        &raw const house as *const std::ffi::c_void,
        ::core::mem::size_of::<House>(),
    );
}
        "#,
        &[
            "#[derive(bytemuck::NoUninit)]",
            "let ___src = &(house)",
            "bytemuck::bytes_of(___src)",
            "copy_from_slice(___src)",
        ],
        &["memcpy(raw.as_mut_ptr"],
    );
    assert!(res.bytemuck);
    assert!(res.bytemuck_derive);
}

#[test]
fn test_memcpy_from_padded_struct_to_byte_array_is_left_alone() {
    let res = run_test(
        r#"
extern "C" {
    fn memcpy(__dest: *mut core::ffi::c_void, __src: *const core::ffi::c_void, __n: usize) -> *mut core::ffi::c_void;
}

#[repr(C)]
pub struct Padded {
    pub a: i8,
    pub b: i32,
}

impl Copy for Padded {}
impl Clone for Padded {
    fn clone(&self) -> Padded {
        *self
    }
}

pub unsafe fn foo(x: Padded) {
    let mut raw = [0i8; 8];
    memcpy(
        raw.as_mut_ptr() as *mut _,
        &raw const x as *const std::ffi::c_void,
        ::core::mem::size_of::<Padded>(),
    );
}
        "#,
        &["memcpy(raw.as_mut_ptr"],
        &["bytemuck::NoUninit", "bytemuck::bytes_of"],
    );
    assert!(!res.bytemuck);
    assert!(!res.bytemuck_derive);
}

#[test]
fn test_offset_memory_calls_use_slice_replacements() {
    run_test(
        r#"
extern "C" {
    fn memcpy(__dest: *mut core::ffi::c_void, __src: *const core::ffi::c_void, __n: usize) -> *mut core::ffi::c_void;
    fn memmove(__dest: *mut core::ffi::c_void, __src: *const core::ffi::c_void, __n: usize) -> *mut core::ffi::c_void;
    fn memset(__s: *mut core::ffi::c_void, __c: core::ffi::c_int, __n: usize) -> *mut core::ffi::c_void;
}

pub unsafe fn foo(mut src: &[u8], mut dst: &mut [u8]) {
    memcpy(dst.as_mut_ptr().offset(2) as *mut _, src.as_ptr().offset(1) as *const _, 4);
    memmove(dst.as_mut_ptr().offset(1) as *mut _, dst.as_ptr() as *const _, 4);
    memset(dst.as_mut_ptr().offset(6) as *mut _, 0, 2);
}
pub unsafe fn copy_signed(src: &[i8], dst: &mut [i8]) {
    memcpy(dst.as_mut_ptr().offset(2) as *mut _, src.as_ptr().offset(1) as *const _, 4);
}
        "#,
        &[
            "copy_from_slice",
            "copy_within",
            ".fill",
            "(2) as",
            "(6) as usize..",
        ],
        &[
            "memcpy(dst.as_mut_ptr",
            "memmove(dst.as_mut_ptr",
            ".to_vec()",
            "memset(dst.as_mut_ptr",
        ],
    );
}

#[test]
fn test_strncpy_from_short_slice_caps_copy_len() {
    run_test(
        r#"
extern "C" {
    fn strncpy(__dest: *mut i8, __src: *const i8, __n: usize) -> *mut i8;
}

pub unsafe fn copy_name(mut src: &[i8]) {
    let mut dst = [1i8; 64];
    strncpy(dst.as_mut_ptr(), src.as_ptr(), 63);
}
        "#,
        &[
            "___dst.fill(0)",
            "copy_from_slice(&___src[..___len])",
            "position(|&___c|",
            "___c == 0",
            ".min(___n)",
            "bytemuck::cast_slice::<_, u8>",
            "bytemuck::cast_slice_mut::<_, u8>",
        ],
        &[
            "std::ptr::write_bytes",
            "std::ptr::copy_nonoverlapping",
            "copy_from_slice(&src[..63])",
        ],
    );
}

#[test]
fn test_strncpy_copies_into_nested_static_in_place() {
    run_test(
        r#"
extern "C" {
    fn strncpy(__dest: *mut i8, __src: *const i8, __n: usize) -> *mut i8;
}

static mut COMMON: [[i8; 256]; 100] = [[0; 256]; 100];

pub unsafe fn copy_static(mut src: &[i8], idx: usize) {
    strncpy(COMMON[idx].as_mut_ptr(), src.as_ptr(), 255);
}
        "#,
        &[
            "&mut (COMMON[idx])",
            "___dst.fill(0)",
            "copy_from_slice(&___src[..___len])",
        ],
        &["strncpy(COMMON[idx].as_mut_ptr()"],
    );
}

#[test]
fn test_slice_cursor_offset_by_as_ptr_uses_safe_byte_slice() {
    run_test(
        r#"
extern "C" {
    fn strlen(__s: *const i8) -> usize;
    fn atoi(__nptr: *const i8) -> i32;
}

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

pub unsafe fn parse_len(
    cursor: crate::slice_cursor::SliceCursor<'_, i8>,
    mut_cursor: crate::slice_cursor::SliceCursorMut<'_, i8>,
    start: isize,
) -> usize {
    strlen(cursor.offset_by(start).as_ptr())
        + atoi(cursor.offset_by(start).as_ptr()) as usize
        + strlen(mut_cursor.offset_by(start).as_ptr())
}
        "#,
        &[
            "std::ffi::CStr::from_bytes_until_nul",
            "::proctor_libc::atoi",
            "bytemuck::cast_slice::<_",
            "(cursor.offset_by(start)).as_slice()",
            "(mut_cursor.offset_by(start)).as_deref().as_slice()",
        ],
        &[
            "std::ffi::CStr::from_ptr",
            "std::slice::from_raw_parts((cursor.offset_by(start).as_ptr())",
        ],
    );
}

#[test]
fn zero_length_field_does_not_bound_a_trailing_string() {
    let out = run_test(
        r#"
#[repr(C)]
struct Record { label: [i8; 8], data: [i8; 0] }
extern "C" { fn strcmp(a: *const i8, b: *const i8) -> i32; }
unsafe fn cmp(record: &Record, key: &[i8]) -> (i32, i32) {
    (strcmp(record.label.as_ptr(), key.as_ptr()),
     strcmp(record.data.as_ptr(), key.as_ptr()))
}
"#,
        &["::proctor_libc::strcmp", "strcmp(record.data.as_ptr()"],
        &["strcmp(record.label.as_ptr()"],
    );
    assert_eq!(out.code.matches("::proctor_libc::strcmp").count(), 1);
}

#[test]
fn test_string_compare_copy_and_concat_use_proctor_libc() {
    run_test(
        r#"
extern "C" {
    fn strcmp(__s1: *const i8, __s2: *const i8) -> i32;
    fn strncmp(__s1: *const i8, __s2: *const i8, __n: usize) -> i32;
    fn strcpy(__dest: *mut i8, __src: *const i8) -> *mut i8;
    fn strcat(__dest: *mut i8, __src: *const i8) -> *mut i8;
    fn strncat(__dest: *mut i8, __src: *const i8, __n: usize) -> *mut i8;
}

pub unsafe fn foo(mut src: &[i8]) -> i32 {
    let mut dst = [0i8; 32];
    strcpy(dst.as_mut_ptr(), src.as_ptr());
    strcat(dst.as_mut_ptr(), b"-\0" as *const u8 as *const i8);
    strncat(dst.as_mut_ptr(), b"xxy\0" as *const u8 as *const i8, 2);
    strcmp(dst.as_ptr(), b"abc-xx\0" as *const u8 as *const i8)
        + strncmp(dst.as_ptr(), src.as_ptr(), 3)
}
        "#,
        &[
            "::proctor_libc::strcpy",
            "::proctor_libc::strcat",
            "::proctor_libc::strncat",
            "::proctor_libc::strcmp",
            "::proctor_libc::strncmp",
        ],
        &[
            "strcmp(dst.as_ptr",
            "strncmp(dst.as_ptr",
            "strcpy(dst.as_mut_ptr",
            "strcat(dst.as_mut_ptr",
            "strncat(dst.as_mut_ptr",
        ],
    );
}

#[test]
fn test_string_stdio_rewrites_safe_slice_calls() {
    run_test(
        r#"
extern "C" {
    fn sprintf(__s: *mut i8, __format: *const i8, ...) -> i32;
    fn snprintf(__s: *mut i8, __maxlen: usize, __format: *const i8, ...) -> i32;
    fn sscanf(__s: *const i8, __format: *const i8, ...) -> i32;
}

pub unsafe fn foo(mut input: &[i8], mut n: i32) -> i32 {
    let mut buf = [0i8; 64];
    let a = sprintf(buf.as_mut_ptr(), b"x%d\0" as *const u8 as *const i8, n);
    let b = snprintf(buf.as_mut_ptr(), 64, b"%04x\0" as *const u8 as *const i8, n);
    let c = sscanf(input.as_ptr(), b"%d\0" as *const u8 as *const i8, &raw mut n);
    a + b + c
}
        "#,
        &[
            "::proctor_libc::fprintf(",
            "::xj_scanf::sscanf(",
            "Argument::ULong",
            "___dst[___len] = 0",
        ],
        &[
            "sprintf(buf.as_mut_ptr",
            "snprintf(buf.as_mut_ptr",
            "sscanf(input.as_ptr",
        ],
    );
}

#[test]
fn test_string_stdio_rewrites_mut_slice_receiver_without_temp_borrow() {
    run_test(
        r#"
extern "C" {
    fn snprintf(__s: *mut i8, __maxlen: usize, __format: *const i8, ...) -> i32;
}

pub unsafe fn foo(mut buf: Box<[i8]>, n: i32) -> i32 {
    snprintf((&mut buf[..]).as_mut_ptr(), 64, b"%d\0" as *const u8 as *const i8, n)
}
        "#,
        &["::proctor_libc::fprintf(", "bytemuck::cast_slice_mut"],
        &["bytemuck::cast_slice_mut(&mut ((&mut", "snprintf((&mut buf"],
    );
}

#[test]
fn test_string_stdio_reborrows_mut_slice_local() {
    run_test(
        r#"
extern "C" {
    fn sprintf(__s: *mut i8, __format: *const i8, ...) -> i32;
}

pub unsafe fn foo(mut output_pointer: &mut [u8], n: i32) -> u8 {
    sprintf(output_pointer.as_mut_ptr() as *mut i8, b"%04x\0" as *const u8 as *const i8, n);
    output_pointer = &mut output_pointer[1..];
    output_pointer[0]
}
        "#,
        &["::proctor_libc::fprintf(", "&mut *(output_pointer)"],
        &["let ___dst = ((output_pointer));", "sprintf(output_pointer"],
    );
}

#[test]
fn test_string_stdio_skips_raw_and_unsupported_calls() {
    run_test(
        r#"
extern "C" {
    fn sprintf(__s: *mut i8, __format: *const i8, ...) -> i32;
    fn sscanf(__s: *const i8, __format: *const i8, ...) -> i32;
}

pub unsafe fn foo(mut out: *mut i8, mut input: &[i8], mut n: i32, mut consumed: usize) {
    sprintf(out, b"%d\0" as *const u8 as *const i8, n);
    sscanf(input.as_ptr(), b"%s\0" as *const u8 as *const i8, out);
}
        "#,
        &["sprintf(out", "sscanf(input.as_ptr"],
        &["std::io::Cursor::new"],
    );
}

#[test]
fn test_string_stdio_rewrites_sscanf_num_conversion() {
    run_test(
        r#"
extern "C" {
    fn sscanf(__s: *const i8, __format: *const i8, ...) -> i32;
}

pub unsafe fn foo(mut input: &[i8], mut i: usize) -> i32 {
    let mut data = [0i32; 4];
    let mut consumed: usize = 0;
    sscanf(
        input.as_ptr(),
        b"%d%zn\0" as *const u8 as *const i8,
        (&mut data)[i..].as_mut_ptr(),
        &raw mut consumed,
    )
}
        "#,
        &[
            "::xj_scanf::sscanf(",
            "%d%zn",
            "&mut (consumed)",
            "&mut ((&mut data)[i..])[0]",
        ],
        &["sscanf(input.as_ptr"],
    );
}

#[test]
fn test_string_stdio_rewrites_leading_sscanf_num_conversion() {
    run_test(
        r#"
extern "C" {
    fn sscanf(__s: *const i8, __format: *const i8, ...) -> i32;
}

pub unsafe fn foo(mut input: &[i8], mut consumed: i32, mut n: i32) -> i32 {
    sscanf(
        input.as_ptr(),
        b"%n%d\0" as *const u8 as *const i8,
        &raw mut consumed,
        &raw mut n,
    )
}
        "#,
        &["::xj_scanf::sscanf(", "%n%d", "&mut (consumed)", "&mut (n)"],
        &["sscanf(input.as_ptr"],
    );
}

#[test]
fn distance_to_search_result_uses_the_common_buffer_end() {
    let out = run_test(
        r#"
use std::ffi::c_void;
extern "C" {
    fn rawmemchr(s: *const c_void, byte: i32) -> *mut c_void;
    fn memchr(s: *const c_void, byte: i32, n: usize) -> *mut c_void;
}
unsafe fn position(s: &[i8], other: &[i8], i: usize, n: usize) {
    let _a = (rawmemchr(s[i..].as_ptr() as *const _, 10) as *mut i8).offset_from(s.as_ptr());
    let _b = (memchr(s.as_ptr() as *const _, 10, n) as *mut i8).offset_from(s[i..].as_ptr());
    let _c = (rawmemchr(s.as_ptr() as *const _, 10) as *mut i8).offset_from(other.as_ptr());
    let _d = (rawmemchr(s.as_ptr() as *const _, 10) as *mut i32).offset_from(s.as_ptr() as *const i32);
}
"#,
        &["___tail", ".len() as isize", "___bytes[..(n) as"],
        &["rawmemchr(s.", "memchr(s."],
    );
    assert_eq!(out.code.matches(".offset_from(").count(), 2, "{}", out.code);
}

#[test]
fn reverse_and_sentinel_searches_use_existing_byte_views() {
    run_test(
        r#"
use std::ffi::c_void;
extern "C" {
    fn memrchr(s: *const c_void, byte: i32, n: usize) -> *mut c_void;
    fn rawmemchr(s: *const c_void, byte: i32) -> *mut c_void;
}
unsafe fn find(s: &[i8], dst: &mut [u8], n: usize, raw: *const c_void) {
    let _a = memrchr(s.as_ptr() as *const _, -1, n);
    let _b = memrchr(dst.as_mut_ptr() as *const _, 0, dst.len());
    let _c = rawmemchr(s.as_ptr() as *const _, 10);
    let _d = rawmemchr(raw, 10);
}
"#,
        &[
            ".rposition(",
            "[..___n]",
            ".wrapping_add(i)",
            "::proctor_libc::memchr(",
            "rawmemchr(raw, 10)",
        ],
        &[
            "memrchr(s.as_ptr()",
            "memrchr(dst.as_mut_ptr()",
            "rawmemchr(s.as_ptr()",
            "from_raw_parts",
        ],
    );
}

#[test]
fn sentinel_search_and_advance_retain_the_input_end() {
    let code = r#"
use core::ffi::c_void;
extern "C" { fn rawmemchr(p: *const c_void, byte: i32) -> *mut c_void; }
unsafe fn separate(mut s: &[i8], count: usize) -> &[i8] {
    for _ in 0..count {
        s = {
            let found = rawmemchr(s.as_ptr() as *const _, 0);
            if found.is_null() { &[] } else {
                std::slice::from_raw_parts(found as *const _, 2_000_000)
            }
        };
        s = &s[1..];
    }
    s
}
unsafe fn combined(mut s: &[i8], count: usize, byte: i32) -> &[i8] {
    for _ in 0..count {
        s = std::slice::from_raw_parts(
            ((rawmemchr((s).as_ptr() as *const _, byte) as *const i8).offset(1)),
            2_000_000,
        );
    }
    s
}
unsafe fn unsigned(s: &[u8]) -> &[u8] {
    std::slice::from_raw_parts(
        (rawmemchr(s[1..].as_ptr() as *const _, -1) as *const u8).add(1),
        2_000_000,
    )
}
unsafe fn void_advance(s: &[i8], byte: i32) -> &[i8] {
    std::slice::from_raw_parts(
        (rawmemchr(s.as_ptr() as *const _, byte).offset(1)) as *const _,
        2_000_000,
    )
}
"#;
    let result = run_test(
        code,
        &[
            "__bytes.iter().position(",
            "&__bytes[i..]",
            "&__bytes[__pos + 1..]",
        ],
        &["from_raw_parts", ".offset(", ".add(", "::proctor_libc::"],
    );
    assert_eq!(
        result.code.matches(".position(").count(),
        4,
        "{}",
        result.code
    );
}

#[test]
fn sentinel_suffix_requires_a_byte_advance_and_the_pointer_length_hint() {
    let code = r#"
use core::ffi::c_void;
extern "C" { fn rawmemchr(p: *const c_void, byte: i32) -> *mut c_void; }
unsafe fn search(s: &[i8]) {
    let _ = std::slice::from_raw_parts(
        (rawmemchr(s.as_ptr() as *const _, 0) as *const i8).offset(1), 2_000_000);
}
"#;
    for other in [
        code.replace("2_000_000", "4"),
        code.replace("offset(1)", "offset(-1)"),
        code.replace("*const i8", "*const u32"),
        code.replace("*const i8).offset(1)", "*const u32).offset(1) as *const i8"),
        code.replace("offset(1)", "offset(1) as *const u32"),
        code.replace("s: &[i8]", "s: *const c_void")
            .replace("s.as_ptr() as *const _", "s"),
    ] {
        run_test(&other, &["from_raw_parts", ".offset("], &["__pos"]);
    }
}

#[test]
fn bounded_reverse_search_borrows_the_full_suffix_or_an_empty_slice() {
    let code = r#"
use core::ffi::c_void;
extern "C" { fn memrchr(p: *const c_void, byte: i32, n: usize) -> *mut c_void; }
unsafe fn search(s: &Option<Box<[i8]>>, n: usize) -> &[i8] {
    {
        let found = memrchr(s.as_deref().unwrap_or(&[]).as_ptr() as *const _, -1, n);
        if found.is_null() {
            &[]
        } else {
            std::slice::from_raw_parts(found as *const _, 2_000_000)
        }
    }
}
"#;
    run_test(
        code,
        &[
            "__bytes[..n]",
            ".rposition(",
            "&__bytes[i..]",
            ".unwrap_or(&[])",
        ],
        &["from_raw_parts", ".wrapping_add("],
    );
    let fixed = code.replace("2_000_000", "1");
    run_test(&fixed, &["from_raw_parts"], &["__bytes[i..]"]);
}

#[test]
fn bounded_search_cursor_keeps_the_rest_of_the_slice() {
    let code = r#"
mod slice_cursor {
    pub struct SliceCursor<'a, T>(&'a [T]);
    impl<'a, T> SliceCursor<'a, T> {
        pub fn new(s: &'a [T]) -> Self { Self(s) }
        pub fn empty() -> Self { Self(&[]) }
        pub fn as_slice(&self) -> &'a [T] { self.0 }
        pub fn as_ptr(&self) -> *const T { self.0.as_ptr() }
        pub fn offset_by(self, n: isize) -> Self { Self(&self.0[n as usize..]) }
        pub unsafe fn from_raw_parts(p: *const T, n: usize) -> Self { Self(std::slice::from_raw_parts(p, n)) }
    }
}
extern "C" { fn memchr(p: *const u8, byte: i32, n: usize) -> *mut u8; }
unsafe fn search(s: &[i8], n: usize) -> slice_cursor::SliceCursor<'_, i8> {
    {
        let found = memchr(s.as_ptr() as *const u8, 42, n);
        if found.is_null() {
            slice_cursor::SliceCursor::empty()
        } else {
            slice_cursor::SliceCursor::from_raw_parts(found as *const _, 2_000_000)
        }
    }
}
"#;
    run_test(
        code,
        &[
            "__bytes[..n]",
            ".position(",
            "SliceCursor::new(&__bytes[i..])",
        ],
        &["memchr(s.as_ptr()", "from_raw_parts(found"],
    );
    run_test(
        &code.replace(
            "memchr(s.as_ptr()",
            "memchr(slice_cursor::SliceCursor::new(s).offset_by(1).as_ptr()",
        ),
        &[
            ".as_slice()",
            "__bytes[..n]",
            "SliceCursor::new(&__bytes[i..])",
        ],
        &["from_raw_parts(found"],
    );
    run_test(
        &code.replace("s: &[i8], n:", "s: slice_cursor::SliceCursor<'_, i8>, n:"),
        &[".as_slice()", "SliceCursor::new(&__bytes[i..])"],
        &["from_raw_parts(found"],
    );
}

#[test]
fn test_string_and_memory_searches_use_safe_replacements() {
    run_test(
        r#"
extern "C" {
    fn strchr(__s: *const i8, __c: i32) -> *mut i8;
    fn strrchr(__s: *const i8, __c: i32) -> *mut i8;
    fn strstr(__haystack: *const i8, __needle: *const i8) -> *mut i8;
    fn memchr(__s: *const core::ffi::c_void, __c: i32, __n: usize) -> *mut core::ffi::c_void;
    fn memcmp(__s1: *const core::ffi::c_void, __s2: *const core::ffi::c_void, __n: usize) -> i32;
}

pub unsafe fn foo(mut s: &[i8], mut bytes: &[u8]) -> i32 {
    (!strchr(s.as_ptr(), 'x' as i32).is_null()) as i32
        + (!strrchr(s.as_ptr(), 'y' as i32).is_null()) as i32
        + (!strstr(s.as_ptr(), b"zz\0" as *const u8 as *const i8).is_null()) as i32
        + (!memchr(bytes.as_ptr() as *const _, 7, bytes.len()).is_null()) as i32
        + memcmp(bytes.as_ptr() as *const _, b"abc\0" as *const u8 as *const _, 3)
}
        "#,
        &[
            "::proctor_libc::strchr",
            "::proctor_libc::strrchr",
            "::proctor_libc::strstr",
            "::proctor_libc::memchr",
            "::proctor_libc::memcmp",
        ],
        &[
            "strchr(s.as_ptr",
            "strrchr(s.as_ptr",
            "strstr(s.as_ptr",
            "memchr(bytes.as_ptr",
            "memcmp(bytes.as_ptr",
        ],
    );
}

#[test]
fn test_strcspn_accepts_byte_string_reject_set() {
    run_test(
        r#"
extern "C" {
    fn strcspn(__s: *const i8, __reject: *const i8) -> usize;
}

pub unsafe fn foo() -> usize {
    let mut input = [0i8; 16];
    input[0] = b'a' as i8;
    input[1] = b'\n' as i8;
    strcspn(input.as_ptr(), b"\n\0" as *const u8 as *const i8)
}
        "#,
        &["::proctor_libc::strcspn", "b\"\\n\\0\""],
        &["strcspn(input.as_ptr"],
    );
}

#[test]
fn test_setlocale_preserved_when_return_value_is_ignored() {
    run_test(
        r#"
const LC_ALL: i32 = 6;
extern "C" {
    fn setlocale(category: i32, locale: *const i8) -> *mut i8;
}

pub unsafe fn initialize_locale() {
    setlocale(LC_ALL, b"\0" as *const u8 as *const i8);
}
        "#,
        &["setlocale(LC_ALL,"],
        &[],
    );
}

#[test]
fn pointer_byte_copy_preserves_the_source_cast_and_count() {
    run_test(
        r#"
unsafe fn append(dst: &mut [i8], bytes: Vec<u8>, n: usize) {
    dst.as_mut_ptr().copy_from_nonoverlapping(bytes.as_ptr().cast(), n);
    dst[n] = 0;
}
"#,
        &[
            ".copy_from_slice(",
            "bytemuck::cast_slice_mut",
            "dst[n] = 0",
        ],
        &["copy_from_nonoverlapping", "from_raw_parts"],
    );
}

#[test]
fn pointer_byte_copy_does_not_duplicate_a_count_with_side_effects() {
    run_test(
        r#"
unsafe fn copy(dst: &mut [u8], src: &[u8], n: &mut usize) {
    dst.as_mut_ptr().copy_from_nonoverlapping(src.as_ptr(), std::mem::take(n));
}
"#,
        &[".copy_from_nonoverlapping("],
        &["copy_from_slice"],
    );
}

#[test]
fn pointer_copy_element_count_is_not_a_byte_count() {
    run_test(
        r#"
unsafe fn append(dst: &mut [u32], src: &[u32], n: usize) {
    dst.as_mut_ptr().copy_from_nonoverlapping(src.as_ptr(), n);
}
"#,
        &[".copy_from_nonoverlapping("],
        &["copy_from_slice"],
    );
}

#[test]
fn ctype_direct_mask_preserves_unsigned_result() {
    run_test(
        r#"
const _ISspace: u32 = 8192;
extern "C" { fn __ctype_b_loc() -> *mut *const u16; }
unsafe fn space(c: i8) -> bool {
    c != 0 && *(*__ctype_b_loc()).offset(c as isize) & _ISspace as u16 != 0
}
unsafe fn mask(c: i8) -> u16 {
    *(*__ctype_b_loc()).offset(c as isize) & _ISspace as u16
}
"#,
        &["matches!", "0x0b", "_ISspace as u16"],
        &[".offset(", "(*__ctype_b_loc())"],
    );
}

#[test]
fn test_ctype_masks_use_ascii_classification() {
    run_test(
        r#"
pub const _ISalnum: core::ffi::c_uint = 8;
pub const _ISalpha: core::ffi::c_uint = 1024;
pub const _ISspace: core::ffi::c_uint = 8192;

extern "C" {
    fn __ctype_b_loc() -> *mut *const core::ffi::c_ushort;
}

pub unsafe fn foo(mut c: core::ffi::c_char) -> core::ffi::c_int {
    let mut n = 0;
    if *(*__ctype_b_loc()).offset(c as core::ffi::c_int as isize) as core::ffi::c_int
        & _ISalnum as core::ffi::c_int as core::ffi::c_ushort as core::ffi::c_int
        != 0
    {
        n += 1;
    }
    if *(*__ctype_b_loc()).offset(c as core::ffi::c_int as isize) as core::ffi::c_int
        & _ISalpha as core::ffi::c_int as core::ffi::c_ushort as core::ffi::c_int
        != 0
    {
        n += 1;
    }
    if (*(*__ctype_b_loc()).offset(c as core::ffi::c_int as isize)) as core::ffi::c_int
        & _ISspace as core::ffi::c_int as core::ffi::c_ushort as core::ffi::c_int
        != 0
    {
        n += 1;
    }
    n
}
        "#,
        &[
            ".is_ascii_alphanumeric()",
            ".is_ascii_alphabetic()",
            "matches!",
            "0x0b",
        ],
        &[
            ".is_alphanumeric()",
            ".is_alphabetic()",
            ".is_whitespace()",
            ".is_ascii_whitespace()",
        ],
    );
}

#[test]
fn foreign_logarithms_keep_their_precision() {
    run_test(
        r#"
extern "C" { fn log(x: f64) -> f64; fn logf(x: f32) -> f32; }
unsafe fn entropy(n: usize) -> (f64, f32) {
    (log(n as f64), logf(1.0))
}
fn report(log: fn(i32)) { log(1) }
"#,
        &["f64::ln(n as f64)", "f32::ln(1.0)", "log(1)"],
        &["log(n as f64)", "logf(1.0)"],
    );
}

#[test]
fn local_exit_callback_is_not_process_exit() {
    run_test(
        r#"
fn invoke(exit: fn(&[u8]), value: &[u8]) { exit(value); }
"#,
        &["exit(value)"],
        &["process::exit"],
    );
}

#[test]
fn test_exit_and_time_calls_use_safe_replacements() {
    run_test(
        r#"
type time_t = i64;

extern "C" {
    fn exit(__status: i32);
    fn time(__timer: *mut time_t) -> time_t;
}

pub unsafe fn foo() -> time_t {
    let mut current_time: time_t = 0;
    time(&raw mut current_time);
    let now: time_t = time(std::ptr::null_mut());
    if now < current_time {
        exit(1);
    }
    now
}
        "#,
        &[
            "std::process::exit",
            "std::time::SystemTime::now()",
            "std::time::UNIX_EPOCH",
            "current_time = ___time",
        ],
        &["time(&raw", "time(std::ptr::null_mut", "exit(1);"],
    );
}

#[test]
fn test_assert_fail_block_rewrites_to_assert_statement() {
    run_test(
        r#"
extern "C" {
    fn __assert_fail(
        __assertion: *const core::ffi::c_char,
        __file: *const core::ffi::c_char,
        __line: core::ffi::c_uint,
        __function: *const core::ffi::c_char,
    ) -> !;
}

pub unsafe fn foo(mut x: core::ffi::c_int) {
    if x != 0 {} else {
        __assert_fail(
            b"x\0" as *const u8 as *const core::ffi::c_char,
            b"a.c\0" as *const u8 as *const core::ffi::c_char,
            5 as core::ffi::c_uint,
            b"foo\0" as *const u8 as *const core::ffi::c_char,
        );
    }
    x += 1;
}
        "#,
        &["assert!(x != 0);", "x += 1;"],
        &["b\"x\\0\""],
    );
}

#[test]
fn standalone_false_assertions_preserve_the_diverging_arm() {
    run_test(
        r#"
extern "C" {
    fn __assert_fail(e: *const i8, file: *const i8, line: u32, func: *const i8) -> !;
}
const FUNC: [i8; 2] = [102, 0];
unsafe fn f(code: i32) -> i32 {
    match code {
        1 => 42,
        2 => __assert_fail(b"0\0" as *const u8 as *const i8,
                           b"x.c\0" as *const u8 as *const i8, 12, [b'f' as i8, b'\0' as i8].as_ptr()),
        _ => __assert_fail(b"0\0" as *const u8 as *const i8,
                           b"x.c\0" as *const u8 as *const i8, 12, FUNC.as_ptr()),
    }
}
"#,
        &["unreachable!()"],
        &["__assert_fail(b"],
    );
}

#[test]
fn test_assert_fail_block_with_trailing_semicolon() {
    run_test(
        r#"
extern "C" { fn __assert_fail() -> !; }
pub unsafe fn check(n: usize) {
    if n == 1 || n == 2 {} else { __assert_fail(); };
}
"#,
        &["assert!(n == 1 || n == 2);"],
        &["__assert_fail();"],
    );
}

#[test]
fn test_assert_fail_block_with_non_empty_then_is_left_alone() {
    run_test(
        r#"
extern "C" {
    fn __assert_fail(
        __assertion: *const core::ffi::c_char,
        __file: *const core::ffi::c_char,
        __line: core::ffi::c_uint,
        __function: *const core::ffi::c_char,
    ) -> !;
}

pub unsafe fn foo(mut x: core::ffi::c_int) {
    if x != 0 {
        x += 1;
    } else {
        __assert_fail(
            b"x\0" as *const u8 as *const core::ffi::c_char,
            b"a.c\0" as *const u8 as *const core::ffi::c_char,
            5 as core::ffi::c_uint,
            b"foo\0" as *const u8 as *const core::ffi::c_char,
        );
    }
}
        "#,
        &["__assert_fail", "x += 1;"],
        &["assert!"],
    );
}

#[test]
fn test_trig_abs_and_difftime_calls_use_safe_replacements() {
    run_test(
        r#"
extern "C" {
    fn abs(__x: core::ffi::c_int) -> core::ffi::c_int;
    fn sin(__x: core::ffi::c_double) -> core::ffi::c_double;
    fn cos(__x: core::ffi::c_double) -> core::ffi::c_double;
    fn atan2(__y: core::ffi::c_double, __x: core::ffi::c_double) -> core::ffi::c_double;
    fn difftime(__time1: core::ffi::c_long, __time0: core::ffi::c_long) -> core::ffi::c_double;
}

pub unsafe fn foo(mut i: core::ffi::c_int, mut x: f64, mut y: f64) -> f64 {
    abs(i) as f64 + sin(x) + cos(y) + atan2(y, x) + difftime(i as core::ffi::c_long, 0)
}
        "#,
        &[
            "i.abs()",
            "x.sin()",
            "y.cos()",
            "y.atan2(x)",
            "(i as core::ffi::c_long) as f64 - 0 as f64",
        ],
        &["abs(i)", "sin(x)", "cos(y)", "atan2(y, x)", "difftime(i"],
    );
}

#[test]
fn test_libc_preserves_existing_io_module() {
    let result = run_test(
        r#"
mod c_lib {
    pub static mut STDOUT_ERROR: i32 = 0;
    pub fn helper() -> i32 { 7 }
}
extern "C" { fn atoi(buf: *const i8) -> i32; }
pub unsafe fn f(s: *const i8) -> i32 { atoi(s) }
"#,
        &[
            "::proctor_libc::atoi",
            "CStr::from_ptr",
            "to_bytes_with_nul",
            "pub fn helper()",
            "STDOUT_ERROR",
        ],
        &["fn peek", "fn parse_integer", "from_raw_parts"],
    );
    assert_eq!(result.code.matches("mod c_lib").count(), 1);
}

#[test]
fn test_libc_skips_locally_defined_names() {
    run_test(
        r#"
unsafe fn atoi(x: *const i8) -> i32 { 7 }
unsafe fn f(s: *const i8) -> i32 { atoi(s) }
"#,
        &["atoi(s)"],
        &["proctor_libc", "xj_scanf"],
    );
}

#[test]
fn strto_preserves_only_the_first_suffix_byte_when_the_pointer_does_not_escape() {
    let input = r#"
extern "C" {
    fn strtol(s: *const i8, end: *mut *mut i8, base: i32) -> i64;
}
pub unsafe fn parse(s: &[i8]) -> bool {
    let mut tail = std::ptr::null_mut();
    let n = strtol(s.as_ptr(), &raw mut tail, 10);
    if *tail == 0 { return n != 0; }
    let other = std::ffi::CString::new("12x").unwrap();
    let m = strtol(other.as_ptr(), &mut tail, 16);
    (*tail) as i32 == 120 && m > n
}
"#;
    run_test(
        input,
        &[
            "tail: i8",
            "___rest.first().copied()",
            "as_bytes_with_nul()",
        ],
        &["from_ptr", "*tail", "*___end"],
    );
    run_test(
        &input.replace("if *tail == 0", "if tail == s.as_ptr().cast_mut()"),
        &["tail = ___rest.as_ptr().cast_mut()", "*tail"],
        &["tail: i8", "*___end"],
    );
}

#[test]
fn sleep_keeps_calls_that_observe_the_remaining_seconds() {
    run_test(
        r#"
extern "C" { fn sleep(seconds: u32) -> u32; }
unsafe fn pause(n: u32) -> u32 {
    sleep(n);
    sleep(n + 1)
}
"#,
        &["thread::sleep", "Duration::from_secs", "sleep(n + 1)"],
        &["sleep(n);"],
    );
}

#[test]
fn unix_credential_calls_require_known_group_storage() {
    let result = run_test(
        r#"
extern "C" {
    fn getgid() -> u32;
    fn getuid() -> u32;
    fn setuid(id: u32) -> i32;
    fn setgid(id: u32) -> i32;
    fn setgroups(n: usize, groups: *const u32) -> i32;
}
pub unsafe fn credentials(ids: Vec<nix::unistd::Gid>, other: Vec<nix::unistd::Gid>) -> i32 {
    let group = getgid();
    if setgroups(1, &raw const group) < 0 { return -1; }
    setgroups(ids.len(), ids.as_ptr().cast());
    setgroups(other.len(), ids.as_ptr().cast());
    setgid(group);
    setuid(getuid())
}
"#,
        &[
            "::nix::unistd::setgroups(&[",
            "::nix::unistd::setgroups(&ids)",
            "setgroups(other.len(), ids.as_ptr().cast())",
            "::nix::unistd::getuid().as_raw()",
            "::nix::unistd::setgid(",
            "::nix::unistd::setuid(",
        ],
        &["setgroups(1,"],
    );
    assert!(result.nix);
    let local = run_test(
        "fn getuid() -> u32 { 42 } pub fn f() -> u32 { getuid() }",
        &["getuid()"],
        &["::nix::"],
    );
    assert!(!local.nix);
}

#[test]
fn owned_accounts_and_command_environment_require_compatible_uses() {
    let input = r#"
#[repr(C)]
pub struct UserEntry { uid: u32, pw_gid: u32, pw_name: *mut i8, pw_dir: *mut i8 }
extern "C" {
    fn getpwuid(id: u32) -> *mut UserEntry;
    fn getpwnam(s: *const i8) -> *mut UserEntry;
    fn setenv(key: *const i8, val: *const i8, replace: i32) -> i32;
}
fn read(name: &std::ffi::CStr) {}
pub unsafe fn prepare(id: u32, name: std::ffi::CString) {
    let mut user: Option<&mut UserEntry> = getpwnam(name.as_ptr()).as_mut();
    if user.is_none() { user = getpwuid(id).as_mut(); }
    if user.is_some() {
        let n = (*user.as_deref().unwrap()).pw_gid;
        read(std::ffi::CStr::from_ptr((*user.as_deref().unwrap()).pw_name));
    }
    setenv(b"USER_DIR\0" as *const u8 as *const i8, if !user.is_none() {
        (*user.as_deref().unwrap()).pw_dir as *const i8
    } else { b"/fallback\0" as *const u8 as *const i8 }, 1);
    user = None;
    std::os::unix::process::CommandExt::exec(&mut std::process::Command::new("app"));
}
"#;
    let result = run_test(
        input,
        &[
            "::nix::unistd::User::from_name",
            "::nix::unistd::User::from_uid",
            ".gid.as_raw()",
            ".as_c_str()",
            "entry.dir.clone()",
            "PathBuf::from(\"/fallback\")",
            ".env(\"USER_DIR\"",
        ],
        &[".as_mut()", "setenv(b", "from_ptr("],
    );
    assert!(result.nix);
    for other in [
        input.replace("}, 1);", "}, 0);"),
        input.replace(").pw_gid", ").uid"),
        input.replace("std::os::unix::process::CommandExt::exec", "std::mem::drop"),
    ] {
        let result = run_test(&other, &["getpwnam(name.as_ptr())", "setenv(b"], &[".env("]);
        assert!(!result.nix);
    }
}

#[test]
fn err_after_exec_reports_the_returned_error() {
    run_test(
        r#"
extern "C" { fn err(status: i32, fmt: *const i8, ...) -> !; }
pub unsafe fn launch(command: &mut std::process::Command) {
    let failure = std::os::unix::process::CommandExt::exec(command);
    err(1, b"exec\0" as *const u8 as *const i8);
}
"#,
        &["failure.to_string()"],
        &["last_os_error()"],
    );
}

#[test]
fn err_reuses_literal_printf_conversions_and_preserves_unknown_inputs() {
    run_test(
        r#"
extern "C" { fn err(code: i32, format: *const i8, ...) -> !; }
pub unsafe fn fail(code: i32, arg: &[i8], format: *const i8) -> ! {
    if code == 1 { err(1, format, arg.as_ptr()); }
    let _word = std::ffi::CStr::from_ptr(arg.as_ptr());
    err(code, b"%s (%i)\0" as *const u8 as *const i8, arg.as_ptr(), code);
}
"#,
        &[
            "err(1, format,",
            "from_bytes_until_nul",
            "last_os_error()",
            "::proctor_libc::fprintf(",
            "Argument::String",
            "Argument::Long",
            "::std::process::exit(",
        ],
        &["err(code, b", "from_ptr("],
    );
}

#[test]
fn errno_reads_and_writes_around_a_fallible_operation() {
    let result = run_test(
        r#"
extern "C" { fn __errno_location() -> *mut i32; fn read_value() -> i32; }
pub unsafe fn read() -> bool {
    *__errno_location() = 0;
    let rc = read_value();
    rc > 0 && *__errno_location() == 0
}
"#,
        &["Errno::set_raw(0)", "Errno::last_raw() == 0"],
        &["*__errno_location()"],
    );
    assert!(result.nix);
}

#[test]
fn max_width_conversions_read_and_advance_a_borrowed_suffix() {
    let code = r#"
extern "C" {
    fn strtoimax(s: *const i8, end: *mut *mut i8, base: i32) -> i64;
    fn __errno_location() -> *mut i32;
}
pub unsafe fn parse(s: &[i8]) -> bool {
    let mut end = std::ptr::null_mut();
    let value = strtoimax(s.as_ptr(), &mut end, 10);
    if *__errno_location() != 0 || end == s.as_ptr().cast_mut() { return false; }
    let width = if *end == 75 && *end.offset(1) == 66 { 2 } else { 1 };
    end = end.offset(width as isize);
    value != 0 && *end == 0
}
"#;
    for (name, ty, replacement) in [
        ("strtoimax", "i64", "strtol"),
        ("strtoumax", "u64", "strtoul"),
    ] {
        let src = code.replace("strtoimax", name).replace("i64", ty);
        run_test(
            &src,
            &[
                &format!("::proctor_libc::{replacement}("),
                "end: &[i8]",
                "end.get(1)",
                "end = &end[width as usize..]",
                "StrtoIntError::OutOfRange",
            ],
            &["*end", "end.offset(", "from_raw_parts"],
        );
    }
}

#[test]
fn strtol_measures_consumption_only_from_the_input_slice() {
    let code = r#"
extern "C" { fn strtol(s: *const i8, end: *mut *mut i8, base: i32) -> i64; }
pub unsafe fn parse(s: &[i8], other: &[i8]) -> isize {
    let mut end = std::ptr::null_mut();
    strtol(s.as_ptr(), &mut end, 10);
    end.offset_from(s.as_ptr().cast_mut())
}
"#;
    run_test(code, &["s.len() - end.len()", "as isize"], &["offset_from"]);
    run_test(
        &code.replace("offset_from(s.", "offset_from(other."),
        &["end.offset_from(other."],
        &["end.len()"],
    );
}

#[test]
fn strtod_borrows_the_remainder_from_a_c_string_including_its_terminator() {
    let code = r#"
extern "C" { fn strtod(s: *const i8, end: *mut *mut i8) -> f64; }
pub unsafe fn parse(s: &std::ffi::CStr) -> isize {
    let mut end = std::ptr::null_mut();
    strtod(s.as_ptr(), &raw mut end);
    if end == s.as_ptr().cast_mut() || *end != 0 { return -1; }
    end.offset_from(s.as_ptr().cast_mut())
}
"#;
    run_test(
        code,
        &[
            "end: &[i8]",
            "s.to_bytes_with_nul().len() - end.len()",
            "end.as_ptr()",
        ],
        &["*end", "offset_from", "from_ptr"],
    );
    run_test(
        &code.replace("&std::ffi::CStr", "std::ffi::CString"),
        &["s.as_bytes_with_nul().len() - end.len()"],
        &["*end", "offset_from", "from_ptr"],
    );
}

#[test]
fn strtol_borrows_the_remainder_for_position_checks_and_forward_steps() {
    run_test(
        r#"
extern "C" { fn strtol(s: *const i8, end: *mut *mut i8, base: i32) -> i64; }
pub unsafe fn parse(s: &[i8]) -> bool {
    let mut end: *mut i8 = std::ptr::null_mut();
    strtol(s.as_ptr(), &raw mut end, 10);
    if end == s.as_ptr().cast_mut() { return false; }
    if *end == 75 { end = end.offset(1); }
    *end == 0
}
"#,
        &[
            "end: &[i8]",
            "end = ___rest;",
            "end.as_ptr()",
            "end = &end[1..]",
        ],
        &["*end", "end.offset", "from_raw_parts"],
    );
}

#[test]
fn strtol_remainder_can_be_rebound_to_walk_an_owned_buffer() {
    let input = r#"
extern "C" { fn strtol(s: *const i8, end: *mut *mut i8, base: i32) -> i64; }
unsafe fn parse(input: &[i8], mut bytes: Option<Box<[i8]>>) {
    let mut end = std::ptr::null_mut();
    let count = strtol(input.as_ptr(), &mut end, 10);
    if end == input.as_ptr().cast_mut() || *end != 0 { return; }
    end = bytes.as_deref_mut().unwrap_or(&mut []).as_mut_ptr();
    let mut i = 0;
    while i < count {
        *end = 1;
        end = end.offset(13);
        i += 13;
    }
}
"#;
    run_test(
        input,
        &[
            "end = ___rest",
            "black_box(Box::leak(",
            "end[0] = 1",
            "end.get_mut(13..)",
        ],
        &["*end", "end.offset("],
    );
    run_test(
        &input.replace("i += 13;", "i += 13; if bytes.is_none() { break; }"),
        &["end.offset("],
        &["Box::leak("],
    );
}

#[test]
fn strtol_preserves_conversion_errors_for_the_caller() {
    let result = run_test(
        r#"
extern "C" {
    fn strtol(s: *const i8, end: *mut *mut i8, base: i32) -> i64;
    fn __errno_location() -> *mut i32;
}
unsafe fn parse(s: &[i8]) -> i64 {
    strtol(s.as_ptr(), std::ptr::null_mut(), 10)
}
pub unsafe fn check(s: &[i8]) -> i32 {
    parse(s);
    *__errno_location()
}
"#,
        &[
            "if ___code != 0",
            "Errno::set_raw(___code)",
            "Errno::last_raw()",
        ],
        &["*__errno_location()"],
    );
    assert!(result.nix);
}

#[test]
fn test_libc_numeric_conversions_keep_end_pointers_and_error_values() {
    run_test(
        r#"
extern "C" {
    fn strtol(s: *const i8, end: *mut *mut i8, base: i32) -> i64;
    fn strtoul(s: *const i8, end: *mut *mut i8, base: i32) -> u64;
    fn strtod(s: *const i8, end: *mut *mut i8) -> f64;
    fn atof(s: *const i8) -> f64;
    fn atoll(s: *const i8) -> i64;
    fn __errno_location() -> *mut i32;
    fn report(code: i32);
}
pub unsafe fn f(s: &[i8], out: *mut *mut i8) -> i64 {
    let mut end = std::ptr::null_mut();
    let value = strtol(s.as_ptr(), &raw mut end, 10);
    if *__errno_location() != 0 { report(*__errno_location()); }
    let x = strtoul(end, out, 16);
    let y = strtod(s.as_ptr(), std::ptr::null_mut());
    let z = atof(s.as_ptr());
    value + x as i64 + y as i64 + z as i64 + atoll(s.as_ptr())
}
"#,
        &[
            "::proctor_libc::strtol(",
            "::proctor_libc::strtoul(",
            "::proctor_libc::strtod(",
            "::proctor_libc::atof(",
            "::proctor_libc::atol(",
            "___rest.as_ptr()",
            "report(error0)",
            "OutOfRange",
        ],
        &["*__errno_location()", "from_raw_parts", "num_traits"],
    );
}

#[test]
fn sprintf_accepts_literal_dollars_but_leaves_argument_positions_alone() {
    run_test(
        r#"
extern "C" { fn sprintf(dst: *mut i8, fmt: *const i8, ...) -> i32; }
unsafe fn f(dst: &mut [i8], n: i32) {
    sprintf(dst.as_mut_ptr(), b"%d $name %%$\0".as_ptr() as *const i8, n);
    sprintf(dst.as_mut_ptr(), b"%1$d\0".as_ptr() as *const i8, n);
    sprintf(dst.as_mut_ptr(), b"%*2$d\0".as_ptr() as *const i8, n, n);
}
"#,
        &[
            "::proctor_libc::fprintf(",
            r#"sprintf(dst.as_mut_ptr(), b"%1$d"#,
            r#"sprintf(dst.as_mut_ptr(), b"%*2$d"#,
        ],
        &[r#"sprintf(dst.as_mut_ptr(), b"%d $name"#],
    );
}

#[test]
fn snprintf_preserves_dynamic_precision_and_a_conditional_separator() {
    let code = r#"
extern "C" { fn snprintf(dst: *mut i8, n: usize, fmt: *const i8, ...) -> i32; }
unsafe fn join(prefix: &[i8], n: usize, name: &[i8]) -> i32 {
    let mut out = [0i8; 64];
    snprintf(out.as_mut_ptr(), out.len(), b"%.*s%s%s\0" as *const u8 as *const i8,
        n as i32, prefix.as_ptr(),
        if n != 0 { b"/\0" as *const u8 as *const i8 } else { b"\0" as *const u8 as *const i8 },
        name.as_ptr())
}
"#;
    for input in [code.to_owned(), code.replace(" as *const u8", ".as_ptr()")] {
        let result = run_test(
            &input,
            &[
                "Argument::Int",
                "&*(prefix)",
                "if n != 0",
                "&*(name)",
                "copy_from_slice",
            ],
            &["snprintf(out.", "from_ptr"],
        );
        assert_eq!(result.code.matches("Argument::String").count(), 3);
    }
}

#[test]
fn snprintf_measures_then_writes_with_each_assigned_format() {
    let code = r#"
extern "C" { fn snprintf(p: *mut i8, n: usize, fmt: *const i8, ...) -> i32; }
unsafe fn f(out: &mut [i8], n: i32) -> i32 {
    let mut fmt: &[i8] = bytemuck::cast_slice(b"%d\0");
    let a = snprintf(0 as *mut i8, 0, fmt.as_ptr(), n);
    snprintf(out.as_mut_ptr(), out.len(), fmt.as_ptr(), n);
    fmt = bytemuck::cast_slice(b"\xff%s\0");
    a + snprintf(std::ptr::null_mut(), 0, fmt.as_ptr(), b"\x80\0".as_ptr())
}
"#;
    let result = run_test(
        code,
        &[
            "::std::io::sink()",
            "Argument::Long",
            "Argument::String",
            "copy_from_slice",
            "&*(fmt)",
        ],
        &["snprintf(0", "snprintf(std", "snprintf(out"],
    );
    assert_eq!(result.code.matches("::proctor_libc::fprintf").count(), 3);
    run_test(
        &code.replace(
            "fmt = bytemuck::cast_slice(b\"\\xff%s\\0\");",
            "if n == 0 { fmt = bytemuck::cast_slice(b\"%s\\0\"); }",
        ),
        &["snprintf(std"],
        &["::proctor_libc::Argument::String"],
    );
}

#[test]
fn snprintf_forwards_different_integer_layouts_using_the_call_arguments() {
    let code = r#"
extern "C" {
    fn strlen(s: *const i8) -> usize;
    fn snprintf(p: *mut i8, n: usize, fmt: *const i8, ...) -> i32;
}
unsafe fn write(out: &mut [i8], fmt: &[i8], width: i32, n: u32) -> i32 {
    let size = strlen(fmt.as_ptr());
    if width == 0 {
        snprintf(out.as_mut_ptr(), size, fmt.as_ptr(), n)
    } else {
        snprintf(out.as_mut_ptr(), size, fmt.as_ptr(), width, n)
    }
}
unsafe fn caller(out: &mut [i8]) {
    write(out, bytemuck::cast_slice(b"%x\0"), 0, 32);
    write(out, bytemuck::cast_slice(b"%*u\0"), 64, 7);
}
"#;
    run_test(
        code,
        &["Argument::UInt", "Argument::Int", "&*(fmt)"],
        &["snprintf(out."],
    );
    for input in [
        code.replace("%x", "%s"),
        code.replace("%x", "%n"),
        code.replace("%x", "%lc"),
        code.replace("%*u", "%2$u"),
        code.replace("fmt.as_ptr(), n)", "fmt.as_ptr(), n as *const i8)"),
    ] {
        run_test(&input, &["snprintf(out."], &[]);
    }
}

#[test]
fn snprintf_uses_forwarded_bytes_for_matching_direct_callers() {
    let code = r#"
extern "C" { fn snprintf(p: *mut i8, n: usize, fmt: *const i8, ...) -> i32; }
pub(crate) unsafe fn write(out: &mut [i8], mut fmt: &[i8], n: u32, text: &[i8]) -> i32 {
    let size = snprintf(std::ptr::null_mut(), 0, fmt.as_ptr(), n, text.as_ptr());
    size + snprintf(out.as_mut_ptr(), out.len(), fmt.as_ptr(), n, text.as_ptr())
}
unsafe fn caller(out: &mut [i8], s: &[i8]) {
    write(out, bytemuck::cast_slice(b"\xff%08X=%s\0"), 1, s);
    write(out, bytemuck::cast_slice(b"%08X %s\0"), 2, s);
}
"#;
    let result = run_test(
        code,
        &[
            "::std::io::sink()",
            "Argument::ULong",
            "Argument::String",
            "&*(fmt)",
            "&*(text)",
            "copy_from_slice",
        ],
        &["snprintf(std", "snprintf(out"],
    );
    assert_eq!(result.code.matches("::proctor_libc::fprintf").count(), 2);
    let exported = utils::compilation::run_compiler_on_str(code, |tcx| {
        super::replace_libc_with_exports(tcx, &["write".into()])
    })
    .unwrap();
    assert!(!exported.proctor_libc);
    for input in [
        code.replace("%08X %s", "%08lX %s"),
        code.replace(r"%08X %s\0", "%08X %s"),
        code.replace("pub(crate)", "pub"),
        code.replace("let size =", "fmt = &[0]; let size ="),
        code.replace("let size =", "let _alias = write; let size ="),
        code.replace(r#"bytemuck::cast_slice(b"%08X %s\0")"#, "s"),
        code.replace("n, text.as_ptr()", "n as f64, text.as_ptr()"),
        code.replace("%08X", "%*X")
            .replace("n, text.as_ptr()", "n as f64, n, text.as_ptr()"),
    ] {
        run_test(
            &input,
            &["snprintf(std", "snprintf(out"],
            &["::proctor_libc::fprintf"],
        );
    }
}

#[test]
fn snprintf_requires_a_known_zero_size_for_a_null_destination() {
    run_test(
        r#"
extern "C" { fn snprintf(p: *mut i8, n: usize, fmt: *const i8, ...) -> i32; }
unsafe fn f(n: usize) -> i32 {
    snprintf(std::ptr::null_mut(), n, b"%d\0" as *const u8 as *const i8, 2)
}
"#,
        &["snprintf(std"],
        &["::std::io::sink()", "::proctor_libc::fprintf"],
    );
}

#[test]
fn test_libc_sprintf_uses_bytes_and_snprintf_retains_the_full_count() {
    run_test(
        r##"
extern "C" {
    fn snprintf(s: *mut i8, n: usize, fmt: *const i8, ...) -> i32;
    fn sprintf(s: *mut i8, fmt: *const i8, ...) -> i32;
}
pub unsafe fn f(b: &mut [i8], n: usize) -> i32 {
    let written = sprintf(b.as_mut_ptr(), b"%s:%d\0".as_ptr() as *const i8,
        b"\xff\0".as_ptr() as *const i8, -7i32);
    written + snprintf(b.as_mut_ptr(), n, b"#%.2x%.2x%.2x\0" as *const u8 as *const i8,
        255i32, 204i32, 0i32)
}
"##,
        &[
            "::proctor_libc::fprintf",
            "Argument::String",
            "___capacity != 0",
            "___capacity - 1",
            "___dst[___len] = 0",
            "___count",
        ],
        &[
            "format_args!",
            ".to_str()",
            "sprintf(b.as_mut_ptr",
            "snprintf(b.as_mut_ptr",
        ],
    );
}

#[test]
fn test_sprintf_constant_byte_array_into_optional_buffer() {
    run_test(
        r#"
extern "C" {
    fn sprintf(out: *mut i8, fmt: *const i8, ...) -> i32;
}
const FMT: [i8; 4] = [b'%' as i8, b'l' as i8, b'd' as i8, 0];
pub unsafe fn write(mut out: Option<Box<[i8]>>, n: i64) -> i32 {
    sprintf(out.as_deref_mut().unwrap_or(&mut []).as_mut_ptr(), FMT.as_ptr(), n)
}
"#,
        &[
            "::proctor_libc::fprintf",
            "Argument::Long",
            "copy_from_slice",
            "FMT",
        ],
        &["sprintf(out."],
    );
}

#[test]
fn memcpy_keeps_the_byte_count_when_copying_from_a_literal() {
    run_test(
        r#"
extern "C" { fn memcpy(p: *mut core::ffi::c_void, q: *const core::ffi::c_void, n: usize) -> *mut core::ffi::c_void; }
unsafe fn copy(dst: &mut [i8]) {
    memcpy(dst.as_mut_ptr() as *mut _, b"a\0b\0" as *const u8 as *const _, 3);
}
"#,
        &["copy_from_slice", r#"b"a\0b\0""#],
        &["memcpy(dst.", "CStr::"],
    );
}

#[test]
fn memset_zeroes_one_record_through_a_slice_with_a_full_word_union() {
    let input = r#"
#[repr(C)]
union Word { tag: u8, number: u32, bytes: [u8; 4] }
#[repr(C)]
struct Record { length: i32, value: Word }
const BYTES: usize = core::mem::size_of::<Record>();
extern "C" { fn memset(p: *mut core::ffi::c_void, c: i32, n: usize) -> *mut core::ffi::c_void; }
unsafe fn reset(buf: &mut [Record]) {
    memset(buf.as_mut_ptr() as *mut _, 0, BYTES);
}
"#;
    run_test(
        input,
        &["[0] =", "length: 0", "number: 0"],
        &["memset(buf.", "tag: 0"],
    );
    for code in [
        input.replace("size_of::<Record>", "size_of::<Word>"),
        input.replace(", 0, BYTES", ", 1, BYTES"),
        input.replace("tag: u8", "tag: *mut i8"),
    ] {
        run_test(&code, &["memset(buf."], &["number: 0"]);
    }
}

#[test]
fn memset_initializes_only_the_requested_records_after_growth() {
    let input = r#"
struct Entry { size: usize, data: Option<Box<[i8]>> }
struct Buffer { records: Option<Box<[Entry]>> }
extern "C" { fn memset(dst: *mut core::ffi::c_void, byte: i32, length: usize) -> *mut core::ffi::c_void; }
unsafe fn clear(buf: &mut Buffer, old: usize, new: usize) {
    memset(buf.records.as_deref_mut().unwrap_or(&mut [])[old..].as_mut_ptr() as *mut _, 0,
           (new - old).wrapping_mul(core::mem::size_of::<Entry>()));
}
"#;
    run_test(
        input,
        &["[old..]", "new -", "fill_with", "size: 0", "data: None"],
        &["memset(buf.", "bytes_of_mut"],
    );
    for code in [
        input.replace(", 0,", ", 1,"),
        input.replace("size_of::<Entry>", "size_of::<i8>"),
        input.replace("Option<Box<[i8]>>", "Box<[i8]>"),
    ] {
        run_test(&code, &["memset(buf."], &["fill_with"]);
    }
}

#[test]
fn memset_zeroes_nullable_fields_without_filling_arbitrary_bytes() {
    let code = r#"
#[repr(C)]
struct Link<'a> { tag: i32, ptr: *mut u8, next: Option<&'a mut Link<'a>> }
extern "C" { fn memset(p: *mut core::ffi::c_void, c: i32, n: usize) -> *mut core::ffi::c_void; }
unsafe fn clear(mut link: Link<'_>) {
    memset(&raw mut link as *mut _, 0, std::mem::size_of::<Link>());
}
"#;
    run_test(
        code,
        &["tag: 0", "ptr: ::std::ptr::null_mut()", "next: None"],
        &["memset(&raw", "bytes_of_mut"],
    );
    for original in [
        code.replace(", 0,", ", 1,"),
        code.replace("size_of::<Link>", "size_of::<i32>"),
        code.replace("Option<&'a mut Link<'a>>", "&'a mut Link<'a>"),
        code.replace("memset(&raw", "let _ptr = memset(&raw"),
    ] {
        run_test(&original, &["memset(&raw"], &["next: None", "bytes_of_mut"]);
    }
}

#[test]
fn memset_over_complete_pod_and_network_byte_order() {
    let code = r#"
#[repr(C)]
struct Record { src: u16, dst: u16, addr: u32 }
impl Copy for Record {}
impl Clone for Record { fn clone(&self) -> Self { *self } }
extern "C" {
    fn memset(p: *mut core::ffi::c_void, c: i32, n: usize) -> *mut core::ffi::c_void;
    fn htons(port: u16) -> u16;
    fn ntohs(port: u16) -> u16;
    fn htonl(addr: u32) -> u32;
    fn ntohl(addr: u32) -> u32;
}
pub unsafe fn fill(port: u16, addr: u32) -> (u16, u32) {
    let mut record = Record { src: 1, dst: 2, addr: 3 };
    memset(&raw mut record as *mut _, 0, std::mem::size_of::<Record>());
    record.src = htons(port);
    record.addr = htonl(addr);
    (ntohs(record.src), ntohl(record.addr))
}
"#;
    let res = run_test(
        code,
        &["bytes_of_mut(", "u16::to_be(port)", "u32::to_be(addr)"],
        &["memset(&raw", "ntohs(record", "ntohl(record"],
    );
    assert!(res.bytemuck_derive);
    run_test(
        &code.replace(
            "    memset(",
            "    let dst: *mut core::ffi::c_void = memset(",
        ),
        &["memset(&raw"],
        &["bytes_of_mut("],
    );
}

#[test]
fn account_lookup_reads_a_nul_terminated_slice_suffix() {
    let result = run_test(
        r#"
struct Entry { gr_gid: u32 }
extern "C" { fn getgrnam(s: *const i8) -> *mut Entry; }
unsafe fn lookup(buf: &mut [i8], start: usize) -> u32 {
    let entry = getgrnam(buf[start..].as_ptr()).as_mut();
    (*entry.as_deref().unwrap()).gr_gid
}
"#,
        &[
            "Group::from_name",
            "cast_slice(&buf[start..])",
            ".gid.as_raw()",
        ],
        &["getgrnam(buf", ".as_mut()"],
    );
    assert!(result.nix && result.bytemuck);
}

#[test]
fn account_lookup_preserves_conditional_copies_and_shell_fallback() {
    let code = r#"
struct User { pw_uid: u32, pw_name: *mut i8, pw_dir: *mut i8, pw_shell: *mut i8 }
struct Cache { id: u32 }
static mut CACHE: Cache = Cache { id: 1 };
extern "C" {
    fn getpwuid(id: u32) -> *mut User;
    fn strlen(p: *const i8) -> usize;
    fn strcpy(dst: *mut i8, src: *const i8) -> *mut i8;
    fn allocate(n: usize) -> *mut i8;
}
unsafe fn read(needed: bool, dst: *mut i8) {
    let mut user: *mut User = std::ptr::null_mut();
    if needed {
        user = getpwuid(CACHE.id);
        if !user.is_null() {
            strcpy(allocate(1usize.wrapping_add(strlen((*user).pw_name))), (*user).pw_name);
            if !(*user).pw_shell.is_null() && *(*user).pw_shell.offset(0) as i32 != 0 {
                strcpy(dst, (*user).pw_shell);
            } else {
                strcpy(dst, b"/sh\0" as *const u8 as *const i8);
            }
        }
        strcpy(dst, if !user.is_null() {
            (*user).pw_dir as *const i8
        } else { b"/\0" as *const u8 as *const i8 });
    }
}
"#;
    let result = run_test(
        code,
        &[
            "Option<::nix::unistd::User>",
            "Uid::from_raw(CACHE.id)",
            "user.is_none()",
            ".name.as_bytes().len()",
            ".shell.as_os_str()",
            ".is_empty()",
            "map_or(\"/\".as_bytes()",
            ".dir.as_os_str()",
            "strcpy(allocate(",
        ],
        &["getpwuid(CACHE", "(*user)", ".offset(0)", "from_ptr("],
    );
    assert!(result.nix);
    let owned = code.replace(
        "strcpy(allocate(1usize.wrapping_add(strlen((*user).pw_name))), (*user).pw_name);",
        "let mut name = Vec::new();
         name.resize(1 + strlen((*user).pw_name), 0i8);
         let mut name = name.into_boxed_slice();
         strcpy(name[..].as_mut_ptr(), (*user).pw_name);",
    );
    let result = run_test(
        &owned,
        &["::proctor_libc::strcpy", ".as_bytes_with_nul()"],
        &["strcpy(name["],
    );
    assert!(result.bytemuck);
    for unsupported in [
        code.replace("offset(0)", "offset(1)"),
        code.replace("pw_shell.offset", "pw_name.offset"),
        code.replace(
            "if !user.is_null() {",
            "if !user.is_null() { let id = &mut (*user).pw_uid; *id = 42;",
        ),
        code.replace(
            "strcpy(dst, (*user).pw_shell)",
            "strcpy((*user).pw_shell, dst)",
        ),
    ] {
        let result = run_test(
            &unsupported,
            &["getpwuid(CACHE.id)", "user.is_null()"],
            &["User::from_uid"],
        );
        assert!(!result.nix);
    }
}

#[test]
fn account_directory_view_tracks_the_checked_field_and_terminator() {
    let code = r#"
struct User { pw_dir: *mut i8, pw_name: *mut i8 }
extern "C" { fn getpwnam(name: *const i8) -> *mut User; }
fn copy(dir: &[i8]) {}
unsafe fn read(name: Option<Box<[i8]>>) {
    let mut user: Option<&User> = None;
    user = getpwnam(name.as_deref().unwrap_or(&[]).as_ptr()).as_ref();
    if user.is_some() {
        copy(if (*user.unwrap()).pw_dir.is_null() { &[] }
            else { std::slice::from_raw_parts((*user.unwrap()).pw_dir, 2_000_000) });
    }
}
"#;
    let result = run_test(
        code,
        &[
            "User::from_name",
            ".dir.as_os_str()",
            ".as_bytes_with_nul()",
        ],
        &["getpwnam(name.", "from_raw_parts", "user.unwrap()"],
    );
    assert!(result.bytemuck && result.nix);
    for unsupported in [
        code.replace("2_000_000", "2"),
        code.replace("pw_dir.is_null()", "pw_name.is_null()"),
    ] {
        let result = run_test(
            &unsupported,
            &["getpwnam(name.", "from_raw_parts"],
            &["User::from_name"],
        );
        assert!(!result.nix && !result.bytemuck);
    }
}

#[test]
fn account_directory_bytes_and_password_database_cursor() {
    let code = r#"
struct User { pw_dir: *mut i8 }
extern "C" {
    fn getpwuid(id: u32) -> *mut User;
    fn getpwnam(name: *const i8) -> *mut User;
    fn endpwent();
}
fn copy(dir: &std::ffi::CStr) {}
unsafe fn lookup(id: u32, name: Vec<i8>) {
    let mut user = getpwnam(name.as_ptr()).as_ref();
    if user.is_none() { user = getpwuid(id).as_ref(); }
    if user.is_some() {
        copy(std::ffi::CStr::from_ptr((*user.as_deref().unwrap()).pw_dir));
    }
    endpwent();
}
"#;
    let result = run_test(
        code,
        &[
            "User::from_uid",
            "User::from_name",
            "cast_slice(&name)",
            ".dir.as_os_str()",
            ".as_c_str()",
        ],
        &["from_ptr(", "\n    endpwent();"],
    );
    assert!(result.nix && result.bytemuck);
    let borrowed = run_test(
        &code.replace("Vec<i8>", "&[i8]"),
        &["User::from_name", "cast_slice(&name)"],
        &["getpwnam(name.as_ptr())"],
    );
    assert!(borrowed.nix && borrowed.bytemuck);
    let iterating = code
        .replace("    fn endpwent();", "    fn setpwent(); fn endpwent();")
        .replace("    endpwent();", "    setpwent(); endpwent();");
    run_test(&iterating, &["setpwent();\n    endpwent();"], &[]);
}

#[test]
fn static_array_writes_keep_the_destination_borrow_in_the_expression() {
    run_test(
        r#"
extern "C" {
    fn getcwd(buf: *mut i8, n: usize) -> *mut i8;
    fn strcpy(dst: *mut i8, src: *const i8) -> *mut i8;
}
static mut BUF: [i8; 512] = [0; 512];
unsafe fn fill(fallback: &[i8]) {
    if getcwd(BUF.as_mut_ptr(), 512).is_null() {
        strcpy(BUF.as_mut_ptr(), fallback.as_ptr());
    }
}
"#,
        &[
            "current_dir()",
            "::proctor_libc::strcpy",
            "___buf.as_mut_ptr()",
        ],
        &["let ___buf =", "getcwd(BUF.", "strcpy(BUF."],
    );
}

#[test]
fn effective_permissions_and_current_directory_use_bounded_unix_paths() {
    let res = run_test(
        r#"
extern "C" {
    fn eaccess(path: *const i8, mode: i32) -> i32;
    fn getcwd(buf: *mut i8, n: usize) -> *mut i8;
}
unsafe fn check(buf: &mut [i8], n: usize, mode: i32) -> bool {
    !getcwd(buf.as_mut_ptr(), n).is_null() && eaccess(buf.as_ptr(), mode) == 0
}
unsafe fn unknown(ptr: *mut i8) -> bool {
    !getcwd(ptr, 10).is_null() && eaccess(ptr, 4) == 0
}
"#,
        &[
            "current_dir()",
            "___capacity.min(___buf.len())",
            "___buf[___name.len()] = 0",
            "fs::accessat",
            "AtFlags::EACCESS",
            "getcwd(ptr, 10)",
            "eaccess(ptr, 4)",
        ],
        &["getcwd(buf.", "eaccess(buf.", "from_raw_parts"],
    );
    assert_eq!(res.rustix_features, ["fs"]);
}

#[test]
fn stat_uses_metadata_for_supported_fields_only() {
    run_test(
        r#"
#[repr(C)]
pub struct Info { st_mode: u32, st_size: i64, other: i64 }
extern "C" { fn stat(path: *const i8, out: *mut Info) -> i32; }
pub unsafe fn mode(path: &[i8]) -> u32 {
    let mut info = Info { st_mode: 0, st_size: 0, other: 0 };
    if stat(path.as_ptr(), &raw mut info) == -1 { return 0; }
    info.st_mode
}
pub unsafe fn size(path: &[i8]) -> i64 {
    let mut data = Info { st_mode: 0, st_size: 0, other: 0 };
    stat(path.as_ptr(), &mut data);
    data.st_size
}
pub unsafe fn unsupported(path: &[i8]) -> i64 {
    let mut other = Info { st_mode: 0, st_size: 0, other: 0 };
    stat(path.as_ptr(), &mut other);
    other.other
}
"#,
        &[
            "::std::fs::metadata(",
            "info.st_mode =",
            "data.st_size =",
            "stat(path.as_ptr(), &mut other)",
        ],
        &[
            "stat(path.as_ptr(), &raw mut info)",
            "stat(path.as_ptr(), &mut data)",
        ],
    );
}

#[test]
fn case_insensitive_comparisons_use_signed_slices() {
    run_test(
        r#"
extern "C" {
    fn strcasecmp(a: *const i8, b: *const i8) -> i32;
    fn strncasecmp(a: *const i8, b: *const i8, n: usize) -> i32;
}
pub unsafe fn compare(a: &[i8], b: &[i8], n: usize) -> bool {
    strcasecmp(a.as_ptr(), b"get\0".as_ptr() as *const i8) == 0
        && strncasecmp(a.as_ptr(), b.as_ptr(), n) == 0
}
"#,
        &[
            "::proctor_libc::strcasecmp(",
            "::proctor_libc::strncasecmp(",
            "(n) as usize",
        ],
        &["strcasecmp(a.as_ptr()", "from_raw_parts"],
    );
}

#[test]
fn test_perror_constant_prefix() {
    run_test(
        r#"
extern "C" { fn perror(prefix: *const i8); }
pub unsafe fn report(dynamic: *const i8, label: &[i8]) {
    perror(b"open\0unused".as_ptr() as *const i8);
    perror(b"\0" as *const u8 as *const i8);
    perror(dynamic);
    perror(label.as_ptr());
}
"#,
        &[
            "last_os_error()",
            "\"open: \"",
            "\"\"",
            "perror(dynamic)",
            "from_bytes_until_nul",
        ],
        &["unused", "proctor_libc", "perror(label."],
    );
}

#[test]
fn test_libc_string_stdio_native_fallbacks() {
    run_test(
        r#"
extern "C" {
    fn snprintf(s: *mut i8, n: usize, fmt: *const i8, ...) -> i32;
    fn sscanf(s: *const i8, fmt: *const i8, ...) -> i32;
}
pub unsafe fn f(s: &[i8], fmt: *const i8) {
    let mut n = 0i32;
    let mut buf = [0i8; 16];
    snprintf(buf.as_mut_ptr(), 16, fmt, 1);
    snprintf(buf.as_mut_ptr(), 16, b"%n\0" as *const u8 as *const i8, &raw mut n);
    snprintf(buf.as_mut_ptr(), 16, b"%ls\0" as *const u8 as *const i8, s.as_ptr());
    sscanf(s.as_ptr(), b"%d%d\0" as *const u8 as *const i8, &raw mut n, &raw mut n);
}
"#,
        &["snprintf(buf.as_mut_ptr", "sscanf(s.as_ptr"],
        &["proctor_libc", "xj_scanf", "mod c_lib"],
    );
}

#[test]
fn test_libc_mutable_search_preserves_mutable_suffix() {
    run_test(
        r#"
extern "C" {
    fn memchr(s: *const std::ffi::c_void, byte: i32, n: usize) -> *mut std::ffi::c_void;
    fn strchr(s: *const i8, byte: i32) -> *mut i8;
}
pub unsafe fn f(s: &mut [i8]) -> *mut i8 {
    let _p = memchr(s.as_mut_ptr() as *const _, -1, s.len());
    strchr(s.as_mut_ptr(), 42)
}
"#,
        &[
            "::proctor_libc::memchr_mut",
            "[..___n]",
            "::proctor_libc::strchr_mut",
            "s.as_mut_ptr()",
        ],
        &[],
    );
}

#[test]
fn test_libc_borrows_array_behind_raw_pointer_explicitly() {
    run_test(
        r#"
#![deny(dangerous_implicit_autorefs)]
extern "C" { fn strlen(s: *const i8) -> usize; }
struct Entry { name: [i8; 256] }
unsafe fn length(e: *const Entry) -> usize {
    strlen((*e).name.as_ptr())
}
"#,
        &["CStr::from_bytes_until_nul", "&((*e).name)"],
        &[".name)[..]"],
    );
}

#[test]
fn move_within_a_borrowed_box_field_matches_implicit_dereferences() {
    let code = r#"
        extern "C" { fn memmove(dst:*mut core::ffi::c_void, src:*const core::ffi::c_void, n:usize) -> *mut core::ffi::c_void; }
        struct Buffers { left:Box<[u8]>, right:Box<[u8]> }
        unsafe fn update(s:&mut Buffers,t:&Buffers,i:usize,n:usize) {
            memmove((&mut (s.left)[..]).as_mut_ptr().cast(), (&*((*s).left))[i..].as_ptr().cast(),n);
            memmove((&mut (s.left)[..]).as_mut_ptr().cast(), (&*((*s).right))[i..].as_ptr().cast(),n);
            memmove((&mut (s.left)[..]).as_mut_ptr().cast(), (&*((*t).left))[i..].as_ptr().cast(),n);
        }
    "#;
    let out = run_test(code, &["(s.left).copy_within("], &["memmove(("]);
    assert_eq!(out.code.matches("copy_within(").count(), 1, "{}", out.code);
}

#[test]
fn overlapping_move_uses_one_borrow_despite_unrelated_errno() {
    let out = run_test(
        r#"
        extern "C" {
            fn memmove(dst: *mut core::ffi::c_void, src: *const core::ffi::c_void, n: usize) -> *mut core::ffi::c_void;
            fn __errno_location() -> *mut i32;
        }
        unsafe fn shift(a: &mut [u8], i: usize, n: usize) -> i32 {
            memmove(a.as_mut_ptr().cast(), a.as_ptr().offset(i as isize).cast(), n - i);
            memmove(a[i..].as_mut_ptr().cast(), a.as_ptr().cast(), n - i);
            memmove(a.as_mut_ptr() as *mut _, a[i..].as_ptr() as *const _, n - i);
            memmove((&mut a[..]).as_mut_ptr().cast(), (&a[..])[i..].as_ptr().cast(), n - i);
            *__errno_location()
        }
        unsafe fn typed(a: &mut [u16], n: usize) {
            memmove(a.as_mut_ptr().add(1).cast(), a.as_ptr().cast(), n.wrapping_mul(core::mem::size_of::<u16>()));
        }
        unsafe fn used(a: &mut [u8]) -> *mut core::ffi::c_void {
            memmove(a.as_mut_ptr().cast(), a.as_ptr().cast(), 1)
        }
    "#,
        &[".copy_within(", "memmove(a.as_mut_ptr()", "last_raw"],
        &[".to_vec()"],
    );
    assert_eq!(out.code.matches(".copy_within(").count(), 5, "{}", out.code);
}

#[test]
fn only_null_checks_on_foreign_getenv_are_presence_tests() {
    let out = run_test(
        r#"
        extern "C" {
            fn getenv(name: *const i8) -> *mut i8;
            fn secure_getenv(name: *const i8) -> *mut i8;
        }
        unsafe fn enabled(key:&[u8]) -> bool {
            !getenv(b"FLAG\0" as *const u8 as *const i8).is_null()
                && getenv(key.as_ptr().cast()).is_null()
                && secure_getenv(key.as_ptr().cast()).is_null()
        }
        unsafe fn value(key:&[u8]) -> *mut i8 { getenv(key.as_ptr().cast()) }
        mod local {
            fn getenv(_: *const u8) -> *const u8 { std::ptr::null() }
            fn missing() -> bool { getenv(b"OTHER\0".as_ptr()).is_null() }
        }
    "#,
        &[
            "env::var_os",
            "secure_getenv(key",
            "getenv(key",
            "getenv(b\"OTHER",
        ],
        &["env::var("],
    );
    assert_eq!(out.code.matches("env::var_os").count(), 2, "{}", out.code);
}

#[test]
fn stay_raw_for_mixed_offset_units_and_cast_away_const() {
    run_test(
        r#"
        extern "C" {
            fn memmove(dst: *mut core::ffi::c_void, src: *const core::ffi::c_void, n: usize) -> *mut core::ffi::c_void;
        }
        unsafe fn copy_bytes(a:&mut [u16]) {
            memmove(a.as_mut_ptr().cast(), (a.as_ptr() as *const u8).add(2).cast(), 4);
        }
        unsafe fn shared(a:&[u8]) {
            memmove(a.as_ptr() as *mut _, a.as_ptr().add(1).cast(), 2);
        }
    "#,
        &["memmove(a.as_ptr()", "memmove(a.as_mut_ptr()"],
        &["copy_within", "copy_from_slice"],
    );
}

#[test]
fn variadic_forwarding_keeps_a_named_return_borrow_of_a_fixed_input() {
    let code = r#"
#![feature(c_variadic)]
extern "C" { fn vsnprintf(s:*mut i8,n:usize,fmt:*const i8,ap:core::ffi::VaList)->i32; }
unsafe fn write<'a>(s:Option<&'a mut i32>, fmt:&[i8], ap:core::ffi::VaList)->Option<&'a mut i32> {
    let mut stack = [0i8;8];
    let mut other: Option<Box<[i8]>> = None;
    let mut copy = ap.clone();
    let n = 8;
    vsnprintf(if !other.is_none() {
        other.as_deref_mut().unwrap_or(&mut []).as_mut_ptr()
    } else { stack.as_mut_ptr() }, n, fmt.as_ptr(), copy.as_va_list());
    s
}
unsafe extern "C" fn print<'a>(s:Option<&'a mut i32>,fmt:&[i8],mut args:...)->Option<&'a mut i32> {
    write(s,fmt,args.as_va_list())
}
pub unsafe fn run(p: &mut i32) { print(Some(p),bytemuck::cast_slice(b"%d\0"),3); }
"#;
    run_test(
        code,
        &["Argument::Long", "copy_from_slice", "if !other.is_none()"],
        &["args: ...", "VaListImpl", ".as_va_list()"],
    );
    run_test(
        &code.replace("fmt:&[i8]", "fmt:&'a [i8]"),
        &["args: ...", "args.as_va_list()"],
        &["Argument::Long"],
    );
    run_test(
        &code
            .replace("let n = 8;", "let mut n = 8;")
            .replace("stack.as_mut_ptr()", "{ n = 1; &mut stack }.as_mut_ptr()"),
        &["args: ...", "args.as_va_list()"],
        &["Argument::Long"],
    );
}

#[test]
fn variadic_measure_then_write() {
    run_test(
        r#"
#![feature(c_variadic)]
extern "C" { fn vsnprintf(p:*mut i8,n:usize,fmt:*const i8,ap:core::ffi::VaList)->i32; }
unsafe extern "C" fn print(out:&mut [i8], fmt:*const i8, mut args:...)->i32 {
    let mut a:core::ffi::VaListImpl;
    a=args.clone();
    let mut b=a.clone();
    let n=vsnprintf(0 as *mut i8,0,fmt,b.as_va_list());
    vsnprintf(out.as_mut_ptr(),out.len(),fmt,a.as_va_list()) + n
}
pub unsafe fn run(out:&mut [i8])->i32 {
    print(out,b"%*d %s\0" as *const u8 as *const i8, 3, 42, b"x\0".as_ptr())
}
"#,
        &[
            "args: &[::proctor_libc::Argument",
            "std::io::sink()",
            "copy_from_slice",
            "::proctor_libc::Argument::String",
        ],
        &[
            "args: ...",
            ".as_va_list()",
            "VaListImpl",
            "extern \"C\" fn print",
        ],
    );
}

#[test]
fn variadic_list_helper_and_length() {
    run_test(
        r#"
#![feature(c_variadic)]
extern "C" {
    fn vsnprintf(p:*mut i8,n:usize,fmt:*const i8,ap:core::ffi::VaList)->i32;
    fn strlen(p:*const i8)->usize;
}
unsafe fn measure(fmt:*const i8,ap:core::ffi::VaList)->i32 {
    let mut b:core::ffi::VaListImpl;
    b=ap.clone();
    vsnprintf(std::ptr::null_mut(),0,fmt,b.as_va_list()) + strlen(fmt) as i32
}
unsafe extern "C" fn size(fmt:*const i8,mut args:...)->i32 {
    measure(fmt,args.as_va_list())
}
pub unsafe fn run()->i32 {size(b"%d\0" as *const u8 as *const i8,42)}
"#,
        &[
            "fn size(fmt: &[i8]",
            "measure(fmt, args)",
            "std::io::sink()",
            ".position(",
        ],
        &["VaListImpl", "args: ...", ".as_va_list()"],
    );
}

#[test]
fn variadic_stream_uses_the_copied_list_after_shadowing() {
    let program = r#"
#![feature(c_variadic)]
extern "C" {
    fn vfprintf(stream:*mut u8,fmt:*const i8,list:core::ffi::VaList)->i32;
    static mut stderr:*mut u8;
}
unsafe extern "C" fn report(fmt:*const i8, mut args:...)->i32 {
    let mut copy=args.clone();
    let args=10;
    vfprintf(stderr,fmt,copy.as_va_list()) + args
}
pub unsafe fn run(s:&[i8])->i32 {
    report(b"%s\0" as *const u8 as *const i8,s.as_ptr(),s.as_ptr())
}
"#;
    run_test(
        program,
        &["::std::io::stderr()", "fmt, copy", "Argument::String"],
        &["args: ...", "as_va_list"],
    );
    let result = utils::compilation::run_compiler_on_str(program, |tcx| {
        super::replace_libc_with_exports(tcx, &["report".to_string()])
    })
    .unwrap();
    assert!(result.code.contains("args: ..."));
    assert!(!result.proctor_libc);
}

#[test]
fn variadic_requires_supported_formats_and_a_closed_call_graph() {
    let program = r#"
#![feature(c_variadic)]
extern "C" {fn vprintf(fmt:*const i8,list:core::ffi::VaList)->i32;}
unsafe extern "C" fn report(fmt:*const i8,mut ap:...)->i32 {
    vprintf(fmt,ap.as_va_list())
}
pub unsafe fn run(f:*const i8, s:&mut [i8])->i32 {
    report(b"%d\0" as *const u8 as *const i8,42)
}
"#;
    run_test(
        program,
        &["std::io::stdout()", "Argument::Long"],
        &["ap: ..."],
    );
    for call in [
        "report(f, 42)",
        r#"struct Probe(i32);
           impl Probe { fn as_ptr(&mut self)->*const i32 { self.0+=1; &self.0 } }
           let mut obj=Probe(0);
           report(b"%d\0".as_ptr() as _,42,obj.as_ptr())"#,
        r#"report(b"%\0".as_ptr() as _, 42)"#,
        r#"report(b"%n\0".as_ptr() as _,s.as_mut_ptr())"#,
        r#"report(b"%s\0".as_ptr() as _, s.as_ptr(),{s[0]=0;1})"#,
        r#"report(b"%d\0".as_ptr() as _, 42, run(f,s))"#,
        r#"report(b"%9999999999999999999999999999999d\0".as_ptr() as _,1)"#,
        r#"let other=report; other(f,42)"#,
    ] {
        let modified = program.replace("    report(b", &format!("    {call}; report(b"));
        run_test(&modified, &["ap: ...", "ap.as_va_list()"], &["Argument::"]);
    }
    run_test(
        &program.replace(
            "    vprintf(fmt,",
            "    let _x=ap.arg::<i32>(); vprintf(fmt,",
        ),
        &["ap: ..."],
        &["Argument::"],
    );
}

#[test]
fn variadic_destination_must_be_independent_of_the_call_arguments() {
    let base = r#"
#![feature(c_variadic)]
extern "C" { fn vsnprintf(s:*mut i8,n:usize,fmt:*const i8,ap:core::ffi::VaList)->i32; }
unsafe extern "C" fn print(out:&mut[i8], fmt:*const i8, mut args:...)->i32 {
    let mut n=0;
    vsnprintf(out.as_mut_ptr(),n,fmt,args.as_va_list())
}
pub unsafe fn run(out:&mut[i8])->i32 {
    print(out,b"%s\0" as *const u8 as *const i8,out.as_ptr())
}
"#;
    run_test(base, &["args: ..."], &["Argument::"]);
    let literal = base.replace("out.as_ptr()", r#"b"x\0".as_ptr()"#);
    run_test(
        &literal.replace(
            "out.as_mut_ptr()",
            "{n=out.len(); &mut out[..]}.as_mut_ptr()",
        ),
        &["args: ..."],
        &["Argument::"],
    );
    run_test(
        &literal
            .replace("out.as_mut_ptr(),n", "null_mut(),0")
            .replace("let mut n=0;", "fn null_mut()->*mut i8{ loop {} }"),
        &["args: ..."],
        &["Argument::"],
    );
}

fn getopt_program(functions: &str) -> String {
    format!(
        r#"
extern "C" {{
    fn getopt(n: i32, v: *const *mut i8, spec: *const i8) -> i32;
    fn getopt_long(n: i32, v: *const *mut i8, spec: *const i8, opts: *const Opt, index: *mut i32) -> i32;
    static mut optarg: *mut i8;
    static mut optind: i32;
    static mut opterr: i32;
    static mut optopt: i32;
}}
#[repr(C)]
struct Opt {{ name: *const i8, has_arg: i32, flag: *mut i32, val: i32 }}
{functions}
pub fn main() {{
    let mut args: Vec<*mut i8> = Vec::new();
    for arg in std::env::args() {{
        args.push(std::ffi::CString::new(arg).unwrap().into_raw());
    }}
    args.push(std::ptr::null_mut());
    unsafe {{ std::process::exit(entry((args.len() - 1) as i32, &mut args)) }}
}}
"#
    )
}

#[test]
fn getopt_keeps_an_argument_name_read_by_an_uncalled_diagnostic() {
    let code = getopt_program(
        r#"
static mut NAME: *const i8 = std::ptr::null();
unsafe fn report() -> usize {
    std::ffi::CStr::from_ptr(NAME).to_bytes_with_nul().len()
}
unsafe fn entry(n: i32, args: &mut [*mut i8]) -> i32 {
    NAME = args[0];
    while getopt(n, args.as_ptr(), b"f\0" as *const u8 as *const i8) != -1 {}
    0
}
"#,
    );
    run_test(
        &code,
        &["NAME: &'static [i8]", ".to_vec().leak()"],
        &["from_ptr(NAME)"],
    );
    run_test(
        &code.replace(
            "report() -> usize {",
            "report() -> usize { NAME = std::ptr::null();",
        ),
        &["NAME: *const i8"],
        &["NAME: &'static [i8]"],
    );
}

#[test]
fn getopt_retains_strings_from_options_environment_constants_and_boxes() {
    let code = getopt_program(
        r#"
extern "C" {
    fn getenv(key: *const i8) -> *mut i8;
    fn error(status: i32, number: i32, fmt: *const i8, ...);
}
static mut BUILTIN: [i8; 2] = [65, 0];
static mut TEXT: *const i8 = 0 as *const i8;
unsafe fn build(available: bool) -> *const i8 {
    if !available { return std::ptr::null(); }
    let data = Some(Vec::from([65i8, 0]).into_boxed_slice());
    return data.map_or(std::ptr::null(), |v| Box::leak(v).as_ptr());
}
fn scan(mut text: &[i8]) {
    while text[0] != 0 { text = &text[1..]; }
}
unsafe fn entry(n: i32, args: &mut [*mut i8]) -> i32 {
    let mut env: Option<&i8> = None;
    TEXT = BUILTIN.as_ptr();
    env = getenv(b"VALUE\0" as *const u8 as *const i8).as_ref();
    if env.is_some() { TEXT = env.as_deref().map_or(std::ptr::null(), |p| p); }
    while getopt(n, args.as_ptr(), b"t:\0" as *const u8 as *const i8) != -1 {
        TEXT = optarg;
    }
    if n == 1 { TEXT = build(true) as *const i8; }
    if !TEXT.is_null() {
        error(0, 0, b"%s\0" as *const u8 as *const i8, TEXT);
        scan(if TEXT.is_null() { &[] } else { std::slice::from_raw_parts(TEXT, 2_000_000) });
    }
    (TEXT != BUILTIN.as_ptr()) as i32
}
"#,
    );
    run_test(
        &code,
        &[
            "static BUILTIN:",
            "static mut TEXT: &'static [i8]",
            "var_os(\"VALUE\")",
            "bytes.push(0)",
            "TEXT = &BUILTIN",
            "Argument::String(TEXT)",
            "scan(TEXT)",
            "text.first().copied().unwrap_or_default()",
            "BUILTIN.as_ptr()",
            "s => s.as_ptr()",
        ],
        &["from_raw_parts", "getenv(b", "Box::leak(v).as_ptr()"],
    );
    for write in ["BUILTIN[0] = 66;", "let escape = &raw mut TEXT;"] {
        let code = code.replace("TEXT = BUILTIN", &format!("{write} TEXT = BUILTIN"));
        run_test(
            &code,
            &["static mut TEXT: *const i8", "from_raw_parts"],
            &["scan(TEXT)"],
        );
    }
}

#[test]
fn getopt_retains_lengths_in_local_operand_slots() {
    let code = getopt_program(
        r#"
unsafe fn entry(n: i32, args: &mut [*mut i8]) -> i32 {
    let mut words: [*const i8; 2] = [0 as *const i8; 2];
    words[1] = b"-\0" as *const u8 as *const i8;
    words[0] = words[1];
    while getopt(n, args.as_ptr(), b"x:\0" as *const u8 as *const i8) != -1 {
        words[1] = optarg;
    }
    if optind < n { words[0] = args[optind as usize]; }
    let input = if words[0].is_null() { &[] } else {
        std::slice::from_raw_parts(words[0], 2_000_000)
    };
    input.len() as i32
}
"#,
    );
    run_test(
        &code,
        &["words: [&[i8]; 2]", "words[0] = words[1]"],
        &["from_raw_parts", ".leak()"],
    );
    run_test(
        &code.replace("let input =", "let _escape = &words; let input ="),
        &["words: [*const i8; 2]"],
        &["words: [&[i8]; 2]"],
    );
}

#[test]
fn getopt_tracks_literal_defaults_and_operands_across_foreign_reads() {
    let code = getopt_program(
        r#"
extern "C" {
    fn consume(p: *const i8);
    fn strcmp(a: *const i8, b: *const i8) -> i32;
}
static mut NAME: *const i8 = 0 as *const i8;
unsafe fn check() -> i32 {
    consume(NAME);
    strcmp(NAME, b"-\0" as *const u8 as *const i8)
}
unsafe fn entry(n: i32, args: &mut [*mut i8]) -> i32 {
    while getopt(n, args.as_ptr(), b"x\0" as *const u8 as *const i8) != -1 {}
    NAME = b"other\0" as *const u8 as *const i8;
    if optind < n { NAME = args[optind as usize]; }
    check()
}
"#,
    );
    run_test(
        &code,
        &[
            "static mut NAME: &'static [i8]",
            "NAME = ::bytemuck::cast_slice",
            "consume(NAME.as_ptr())",
            "::proctor_libc::strcmp(",
        ],
        &["from_raw_parts"],
    );
    run_test(
        &code
            .replace("consume(p: *const", "consume(p: *mut")
            .replace("consume(NAME)", "consume(NAME as *mut i8)"),
        &["static mut NAME: *const i8"],
        &["static mut NAME: &'static [i8]"],
    );
}

#[test]
fn saved_options_support_borrowed_paths_and_indexed_copy_sources() {
    let code = getopt_program(
        r#"
extern "C" {
    fn memcpy(dst: *mut core::ffi::c_void, src: *const core::ffi::c_void, n: usize) -> *mut core::ffi::c_void;
}
fn first(s: Option<&i8>) -> i8 { s.copied().unwrap_or_default() }
static mut PATH: *const i8 = std::ptr::null();
unsafe fn entry(n: i32, args: &mut [*mut i8]) -> i32 {
    while getopt(n, args.as_ptr(), b"p:\0" as *const u8 as *const i8) != -1 { PATH = optarg; }
    if PATH.is_null() { return 0; }
    let mut copy = [0i8;1];
    memcpy(copy.as_mut_ptr() as *mut _, PATH as *const _, 1);
    (first(PATH.as_ref()) == *PATH.offset(0) && *PATH == copy[0]) as i32
}
"#,
    );
    run_test(
        &code,
        &["static mut PATH: &'static [i8]", ".first()", "PATH)[0]"],
        &["PATH.as_ref()", "PATH.offset(", "from_raw_parts"],
    );
}

#[test]
fn getopt_retains_paths_for_metadata_and_c_string_reads() {
    let code = getopt_program(
        r#"
#[derive(Default)]
struct Info { st_size: i64 }
extern "C" {
    fn stat(path: *const i8, out: *mut Info) -> i32;
    fn lstat(path: *const i8, out: *mut Info) -> i32;
    fn __errno_location() -> *mut i32;
}
static mut PATH: *const i8 = std::ptr::null();
unsafe fn entry(n: i32, args: &mut [*mut i8]) -> i32 {
    while getopt(n, args.as_ptr(), b"p:\0" as *const u8 as *const i8) != -1 {
        PATH = optarg;
    }
    if PATH.is_null() { return 0; }
    let mut file = Info::default();
    let mut link = Info::default();
    if stat(PATH, &raw mut file) != 0 || lstat(PATH as _, &mut link) != 0 {
        return *__errno_location();
    }
    let bytes = if PATH.is_null() { &[] } else { std::slice::from_raw_parts(PATH, 2_000_000) };
    let name = std::ffi::CStr::from_ptr(PATH as _);
    (file.st_size == link.st_size && bytes.len() == name.to_bytes_with_nul().len()) as i32
}
"#,
    );
    let result = run_test(
        &code,
        &[
            "static mut PATH: &'static [i8]",
            "PATH.is_empty()",
            "::std::fs::metadata(",
            "::std::fs::symlink_metadata(",
            "file.st_size =",
            "link.st_size =",
            "Errno::set_raw(code)",
            "Errno::last_raw()",
            "let bytes = PATH",
        ],
        &["stat(PATH", "from_raw_parts", "CStr::from_ptr"],
    );
    assert!(result.nix);
    run_test(
        &code.replace("st_size", "unknown"),
        &["stat(PATH.as_ptr()", "lstat(PATH.as_ptr()"],
        &["::std::fs::metadata(", "::std::fs::symlink_metadata("],
    );
    run_test(
        &code.replace("&mut link", "PATH as *mut Info"),
        &["static mut PATH: *const i8", "stat(PATH", "from_raw_parts"],
        &["::std::fs::metadata("],
    );
}

#[test]
fn getopt_follows_invocation_name_suffixes_and_diagnostic_prefixes() {
    let code = getopt_program(
        r#"
extern "C" {
    static mut program_invocation_name: *mut i8;
    static mut program_invocation_short_name: *mut i8;
    fn strrchr(p: *const i8, c: i32) -> *mut i8;
    fn strncmp(a: *const i8, b: *const i8, n: usize) -> i32;
    fn error(status: i32, number: i32, fmt: *const i8, ...);
}
static mut LABEL: *const i8 = std::ptr::null();
unsafe fn label(mut input: *const i8) {
    let mut section: &[i8] = &[];
    let mut selected: *const i8 = std::ptr::null();
    if input.is_null() { return; }
    section = {
        let p = strrchr(input, 58);
        if p.is_null() { &[] } else { std::slice::from_raw_parts(p, 2_000_000) }
    };
    selected = if !section.is_empty() { section[1..].as_ptr() } else { input };
    if selected.offset_from(input) >= 2
        && strncmp(selected.offset(-2), b"x:\0" as *const u8 as *const i8, 2) == 0 {
        input = selected;
        if strncmp(selected, b"_\0" as *const u8 as *const i8, 1) == 0 {
            input = selected.offset(1);
            program_invocation_short_name = input as *mut i8;
        }
    }
    LABEL = input;
    program_invocation_name = input as *mut i8;
}
unsafe fn entry(n: i32, args: &mut [*mut i8]) -> i32 {
    label(args[0]);
    while getopt(n, args.as_ptr(), b"a\0" as *const u8 as *const i8) != -1 {}
    let _ = std::ffi::CStr::from_ptr(LABEL as _);
    error(0, 0, b"problem\0" as *const u8 as *const i8);
    0
}
"#,
    );
    run_test(
        &code,
        &[
            "label(args[0])",
            "::proctor_libc::strrchr(input, 58)",
            "&input[input.len() - selected.len() -",
            "input = &selected[1",
            "cast_slice(crate::LABEL)",
        ],
        &[
            "from_ptr(",
            "from_raw_parts",
            ".offset(",
            "program_invocation_name =",
        ],
    );
    let code = code.replace(
        "label(args[0]);",
        "label(args[0]); let _ = program_invocation_name;",
    );
    run_test(
        &code,
        &["program_invocation_name =", "from_raw_parts"],
        &["cast_slice(crate::LABEL)"],
    );
}

#[test]
fn getopt_preserves_the_ordered_views_and_advances_the_option_value() {
    let code = getopt_program(
        r#"
unsafe fn entry(n: i32, mut args: &mut [*mut i8]) -> i32 {
    opterr = 0;
    let mut saved: &[i8] = &[];
    loop {
        let c = getopt(n, args.as_ptr(), b"-a:h\0" as *const u8 as *const i8);
        if c == -1 { break; }
        if c == 97 {
            if *optarg == 45 { optarg = optarg.offset(1); }
            saved = if optarg.is_null() { &[] } else { std::slice::from_raw_parts(optarg, 2_000_000) };
        } else if c == 63 { return optopt; }
    }
    if optind < n {
        let value = if args[optind as usize].is_null() { &[] }
            else { std::slice::from_raw_parts(args[optind as usize], 2_000_000) };
        return (saved == value) as i32;
    }
    0
}"#,
    );
    let result = run_test(
        &code,
        &[
            "::proctor_libc::Getopt::new()",
            "args_os()",
            "&mut [&[i8]]",
            "___options.opterr = 0",
            "___options.getopt(",
            "Some(&___options.optarg.unwrap()",
            "return ___options.optopt",
            "args[___options.optind as usize]",
        ],
        &[
            ".into_raw()",
            "from_raw_parts",
            "*optarg",
            "args[optind as",
            "getopt(n, args",
        ],
    );
    assert!(result.bytemuck && result.proctor_libc);
}

#[test]
fn getopt_long_maps_flags_table_sentinel_and_selected_index() {
    let code = getopt_program(
        r#"
const REQUIRED: i32 = 1;
unsafe fn entry(n: i32, v: &mut [*mut i8]) -> i32 {
    let mut mode = 0;
    let mut index = -1;
    let opts = [
        { let init = Opt {name: b"one\0" as *const u8 as *const i8, has_arg: 0, flag: &mut mode, val: 1}; init },
        Opt {name: b"two\0" as *const u8 as *const i8, has_arg: REQUIRED, flag: &mut mode, val: 2},
        Opt {name: b"three\0" as *const u8 as *const i8, has_arg: 2, flag: std::ptr::null_mut(), val: 4},
        Opt {name: 0 as *const i8, has_arg: 0, flag: 0 as *mut i32, val: 0}
    ];
    loop {
        let result = getopt_long(n, v.as_ptr(), b"+a\0" as *const u8 as *const i8, opts.as_ptr(), &mut index);
        if result == -1 { return mode + index; }
    }
}"#,
    );
    let result = run_test(
        &code,
        &[
            "___options.getopt_long(",
            "OptionArgument::None",
            "OptionArgument::Required",
            "OptionArgument::Optional",
            "mode = ___flag",
            "index = ___index",
        ],
        &["let opts =", "opts.as_ptr()", "flag: Some(1)"],
    );
    assert_eq!(
        result.code.matches("::proctor_libc::LongOption {").count(),
        3
    );
    assert_eq!(result.code.matches("flag: Some(0)").count(), 2);
}

#[test]
fn getopt_copies_a_discarded_word_before_mutating_it() {
    let code = getopt_program(
        r#"
unsafe fn entry(n: i32, v: &mut [*mut i8]) -> i32 {
    if n > 2 && *v[2].offset(1) != 0 {
        let word: &mut [i8] = VIEW;
        word[0] = 0;
        v[2] = v[0];
    }
    while getopt(n, v.as_ptr(), b"x\0" as *const u8 as *const i8) != -1 {}
    optind
}"#,
    );
    let suffix = "std::slice::from_raw_parts_mut(v[2].offset(1), 2_000_000)";
    let checked =
        "if v[2].is_null() { &mut [] } else { std::slice::from_raw_parts_mut(v[2], 2_000_000) }";
    for (view, borrow) in [
        (suffix, "&mut ___word["),
        (checked, "___word.as_mut_slice()"),
    ] {
        run_test(
            &code.replace("VIEW", view),
            &[
                "___options.getopt(",
                "let mut ___word",
                borrow,
                "v[2] = v[0]",
            ],
            &["from_raw_parts_mut", "cast_mut()", ".into_raw()"],
        );
    }
    for other in [
        code.replace("VIEW", suffix).replace("v[2] =", "v[1] ="),
        code.replace("VIEW", suffix).replace("= v[0];", "= v[2];"),
        code.replace("VIEW", checked)
            .replace("v[2] =", "let _ = *v[2]; v[2] ="),
        code.replace("VIEW", suffix).replace("2_000_000", "1"),
        code.replace("VIEW", checked)
            .replace("v[2].is_null()", "v[1].is_null()"),
    ] {
        run_test(
            &other,
            &["getopt(n, v.as_ptr()", ".into_raw()"],
            &["___word"],
        );
    }
}

#[test]
fn getopt_borrows_argument_suffix_or_a_single_literal_slot() {
    let code = getopt_program(
        r#"
extern "C" { fn strcmp(a:*const i8, b:*const i8)->i32; }
unsafe fn entry(n: i32, v: &mut [*mut i8]) -> i32 {
    static mut DEFAULT: *mut i8 = b"alt\0" as *const u8 as *mut i8;
    let mut rest: &mut [*mut i8] = &mut [];
    while getopt(n, v.as_ptr(), b"x\0" as *const u8 as *const i8) != -1 {}
    if optind < n {
        rest = &mut v[optind as usize..];
    } else {
        rest = std::slice::from_mut(&mut DEFAULT);
    }
    let bytes: &[i8] = bytemuck::cast_slice(std::ffi::CStr::from_ptr((&rest[0..])[0]).to_bytes_with_nul());
    strcmp(rest[0], bytes.as_ptr())
}"#,
    );
    run_test(
        &code,
        &[
            "rest: &[&[i8]]",
            "cast_slice(b\"alt\\0\")",
            "let bytes: &[i8] =",
        ],
        &["___arg_ptrs", "from_ptr", "from_mut("],
    );
    let other = code.replace(
        "strcmp(rest[0]",
        "rest[0] = std::ptr::null_mut(); strcmp(rest[0]",
    );
    run_test(&other, &["___arg_ptrs", "from_mut("], &["rest: &[&[i8]]"]);
}

#[test]
fn getopt_selects_borrowed_operands_or_literal_defaults() {
    let code = getopt_program(
        r#"
struct SliceCursor<'a, T>(&'a [T]);
impl<'a, T> SliceCursor<'a, T> {
    fn new(words: &'a [T]) -> Self { Self(words) }
    fn offset_by(self, n: isize) -> Self { Self(&self.0[n as usize..]) }
    fn as_ptr(&self) -> *const T { self.0.as_ptr() }
    fn as_slice(&self) -> &'a [T] { self.0 }
}
unsafe fn entry(n: i32, v: &mut [*mut i8]) -> i32 {
    static mut DEFAULTS: [*const i8; 2] = [b"alt\0" as *const u8 as *const i8, 0 as *const i8];
    let mut words: *const *const i8 = std::ptr::null();
    while getopt(n, v.as_ptr(), b"x\0" as *const u8 as *const i8) != -1 {}
    words = if optind < n {
        SliceCursor::new(v).offset_by(optind as isize).as_ptr() as *const _
    } else { DEFAULTS.as_ptr() };
    let mut i = 0;
    while !(*words.offset(i)).is_null() {
        let s = if (*words.offset(i)).is_null() { &[] } else {
            std::slice::from_raw_parts(*words.offset(i), 2_000_000)
        };
        if s[0] == 0 { break; }
        i += 1;
    }
    i as i32
}"#,
    );
    run_test(
        &code,
        &[
            "___options.getopt(",
            "words: &[&[i8]]",
            "cast_slice(b\"alt\\0\")",
            ".as_slice()",
            "words[",
        ],
        &[
            "___arg_ptrs",
            "words.offset(",
            "from_raw_parts",
            "DEFAULTS.as_ptr()",
        ],
    );
    for other in [
        code.replace("let mut i = 0;", "let _ = words.is_null(); let mut i = 0;"),
        code.replace("words = if", "for _ in 0..2 { words = if")
            .replace("let mut i = 0;", "} let mut i = 0;"),
    ] {
        run_test(
            &other,
            &[
                "let mut ___arg_ptrs",
                "let mut v = &mut ___arg_ptrs[..]",
                "words.offset(",
            ],
            &["words: &[&[i8]]"],
        );
    }
}

#[test]
fn getopt_keeps_the_argument_suffix_after_a_separator() {
    let code = getopt_program(
        r#"
extern "C" { fn strrchr(s: *const i8, c: i32) -> *mut i8; }
fn size(word: &[i8]) -> i32 { word.len() as i32 }
unsafe fn entry(n: i32, v: &mut [*mut i8]) -> i32 {
    while getopt(n, v.as_ptr(), b"f\0" as *const u8 as *const i8) != -1 {}
    size(std::slice::from_raw_parts(strrchr(v[0], '/' as i32).offset(1), 2_000_000))
}"#,
    );
    run_test(
        &code,
        &["::proctor_libc::strrchr(v[0]", ".unwrap()[1..]"],
        &["from_raw_parts", ".offset(1)"],
    );
    for other in [
        code.replace("2_000_000", "1"),
        code.replace("offset(1)", "offset(-1)"),
    ] {
        run_test(&other, &["from_raw_parts"], &[".unwrap()[1..]"]);
    }
}

#[test]
fn getopt_rewrites_borrowed_arguments_captured_by_a_closure() {
    let code = getopt_program(
        r#"
mod slice_cursor {
    pub struct SliceCursor<'a, T>(pub &'a [T]);
    impl<T> std::ops::Index<usize> for SliceCursor<'_, T> {
        type Output = T;
        fn index(&self, index: usize) -> &T { &self.0[index] }
    }
}
fn size(word: &[i8]) -> i32 { word.len() as i32 }
unsafe fn read(v: slice_cursor::SliceCursor<'_, *mut i8>) -> i32 {
    let n = optind as usize;
    let value = || size(if v[n].is_null() { &[] } else { std::slice::from_raw_parts(v[n], 2_000_000) });
    value()
}
unsafe fn entry(n: i32, v: &mut [*mut i8]) -> i32 {
    while getopt(n, v.as_ptr(), b"f\0" as *const u8 as *const i8) != -1 {}
    read(slice_cursor::SliceCursor(v))
}"#,
    );
    run_test(
        &code,
        &["___options.getopt(", "SliceCursor<'_, &[i8]>", "size(v[n])"],
        &["from_raw_parts", ".is_null()"],
    );
}

#[test]
fn getopt_threads_state_through_private_helpers_and_uses_the_whole_argument_array() {
    let code = getopt_program(
        r#"
unsafe fn position() -> i32 { optind }
unsafe fn helper() -> i32 { position() + 1 }
unsafe fn scan(n: i32, v: Option<&mut *mut i8>) {
    while getopt(n, v.as_deref().map_or(std::ptr::null(), |p| p), b"f\0" as *const u8 as *const i8) != -1 {}
}
unsafe fn entry(n: i32, v: &mut [*mut i8]) -> i32 {
    scan(n, v.first_mut());
    helper() + optind
}"#,
    );
    run_test(
        &code,
        &[
            "scan<'___args>",
            "___options.getopt(",
            "___options.optind",
            "helper(&___options)",
            "position(&___options)",
        ],
        &[".first_mut()", ".map_or("],
    );
}

#[test]
fn getopt_long_follows_the_scanner_parameter_past_leading_state() {
    let code = getopt_program(
        r#"
unsafe fn scan(mode: &mut i32, n: i32, words: Option<&mut *mut i8>) {
    let opts = [
        Opt {name: b"one\0" as *const u8 as *const i8, has_arg: 0, flag: std::ptr::null_mut(), val: 1},
        Opt {name: 0 as *const i8, has_arg: 0, flag: 0 as *mut i32, val: 0}
    ];
    *mode = getopt_long(n, words.as_deref().map_or(std::ptr::null(), |p| p),
        b"\0" as *const u8 as *const i8, opts.as_ptr(), std::ptr::null_mut());
}
unsafe fn entry(n: i32, v: &mut [*mut i8]) -> i32 {
    let mut mode = 0;
    scan(&mut mode, n, v.first_mut());
    mode + optind
}"#,
    );
    run_test(
        &code,
        &[
            "scan(&mut mode, n, v, &mut ___options)",
            "___options.getopt_long(",
        ],
        &[".first_mut()", ".map_or("],
    );
    let alias = code
        .replace("scan(mode:", "scan(_: *const *mut i8, mode:")
        .replace("scan(&mut mode,", "scan(v.as_ptr(), &mut mode,");
    run_test(&alias, &[".first_mut()", ".map_or("], &["___options"]);
}

#[test]
fn getopt_borrows_the_returned_operands_through_private_readers() {
    let code = getopt_program(
        r#"
extern "C" { fn strtol(s: *const i8, end: *mut *mut i8, base: i32) -> i64; }
unsafe fn scan(n: i32, v: &mut [*mut i8]) -> *mut *mut i8 {
    while getopt(n, v.as_ptr(), b"a:\0" as *const u8 as *const i8) != -1 {
        let mut end = std::ptr::null_mut();
        let value = strtol(optarg, &mut end, 10);
        if end == optarg || *end != 0 { break; }
    }
    return v.as_mut_ptr().add(optind as usize);
}
unsafe fn count(words: &[*mut i8]) -> i32 {
    let mut rest: &[*mut i8] = &[];
    rest = words;
    let mut n = 0;
    while !rest[0].is_null() { rest = &rest[1..]; n += 1; }
    n
}
unsafe fn forward(words: &[*mut i8]) -> i32 { count(words) }
unsafe fn entry(n: i32, v: &mut [*mut i8]) -> i32 {
    let mut args: *mut *mut i8 = std::ptr::null_mut();
    args = scan(n, v);
    forward(if args.is_null() { &[] } else { std::slice::from_raw_parts(args, 2_000_000) })
}"#,
    );
    run_test(
        &code,
        &[
            "&'___slots [&'___args [i8]]",
            "forward(args)",
            "words: &[&[i8]]",
            "rest: &[&[i8]]",
            "end = ___rest",
        ],
        &["___arg_ptrs", "from_raw_parts", "*end", "rest[0].is_null()"],
    );
    let read_only = code
        .replace("count(words: &[*mut i8]", "count(words: &[*const i8]")
        .replace("rest: &[*mut i8]", "rest: &[*const i8]")
        .replace(
            "count(words) }",
            "count(std::slice::from_raw_parts(words.as_ptr() as *const *const i8, 2_000_000)) }",
        );
    run_test(
        &read_only,
        &["count(words)", "rest: &[&[i8]]"],
        &["from_raw_parts("],
    );
    run_test(
        &read_only.replace("*const *const i8, 2_000_000", "*const *const i8, 1"),
        &["from_raw_parts(", "___arg_ptrs"],
        &["&'___slots"],
    );
}

#[test]
fn getopt_keeps_the_permuted_slots_alive_for_a_returned_operand_pointer() {
    let code = getopt_program(
        r#"
unsafe fn scan(n: i32, v: &mut [*mut i8]) -> *mut *mut i8 {
    while getopt(n, v.as_ptr(), b"h\0" as *const u8 as *const i8) != -1 {}
    v.as_mut_ptr().add(optind as usize)
}
unsafe fn entry(n: i32, v: &mut [*mut i8]) -> i32 {
    let rest = scan(n, v);
    (*rest).is_null() as i32
}"#,
    );
    let result = run_test(
        &code,
        &[
            "___arg_ptrs: &mut Vec<*mut i8>",
            "___options.optind as usize",
            "let mut ___arg_ptrs = Vec::new()",
            "scan(n, v, &mut ___options, &mut ___arg_ptrs)",
        ],
        &[".into_raw()"],
    );
    let scan = result.code.find("___options.getopt(").unwrap();
    let project = result.code.find("*___arg_ptrs =").unwrap();
    assert!(scan < project);
}

#[test]
fn getopt_keeps_the_original_state_for_indirect_readers() {
    let code = getopt_program(
        r#"
unsafe fn position() -> i32 { optind }
unsafe fn entry(n: i32, v: &mut [*mut i8]) -> i32 {
    let read: unsafe fn() -> i32 = position;
    while getopt(n, v.as_ptr(), b"f\0" as *const u8 as *const i8) != -1 {}
    read()
}"#,
    );
    run_test(
        &code,
        &["getopt(n, v.as_ptr()", ".into_raw()"],
        &["::proctor_libc::Getopt", "___options"],
    );
}

#[test]
fn getopt_keeps_unrecognized_and_unsafe_to_borrow_scans_intact() {
    let source = r#"
unsafe fn entry(n: i32, v: &mut [*mut i8]) -> i32 {
    loop {
        let c = getopt(n, v.as_ptr(), b"f:\0" as *const u8 as *const i8);
        if c == -1 { break; }
        ACTION
    }
    optind
}"#;
    for action in [
        "*optarg = 0;",
        "optarg.write(0);",
        "if v[*optarg as usize].is_null() { break; }",
        "optarg = std::ptr::null_mut();",
        "optarg = optarg.offset(-1);",
        "let mut p; p = optarg.offset(1);",
        "let _p = &raw mut optind;",
        "let _ = getopt(n, v.as_ptr(), b\"x\\0\" as *const u8 as *const i8);",
    ] {
        run_test(
            &getopt_program(&source.replace("ACTION", action)),
            &["getopt(n, v.as_ptr()", ".into_raw()"],
            &["::proctor_libc::Getopt", "___options"],
        );
    }
}

#[test]
fn spawn_preserves_file_actions_signal_defaults_and_empty_arguments() {
    let code = r#"
struct Actions(i32);
struct Attributes(i32);
struct Set(i32);
extern "C" {
    static mut environ: *mut *mut i8;
    fn posix_spawn_file_actions_init(out: *mut Actions) -> i32;
    fn posix_spawn_file_actions_adddup2(out: *mut Actions, from: i32, to: i32) -> i32;
    fn posix_spawn_file_actions_addclose(out: *mut Actions, fd: i32) -> i32;
    fn posix_spawn_file_actions_destroy(out: *mut Actions) -> i32;
    fn posix_spawnattr_init(out: *mut Attributes) -> i32;
    fn posix_spawnattr_setsigdefault(out: *mut Attributes, defaults: *const Set) -> i32;
    fn posix_spawnattr_setflags(out: *mut Attributes, flags: i16) -> i32;
    fn posix_spawnattr_destroy(out: *mut Attributes) -> i32;
    fn sigemptyset(s: *mut Set) -> i32;
    fn sigaddset(s: *mut Set, sig: i32) -> i32;
    fn posix_spawn(pid: *mut i32, path: *const i8, ops: *const Actions, settings: *const Attributes,
        args: *const *mut i8, envp: *const *mut i8) -> i32;
}
unsafe fn launch(path: &[i8], fd: i32, signal: i32) -> i32 {
    let mut ops = Actions(0);
    let mut settings = Attributes(0);
    let mut set = Set(0);
    let mut args: [*mut i8; 1] = [std::ptr::null_mut()];
    let mut pid = 0;
    if posix_spawn_file_actions_init(&mut ops) != 0 || posix_spawnattr_init(&mut settings) != 0 {
        return -1;
    }
    posix_spawn_file_actions_adddup2(&mut ops, fd, 0);
    posix_spawn_file_actions_addclose(&mut ops, fd);
    sigemptyset(&mut set);
    sigaddset(&mut set, signal);
    posix_spawnattr_setsigdefault(&mut settings, &set);
    posix_spawnattr_setflags(&mut settings, 4);
    let code = posix_spawn(&raw mut pid, path.as_ptr(), &ops, &settings, args.as_ptr(), environ);
    posix_spawnattr_destroy(&mut settings);
    posix_spawn_file_actions_destroy(&mut ops);
    if code == 0 { pid } else { -code }
}
"#;
    let result = run_test(
        code,
        &[
            "add_dup2(fd,",
            "add_close(fd)",
            "set_sigdefault(&set)",
            "SigSet::empty()",
            "PosixSpawnFlags::from_bits_retain",
            "[&::std::ffi::CStr; 0]",
            "vars_os()",
            "::nix::spawn::posix_spawn(",
            "pid = ___pid.as_raw()",
        ],
        &[
            "sigaddset(&mut",
            "posix_spawn_file_actions_init(&mut",
            "args.as_ptr()",
        ],
    );
    assert!(result.nix_process && result.nix_signal);
    run_test(
        &code.replace(
            "let mut pid = 0;",
            "let mut pid = 0; args[0] = path.as_ptr().cast_mut();",
        ),
        &["args.as_ptr()", "posix_spawn_file_actions_init(&mut"],
        &["::nix::spawn::"],
    );
}

#[test]
fn spawn_keeps_an_empty_first_argument_distinct_from_the_null_terminator() {
    let code = r#"
extern "C" {
    static mut environ: *mut *mut i8;
    fn posix_spawn(pid: *mut i32, path: *const i8, actions: *const (), attrs: *const (),
        args: *const *mut i8, env: *const *mut i8) -> i32;
}
unsafe fn launch(path: &[i8]) -> i32 {
    let mut pid = 0;
    let mut empty: [i8; 1] = [b'\0' as i8];
    let mut args: [*mut i8; 2] = [empty.as_mut_ptr(), 0 as *mut i8];
    posix_spawn(&raw mut pid, path.as_ptr(), std::ptr::null(), std::ptr::null(), args.as_ptr(), environ)
}
"#;
    let literal = code.replace(
        "empty.as_mut_ptr()",
        r#"b"\0" as *const u8 as *const i8 as *mut i8"#,
    );
    for (input, value) in [(code, "cast_slice(&empty)"), (&literal, r#"b"\x00""#)] {
        run_test(
            input,
            &[
                "[&::std::ffi::CStr; 1]",
                value,
                "::nix::spawn::posix_spawn(",
            ],
            &["args.as_ptr()", "empty.as_mut_ptr()"],
        );
    }
    for unsupported in [
        code.replace("posix_spawn(&raw", "empty[0] = 1; posix_spawn(&raw"),
        format!(
            r#"
            trait Redirect {{ fn as_mut_ptr(&mut self) -> *mut i8; }}
            impl Redirect for [i8; 1] {{
                fn as_mut_ptr(&mut self) -> *mut i8 {{ std::ptr::null_mut() }}
            }}
            {code}
        "#
        ),
        code.replace("args.as_ptr()", "args.as_ptr().add(1)"),
        code.replace("0 as *mut i8", "empty.as_mut_ptr()"),
        literal.replace(r#"b"\0""#, r#"b"x""#),
    ] {
        run_test(&unsupported, &["args.as_ptr()"], &["::nix::spawn::"]);
    }
}

#[test]
fn spawn_borrows_a_slice_result_and_a_saved_option_in_a_local_vector() {
    let code = getopt_program(
        r#"
extern "C" {
    static mut environ: *mut *mut i8;
    fn posix_spawn(pid: *mut i32, path: *const i8, actions: *const (), attr: *const (),
        args: *const *mut i8, env: *const *mut i8) -> i32;
}
static mut VALUE: *const i8 = std::ptr::null();
fn suffix(path: &[i8]) -> &[i8] { &path[1..] }
unsafe fn launch(path: &[i8]) -> i32 {
    let mut pid = 0;
    let args = [suffix(path).as_ptr().cast_mut(), b"\0" as *const u8 as *mut i8,
        VALUE as *mut i8, 0 as *mut i8];
    let code = posix_spawn(&mut pid, path.as_ptr(), std::ptr::null(), std::ptr::null(), args.as_ptr(), environ);
    if code == 0 { return pid; }
    let alt = [b"alt\0" as *const u8 as *mut i8, 0 as *mut i8];
    posix_spawn(&mut pid, b"/alt\0" as *const u8 as *const i8,
        std::ptr::null(), std::ptr::null(), alt.as_ptr(), environ)
}
unsafe fn entry(n: i32, args: &mut [*mut i8]) -> i32 {
    while getopt(n, args.as_ptr(), b"v:\0" as *const u8 as *const i8) != -1 {
        VALUE = optarg;
    }
    if VALUE.is_null() { return 1; }
    launch(&[47, 65, 0])
}
"#,
    );
    let result = run_test(
        &code,
        &[
            "static mut VALUE: &'static [i8]",
            "VALUE.is_empty()",
            "cast_slice(suffix(path))",
            "cast_slice(VALUE)",
            "take_while(",
            r#"b"\x00""#,
        ],
        &["args.as_ptr()", "alt.as_ptr()", "cast_mut()", "from_ptr("],
    );
    assert_eq!(result.code.matches("::nix::spawn::posix_spawn(").count(), 2);
    let other = code
        .replace(
            "static mut VALUE:",
            "static mut OTHER: *const i8 = std::ptr::null(); static mut VALUE:",
        )
        .replace("VALUE as *mut i8,", "VALUE as *mut i8, OTHER as *mut i8,");
    run_test(
        &other,
        &["match VALUE", "s => s.as_ptr()", "args.as_ptr()"],
        &["::nix::spawn::"],
    );
    for unsupported in [
        code.replace("VALUE = optarg;", "VALUE = optarg; let _ = &raw mut VALUE;"),
        code.replace("args.as_ptr(), environ", "args.as_ptr().add(1), environ"),
        code.replace("suffix(path).as_ptr()", "suffix(path).as_ptr().add(1)"),
        code.replace("suffix(path).as_ptr()", "suffix(&path[..1]).as_ptr()"),
        code.replace(r#"b"/alt\0""#, r#"b"/alt""#),
    ] {
        run_test(
            &unsupported,
            &["args.as_ptr()", "alt.as_ptr()"],
            &["::nix::spawn::"],
        );
    }
}

#[test]
fn spawn_wait_preserves_status_and_leaves_unhandled_options_and_local_calls() {
    let result = run_test(
        r#"
extern "C" { fn waitpid(pid: i32, status: *mut i32, flags: i32) -> i32; }
unsafe fn reap(child: i32) -> i32 {
    let mut status = 0;
    if waitpid(child, &raw mut status, 0) < 0 { return -1; }
    waitpid(child, std::ptr::null_mut(), 0);
    waitpid(child, &mut status, 1);
    status
}
mod own {
    fn waitpid(a: i32, b: *mut i32, c: i32) -> i32 { a }
    fn test() -> i32 { waitpid(9, std::ptr::null_mut(), 0) }
}
"#,
        &[
            "___process::waitpid(",
            "___process::waitpgid(",
            "status = ___status.as_raw()",
            "Errno::set_raw(",
            "waitpid(child, &mut status, 1)",
            "waitpid(9,",
        ],
        &["waitpid(child, &raw mut status, 0)"],
    );
    assert!(result.nix_process);
    assert!(result.rustix_features.contains(&"process"));
}

#[test]
fn formatted_buffers_are_borrowed_only_by_private_copy_helpers() {
    let view = "if p.is_null() { &[] } else { std::slice::from_raw_parts(p, 2_000_000) }";
    let code = r#"
extern "C" {
    fn asprintf(dst: *mut *mut i8, fmt: *const i8, ...) -> i32;
    fn memcpy(dst: *mut i8, src: *const i8, n: usize) -> *mut i8;
    fn free(p: *mut i8);
}
unsafe fn save(dst: &mut [i8], text: &[i8], count: i32) -> i32 {
    if count < 0 { return -1; }
    if dst.len() <= count as usize {
        free(text.as_ptr().cast_mut());
        return -2;
    }
    memcpy(dst.as_mut_ptr(), text.as_ptr(), (count as usize).wrapping_add(1));
    free(text.as_ptr().cast_mut());
    count
}
unsafe fn render(dst: &mut [i8]) -> i32 {
    let mut p: *mut i8 = std::ptr::null_mut();
    let count = asprintf(&raw mut p, b"%c%08X\0" as *const u8 as *const i8, 0, 35u32);
    save(dst, VIEW, count)
}
"#
    .replace("VIEW", view);
    let raw = code
        .replace("text: &[i8]", "text: *mut i8")
        .replace("text.as_ptr().cast_mut()", "text")
        .replace("text.as_ptr()", "text")
        .replace("if count < 0 { return -1; }", "")
        .replace(view, "p")
        .replace(
            "save(dst, p, count)",
            "if count < 0 { return -1; } save(dst, p, count)",
        );
    let borrowed = code
        .replace(
            "memcpy(dst.as_mut_ptr()",
            "{ let buf = &mut *dst; memcpy(buf.as_mut_ptr()",
        )
        .replace("wrapping_add(1));", "wrapping_add(1)) };");
    for source in [&code, &raw, &borrowed] {
        run_test(
            source,
            &[
                "text: &[u8]",
                "if count < 0",
                "return -2",
                "copy_from_slice(&text[..___n])",
                "wrapping_add(1)",
                "::proctor_libc::fprintf",
                "p.push(0)",
                "save(dst, &p, count)",
            ],
            &["free(text", "from_raw_parts(", "asprintf(&", "memcpy(dst."],
        );
    }
    for unsupported in [
        format!("{code} unsafe fn other(dst: &mut [i8], data: &[i8]) {{ save(dst, data, 1); }}"),
        code.replace("unsafe fn save", "#[no_mangle] unsafe fn save"),
        code.replace("let mut p:", "let alias = save; let mut p:"),
        code.replace(
            "memcpy(dst.as_mut_ptr()",
            "let _address = memcpy(dst.as_mut_ptr()",
        ),
        code.replace("if count < 0", "let alias = text; if count < 0"),
        code.replace("save(dst,", "let alias = p; save(dst,"),
        code.replace("{ &[] }", "{ return -3; }"),
    ] {
        run_test(
            &unsupported,
            &["free(text.", "asprintf(&", "from_raw_parts("],
            &["::proctor_libc::fprintf", "p.push(0)"],
        );
    }
}

#[test]
fn filtered_child_environment_borrows_the_snapshot_and_local_strings() {
    let code = r#"
extern "C" {
    static mut environ: *mut *mut i8;
    fn snprintf(out: *mut i8, n: usize, format: *const i8, ...) -> i32;
    fn strncmp(a: *const i8, b: *const i8, length: usize) -> i32;
    fn posix_spawn(pid: *mut i32, path: *const i8, actions: *const (), attrs: *const (),
        argv: *const *mut i8, env: *const *mut i8) -> i32;
}
unsafe fn run(path: &[i8], key: &[i8], length: usize) -> i32 {
    let args: [*mut i8; 1] = [std::ptr::null_mut()];
    let mut pid = 0;
    let mut value: [i8; 5] = [65, 61, -1, 0, 0];
    let mut count = 0usize;
    while !(*environ.offset(count as isize)).is_null() { count += 1; }
    let mut env = std::vec::from_elem(std::ptr::null_mut(), count + 2);
    let mut used = 0;
    let mut i = 0;
    while i < count {
        if strncmp(*environ.offset(i as isize), key.as_ptr(), length) != 0 {
            env[used] = *environ.offset(i as isize);
            used += 1;
        }
        i += 1;
    }
    if length == 2 {
        snprintf(value.as_mut_ptr(), 5, b"B=%d\0" as *const u8 as *const i8, 3);
    }
    env[used] = value.as_mut_ptr();
    env[used + 1] = std::ptr::null_mut();
    posix_spawn(&mut pid, path.as_ptr(), std::ptr::null(), std::ptr::null(), args.as_ptr(), env.as_ptr())
}
"#;
    let heap = code.replace(
        "let mut env = std::vec::from_elem(std::ptr::null_mut(), count + 2);",
        "let mut env: Option<Box<[*mut i8]>> = None;
        env = Some(std::iter::repeat_with(std::ptr::null_mut).take(count + 2).collect::<Vec<_>>().into_boxed_slice());
        if env.is_none() { return -1; }",
    ).replace("env[", "env.as_deref_mut().unwrap()[").replace("env.as_ptr()", "env.as_deref().unwrap().as_ptr()");
    for input in [code, &heap] {
        let result = run_test(
            input,
            &[
                "proctor_libc::strncmp",
                "as_bytes_with_nul()",
                "as_c_str()",
                "cast_slice(&value)",
                "nix::spawn::posix_spawn(",
                ".map_while(",
            ],
            &["environ.offset(", "value.as_mut_ptr()", "env.as_ptr()"],
        );
        assert_eq!(result.code.matches("vars_os()").count(), 1);
    }
    for unsupported in [
        code.replace("used += 1;", "used += 1; let alias = env.as_ptr();"),
        code.replace("i += 1;", "i += 1; let alias = environ;"),
        code.replace("if length", "let alias = value.as_mut_ptr(); if length"),
        code.replace("env[used + 1]", "value[0] = 0; env[used + 1]"),
    ] {
        run_test(
            &unsupported,
            &["environ.offset(", "value.as_mut_ptr()"],
            &["vars_os()", "nix::spawn::posix_spawn("],
        );
    }
}

#[test]
fn formatted_child_environment_keeps_the_key_and_value_as_bytes() {
    let code = r#"
extern "C" {
    static mut environ: *mut *mut i8;
    fn memcpy(dst: *mut *mut i8, src: *mut *mut i8, size: usize) -> *mut *mut i8;
    fn asprintf(dst: *mut *mut i8, fmt: *const i8, ...) -> i32;
    fn strncmp(a: *const i8, b: *const i8, n: usize) -> i32;
    fn free(p: *mut i8);
    fn posix_spawn(pid: *mut i32, path: *const i8, actions: *const (), attrs: *const (),
        argv: *const *mut i8, env: *const *mut i8) -> i32;
}
unsafe fn update(table: &mut [*mut i8], n: &mut usize, value: &[i8], key: usize) {
    if *n > 0 && strncmp(table[0], value.as_ptr(), key) == 0 {
        table[0] = value.as_ptr().cast_mut();
    } else {
        table[*n] = value.as_ptr().cast_mut();
        *n += 1;
    }
}
unsafe fn run(program: &[i8], data: &[i8]) -> i32 {
    let mut record: *mut i8 = std::ptr::null_mut();
    let mut env: Option<Box<[*mut i8]>> = None;
    let mut n: usize = 0;
    let mut pid = 0;
    let args: [*mut i8; 1] = [std::ptr::null_mut()];
    let count = if data.is_empty() {
        asprintf(&raw mut record, b"NAME=%d\0" as *const u8 as *const i8, 0)
    } else {
        asprintf(&raw mut record, b"NAME=%s\0" as *const u8 as *const i8, data.as_ptr())
    };
    if count < 0 {return -1;}
    while !(*environ.offset(n as isize)).is_null() {n = n.wrapping_add(1);}
    env = Some(std::iter::repeat_with(std::ptr::null_mut).take(n + 2).collect::<Vec<_>>().into_boxed_slice());
    if env.is_none() {return -1;}
    memcpy(env.as_deref_mut().unwrap().as_mut_ptr(), environ, n.wrapping_mul(std::mem::size_of::<*mut i8>()));
    update(env.as_deref_mut().unwrap(), &mut n,
        if record.is_null() { &[] } else { std::slice::from_raw_parts(record, 1024) }, 5);
    env.as_deref_mut().unwrap()[n] = std::ptr::null_mut();
    let status = posix_spawn(&raw mut pid, program.as_ptr(), std::ptr::null(), std::ptr::null(),
        args.as_ptr(), env.as_deref().unwrap().as_ptr());
    free(record);
    status
}
"#;
    run_test(
        code,
        &[
            "std::env::vars_os()",
            "proctor_libc::fprintf",
            "Argument::Long",
            "Argument::String",
            "proctor_libc::strncmp",
            "nix::spawn::posix_spawn(",
            "record.push(0)",
            ".truncate(n)",
        ],
        &[
            "environ.offset(",
            "from_raw_parts(",
            "free(record)",
            "asprintf(&",
        ],
    );
    for unsupported in [
        code.replace("free(record);", "let alias = record; free(record);"),
        code.replace("let args:", "let actions = (); let args:")
            .replace(
                "program.as_ptr(), std::ptr::null()",
                "program.as_ptr(), &actions",
            ),
    ] {
        run_test(
            &unsupported,
            &["environ.offset(", "free(record)", "from_raw_parts("],
            &["std::env::vars_os()", "nix::spawn::posix_spawn("],
        );
    }
}

#[test]
fn byte_regex_uses_owned_format_results_and_optarg_copies() {
    let code = getopt_program(
        r#"
struct Pattern { bits: usize }
struct Range { rm_so: i32, rm_eo: i32 }
static mut RE: Pattern = Pattern { bits: 0 };
extern "C" {
    fn malloc(n: usize) -> *mut u8;
    fn free(p: *mut u8);
    fn strdup(p: *const i8) -> *mut i8;
    fn snprintf(p: *mut i8, n: usize, fmt: *const i8, ...) -> i32;
    fn setlocale(category: i32, locale: *const i8) -> *mut i8;
    fn regcomp(re: *mut Pattern, pattern: *const i8, flags: i32) -> i32;
    fn regexec(re: *const Pattern, p: *const i8, count: usize, r: *mut Range, flags: i32) -> i32;
}
unsafe fn word(s: &[i8]) -> *mut i8 {
    let fmt: &[i8] = bytemuck::cast_slice(b"(%s)+\0");
    let mut buf: *mut i8 = std::ptr::null_mut();
    buf = malloc(32) as *mut i8;
    if buf.is_null() { std::process::exit(1); }
    snprintf(buf, 32, fmt.as_ptr(), s.as_ptr());
    return buf;
}
unsafe fn search(s: &[i8]) -> i32 {
    let mut hit = Range { rm_so: 0, rm_eo: 0 };
    if regexec(&raw const RE, s.as_ptr(), 1, &raw mut hit, 0) == 0 {
        return hit.rm_eo - hit.rm_so;
    }
    0
}
unsafe fn entry(n: i32, args: &mut [*mut i8]) -> i32 {
    let mut pat: *mut i8 = std::ptr::null_mut();
    setlocale(0, b"\0" as *const u8 as *const i8);
    pat = word(&[97, 0]);
    if getopt(n, args.as_ptr(), b"e:\0" as *const u8 as *const i8) == 101 {
        free(pat as *mut u8);
        pat = strdup(optarg);
    }
    if regcomp(&raw mut RE, pat, 7) != 0 { return 1; }
    search(&[97, 98, 0])
}
"#,
    );
    let result = run_test(
        &code,
        &[
            "Option<::regex::bytes::Regex>",
            "RegexBuilder::new",
            "Box::<[i8]>::from(___options.optarg",
            "hit.rm_so =",
            "hit.rm_eo =",
            "locale.contains(\"utf-8\")",
            "proctor_libc::fprintf",
        ],
        &[
            "free(pat",
            "snprintf(buf",
            "setlocale(0",
            "regcomp(&raw",
            "regexec(&raw",
        ],
    );
    assert!(result.regex);
    let mixed = code.replace(
        "pat = word",
        r#"extern "C" { fn iswalpha(ch: u32) -> i32; }
        iswalpha(42); pat = word"#,
    );
    run_test(
        &mixed,
        &["RegexBuilder::new", "setlocale(0,", "iswalpha(42)"],
        &[],
    );
    for unsupported in [
        code.replace("1, &raw mut hit", "2, &raw mut hit"),
        code.replace("pat, 7", "pat, 0"),
        code.replace("return buf;", "let _ = &buf; return buf;"),
        code.replace("pat = word", "let _ = word; pat = word"),
    ] {
        let result = run_test(
            &unsupported,
            &["regcomp(&raw", "snprintf(buf", "regexec(&raw"],
            &["RegexBuilder", "drop(pat)"],
        );
        assert!(!result.regex);
    }
}

#[test]
fn command_table_owns_option_operands_and_keeps_a_default_word() {
    let code = getopt_program(
        r#"
struct Actions { used: i32 }
extern "C" {
    fn calloc(n: usize, size: usize) -> *mut u8;
    fn posix_spawn_file_actions_init(out: *mut Actions) -> i32;
    fn posix_spawnp(pid: *mut i32, file: *const i8, actions: *const Actions,
        attr: *const u8, argv: *const *mut i8, env: *const *mut i8) -> i32;
    static mut environ: *mut *mut i8;
    fn err(status: i32, fmt: *const i8, ...) -> !;
}
static mut WORDS: *mut *mut i8 = std::ptr::null_mut();
unsafe fn invoke(actions: Option<&Actions>, words: *const *mut i8) -> i32 {
    let mut pid = 0;
    posix_spawnp(&mut pid, *words.offset(0), actions.unwrap(), std::ptr::null(), words, environ)
}
unsafe fn entry(n: i32, args: &mut [*mut i8]) -> i32 {
    let mut actions = Actions { used: 0 };
    if posix_spawn_file_actions_init(&mut actions) != 0 {return 1;}
    getopt(n, args.as_ptr(), b"\0" as *const u8 as *const i8);
    WORDS = calloc(2, core::mem::size_of::<*mut i8>()) as *mut *mut i8;
    *WORDS.offset(0) = b"date\0" as *const u8 as *mut i8;
    if optind < n {
        *WORDS.offset(0) = args[optind as usize];
    }
    let result = invoke(Some(&actions), WORDS as *const *mut i8);
    if result != 0 {err(result, b"%s\0" as *const u8 as *const i8, *WORDS.offset(0));}
    result
}
"#,
    );
    let result = run_test(
        &code,
        &[
            "Vec<::std::ffi::CString>",
            "Vec::push",
            "args[___options.optind",
            "posix_spawnp",
            "as_bytes_with_nul",
        ],
        &["WORDS.offset", "calloc(2", "err(result"],
    );
    assert!(!result.regex);
    run_test(
        &code.replace("let result =", "let _ = &raw const WORDS; let result ="),
        &["WORDS.offset", "calloc(2"],
        &["Vec<::std::ffi::CString>"],
    );
    let result = utils::compilation::run_compiler_on_str(&code, |tcx| {
        super::replace_libc_with_exports(tcx, &["invoke".to_owned()])
    })
    .unwrap();
    utils::compilation::run_compiler_on_str(&result.code, utils::type_check).expect(&result.code);
    assert!(result.code.contains("WORDS.offset"));
    assert!(!result.nix_process);
}

fn shared_command(launch: &str) -> String {
    let owner = r#"
extern "C" {
    fn calloc(n: usize, size: usize) -> *mut u8;
    fn memcpy(dst: *mut u8, src: *const u8, n: usize) -> *mut u8;
    fn posix_spawn(pid: *mut i32, file: *const i8, actions: *const (),
        attr: *const (), argv: *const *mut i8, env: *const *mut i8) -> i32;
    static mut environ: *mut *mut i8;
}
static mut WORDS: *mut *mut i8 = std::ptr::null_mut();
unsafe fn entry() -> i32 {
    WORDS = calloc(3, core::mem::size_of::<*mut i8>()) as *mut *mut i8;
    *WORDS.offset(0) = b"tool\0" as *const u8 as *mut i8;
    *WORDS.offset(1) = b"\0" as *const u8 as *mut i8;
    launch()
}
"#;
    format!("{owner}{launch}")
}

#[test]
fn spawn_borrows_a_whole_owned_table_directly_or_through_a_checked_view() {
    let direct = shared_command(
        r#"
unsafe fn launch() -> i32 {
    let mut pid = 0;
    posix_spawn(&mut pid, *WORDS.offset(0), std::ptr::null(), std::ptr::null(),
        WORDS as *const *mut i8, environ)
}
"#,
    );
    run_test(
        &direct,
        &[
            "::nix::spawn::posix_spawn(",
            "CString::as_c_str(",
            "&WORDS[..]",
        ],
        &["WORDS.offset", "calloc(3"],
    );
    let checked = shared_command(
        r#"
unsafe fn launch() -> i32 {
    invoke(if WORDS.is_null() { &mut [] } else { std::slice::from_raw_parts_mut(WORDS, 2_000_000) })
}
unsafe fn invoke(words: &mut [*mut i8]) -> i32 {
    let mut pid = 0;
    posix_spawn(&mut pid, words[0], std::ptr::null(), std::ptr::null(), words.as_ptr(), environ)
}
"#,
    );
    run_test(
        &checked,
        &[
            "::nix::spawn::posix_spawn(",
            "words: &[&[i8]]",
            "as_bytes_with_nul",
        ],
        &["from_raw_parts_mut(", "WORDS.offset"],
    );
    for unsupported in [
        direct.replace("WORDS as *const", "WORDS.add(1) as *const"),
        checked.replace("2_000_000", "1"),
        checked.replace(
            "from_raw_parts_mut(WORDS,",
            "from_raw_parts_mut(WORDS.add(1),",
        ),
        checked.replace("invoke(if", "let _ = invoke; invoke(if"),
    ] {
        run_test(
            &unsupported,
            &["WORDS.offset", "calloc(3"],
            &["::nix::spawn::", "Vec<::std::ffi::CString>"],
        );
    }
}

#[test]
fn spawn_lends_the_checked_path_and_null_terminated_arguments_to_the_shell() {
    let code = shared_command(
        r#"
unsafe fn launch() -> i32 {
    let command: &mut [i8] = if (*WORDS.add(0)).is_null() { &mut [] }
        else { std::slice::from_raw_parts_mut(*WORDS.add(0), 2_000_000) };
    let mut pid = 0;
    let rc = posix_spawn(&mut pid, command.as_ptr(), std::ptr::null(), std::ptr::null(), WORDS, environ);
    if rc == 8 { retry(command.first_mut()) } else { rc }
}
unsafe fn retry(mut path: Option<&mut i8>) -> i32 {
    let mut pid = 0;
    let mut n = 0usize;
    while !(*WORDS.add(n)).is_null() { n += 1; }
    let mut args: Option<Box<[*mut i8]>> = None;
    args = Some(std::iter::repeat(std::ptr::null_mut()).take(n + 2).collect::<Vec<_>>().into_boxed_slice());
    args.as_deref_mut().unwrap()[0] = b"sh\0" as *const u8 as *mut i8;
    args.as_deref_mut().unwrap()[1] = path.as_deref_mut().map_or(std::ptr::null_mut(), |p| p);
    memcpy(args.as_deref_mut().unwrap()[2..].as_mut_ptr() as *mut u8,
        WORDS.add(1) as *const u8, n.wrapping_mul(std::mem::size_of::<*mut i8>()));
    posix_spawn(&mut pid, b"/bin/sh\0" as *const u8 as *const i8, std::ptr::null(),
        std::ptr::null(), args.as_deref().unwrap().as_ptr(), environ)
}
"#,
    );
    run_test(
        &code,
        &[
            "command: &[i8]",
            "retry(command, ___command)",
            ".copy_from_slice(&___command",
            ".take_while(",
            ".chain(",
            "::nix::spawn::posix_spawn(",
        ],
        &["WORDS.add", "from_raw_parts_mut(", "memcpy(args"],
    );
    for unsupported in [
        code.replace(
            "from_raw_parts_mut(*WORDS.add(0)",
            "from_raw_parts_mut(*WORDS.add(1)",
        ),
        code.replace("n.wrapping_mul(std::mem::size_of::<*mut i8>())", "n"),
        code.replace("let rc =", "let _ = retry; let rc ="),
    ] {
        run_test(
            &unsupported,
            &["WORDS.add", "memcpy(args"],
            &["::nix::spawn::", "Vec<::std::ffi::CString>"],
        );
    }
}

const FORWARDED_COMMAND: &str = r#"
struct Actions(i32);
extern "C" {
    fn calloc(n: usize, size: usize) -> *mut u8;
    fn posix_spawn_file_actions_init(out: *mut Actions) -> i32;
    fn posix_spawnp(pid: *mut i32, file: *const i8, actions: *const Actions,
        attr: *const u8, argv: *const *mut i8, env: *const *mut i8) -> i32;
    static mut environ: *mut *mut i8;
}
static mut WORDS: *mut *mut i8 = std::ptr::null_mut();
unsafe fn launch(actions: Option<&Actions>, args: &[*mut i8], file: *const i8) -> i32 {
    let mut pid = 0;
    posix_spawnp(&mut pid, file.offset(1), actions.unwrap(), std::ptr::null(), args.as_ptr(), environ)
}
unsafe fn forward(actions: Option<&Actions>, argv: &[*mut i8], file: *const i8) -> i32 {
    launch(actions, argv, file)
}
unsafe fn invoke(actions: Option<&Actions>, words: *const *mut i8) -> i32 {
    forward(actions, if words.is_null() { &[] } else { std::slice::from_raw_parts(words, 2_000_000) },
        *words.offset(0))
}
unsafe fn entry() -> i32 {
    let mut actions = Actions(0);
    if posix_spawn_file_actions_init(&mut actions) != 0 {return 1;}
    WORDS = calloc(2, core::mem::size_of::<*mut i8>()) as *mut *mut i8;
    *WORDS.offset(0) = b"-date\0" as *const u8 as *mut i8;
    invoke(Some(&actions), WORDS as *const *mut i8)
}
"#;

#[test]
fn spawn_follows_the_pid_and_borrows_only_complete_argument_slots() {
    let code = getopt_program(
        r#"
extern "C" {
    static mut environ: *mut *mut i8;
    fn posix_spawn(pid: *mut i32, file: *const i8, actions: *const (), attr: *const (),
        argv: *const *mut i8, env: *const *mut i8) -> i32;
    fn memcpy(dst: *mut u8, src: *const u8, n: usize) -> *mut u8;
    fn strcpy(dst: *mut i8, src: *const i8) -> *mut i8;
}
unsafe fn scan(n: i32, v: &mut [*mut i8]) -> *mut *const i8 {
    getopt(n, v.as_ptr(), b"\0" as *const u8 as *const i8);
    return v.as_mut_ptr().add(optind as usize) as *mut *const i8;
}
unsafe fn script(mut pid: Option<&mut i32>, path: Option<&mut i8>, words: &[*mut i8]) -> i32 {
    let mut n = 1usize;
    while !words[n].is_null() { n += 1; }
    let mut args: Vec<*mut i8> = std::vec::from_elem(std::ptr::null_mut(), n + 2);
    args[0] = b"sh\0" as *const u8 as *mut i8;
    args[1] = path.map_or(std::ptr::null_mut(), |p| p);
    memcpy(args[2..].as_mut_ptr() as *mut u8, words[1..].as_ptr() as *const u8,
        n.wrapping_mul(std::mem::size_of::<*mut i8>()));
    posix_spawn(pid.as_deref_mut().map_or(std::ptr::null_mut(), |p| p), args[0],
        std::ptr::null(), std::ptr::null(), args.as_ptr(), environ)
}
unsafe fn search(pid: Option<&mut i32>, words: &[*mut i8]) -> i32 {
    let mut buf = [0i8; 128];
    let mut path = words[0];
    if *words[0] != 0 {
        path = buf.as_mut_ptr();
        strcpy(buf.as_mut_ptr(), words[0]);
    }
    script(pid, path.as_mut(), words)
}
unsafe fn run(words: &[*mut i8]) -> i32 {
    let mut child = 0;
    search(Some(&mut child), words)
}
unsafe fn entry(n: i32, v: &mut [*mut i8]) -> i32 {
    let mut args: *mut *const i8 = std::ptr::null_mut();
    args = scan(n, v);
    run(if args.is_null() { &[] } else { std::slice::from_raw_parts(args as *const _, 2_000_000) })
}
"#,
    );
    run_test(
        &code,
        &[
            "words: &[&[i8]]",
            "Vec<&[i8]>",
            "path.unwrap_or(&buf[..])",
            "let ___count = n;",
            "::nix::spawn::posix_spawn(",
        ],
        &[
            "___arg_ptrs",
            "from_raw_parts(",
            "memcpy(args",
            "strcpy(buf",
        ],
    );
    let direct = code.replace(
        "search(Some(&mut child), words)",
        r#"
        let rc = posix_spawn(&mut child, words[0], std::ptr::null(), std::ptr::null(),
            words.as_ptr(), environ);
        if rc == 8 { search(Some(&mut child), words) } else { rc }
    "#,
    );
    run_test(
        &direct,
        &["child = ___pid.as_raw()"],
        &["words.as_ptr()", "from_raw_parts("],
    );
    for unsupported in [
        code.replace("n.wrapping_mul(std::mem::size_of::<*mut i8>())", "n"),
        code.replace("2_000_000", "1"),
        code.replace(
            "script(pid, path.as_mut(), words)",
            "script(pid, path.as_mut(), &words[1..])",
        ),
    ] {
        run_test(&unsupported, &["from_raw_parts("], &["::nix::spawn::"]);
    }
}

#[test]
fn spawn_preserves_path_offsets_and_requires_whole_command_views() {
    let code = FORWARDED_COMMAND;
    run_test(
        code,
        &["::nix::spawn::posix_spawnp", "cast_slice(&(file)[(1)"],
        &["from_raw_parts(", "WORDS.offset"],
    );
    for shifted in [
        code.replace("actions, argv, file", "actions, &argv[1..], file"),
        code.replace("from_raw_parts(words,", "from_raw_parts(words.add(1),"),
        code.replace("args.as_ptr()", "args.as_ptr().add(1)"),
    ] {
        run_test(
            &shifted,
            &["WORDS.offset", "from_raw_parts("],
            &["::nix::spawn::", "Vec<::std::ffi::CString>"],
        );
    }
}

#[test]
fn spawn_search_borrows_the_environment_while_the_cursor_advances() {
    let direct = FORWARDED_COMMAND
        .replace(
            "fn calloc(",
            "fn getenv(name: *const i8) -> *mut i8; fn calloc(",
        )
        .replace(
            "launch(actions, argv, file)",
            r#"
            let path: *const i8 = getenv(b"PATH\0" as *const u8 as *const i8);
            if path.is_null() { return 1; }
            launch(actions, argv, path)"#,
        );
    run_test(
        &direct,
        &["path: &[i8]", "::std::env::var_os", "is_empty()"],
        &["getenv(b"],
    );
    let code = FORWARDED_COMMAND
        .replace(
            "fn calloc(",
            "fn getenv(name: *const i8) -> *mut i8;
             fn strchr(s: *const i8, c: i32) -> *mut i8;
             fn calloc(",
        )
        .replace(
            "launch(actions, argv, file)",
            r#"
            let mut path: &[i8] = &[];
            path = {
                let p = getenv(b"PATH\0" as *const u8 as *const i8);
                if p.is_null() { &[] } else { std::slice::from_raw_parts(p, 2_000_000) }
            };
            let end: &[i8] = {
                let p = strchr(path.as_ptr(), 58);
                if p.is_null() { &[] } else { std::slice::from_raw_parts(p, 2_000_000) }
            };
            if !end.is_empty() { path = &end[1..]; }
            if path.is_empty() { return 1; }
            launch(actions, argv, path.as_ptr())"#,
        );
    run_test(
        &code,
        &[
            "::nix::spawn::posix_spawnp",
            "::std::env::var_os",
            ".position(",
        ],
        &["from_raw_parts(", "strchr(path.", "getenv(b"],
    );
    run_test(
        &code.replace("from_raw_parts(p, 2_000_000)", "from_raw_parts(p, 1)"),
        &["from_raw_parts(p, 1)", "getenv(b"],
        &["::std::env::var_os"],
    );
    let conditional = code.replace("path = {", "path = if file.is_null() { &[] } else {");
    run_test(&conditional, &["::std::env::var_os"], &["getenv(b"]);
}

#[test]
fn wrapped_record_prefix_is_copied_in_element_units() {
    let input = r#"
extern "C" { fn memcpy(dst: *mut Row, src: *const Row, size: usize) -> *mut Row; }
struct Row { data: [i8; 512], used: usize }
impl Copy for Row {}
impl Clone for Row { fn clone(&self) -> Self { *self } }
unsafe fn copy(mut rows: Box<[Row]>, old: isize, n: usize) {
    memcpy(rows.as_mut_ptr().offset(old), rows.as_ptr(), n.wrapping_mul(core::mem::size_of::<Row>()));
}
unsafe fn copy_optional(mut rows: Option<Box<[Row]>>, old: usize, n: usize) {
    memcpy((&mut rows.as_deref_mut().unwrap()[old..]).as_mut_ptr(), rows.as_deref().unwrap().as_ptr(),
           n.wrapping_mul(core::mem::size_of::<Row>()));
    memcpy(rows.as_deref_mut().unwrap_or(&mut [])[old..].as_mut_ptr(), rows.as_deref().unwrap_or(&[]).as_ptr(),
           n.wrapping_mul(core::mem::size_of::<Row>()));
}
"#;
    let res = run_test(
        input,
        &["copy_within"],
        &["memcpy(rows", "memcpy((", "to_vec"],
    );
    assert_eq!(res.code.matches("copy_within").count(), 3);
    for unsupported in [
        input.replace("impl Copy for Row {}", "").replace(
            "impl Clone for Row { fn clone(&self) -> Self { *self } }",
            "",
        ),
        input.replace("size_of::<Row>", "size_of::<usize>"),
        input.replace("    memcpy(", "    let result = memcpy("),
    ] {
        run_test(
            &unsupported,
            &["memcpy(rows"],
            &["copy_within", "copy_from_slice"],
        );
    }
}

#[test]
fn indexed_buffers_can_copy_between_rows_or_within_a_row() {
    let res = run_test(
        r#"
extern "C" {
    fn memcpy(dst: *mut i8, src: *const i8, n: usize);
    fn memmove(dst: *mut i8, src: *const i8, n: usize);
}
struct Row { data: [i8; 64], used: usize }
unsafe fn append(rows: &mut [Row], dst: usize, src: usize) {
    memcpy(rows[dst].data.as_mut_ptr().wrapping_add(rows[dst].used),
        rows[src].data.as_ptr(), rows[src].used);
    memmove((&mut rows[dst..])[0].data.as_mut_ptr().add(1),
        (&rows[src..])[0].data.as_ptr(), 10);
}
"#,
        &["copy_within(", "get_disjoint_mut(", "copy_from_slice("],
        &["memcpy(rows", "memmove((", ".to_vec()"],
    );
    assert_eq!(res.code.matches("get_disjoint_mut").count(), 2);
}

#[test]
fn block_hoisted_copy_requires_a_discarded_result() {
    let input = r#"
extern "C" { fn memcpy(dst: *mut u8, src: *const u8, n: usize) -> *mut u8; }
struct Row { data: [u8; 64], used: usize }
unsafe fn append(a: &mut Option<Box<Row>>, b: &Option<Box<Row>>) {
    {
        let dst = a.as_deref_mut().unwrap();
        let src = b.as_deref().unwrap();
        memcpy((&mut dst.data[dst.used..]).as_mut_ptr(), src.data.as_ptr(), src.used)
    };
}
"#;
    run_test(input, &["copy_from_slice("], &["memcpy(("]);
    let returned = input.replace("    {", "    let result = {");
    run_test(&returned, &["memcpy(("], &["copy_from_slice("]);
}

#[test]
fn offset_obtained_from_the_destination_record_is_read_first() {
    run_test(
        r#"
extern "C" { fn memcpy(dst: *mut i8, src: *const i8, n: usize); }
struct Row { data: [i8; 64], used: usize }
unsafe fn append(rows: &mut [Option<Box<Row>>], i: usize, src: &Row, p: *mut usize) {
    *p = i;
    memcpy(rows[i].as_deref_mut().unwrap().data.as_mut_ptr().wrapping_add(rows[i].as_deref().unwrap().used),
        src.data.as_ptr(), src.used);
}
"#,
        &["copy_from_slice("],
        &["memcpy(rows", ".to_vec()"],
    );
}

#[test]
fn byte_table_reads_preserve_signedness_and_element_size() {
    let result = run_test(
        r#"
        const TAG: i8 = unsafe { *(b"tag\0" as *const u8 as *const i8).offset(1) };
        unsafe fn item(i: isize) -> (*const i8, u8, u16) {
            let label = &*(b"red\0blue\0" as *const u8 as *const i8).offset(i * 4);
            let first = *b"words\0".as_ptr().add(0);
            let word = *(b"\x01\x02" as *const u8 as *const u16).offset(0);
            (label, first, word)
        }
        "#,
        &[
            "bytemuck::cast_slice::<_, i8>",
            "*const u16).offset(0)",
            "*const i8).offset(1)",
        ],
        &[".offset(i * 4)", ".add(0)"],
    );
    assert!(result.bytemuck);
}

#[test]
fn forwarded_positions_follow_only_stable_input_slices() {
    let src = r#"
        fn scan(s: &[i8], mut end: Option<&mut *mut i8>) -> usize {
            if end.is_some() {
                *end.as_deref_mut().unwrap() = s[1..].as_ptr().cast_mut();
            }
            2
        }
        unsafe fn parse(mut arg: &[i8]) -> usize {
            let mut end = std::ptr::null_mut();
            let n = scan(arg, Some(&mut end));
            if *end == 47 {
                let tail = std::slice::from_raw_parts(end.offset(1), 2_000_000);
                return n + tail[0] as usize;
            }
            end.offset_from(arg.as_ptr()) as usize
        }
    "#;
    run_test(
        src,
        &[".addr()", "arg.get("],
        &["*end ==", ".offset_from(", "from_raw_parts("],
    );
    let backwards = src
        .replace("let tail =", "let delta = -1isize; let tail =")
        .replace("end.offset(1)", "end.offset(delta)");
    run_test(&backwards, &[".wrapping_add(delta"], &["from_raw_parts("]);
    for other in [
        src.replace("s[1..]", "[1i8, 2, 3]"),
        src.replace("if *end", "arg = &[1, 2, 3]; if *end"),
        src.replace(
            "2\n        }",
            "*end.unwrap() = std::ptr::null_mut(); 2\n        }",
        ),
    ] {
        run_test(&other, &[".offset_from(", "from_raw_parts("], &[".addr()"]);
    }
}

#[test]
fn string_span_preserves_the_declared_count_and_linkage() {
    let src = r#"
        extern "C" { fn strspn(p: *const i8, set: *const i8) -> u64; }
        unsafe fn count(p: &[i8]) -> u64 {
            strspn(p.as_ptr(), b"123\0" as *const u8 as *const i8)
        }
    "#;
    run_test(src, &["::proctor_libc::strspn("], &["strspn(p.as_ptr()"]);
    run_test(
        &src.replace("fn strspn", r#"#[link_name="other"] fn strspn"#),
        &["strspn(p.as_ptr()"],
        &["::proctor_libc::strspn("],
    );
}
