fn run_test(code: &str, includes: &[&str], excludes: &[&str]) -> super::TransformationResult {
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
fn tcp_stream_descriptor_uses_the_original_integer_and_record_buffers() {
    let code = r#"
use std::os::fd::AsRawFd;
use std::net::TcpStream;
use std::ffi::c_void;
extern "C" {
    fn send(fd: i32, p: *const c_void, n: usize, flags: i32) -> i64;
    fn recv(fd: i32, p: *mut c_void, n: usize, flags: i32) -> i64;
}
#[repr(C)]
struct Record { len: i32, data: [i8; 4] }
impl Copy for Record {}
impl Clone for Record { fn clone(&self) -> Self { *self } }
unsafe fn exchange(s: &TcpStream, r: &Record, n: usize) -> i64 {
    let mut size = 0i32;
    if recv(s.as_raw_fd(), &raw mut size as *mut _, 4, 0) != 4 { return -1; }
    send(s.as_raw_fd(), (r as *const Record as *const i8).offset(n as isize) as *const _, 8 - n, 0)
}
"#;
    run_test(
        code,
        &[
            "Read::read",
            "Write::write",
            "bytes_of_mut",
            "bytes_of(r)",
            "map_or(-1i64",
        ],
        &["s.as_raw_fd()", "from_raw_parts", ".offset("],
    );
    run_test(
        &code.replace(
            "impl Copy for Record",
            "unsafe impl bytemuck::Zeroable for Record {}
            unsafe impl bytemuck::Pod for Record {}
            impl Copy for Record",
        ),
        &["bytes_of(r)", "impl bytemuck::Pod for Record"],
        &["derive(bytemuck"],
    );
    run_test(
        &code
            .replace("*const i8", "*const i32")
            .replace("4, 0)", "4, 1)"),
        &["send(s.as_raw_fd()", "recv(s.as_raw_fd()"],
        &["Write::write", "Read::read"],
    );
}

#[test]
fn files_borrowed_for_metadata_seek_and_resize_keep_close_errors() {
    let code = r#"
struct Info { st_mode: u32, st_size: i64, st_blksize: i64 }
extern "C" {
    fn open(path: *const i8, flags: i32, ...) -> i32;
    fn fstat(fd: i32, info: *mut Info) -> i32;
    fn ftruncate(fd: i32, size: i64) -> i32;
    fn lseek(fd: i32, offset: i64, whence: i32) -> i64;
    fn close(fd: i32) -> i32;
    fn __errno_location() -> *mut i32;
}
fn regular(info: &Info) -> bool { info.st_mode & 0o170000 == 0o100000 }
unsafe fn adjust(fd: i32, size: i64) -> i32 {
    let mut info = Info { st_mode: 0, st_size: 0, st_blksize: 0 };
    if size != 0 && fstat(fd, &raw mut info) != 0 { return *__errno_location(); }
    let old = if regular(Some(&info).unwrap()) { info.st_size } else { lseek(fd, 0, 2) };
    ftruncate(fd, old + info.st_blksize * size)
}
unsafe fn run(path: &[i8], flags: i32) -> bool {
    let mut fd = open(path.as_ptr(), flags, 0o666u32);
    if fd < 0 { return false; }
    let rc = adjust(fd, 2);
    close(fd) == 0 && rc == 0
}
"#;
    let result = run_test(
        code,
        &[
            "Option<::std::fs::File>",
            "&::std::fs::File",
            "::nix::fcntl::open(",
            "OFlag::from_bits_retain(flags)",
            "Mode::from_bits_truncate",
            "fd.as_ref().unwrap()",
            "info.st_size =",
            "info.st_mode =",
            "info.st_blksize =",
            "Errno::set_raw(",
            "Whence::SeekEnd",
            "::nix::unistd::ftruncate",
            "::nix::unistd::close(",
        ],
        &["fstat(fd,", "lseek(fd, 0, 2)", "close(fd)"],
    );
    assert!(result.nix_fs);
    for extra in [
        "unsafe fn other() -> i32 { adjust(2, 1) }",
        "fn alias() { let _ptr = adjust; }",
    ] {
        let skipped = run_test(
            &format!("{code}\n{extra}"),
            &["open(path.as_ptr(), flags", "fstat(fd,", "close(fd)"],
            &["::std::fs::File", "nix::fcntl::open"],
        );
        assert!(!skipped.nix_fs);
    }
}

#[test]
fn file_seek_with_reversed_success_check() {
    run_test(
        r#"
extern "C" {
    fn open(path: *const i8, flags: i32, ...) -> i32;
    fn lseek(fd: i32, offset: i64, whence: i32) -> i64;
    fn close(fd: i32) -> i32;
}
unsafe fn length(path: &[i8]) -> i64 {
    let fd = open(path.as_ptr(), 0);
    if 0 <= fd {
        let size = lseek(fd, 0, 2);
        close(fd);
        return size;
    }
    -1
}"#,
        &["File::open", "fd.is_some()", "Whence::SeekEnd", "drop(fd)"],
        &["close(fd)"],
    );
}

#[test]
fn local_read_only_descriptors_follow_open_read_and_close() {
    let code = r#"
extern "C" {
    fn open(path: *const i8, flags: i32, ...) -> i32;
    fn read(fd: i32, buf: *mut core::ffi::c_void, n: usize) -> i64;
    fn close(fd: i32) -> i32;
}
unsafe fn load(path: &[i8], buf: &mut [i8], count: usize) -> i64 {
    let mut fd: i64 = 0;
    fd = open(path.as_ptr(), 0) as i64;
    if fd < 0 { return -1; }
    let n = read(fd as i32, buf.as_mut_ptr() as *mut _, count);
    close(fd as i32);
    n
}
"#;
    let result = run_test(
        code,
        &[
            "Option<::std::fs::File>",
            "File::open",
            "fd.is_none()",
            "Read::read",
            "fd.take()",
        ],
        &["open(path.as_ptr()", "close(fd as", "read(fd as"],
    );
    assert!(result.bytemuck && !result.socket2);
    let direct = code
        .replace("let mut fd: i64 = 0;", "")
        .replace(
            "fd = open(path.as_ptr(), 0) as i64",
            "let fd = open(path.as_ptr(), 0)",
        )
        .replace("fd as i32", "fd")
        .replace("as *mut _, count", "as *mut _, buf.len()");
    run_test(&direct, &["Read::read", "drop(fd)"], &["fd.take()"]);
    for skip in [
        code.replace("path.as_ptr(), 0", "path.as_ptr(), 1"),
        code.replace("let n = read", "let alias = fd; let n = read"),
        code.replace("fd < 0", "(fd as i8) < 0"),
        code.replace("close(fd as", "let status = close(fd as"),
    ] {
        let result = run_test(
            &skip,
            &["open(path.as_ptr()", "read(fd as", "close(fd as"],
            &["File::open"],
        );
        assert!(!result.bytemuck && !result.socket2);
    }
}

#[test]
fn file_io_preserves_counts_and_terminal_queries() {
    let result = run_test(
        r#"
use std::os::fd::AsRawFd;
extern "C" {
    fn isatty(fd: i32) -> i32;
    fn read(fd: i32, buf: *mut core::ffi::c_void, n: usize) -> isize;
    fn write(fd: i32, buf: *const core::ffi::c_void, n: usize) -> isize;
    fn ioctl(fd: i32, request: u64, ...) -> i32;
}
struct winsize { ws_row: u16, ws_col: u16, ws_xpixel: u16, ws_ypixel: u16 }
const TIOCGWINSZ: i32 = 0x5413;
unsafe fn copy(file: &std::fs::File, n: usize) -> isize {
    let mut ws = winsize { ws_row: 0, ws_col: 0, ws_xpixel: 0, ws_ypixel: 0 };
    if isatty(1) == 0 || isatty(file.as_raw_fd()) == 0 { return -1; }
    if ioctl(file.as_raw_fd(), TIOCGWINSZ as u64, &raw mut ws) == -1 { return -1; }
    let mut buf = [0i8; 4];
    let count = read(file.as_raw_fd(), buf.as_mut_ptr() as *mut _, n);
    if count < 0 { return count; }
    write(file.as_raw_fd(), buf.as_ptr() as *const _, count as usize)
}
"#,
        &[
            "IsTerminal::is_terminal",
            "tcgetwinsize",
            "ws.ws_col =",
            "Read::read",
            "Write::write",
            "[..___len]",
        ],
        &["file.as_raw_fd()", "from_raw_parts"],
    );
    assert_eq!(result.rustix_features, ["termios"]);
}

#[test]
fn fstat_tracks_metadata_copied_into_a_record() {
    let code = r#"
use std::os::fd::{AsRawFd, BorrowedFd};
struct Info { st_dev: u64, st_ino: u64, other: u64 }
struct Files { input: Info }
extern "C" { fn fstat(fd: i32, info: *mut Info) -> i32; }
fn inode(files: &Files) -> u64 { files.input.st_ino }
unsafe fn inspect(fd: BorrowedFd<'_>) -> u64 {
    let mut stat = Info { st_dev: 0, st_ino: 0, other: 0 };
    fstat(fd.as_raw_fd(), &mut stat);
    let dev = stat.st_dev;
    let files = Files { input: stat };
    dev ^ inode(&files)
}
"#;
    run_test(
        code,
        &["stat.st_dev =", "stat.st_ino ="],
        &["fd.as_raw_fd()"],
    );
    run_test(
        &code.replace("files.input.st_ino", "files.input.other"),
        &["fstat(fd.as_raw_fd()"],
        &["stat.st_dev ="],
    );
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
            "___stat.st_mtime as",
            "___stat.st_mtime_nsec as",
            "::std::fs::symlink_metadata(",
            "MetadataExt::mtime(",
            "MetadataExt::mtime_nsec(",
        ],
        &["::std::fs::metadata(", ".st_mode =", "lstat(path.as_ptr()"],
    );
    assert!(result.nix_fs);
}

#[test]
fn fstatfs_requires_exclusive_use_of_the_filesystem_type() {
    let code = r#"
#[derive(Default)]
struct Info { f_type: i64, f_bsize: i64 }
extern "C" { fn fstatfs(fd: i32, out: *mut Info) -> i32; }
unsafe fn inspect() -> i64 {
    let mut fs = Info::default();
    if fstatfs(0, &mut fs) != 0 { return -1; }
    fs.f_type
}
"#;
    let result = run_test(
        code,
        &["fs.f_type =", "filesystem_type().0"],
        &["fstatfs(0,"],
    );
    assert!(result.nix_fs);
    run_test(
        &code.replace("fs.f_type", "fs.f_type + fs.f_bsize"),
        &["fstatfs(0,"],
        &["filesystem_type()"],
    );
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
fn child_pipes_borrow_integer_io_buffers() {
    run_test(
        r#"
use std::os::fd::AsRawFd;
extern "C"{
 fn read(fd: i32, buf: *mut u8, n:usize)->isize;
 fn write(fd: i32, buf: *const u8,n:usize)->isize;
}
unsafe fn transfer(input:std::process::ChildStdout,output:std::process::ChildStdin){
 let mut byte=0u8;
 if read(input.as_raw_fd(),&raw mut byte,1)>0 {
   write(output.as_raw_fd(),&raw const byte,1);
 }
}
"#,
        &[
            "::nix::unistd::read",
            "::nix::unistd::write",
            "bytes_of_mut",
            "bytes_of(",
        ],
        &[".as_raw_fd()"],
    );
}

#[test]
fn borrowed_descriptors_keep_unbuffered_io_and_metadata() {
    let result = run_test(
        r#"
use std::os::fd::{AsRawFd, BorrowedFd};
struct Info { st_dev: u64, st_ino: u64 }
extern "C" {
    fn fstat(fd: i32, info: *mut Info) -> i32;
    fn fcntl(fd: i32, cmd: i32, ...) -> i32;
    fn ftruncate(fd: i32, length: i64) -> i32;
    fn lseek(fd: i32, offset: i64, whence: i32) -> i64;
    fn posix_fadvise(fd: i32, off: i64, len: i64, advice: i32) -> i32;
    fn ioctl(fd: i32, cmd: u64, ...) -> i32;
    fn read(fd: i32, buf: *mut u8, n: usize) -> isize;
    fn write(fd: i32, buf: *const u8, n: usize) -> i64;
}
const FIONREAD: i32 = 0x541b;
unsafe fn inspect(fd: BorrowedFd<'_>, buf: &mut [u8], mode: i32) -> i64 {
    let mut info = Info { st_dev: 0, st_ino: 0 };
    fstat(fd.as_raw_fd(), &raw mut info);
    if info.st_dev == info.st_ino { return -1; }
    let flags = fcntl(1, 3);
    fcntl(fd.as_raw_fd(), 4, flags | 2048);
    ftruncate(fd.as_raw_fd(), 0);
    lseek(fd.as_raw_fd(), 0, 1);
    lseek(fd.as_raw_fd(), -7, mode);
    posix_fadvise(fd.as_raw_fd(), 0, 0, 2);
    let mut n = 0;
    if ioctl(fd.as_raw_fd(), FIONREAD as u64, &mut n as *mut i32) < 0 { return -1; }
    let count = read(fd.as_raw_fd(), buf.as_mut_ptr(), (n as usize).min(buf.len()));
    if count < 0 { return count as i64; }
    write(1, buf.as_ptr(), count as usize)
}
"#,
        &[
            "info.st_dev =",
            "info.st_ino =",
            "FcntlArg::F_GETFL",
            "FcntlArg::F_SETFL",
            "OFlag::from_bits_retain",
            "::nix::unistd::ftruncate(",
            "Whence::SeekCur",
            "match mode",
            "Whence::SeekSet",
            "Errno::EINVAL.set()",
            "POSIX_FADV_SEQUENTIAL",
            "ioctl_fionread",
            "n = ___count as i32",
            "Errno::set_raw",
            "::nix::unistd::read(",
            "::nix::unistd::write(",
        ],
        &["fd.as_raw_fd()", "from_raw_fd", "from_raw_parts"],
    );
    assert!(result.nix_fs);
    assert_eq!(result.rustix_features, ["fs"]);
}

#[test]
fn range_copy_requires_known_descriptors_implicit_offsets_and_zero_flags() {
    let code = r#"
use std::os::fd::{AsRawFd, BorrowedFd};
extern "C" {
    fn copy_file_range(src: i32, p: *mut i64, dst: i32, q: *mut i64, n: usize, flags: u32) -> i64;
}
unsafe fn copy(fd: BorrowedFd<'_>, offset: *mut i64, n: usize, flags: u32) -> i64 {
    copy_file_range(fd.as_raw_fd(), std::ptr::null_mut(), 1, 0 as *mut i64, n, 0)
}
"#;
    let result = run_test(
        code,
        &[
            "::rustix::fs::copy_file_range(",
            "::std::io::stdout()",
            "Errno::set_raw(",
        ],
        &["fd.as_raw_fd()"],
    );
    assert!(result.nix);
    assert_eq!(result.rustix_features, ["fs"]);
    for unsupported in [
        code.replace("std::ptr::null_mut()", "offset"),
        code.replace("0 as *mut i64", "offset"),
        code.replace(", 1, 0 as", ", 8, 0 as"),
        code.replace("n, 0)", "n, flags)"),
    ] {
        let result = run_test(
            &unsupported,
            &["copy_file_range(fd.as_raw_fd()"],
            &["::rustix"],
        );
        assert!(!result.nix && result.rustix_features.is_empty());
    }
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
fn raw_descriptors_and_unknown_requests_stay_native() {
    let result = run_test(
        r#"
use std::os::fd::AsRawFd;
extern "C" {
    fn isatty(fd: i32) -> i32;
    fn read(fd: i32, buf: *mut u8, n: usize) -> isize;
    fn ioctl(fd: i32, request: u64, ...) -> i32;
}
unsafe fn copy(fd: i32, file: &std::fs::File, ptr: *mut u8) {
    let mut buf = [0u8; 2];
    isatty(fd);
    ioctl(file.as_raw_fd(), 0, &raw mut buf);
    read(fd, buf.as_mut_ptr(), 1);
    read(file.as_raw_fd(), ptr, 1);
}
"#,
        &[
            "isatty(fd)",
            "ioctl(file.as_raw_fd()",
            "read(fd,",
            "read(file.as_raw_fd()",
        ],
        &["Read::read", "IsTerminal", "tcgetwinsize"],
    );
    assert!(result.rustix_features.is_empty());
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
            "nanosleep(&t,",
        ],
        &["clock_gettime(CLOCK_MONOTONIC", "nanosleep(&raw const"],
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
            "bytemuck::bytes_of(&(x))",
            "bytemuck::cast_slice_mut::<_",
            "copy_from_slice(___src)",
        ],
        &["memcpy(raw.as_mut_ptr"],
    );
    assert!(res.bytemuck);
    assert!(!res.bytemuck_derive);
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
        &["bytemuck::bytes_of(&(x))", "copy_from_slice(___src)"],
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
            "bytemuck::bytes_of(&(house))",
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
fn test_strncpy_skips_nested_static_destination() {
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
        &["strncpy(COMMON[idx].as_mut_ptr()"],
        &["___dst.fill(0)", "copy_from_slice(&___src[..___len])"],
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
        &["from_bytes_until_nul", "b\"\\n\\0\"", "take_while"],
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
fn accepted_stream_is_owned_by_worker_and_borrowed_by_helpers() {
    let code = r#"
use std::ffi::c_void;
extern "C" {
    fn socket(domain: i32, ty: i32, proto: i32) -> i32;
    fn accept(fd: i32, addr: *mut c_void, len: *mut u32) -> i32;
    fn send(fd: i32, buf: *const c_void, len: usize, flags: i32) -> isize;
    fn recv(fd: i32, buf: *mut c_void, len: usize, flags: i32) -> isize;
    fn strlen(buf: *const i8) -> usize;
    fn close(fd: i32) -> i32;
}
const MSG_PEEK: u32 = 2;
unsafe fn handle(fd: i32) {
    let buf = [65i8, 0];
    echo(fd, &buf);
    if buf[0] == 0 { return; }
    close(fd);
    return;
}
unsafe fn echo(sock: i32, s: &[i8]) {
    let mut byte = 0i8;
    if recv(sock, &raw mut byte as *mut _, 1, MSG_PEEK as i32) > 0 {
        recv(sock, &raw mut byte as *mut _, 1, 0);
        send(sock, &raw const byte as *const _, 1, 0);
        send(sock, s.as_ptr() as *const _, strlen(s.as_ptr()), 0);
    }
}
pub unsafe fn run() {
    let s = socket(2, 1, 0);
    if s == -1 { return; }
    let client = accept(s, std::ptr::null_mut(), std::ptr::null_mut());
    if client != -1 { std::thread::spawn(move || handle(client)); }
}
"#;
    let res = run_test(
        code,
        &[
            "handle(fd: ::std::net::TcpStream)",
            "echo(sock: &::std::net::TcpStream",
            "TcpStream::from(client.unwrap())",
            "peek(",
            "Read::read(",
            "Write::write(",
            "fd.shutdown(::std::net::Shutdown::Write)",
            "drop(fd)",
        ],
        &[
            "send(sock",
            "recv(sock",
            "strlen(s.",
            "close(fd);",
            "from_raw_parts",
        ],
    );
    assert_eq!(res.code.matches("map_or(-1isize").count(), 1);
    for other in [
        code.replace("MSG_PEEK as i32", "123"),
        code.replace("handle(client)", "{ handle(client); handle(client); }"),
        format!("{code} pub unsafe fn caller() {{ handle(7); }}"),
        code.replace("echo(fd, &buf);", "echo(fd, &buf); close(fd);"),
    ] {
        run_test(
            &other,
            &["send(sock", "accept(s,"],
            &["::socket2::Socket", "TcpStream"],
        );
    }
}

#[test]
fn ipv4_listener_returns_to_the_accept_loop() {
    let code = r#"
use std::ffi::c_void;
#[repr(C)]
struct in_addr { s_addr: u32 }
#[repr(C)]
struct sockaddr_in { sin_family: u16, sin_port: u16, sin_addr: in_addr, pad: [u8; 8] }
extern "C" {
    fn socket(domain: i32, kind: i32, proto: i32) -> i32;
    fn bind(fd: i32, addr: *const c_void, len: u32) -> i32;
    fn listen(fd: i32, size: i32) -> i32;
    fn getsockname(fd: i32, addr: *mut c_void, len: *mut u32) -> i32;
    fn accept(fd: i32, addr: *mut c_void, len: *mut u32) -> i32;
    fn close(fd: i32) -> i32;
}
unsafe fn start(port: &mut u16) -> i32 {
    let mut addr = sockaddr_in { sin_family: 2, sin_port: port.to_be(),
        sin_addr: in_addr { s_addr: 0 }, pad: [0; 8] };
    let server = socket(2, 1, 0);
    if server == -1 { std::process::exit(1); }
    if bind(server, &raw const addr as *const _, std::mem::size_of::<sockaddr_in>() as u32) < 0 { std::process::exit(1); }
    if *port == 0 {
        let mut n = std::mem::size_of::<sockaddr_in>() as u32;
        if getsockname(server, &raw mut addr as *mut _, &raw mut n) == -1 { std::process::exit(1); }
        *port = u16::from_be(addr.sin_port);
    }
    if listen(server, 5) < 0 { std::process::exit(1); }
    return server;
}
pub unsafe fn run() {
    let s = start(&mut 0);
    let client = accept(s, std::ptr::null_mut(), std::ptr::null_mut());
    if client != -1 { close(client); }
}
"#;
    run_test(
        code,
        &[
            "-> Option<::socket2::Socket>",
            ".local_addr()",
            "SocketAddrV4::new",
            ".listen(5).is_err()",
            ".accept_raw()",
        ],
        &["bind(server", "accept(s,", "getsockname(server"],
    );
    for change in [
        "if *port == 0 { return -1; } return server;",
        "if *port == 0 { return server; } -1",
        "let ptr = start; return server;",
    ] {
        run_test(
            &code.replace("return server;", change),
            &["accept(s,", "bind(server,"],
            &["::socket2::Socket"],
        );
    }
}

const ADDRESS_LIST: &str = r#"
#[repr(C)]
struct addrinfo {
    ai_flags: i32, ai_family: i32, ai_socktype: i32, ai_protocol: i32,
    ai_addrlen: u32, ai_addr: *mut u8, ai_next: *mut addrinfo,
}
extern "C" {
    fn getaddrinfo(name: *const i8, service: *const i8, hints: *const addrinfo, out: *mut *mut addrinfo) -> i32;
    fn freeaddrinfo(head: *mut addrinfo);
    fn socket(domain: i32, kind: i32, protocol: i32) -> i32;
    fn bind(fd: i32, addr: *const u8, len: u32) -> i32;
    fn close(fd: i32) -> i32;
}
unsafe fn open_socket(hints: addrinfo, service: &[i8]) -> i32 {
    let mut list: *mut addrinfo = std::ptr::null_mut();
    let status = getaddrinfo(std::ptr::null(), service.as_ptr(), &hints, &mut list);
    if status != 0 { return status; }
    let mut item = list;
    while !item.is_null() {
        let fd = socket((*item).ai_family, (*item).ai_socktype, (*item).ai_protocol);
        if fd != -1 {
            if bind(fd, (*item).ai_addr, (*item).ai_addrlen) == 0 { break; }
            close(fd);
        }
        item = (*item).ai_next;
    }
    freeaddrinfo(list);
    item.is_null() as i32
}
"#;

#[test]
fn address_cursor_keeps_its_exhaustion_test_after_free() {
    let res = run_test(
        ADDRESS_LIST,
        &[
            "::dns_lookup::getaddrinfo",
            "error_num()",
            "Socket::new_raw",
            ".bind(&::socket2::SockAddr::from(",
            "drop(list.take())",
            "item.is_none()",
        ],
        &["(*item)", "freeaddrinfo(list)", "from_ptr("],
    );
    assert!(res.dns_lookup && res.socket2);
    assert_eq!(res.code.matches("::iter::Iterator::next").count(), 2);
}

#[test]
fn address_lookup_preserves_nullable_slice_arguments_and_explicit_hints() {
    let code = ADDRESS_LIST.replace(
        "service.as_ptr()",
        "if (service).is_empty() { std::ptr::null() } else { (service).as_ptr() }",
    );
    run_test(
        &code,
        &["::dns_lookup::getaddrinfo", "from_bytes_until_nul"],
        &["freeaddrinfo(list)", "is_empty()"],
    );
    for unsupported in [
        code.replace("&hints,", "std::ptr::null(),"),
        code.replace("(service).is_empty()", "b\"\".is_empty()"),
    ] {
        run_test(&unsupported, &["freeaddrinfo(list)"], &["dns_lookup"]);
    }
}

#[test]
fn address_cursor_recognizes_only_the_pointer_pass_identity_conversion() {
    let code = ADDRESS_LIST
        .replace("bind(", "connect(")
        .replace("ai_next: *mut addrinfo", "ai_next: Option<&'static mut addrinfo>")
        .replace("let mut item = list;", "let mut item: *mut addrinfo = std::ptr::null_mut(); item = list;")
        .replace("item = (*item).ai_next;", "item = (*item).ai_next.as_deref_mut().map_or(std::ptr::null_mut(), |node| node as *mut addrinfo);");
    run_test(
        &code,
        &[
            "while item.is_some()",
            ".connect(&::socket2::SockAddr::from(",
            "item.is_none()",
        ],
        &["as_deref_mut", "(*item)", "freeaddrinfo(list)"],
    );
    run_test(
        &code.replace("node as *mut addrinfo", "std::ptr::null_mut()"),
        &["as_deref_mut", "freeaddrinfo(list)"],
        &["dns_lookup", "Socket::new_raw"],
    );
}

#[test]
fn native_connect_gets_a_live_address_and_preserves_cleanup_paths() {
    let code = ADDRESS_LIST
        .replace("bind(", "connect(")
        .replace(
            "if connect(fd, (*item).ai_addr, (*item).ai_addrlen) == 0",
            "let rc = connect(fd, (*item).ai_addr, (*item).ai_addrlen); if rc == 0",
        )
        .replace(
            "std::ptr::null(), service",
            "b\"localhost\\0\".as_ptr() as _, service",
        )
        .replace(
            "    freeaddrinfo(list);",
            "    if item.is_null() { freeaddrinfo(list); return -1; }
    freeaddrinfo(list);",
        );
    let res = run_test(
        &code,
        &[
            "::dns_lookup::getaddrinfo",
            "let ___address",
            "___address.as_ptr()",
            "___address.len()",
        ],
        &["(*item)", "freeaddrinfo(list)", "Socket::new_raw"],
    );
    assert!(res.dns_lookup && res.socket2);
    assert_eq!(res.code.matches("drop(list.take())").count(), 2);
}

#[test]
fn address_list_requires_one_read_only_forward_cursor() {
    for stmt in [
        "let _second = list;",
        "item = list;",
        "let _save = item;",
        "let _next = (*item).ai_next;",
        "(*item).ai_protocol = 0;",
        "let _ptr = &raw mut (*item).ai_family;",
        "let _len = (*item).ai_addrlen;",
        "let _addr = (*item).ai_addr;",
    ] {
        let code = ADDRESS_LIST.replace("let fd =", &format!("{stmt} let fd ="));
        let res = run_test(
            &code,
            &["freeaddrinfo(list)", "(*item).ai_next"],
            &["dns_lookup", "Socket::new_raw"],
        );
        assert!(!res.dns_lookup && !res.socket2);
    }
}

#[test]
fn test_socket_listener_and_clients_change_ownership_together() {
    let server = r#"
use std::ffi::c_void;
extern "C" {
    fn socket(domain: i32, ty: i32, proto: i32) -> i32;
    fn setsockopt(fd: i32, level: i32, key: i32, val: *const c_void, len: u32) -> i32;
    fn bind(fd: i32, addr: *const c_void, len: u32) -> i32;
    fn listen(fd: i32, backlog: i32) -> i32;
    fn accept(fd: i32, addr: *mut c_void, len: *mut u32) -> i32;
    fn send(fd: i32, buf: *const c_void, len: usize, flags: i32) -> isize;
    fn close(fd: i32) -> i32;
}
const SOL_SOCKET: i32 = 1;
const SO_REUSEADDR: i32 = 2;
const SO_BUSY_POLL: i32 = 46;
const IPPROTO_TCP: u32 = 6;
const TCP_NODELAY: i32 = 1;
pub unsafe fn run(addr: socket2::SockAddr, data: &[i8], count: usize) {
    let mut listener = -1;
    let mut peer = [0u8; 128];
    let mut len = 0;
    let val = 1i32;
    listener = socket(addr.family() as i32, 1, 0);
    if listener == -1 { return; }
    if setsockopt(listener, SOL_SOCKET, SO_REUSEADDR, &raw const val as *const c_void,
        std::mem::size_of::<i32>() as u32) == -1 { return; }
    if setsockopt(listener, SOL_SOCKET, SO_BUSY_POLL, &raw const val as *const c_void,
        std::mem::size_of::<i32>() as u32) == -1 { return; }
    if setsockopt(listener, IPPROTO_TCP as i32, TCP_NODELAY, &raw const val as *const c_void,
        std::mem::size_of::<i32>() as u32) == -1 { return; }
    if bind(listener, addr.as_ptr() as *const c_void, addr.len()) != -1 {
        if listen(listener, 7) == -1 { return; }
        len = std::mem::size_of::<[u8; 128]>() as u32;
        let client = accept(listener, &raw mut peer as *mut c_void, &raw mut len);
        if client != -1 {
            if send(client, data.as_ptr() as *const c_void, count, 0) == -1 { return; }
            close(client);
        }
    }
    close(listener);
}
"#;
    let result = run_test(
        server,
        &[
            "Option<::socket2::Socket>",
            "Socket::new_raw",
            "listener.is_none()",
            "set_reuse_address",
            "set_busy_poll",
            "set_tcp_nodelay",
            ".bind(&addr).is_ok()",
            ".listen(7).is_err()",
            ".accept_raw()",
            "client.is_some()",
            ".send_with_flags(",
            "[..count]",
            "drop(client)",
            "drop(listener.take())",
        ],
        &[
            "socket(addr",
            "accept(listener",
            "send(client",
            "close(listener",
            "len = std::mem::size_of",
        ],
    );
    assert!(result.socket2 && result.bytemuck);
    for (original, replace) in [
        ("close(client);", "let other = client; close(other);"),
        ("close(client);", "if close(client) != 0 { return; }"),
        ("if client != -1", "if peer[0] != 0 && client != -1"),
        ("if client != -1", "if len != 0 && client != -1"),
        ("addr.len()", "4"),
        ("SOL_SOCKET, SO_REUSEADDR", "SOL_SOCKET, TCP_NODELAY"),
        ("size_of::<i32>", "size_of::<u8>"),
        ("data.as_ptr()", "std::ptr::null::<i8>()"),
    ] {
        let fallback = run_test(
            &server.replace(original, replace),
            &[
                "socket(addr",
                "accept(listener",
                "send(client",
                "close(listener",
            ],
            &["Socket::new_raw", ".accept_raw()", "send_with_flags"],
        );
        assert!(!fallback.socket2 && !fallback.bytemuck);
    }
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
