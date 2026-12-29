pub(super) fn run_test(
    code: &str,
    includes: &[&str],
    excludes: &[&str],
) -> crate::transformation::transform::TransformationResult {
    let res = utils::compilation::run_compiler_on_str(code, crate::replace_io).unwrap();
    utils::compilation::run_compiler_on_str(&res.code, utils::type_check).expect(&res.code);
    assert_eq!(
        res.dependencies.proctor_libc.get(),
        res.code.contains("::proctor_libc::")
    );
    assert_eq!(
        res.dependencies.xj_scanf.get(),
        res.code.contains("::xj_scanf::")
    );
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
            "::std::os::fd::BorrowedFd",
            "::nix::fcntl::open(",
            "OFlag::from_bits_retain(flags)",
            "Mode::from_bits_truncate",
            "fd.as_ref().unwrap()",
            "info.st_size =",
            "info.st_mode =",
            "info.st_blksize =",
            "::nix::sys::stat::fstat(",
            "Whence::SeekEnd",
            "::nix::unistd::ftruncate",
            "::nix::unistd::close(",
        ],
        &["fstat(fd,", "lseek(fd, 0, 2)", "close(fd)"],
    );
    assert!(result.dependencies.nix_fs);
    for extra in [
        "unsafe fn other() -> i32 { adjust(42, 1) }",
        "fn alias() { let _ptr = adjust; }",
    ] {
        let skipped = run_test(
            &format!("{code}\n{extra}"),
            &["open(path.as_ptr(), flags", "fstat(fd,", "close(fd)"],
            &["::std::fs::File", "nix::fcntl::open"],
        );
        assert!(!skipped.dependencies.nix_fs);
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
        &[
            "::nix::fcntl::open",
            "fd.is_some()",
            "Whence::SeekEnd",
            "drop(fd)",
        ],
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
            "::nix::fcntl::open",
            "fd.is_none()",
            "::nix::unistd::read",
            "fd.take()",
        ],
        &["open(path.as_ptr()", "close(fd as", "read(fd as"],
    );
    assert!(result.dependencies.bytemuck.get() && !result.dependencies.socket2);
    let direct = code
        .replace("let mut fd: i64 = 0;", "")
        .replace(
            "fd = open(path.as_ptr(), 0) as i64",
            "let fd = open(path.as_ptr(), 0)",
        )
        .replace("fd as i32", "fd")
        .replace("as *mut _, count", "as *mut _, buf.len()");
    run_test(
        &direct,
        &["::nix::unistd::read", "drop(fd)"],
        &["fd.take()"],
    );
    for skip in [
        code.replace("path.as_ptr(), 0", "path.as_ptr(), 64"),
        code.replace("let n = read", "let alias = fd; let n = read"),
        code.replace("fd < 0", "(fd as i8) < 0"),
        code.replace("close(fd as", "close(fd as i32); close(fd as"),
    ] {
        let result = run_test(
            &skip,
            &["open(path.as_ptr()", "read(fd as", "close(fd as"],
            &["::nix::fcntl::open"],
        );
        assert!(!result.dependencies.bytemuck.get() && !result.dependencies.socket2);
    }
}

#[test]
fn raw_paths_and_interior_static_reads_keep_the_file_owned() {
    let code = r#"
extern "C" {
    fn open(path: *const i8, flags: i32, ...) -> i32;
    fn read(fd: i32, buf: *mut core::ffi::c_void, n: usize) -> i64;
    fn close(fd: i32) -> i32;
}
static mut DATA: *mut u8 = core::ptr::null_mut();
unsafe fn load(paths: &[*const i8], start: isize, count: usize) -> i64 {
    let fd = open(paths[0], 0);
    if fd < 0 { return -1; }
    let n = read(fd, DATA.offset(start) as *mut _, count);
    close(fd);
    n
}
"#;
    for input in [
        code.to_owned(),
        code.replace("DATA.offset(start)", "&mut *DATA.offset(start) as *mut u8"),
    ] {
        run_test(
            &input,
            &[
                "::nix::fcntl::open",
                "CStr::from_ptr",
                "read(::std::os::fd::AsRawFd::as_raw_fd",
                "drop(fd)",
            ],
            &["from_raw_parts_mut", "bytes_of_mut", "close(fd)"],
        );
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
    assert_eq!(result.dependencies.rustix_features, ["termios"]);
}

#[test]
fn fstat_reuses_a_local_for_direct_metadata_outputs() {
    let code = r#"
#[derive(Default)]
struct Info { st_dev: u64, st_blksize: u64, st_size: u64, other: u64 }
extern "C" {
    fn fstat(fd: i32, info: *mut Info) -> i32;
    fn lstat(path: *const i8, info: *mut Info) -> i32;
    fn stat(path: *const i8, data: *mut u64) -> i32;
}
fn block(info: &Info) -> u64 { info.st_blksize }
unsafe fn inspect(path: *const i8) -> u64 {
    let mut info = Info::default();
    fstat(1, &raw mut (info));
    let size = block(Some(&info).unwrap());
    fstat(0, &mut info as *mut Info);
    size + info.st_dev
}
"#;
    let result = run_test(code, &[], &["fstat(1,", "fstat(0,", "info.st_size ="]);
    for pattern in [
        "::nix::sys::stat::fstat(",
        "info.st_dev =",
        "info.st_blksize =",
    ] {
        assert_eq!(result.code.matches(pattern).count(), 2, "{}", result.code);
    }
    run_test(
        &code.replace("fstat(0,", "lstat(path,"),
        &["info.st_dev =", "info.st_blksize =", "lstat(path,"],
        &["fstat(1,"],
    );
    for input in [
        code.replace("info.st_blksize", "info.other"),
        code.replace("let size", "let _alias = &mut info; let size"),
        code.replace("fn fstat", "#[link_name = \"other\"] fn fstat"),
        code.replace(
            "let size",
            "stat(path, &raw mut info as *mut u64); let size",
        ),
        code.replace(
            "let size",
            "fn stat(_: i32, _: &mut Info) {} stat(0, &mut info); let size",
        ),
        code.replace(
            "let size",
            "lstat(&raw mut info as *const i8, &mut Info::default()); let size",
        ),
    ] {
        run_test(
            &input,
            &["fstat(1,", "fstat(0,"],
            &["::nix::sys::stat::fstat("],
        );
    }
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
    for input in [
        code.replace("files.input.st_ino", "files.input.other"),
        code.replace("let dev", "let _alias = &raw mut stat; let dev"),
    ] {
        run_test(&input, &["fstat(fd.as_raw_fd()"], &["stat.st_dev ="]);
    }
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
            "lstat(path.as_ptr()",
        ],
        &["::std::fs::metadata(", ".st_mode =", "fstat(0,"],
    );
    assert!(result.dependencies.nix_fs);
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
    assert!(result.dependencies.nix_fs);
    run_test(
        &code.replace("fs.f_type", "fs.f_type + fs.f_bsize"),
        &["fstatfs(0,"],
        &["filesystem_type()"],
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
    assert!(result.dependencies.nix_fs);
    assert_eq!(result.dependencies.rustix_features, ["fs"]);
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
    assert!(result.dependencies.nix);
    assert_eq!(result.dependencies.rustix_features, ["fs"]);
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
        assert!(!result.dependencies.nix && result.dependencies.rustix_features.is_empty());
    }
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
    assert!(result.dependencies.rustix_features.is_empty());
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
    let wrapped = code
        .replace(
            "extern \"C\"",
            "#[repr(C)] union Addr { p: *mut c_void } extern \"C\"",
        )
        .replace("addr: *const c_void", "addr: Addr")
        .replace("addr: *mut c_void", "addr: Addr")
        .replace(
            "&raw const addr as *const _",
            "Addr { p: &raw mut addr as *mut _ }",
        )
        .replace(
            "getsockname(server, &raw mut addr as *mut _",
            "getsockname(server, Addr { p: &raw mut addr as *mut _ }",
        )
        .replace(
            "accept(s, std::ptr::null_mut()",
            "accept(s, Addr { p: std::ptr::null_mut() }",
        );
    run_test(
        &wrapped,
        &["SocketAddrV4::new", ".local_addr()", ".accept_raw()"],
        &["bind(server", "accept(s,", "getsockname(server"],
    );
    run_test(
        &wrapped.replace("union Addr", "struct Addr"),
        &["bind(server", "accept(s,", "getsockname(server"],
        &["SocketAddrV4::new", ".accept_raw()"],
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
    assert!(res.dependencies.dns_lookup.get() && res.dependencies.socket2);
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
fn returned_connection_lives_in_a_global_and_is_lent_to_direct_helpers() {
    let mut code = ADDRESS_LIST
        .replace("bind(", "connect(")
        .replace("let status =", "let mut status =")
        .replace("return status;", "std::process::abort();")
        .replace("let mut item =", "let mut fd = -1; let mut item =")
        .replace("let fd = socket", "fd = socket")
        .replace("if connect(", "status = connect(")
        .replace("ai_addrlen) == 0", "ai_addrlen); if status == 0")
        .replace("close(fd);", "release(fd);")
        .replace("item.is_null() as i32", "return fd;");
    code.push_str(
        r#"
extern "C" { fn recv(fd: i32, buf: *mut u8, len: usize, flags: i32) -> isize; }
static mut ACTIVE: i32 = -1;
unsafe fn release(fd: i32) { close(fd); }
unsafe fn read(fd: i32) -> isize {
    let mut byte = 0;
    recv(fd, &raw mut byte, 1, 0)
}
unsafe fn poll(fd: i32) -> isize { read(fd) }
unsafe fn stop() { if ACTIVE != -1 { release(ACTIVE); } }
pub unsafe fn start(hints: addrinfo, service: &[i8]) -> isize {
    ACTIVE = open_socket(hints, service);
    if (ACTIVE == -1) { return -1; }
    poll(ACTIVE)
}
"#,
    );
    run_test(
        &code,
        &[
            "RefCell<Option<::std::net::TcpStream>>",
            ".connect(&::socket2::SockAddr::from(",
            "drop(fd.take())",
            "ACTIVE.try_with(",
            "try_borrow_mut()",
            "ACTIVE.with_borrow(",
            "poll(fd: &::std::net::TcpStream)",
            "Read::read(",
        ],
        &["release(ACTIVE)", "recv(fd, &raw", "static mut ACTIVE"],
    );
    for other in [
        code.replace("poll(ACTIVE)", "ACTIVE = 4; poll(ACTIVE)"),
        code.replace("poll(ACTIVE)", "let _copy = ACTIVE; poll(ACTIVE)"),
        code.replace("close(fd);", "close(fd); close(fd);"),
        format!("{code} unsafe fn other() {{ poll(1); }}"),
    ] {
        run_test(
            &other,
            &["static mut ACTIVE", "poll(fd: i32)"],
            &["TcpStream", "Socket::new_raw"],
        );
    }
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
    assert!(res.dependencies.dns_lookup.get() && res.dependencies.socket2);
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
        assert!(!res.dependencies.dns_lookup.get() && !res.dependencies.socket2);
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
    assert!(result.dependencies.socket2 && result.dependencies.bytemuck.get());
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
        assert!(!fallback.dependencies.socket2 && !fallback.dependencies.bytemuck.get());
    }
}

#[test]
fn files_and_standard_input_flow_through_aliases_and_nonleading_parameters() {
    let code = r#"
extern "C" {
    fn open(path:*const i8,flags:i32,...) -> i32;
    fn read(fd:i32,buf:*mut u8,len:usize) -> isize;
    fn close(fd:i32) -> i32;
}
unsafe fn raw(bytes:&mut [u8], fd:i32) -> isize {
    read(fd,bytes.as_mut_ptr(),bytes.len())
}
unsafe fn next(fd:i32, bytes:&mut [u8]) -> isize {
    let alias=fd;
    raw(bytes,alias)
}
unsafe fn get(path:&[i8], standard:bool, buf:&mut [u8]) -> isize {
    let mut fd= -1;
    if standard {fd=0;} else {
        fd=open(path.as_ptr(),0o4000);
        if fd<0 {return -1;}
    }
    let size=next(fd,buf);
    if !standard && close(fd)!=0 {return -1;}
    size
}
"#;
    let res = run_test(
        code,
        &[
            "::std::io::Stdin",
            "Some(Err(::std::io::stdin()))",
            "::std::os::fd::BorrowedFd",
            "::nix::unistd::read",
            "::nix::unistd::close",
            "OFlag::from_bits_retain",
        ],
        &["from_raw_fd", "read(fd, bytes.as_mut_ptr()", "close(fd)"],
    );
    assert!(res.dependencies.nix_fs);
    // Unknown callers leave the whole connected set of bindings unchanged.
    run_test(
        &format!("{code}\nunsafe fn other(n:i32){{ next(n,&mut []); }}"),
        &["read(fd,", "close(fd)"],
        &["BorrowedFd", "::nix::"],
    );
}

#[test]
fn pipe_ends_are_owned_and_redirected_independently() {
    let code = r#"
extern "C" {
    fn pipe(fds:*mut i32)->i32;
    fn dup2(fd:i32,to:i32)->i32;
    fn read(fd:i32,p:*mut u8,n:usize)->isize;
    fn close(fd:i32)->i32;
}
unsafe fn launch(child:bool, data:&mut [u8])->i32 {
    let mut ends=[0i32;2];
    if pipe(ends.as_mut_ptr())<0 { return -1; }
    if child {
        if dup2(ends[1],1)<0 { return -1; }
        close(ends[0])
    } else {
        close(ends[1]);
        if read(ends[0],data.as_mut_ptr(),data.len())<0 {return -1;}
        close(ends[0])
    }
}
"#;
    let res = run_test(
        code,
        &[
            "::std::os::fd::OwnedFd",
            "::nix::unistd::pipe()",
            "::nix::unistd::dup2_stdout",
            "::nix::unistd::read",
            "::nix::unistd::close",
        ],
        &["from_raw_fd", "dup2(ends", "close(ends"],
    );
    assert!(res.dependencies.nix_fs);
    for bad in [
        code.replace("ends[1],1", "ends[1],9"),
        code.replace("close(ends[0])", "ends[0]"),
    ] {
        run_test(
            &bad,
            &["pipe(ends.as_mut_ptr())", "dup2(ends"],
            &["::nix::"],
        );
    }
}

#[test]
fn pipe_file_actions_borrow_both_local_and_forwarded_descriptors() {
    let code = r#"
const OUTPUT: i32 = 1;
extern "C" {
    fn pipe2(fds: *mut i32, flags: i32) -> i32;
    fn posix_spawn_file_actions_adddup2(actions: *mut (), fd: i32, target: i32) -> i32;
    fn posix_spawn_file_actions_addclose(actions: *mut (), fd: i32) -> i32;
    fn close(fd: i32) -> i32;
}
unsafe fn redirect(actions: *mut (), src: i32) {
    posix_spawn_file_actions_adddup2(actions, src, OUTPUT);
    if OUTPUT == src { return; }
    posix_spawn_file_actions_addclose(actions, src);
}
unsafe fn launch(actions: *mut (), flags: i32) {
    let mut ends = [0; 2];
    if pipe2(ends.as_mut_ptr(), flags) < 0 { return; }
    redirect(actions, ends[1]);
    if ends[0] != OUTPUT { posix_spawn_file_actions_addclose(actions, ends[0]); }
    close(ends[0]);
    close(ends[1]);
}
"#;
    let res = run_test(
        code,
        &[
            "unistd::pipe2",
            "OFlag::from_bits_retain(flags)",
            "BorrowedFd",
            "OUTPUT == ::std::os::fd::AsRawFd::as_raw_fd",
            "!= OUTPUT",
            "ends[1].take()",
        ],
        &["close(ends", "from_raw_fd", "ends[0] != OUTPUT"],
    );
    assert!(res.dependencies.nix_fs);
    run_test(
        &code.replace("ends[0] != OUTPUT", "ends[0] != flags"),
        &["pipe2(ends.as_mut_ptr()", "ends[0] != flags"],
        &["OwnedFd", "BorrowedFd", "::nix::"],
    );
}

#[test]
fn only_non_escaping_records_can_own_descriptor_fields() {
    let code = r#"
#[repr(C)]
#[derive(Copy,Clone)]
struct State { fd:i32, n:usize }
extern "C" {
    fn open(path:*const i8,flags:i32,...)->i32;
    fn close(fd:i32)->i32;
    fn write(fd:i32,buf:*const u8,len:usize)->isize;
}
unsafe fn send(bytes:&[u8],fd:i32)->isize {
    write(fd,bytes.as_ptr(),bytes.len())
}
unsafe fn run(path:&[i8],bytes:&[u8])->i32 {
    let mut state=State{fd:-1,n:0};
    state.fd=open(path.as_ptr(),1);
    if state.fd<0{return -1;}
    state.n=send(bytes,state.fd) as usize;
    close(state.fd)
}
"#;
    run_test(
        code,
        &[
            "fd: Option<::std::fs::File>",
            "state.fd.take()",
            "::nix::unistd::write",
            "::nix::unistd::close",
        ],
        &["Copy for State", "Clone for State", "from_raw_fd"],
    );
    run_test(
        &code.replace("state.n=send", "let _copy=state; state.n=send"),
        &["Copy for State", "close(state.fd)"],
        &["BorrowedFd", "::nix::"],
    );
}

#[test]
fn explicit_close_of_standard_descriptors_preserves_the_status() {
    run_test(
        r#"
extern "C" {fn close(fd:i32)->i32;}
unsafe fn end(fd:i32)->i32 {close(0)+close(fd)}
"#,
        &["::nix::unistd::close(0i32)", "close(fd)"],
        &["from_raw_fd"],
    );
}

#[test]
fn aliased_descriptors_do_not_borrow_across_close() {
    let code = r#"
extern "C" {
    fn open(path:*const i8,flags:i32,...) -> i32;
    fn close(fd:i32) -> i32;
    fn isatty(fd:i32) -> i32;
}
unsafe fn probe(path:&[i8])->i32 {
    let fd=open(path.as_ptr(),0);
    let alias=fd;
    let value=isatty(alias);
    close(fd);
    value
}
"#;
    run_test(
        code,
        &["BorrowedFd", "::nix::unistd::isatty"],
        &["close(fd)"],
    );
    run_test(
        &code.replace(
            "let value=isatty(alias);\n    close(fd);",
            "close(fd); let value=isatty(alias);",
        ),
        &["close(fd)", "isatty(alias)"],
        &["BorrowedFd", "::nix::"],
    );
}

#[test]
fn conditional_file_cleanup_after_read_into_a_global_buffer() {
    let src = r#"
extern "C" {
    fn open(path: *const i8, flags: i32, ...) -> i32;
    fn read(fd: i32, dst: *mut core::ffi::c_void, len: usize) -> isize;
    fn close(fd: i32) -> i32;
}
static mut DATA: *mut i8 = core::ptr::null_mut();
unsafe fn load(path: &[i8], len: usize) -> isize {
    let mut fd = open(path.as_ptr(), 0) as i64;
    if fd < 0 { return -1; }
    let mut result = 0;
    if !DATA.is_null() {
        result = read(fd as i32, DATA as *mut core::ffi::c_void, len);
        close(fd as i32);
        fd = -1;
    }
    if fd >= 0 { close(fd as i32); }
    result
}
"#;
    let res = run_test(
        src,
        &["read(::std::os::fd::AsRawFd::as_raw_fd", "fd.is_some()"],
        &["close(fd as", "read(fd as", "from_raw_parts_mut"],
    );
    assert_eq!(res.code.matches("drop(fd.take())").count(), 2);
    run_test(
        &src.replace("fd = -1;", ""),
        &["close(fd as"],
        &["::nix::unistd::read"],
    );
}

#[test]
fn direct_writes_keep_the_checked_close_status_and_invalid_descriptor_result() {
    let result = run_test(
        r#"
extern "C" {fn open(p:*const i8,flags:i32,...)->i32;fn close(fd:i32)->i32;fn write(fd:i32,data:*const u8,n:usize)->isize;}
unsafe fn send(path:&[i8],data:&[u8])->isize{
    let fd=open(path.as_ptr(),1);
    let n=write(fd,data.as_ptr(),data.len());
    let status=close(fd);
    if status!=0 {-1} else {n}
}
"#,
        &[
            "::nix::unistd::write",
            "Errno::EBADF",
            "::nix::unistd::close",
        ],
        &["write_all", "close(fd)"],
    );
    assert!(result.dependencies.nix_fs);
}

#[test]
fn saved_terminal_modes_are_copied_before_editing() {
    let code = r#"
#[derive(Clone, Copy)]
struct Modes { c_iflag: u32, c_lflag: u32 }
struct State { fd: i32, saved: Modes }
static mut SCREEN: State = State { fd: -1, saved: Modes { c_iflag: 0, c_lflag: 0 } };
extern "C" {
    fn open(path: *const i8, flags: i32) -> i32;
    fn tcgetattr(fd: i32, out: *mut Modes) -> i32;
    fn tcsetattr(fd: i32, action: i32, src: *const Modes) -> i32;
}
unsafe fn change(path: &[i8]) -> i32 {
    let mut copy = Modes { c_iflag: 0, c_lflag: 0 };
    SCREEN.fd = open(path.as_ptr(), 0);
    if SCREEN.fd == -1 || tcgetattr(SCREEN.fd, &raw mut SCREEN.saved) < 0 { return -1; }
    copy = SCREEN.saved;
    copy.c_iflag |= 4;
    copy.c_lflag &= !3u32;
    tcsetattr(SCREEN.fd, 1, &copy)
}
unsafe fn restore() -> i32 { tcsetattr(SCREEN.fd, 0, &raw const SCREEN.saved) }
"#;
    let result = run_test(
        code,
        &[
            "Option<::rustix::termios::Termios>",
            "Clone::clone(&SCREEN.saved)",
            "InputModes::from_bits_retain",
            "LocalModes::from_bits_retain",
            "OptionalActions::Drain",
            "OptionalActions::Now",
            "Errno::set_raw",
        ],
        &["AsRawFd::as_raw_fd", "tcsetattr(SCREEN.fd"],
    );
    assert_eq!(result.dependencies.rustix_features, ["termios"]);
    for unsupported in [
        code.replace("copy.c_iflag |= 4;", "let _ = copy.c_iflag;"),
        code.replace("SCREEN.fd, 1,", "SCREEN.fd, 8,"),
        code.replace(
            "copy = SCREEN.saved;",
            "let _ = &copy; copy = SCREEN.saved;",
        ),
    ] {
        run_test(
            &unsupported,
            &["AsRawFd::as_raw_fd"],
            &["::rustix::termios"],
        );
    }
}
