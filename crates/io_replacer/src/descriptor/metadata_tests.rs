use super::tests::run_test;

#[test]
fn metadata_follows_optional_static_inputs_through_readers() {
    let code = r#"
pub struct Info { st_dev: u64, st_size: i64, st_mode: u32, other: u64 }
mod cache {
    pub(crate) static mut RECORD: super::Info = super::Info {
        st_dev: 0, st_size: 0, st_mode: 0, other: 0
    };
}
extern "C" { fn fstat(fd: i32, info: *mut Info) -> i32; }
fn regular(s: &Info) -> bool { s.st_mode == 0 }
fn size(s: Option<&Info>) -> i64 {
    if regular(s.unwrap()) { (*s.unwrap()).st_size } else { 0 }
}
unsafe fn read() -> i64 {
    if fstat(0, &raw mut cache::RECORD) != 0 { return -1; }
    size(Some(&cache::RECORD))
}
"#;
    run_test(
        code,
        &["cache::RECORD.st_size =", "cache::RECORD.st_mode ="],
        &["fstat(0,", ".st_dev ="],
    );
    for input in [
        code.replace("s.st_mode", "s.other"),
        code.replace("pub(crate) static", "pub static"),
        code.replace(
            "size(Some(&cache",
            "let p = &cache::RECORD; size(Some(&cache",
        ),
        code.replace("s.st_mode == 0", "let ptr = s as *const Info; true"),
    ] {
        run_test(&input, &["fstat(0,"], &["::nix::sys::stat::fstat("]);
    }
}

#[test]
fn metadata_readers_can_forward_a_shared_record() {
    let code = r#"
#[derive(Default)]
struct Info { st_mode: u32, st_size: i64, st_ino: u64 }
extern "C" { fn fstat(fd: i32, info: *mut Info) -> i32; }
fn id(s: &Info) -> u64 { s.st_ino }
fn record(s: &Info) -> (u32, u64) { (s.st_mode, id(s)) }
unsafe fn inspect() -> (u32, u64) {
    let mut info = Info::default();
    fstat(1, &mut info);
    record(Some(&info).unwrap())
}
"#;
    run_test(
        code,
        &["info.st_ino =", "info.st_mode ="],
        &["info.st_size =", "fstat(1,"],
    );
}
