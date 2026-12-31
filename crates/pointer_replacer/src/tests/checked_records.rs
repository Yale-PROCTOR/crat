use super::{CHECKED_ALLOCATION_WRAPPERS, run_test};

const RECORD: &str = r#"
struct Entry { bytes: [u8; 16], len: usize }
impl Clone for Entry { fn clone(&self) -> Entry { *self } }
impl Copy for Entry {}
unsafe fn read_into(p: *mut u8) { *p = 42; }
unsafe fn run() -> Entry {
    let mut tmp = reserve::<Entry>(size_of::<Entry>());
    read_into((*tmp).bytes.as_mut_ptr());
    (*tmp).len = 1;
    let value = *tmp;
    free(tmp as *mut c_void);
    value
}
"#;

#[test]
fn checked_copy_record_keeps_failure_and_drops_the_owner() {
    run_test(
        &[CHECKED_ALLOCATION_WRAPPERS, RECORD].concat(),
        &[
            "tmp: Box<[crate::Entry]>",
            "let __crat_count = 1usize;",
            "try_reserve_exact",
            "crate::fail()",
            "drop(tmp)",
        ],
        &["reserve::<Entry>", "Box::from_raw", "(*tmp)"],
    );
}

#[test]
fn checked_record_requires_matching_width_and_local_lifetime() {
    let code = [CHECKED_ALLOCATION_WRAPPERS, RECORD].concat();
    for rejected in [
        code.replace("size_of::<Entry>()", "size_of::<[Entry; 2]>()"),
        code.replace("free(tmp as *mut c_void);", ""),
        code.replace(
            "let value = *tmp;",
            "unsafe extern \"C\" { fn keep(p: *mut Entry); } keep(tmp); let value = *tmp;",
        ),
    ] {
        run_test(&rejected, &["reserve::<Entry>"], &["try_reserve_exact"]);
    }
}
