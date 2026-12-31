use super::{CHECKED_ALLOCATION_WRAPPERS, run_test};

const WALK: &str = r#"
struct Bytes { data: *mut i8, len: isize }
struct Row { bytes: Bytes, index: isize }
unsafe fn fill(b: *mut Bytes) {
    (*b).data = resize::<i8>((*b).data, 8, 1);
    *(*b).data.add(0) = 1;
    (*b).len = 1;
}
unsafe fn scan(row: *mut Row) {
    let b: *mut Bytes = &mut (*row).bytes;
    fill(b);
    let mut cursor: *mut i8 = (*b).data;
    let end: *const i8 = cursor.offset((*b).len);
    while end.offset_from(cursor) > 0 && *cursor > 0 {
        cursor = cursor.offset(1);
    }
    (*row).index = cursor.offset_from((*b).data);
}
unsafe fn run() -> isize {
    let mut row = Row { bytes: Bytes { data: 0 as *mut i8, len: 0 }, index: 0 };
    scan(&mut row);
    free(row.bytes.data as *mut c_void);
    row.index
}
"#;

#[test]
fn measured_shared_cursor_uses_a_disjoint_nested_field() {
    run_test(
        &[CHECKED_ALLOCATION_WRAPPERS, WALK].concat(),
        &[
            "b: &mut crate::Bytes",
            "data: Option<Box<[i8]>>",
            "wrapping_sub(",
        ],
        &[".offset_from(", "from_raw_parts"],
    );
}

#[test]
fn shared_scan_rejects_alias_escapes_and_intervening_owner_writes() {
    let source = [CHECKED_ALLOCATION_WRAPPERS, WALK].concat();
    for insertion in [
        "fill(b);",
        "*(*b).data = 7;",
        r#"unsafe extern "C" { fn save(p: *const i8); } save(cursor);"#,
    ] {
        let modified = source.replace("while end", &format!("{insertion} while end"));
        run_test(&modified, &["data: *mut i8"], &[]);
    }
}

#[test]
fn simultaneous_field_borrows_require_disjoint_projections() {
    let source = r#"
struct Cell { value: i32 }
struct Pair { a: Cell, b: Cell }
unsafe fn update(p: *mut Pair) {
    let a: *mut Cell = &mut (*p).a;
    (*p).b.value += 1;
    (*a).value += 1;
}
"#;
    run_test(source, &["a: &mut crate::Cell"], &[]);
    run_test(
        &source.replace("(*p).b", "(*p).a"),
        &["a: *mut crate::Cell"],
        &[],
    );
}
