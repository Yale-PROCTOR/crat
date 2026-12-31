use super::*;

const RESULT: &str = r#"
#[derive(Clone, Copy)]
struct Allocation { data: *mut i8, capacity: usize }
#[derive(Clone, Copy)]
struct Message { scratch: [i8; 2], owned: Allocation }
unsafe fn bytes(p: *mut Message) -> *mut i8 {
    if !(*p).owned.data.is_null() { (*p).owned.data }
    else { (*p).scratch.as_mut_ptr() }
}
unsafe fn emit(dst: *mut i8, cap: usize) -> usize {
    if cap > 2 { *dst = 65; *dst.add(1) = 0; }
    2
}
unsafe fn render(out: *mut Allocation, small: *mut i8, len: usize) -> *mut i8 {
    let mut view = if !(*out).data.is_null() { (*out).data } else { small };
    let cap = if !(*out).data.is_null() { (*out).capacity } else { len };
    let used = emit(view, cap);
    if used >= cap {
        free((*out).data as *mut c_void);
        (*out).capacity = used + 1;
        (*out).data = reserve::<i8>((*out).capacity);
        emit((*out).data, (*out).capacity);
        view = (*out).data;
    }
    return view;
}
unsafe fn make() -> Message {
    let mut item = Message {
        scratch: [0; 2],
        owned: Allocation { data: 0 as *mut i8, capacity: 0 },
    };
    render(&mut item.owned, item.scratch.as_mut_ptr(), 2);
    item
}
unsafe fn clear(p: *mut Message) {
    free((*p).owned.data as *mut c_void);
    (*p).owned = Allocation { data: 0 as *mut i8, capacity: 0 };
}
unsafe fn show(mut item: Message) {
    puts(bytes(&mut item));
    clear(&mut item);
}
unsafe fn example() {
    let msg = make();
    show(msg);
}
"#;

#[test]
fn a_record_owns_its_returned_buffer_after_a_discarded_render() {
    let code = [
        "#![feature(derive_clone_copy)]\n",
        CHECKED_ALLOCATION_WRAPPERS,
        RESULT,
    ]
    .concat();
    run_test(
        &code,
        &[
            "data: Option<Box<[i8]>>",
            "match out.data.as_deref_mut()",
            "msg = make()",
        ],
        &[
            "from_raw_parts",
            " = reserve::<i8>(",
            "free(p.owned.data",
            "Copy for Message",
        ],
    );
}

#[test]
fn an_owner_escaping_the_move_discipline_keeps_its_c_representation() {
    let code = [
        "#![feature(derive_clone_copy)]\n",
        CHECKED_ALLOCATION_WRAPPERS,
        RESULT,
    ]
    .concat();
    for other in [
        code.replace("show(msg);", "show(msg); show(msg);"),
        code.replace("show(msg);", "for _ in 0..2 { show(msg); }"),
        code.replace("show(msg);", "let copy = [msg; 2]; show(copy[0]);"),
        code.replace("show(msg);", "let copy = msg.clone(); show(copy);"),
        code.replace("show(msg);", "let copied = msg.owned; show(msg);"),
    ] {
        run_test(
            &other,
            &["data: *mut i8"],
            &["match out.data.as_deref_mut()"],
        );
    }
}

#[test]
fn a_checked_transfer_cannot_exempt_another_copy() {
    for extra in [
        "unsafe fn inspect(p: *mut Entry) -> usize { let row = *p; row.size }",
        "unsafe fn inspect(p: *mut Pool) -> usize { let row = (*p).first; row.size }",
        "unsafe fn inspect(p: *mut Pool) -> usize { let owner = *p; owner.count }",
        "fn repeat(empty: Entry) -> usize { let rows = [empty; 2]; rows[0].size }",
        "extern crate alloc;
        fn repeat(empty: Entry) -> usize { let rows = vec![empty; 2]; rows[0].size }",
        "fn repeat(empty: Pool) -> usize { let pools = [empty; 2]; pools[0].count }",
        "#[derive(Clone, Copy)] struct Holder { pool: Pool }
        unsafe fn inspect(p: *mut Holder) -> usize { let owner = *p; owner.pool.count }",
        "#[derive(Clone, Copy)] struct Holder { row: Entry }
        unsafe fn inspect(p: *mut Holder) -> usize { let owner = *p; owner.row.size }",
    ] {
        run_test(
            &format!("{}\n{extra}", checked_entry_growth()),
            &["data: *mut i8"],
            &["match row.data.as_deref_mut()", "mem::replace"],
        );
    }
}
