use super::{CHECKED_ALLOCATION_WRAPPERS, run_test};

fn paired_fields(selection: &str) -> String {
    [
        "#![feature(derive_clone_copy)]\n",
        CHECKED_ALLOCATION_WRAPPERS,
        r#"
#[derive(Clone, Copy)]
struct Entry { data: *mut i8, size: usize }
#[derive(Clone, Copy)]
struct Pool { first: *mut i8, size: usize, rows: *mut Entry, small: [i8; 8], count: usize }
unsafe fn enlarge<T>(mut p: *mut T, capacity: *mut usize, stride: usize) -> *mut T {
    let mut n = *capacity;
    if p.is_null() { n = 4; } else { n = n.checked_add(2).unwrap(); }
    p = resize::<T>(p, n, stride);
    *capacity = n;
    return p;
}
unsafe fn render(p: *mut i8, n: usize) -> usize {
    if n > 4 { *p = 65; *p.add(1) = 0; }
    4
}
unsafe fn put(pool: *mut Pool, i: usize) -> *mut i8 {
    if i >= (*pool).count {
        (*pool).rows = enlarge::<Entry>((*pool).rows, &mut (*pool).count,
            core::mem::size_of::<Entry>());
        *(*pool).rows.add(i-1) = Entry { data: 0 as *mut i8, size: 0 };
    }
"#,
        selection,
        r#"
    let used = render(view, n);
    if n <= used {
        n = used + 1;
        *capacity = n;
        free(*owner as *mut c_void);
        *owner = reserve::<i8>(n);
        view = *owner;
        render(view, n);
    }
    return view;
}
unsafe fn show() {
    let mut pool = Pool {
        first: 0 as *mut i8, size: 0, rows: 0 as *mut Entry, small: [0; 8], count: 1,
    };
    puts(put(&mut pool, 0));
    puts(put(&mut pool, 1));
    free(pool.first as *mut c_void);
    free((*pool.rows.add(0)).data as *mut c_void);
    free(pool.rows as *mut c_void);
}
"#,
    ]
    .concat()
}

const SELECTION: &str = r#"
    let owner: *mut *mut i8 = if i != 0 {
        &mut (*(*pool).rows.add(i - 1)).data
    } else { &mut (*pool).first };
    let capacity: *mut usize = if i != 0 {
        &mut (*(*pool).rows.add(i - 1)).size
    } else { &mut (*pool).size };
    let fixed = i == 0 && (*owner).is_null();
    let mut n = if fixed as i32 != 0 { 8 } else { *capacity };
    let mut view = if fixed as i32 != 0 { (*pool).small.as_mut_ptr() } else { *owner };
"#;

#[test]
fn repeated_index_selects_one_mutable_row() {
    run_test(
        &paired_fields(SELECTION),
        &[
            "let (owner, capacity)",
            "first: Option<Box<[i8]>>",
            "data: Option<Box<[i8]>>",
            "drop(owner.take())",
            "match owner.as_deref_mut()",
        ],
        &["from_raw_parts", " = reserve::<i8>("],
    );
}

#[test]
fn switched_fields_borrow_the_same_row() {
    let code = paired_fields(
        r#"
    let mut capacity: *mut usize = &mut (*pool).size;
    let mut owner: *mut *mut i8 = &mut (*pool).first;
    if i != 0 {
        capacity = &mut (*(*pool).rows.add(i - 1)).size;
        owner = &mut (*(*pool).rows.add(i - 1)).data;
    }
    let mut n = *capacity;
    let mut view = *owner;
    if i == 0 && view.is_null() {
        view = (*pool).small.as_mut_ptr();
        n = 8;
    }
"#,
    );
    run_test(
        &code,
        &["(owner, capacity) =", "match owner.as_deref_mut()"],
        &["from_raw_parts", " = reserve::<i8>("],
    );
}

#[test]
fn unrelated_entries_or_escaped_owner_prevent_combining_fields() {
    for code in [
        paired_fields(&SELECTION.replace("i - 1)).size", "i)).size")),
        paired_fields(&SELECTION.replace("let fixed", "let alias = owner; let fixed")),
        paired_fields(
            &SELECTION
                .replace("let fixed", "let mut fixed")
                .replace("let mut n", "fixed = !fixed; let mut n"),
        ),
        paired_fields(&SELECTION.replace("let capacity", "(*pool).size = 1; let capacity")),
        paired_fields(&SELECTION.replace("{ *owner }", "{ (*pool).count += 1; *owner }")),
    ] {
        run_test(
            &code,
            &[],
            &["let (owner, capacity)", "match owner.as_deref_mut()"],
        );
    }
}

#[test]
fn fresh_initializers_move_inside_the_loop_that_declares_them() {
    let code = paired_fields(SELECTION)
        .replace(
            "let mut pool = Pool {",
            "loop { let mut pool = { let init = Pool {",
        )
        .replace("count: 1,\n    };", "count: 1,\n    }; init };")
        .replace(
            "free(pool.rows as *mut c_void);",
            "free(pool.rows as *mut c_void); break; }",
        );
    run_test(
        &code,
        &["let (owner, capacity)", "drop(owner.take())"],
        &["from_raw_parts"],
    );
}
