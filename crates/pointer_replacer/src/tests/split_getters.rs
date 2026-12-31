use super::*;

const LENDER: &str = r#"
#[derive(Clone, Copy)]
struct Entry { data: *mut i8, size: usize }
#[derive(Clone, Copy)]
struct Table { first: Entry, extra: *mut Entry, count: usize, small: [i8; 30] }
unsafe fn enlarge<T>(mut p: *mut T, capacity: *mut usize, stride: usize) -> *mut T {
    let mut n = *capacity;
    if p.is_null() { n = 4; } else { n = n.checked_add(2).unwrap(); }
    p = resize::<T>(p,n,stride);
    *capacity=n;
    return p;
}
unsafe fn choose(t: *mut Table, index: isize) -> *mut Entry {
    if index < 0 { fail(); }
    if index == 0 { return &mut (*t).first; }
    if (*t).count < index as usize {
        (*t).extra = enlarge::<Entry>((*t).extra, &mut (*t).count, core::mem::size_of::<Entry>());
    }
    return &mut *(*t).extra.offset(index-1) as *mut Entry;
}
unsafe fn render(output: *mut i8, size: usize) -> usize {
    if size != 0 { *output.add(size - 1) = 0; }
    size + 1
}
unsafe fn put(table: *mut Table, i: isize) -> *mut i8 {
    let row: *mut Entry = choose(table, i);
    let mut view = (*row).data;
    let mut size = (*row).size;
    if i == 0 && view.is_null() {
        view = (*table).small.as_mut_ptr();
        size = 30;
    }
    let n = render(view, size);
    if n >= size {
        free((*row).data as *mut c_void);
        (*row).size = n + 1;
        (*row).data = reserve::<i8>((*row).size);
        view = (*row).data;
        render(view, (*row).size);
    }
    return view;
}
unsafe fn show(table: *mut Table) { puts(put(table, 0)); }
unsafe fn release(table: *mut Table, i: isize) {
    free((*table).first.data as *mut c_void);
    free((*(*table).extra.offset(i)).data as *mut c_void);
    free((*table).extra as *mut c_void);
}
unsafe fn new() -> Table {
    Table { first: Entry { data: 0 as *mut i8, size: 0 }, extra: 0 as *mut Entry, count: 0, small: [0; 30] }
}
"#;

#[test]
fn lending_a_sibling_after_a_checked_entry_selection() {
    let code = [CHECKED_ALLOCATION_WRAPPERS, LENDER].concat();
    run_test(
        &code,
        &[
            "data: Option<Box<[i8]>>",
            "row, __crat_scratch_0",
            "enlarge_boxed",
            "&mut *__crat_scratch_0",
        ],
        &[" = reserve::<i8>(", "from_raw_parts", "table.small"],
    );
}

#[test]
fn public_reused_or_reborrowed_getters_keep_their_signature() {
    for input in [
        LENDER.replace("unsafe fn choose", "pub unsafe fn choose"),
        format!("{LENDER}\nunsafe fn other(t: *mut Table) {{ let _ = choose(t, 0); }}"),
        LENDER.replace("size = 30;", "size = (*table).count;"),
    ] {
        let code = [CHECKED_ALLOCATION_WRAPPERS, &input].concat();
        run_test(&code, &["choose("], &["__crat_scratch_"]);
    }
}

#[test]
fn the_tail_projection_preserves_effectful_arguments_and_local_names() {
    let code = [CHECKED_ALLOCATION_WRAPPERS, LENDER]
        .concat()
        .replace(
            "return &mut *(*t).extra.offset(index-1) as *mut Entry;",
            "&mut *(*t).extra.offset(index-1) as *mut Entry",
        )
        .replace("let row:", "let __crat_scratch_0 = i; let row:")
        .replace("choose(table, i)", "choose(table, observe(i))");
    let code = format!("{code}\nunsafe extern \"C\" {{ fn observe(i: isize) -> isize; }}");
    let (output, _) = rewrite_with_config(&code, &Config::default());
    ::utils::compilation::run_compiler_on_str(&output, ::utils::type_check).expect(&output);
    assert_eq!(output.matches("observe(i)").count(), 1, "{output}");
    assert_eq!(output.matches("&mut t.small").count(), 2, "{output}");
    assert!(output.contains("row, __crat_scratch_1"), "{output}");
}
