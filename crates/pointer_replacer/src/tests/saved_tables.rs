use super::{Config, checked_entry_growth, rewrite_epoch_split_with_config, run_test};

fn saved_row() -> String {
    let mut code = checked_entry_growth();
    let start = code.find("if i >= (*pool).count").unwrap();
    let end = code.find("let mut n = (*row).size").unwrap();
    code.replace_range(
        start..end,
        r#"let mut row: *mut Entry = if !(*pool).rows.is_null() {
        (*pool).rows
    } else { &mut (*pool).first };
    if i >= (*pool).count {
        let new = (*pool).rows.is_null();
        row = enlarge::<Entry>((*pool).rows, &mut (*pool).count,
            core::mem::size_of::<Entry>());
        (*pool).rows = row;
        if new { *row = (*pool).first; }
    }
    "#,
    );
    code.replace(
        "(*row).data = reserve::<i8>((*row).size);\n        result = (*row).data;",
        "result = reserve::<i8>((*row).size);\n        (*row).data = result;",
    )
    .replace("(*row)", "(*row.add(i))")
}

fn normalize(src: &str) -> String {
    let (code, _) = rewrite_epoch_split_with_config(
        src,
        &Config {
            skip_reused_locals: true,
            skip_in_place: true,
            ..Config::default()
        },
    );
    ::utils::compilation::run_compiler_on_str(&code, ::utils::type_check).expect(&code);
    code
}

#[test]
fn first_growth_moves_the_inline_row_before_borrowing_the_current_element() {
    let src = saved_row();
    let field_first = src
        .replace("row = enlarge", "(*pool).rows = enlarge")
        .replace("(*pool).rows = row;", "row = (*pool).rows;")
        .replace(
            "let new = (*pool).rows.is_null();",
            "let new = row == &mut (*pool).first as *mut Entry;",
        );
    for input in [src, field_first] {
        let fixed = normalize(&input);
        assert!(!fixed.contains("row.add(i)"), "{fixed}");
        run_test(
            &fixed,
            &[
                "row: &mut",
                "data: Option<Box<[i8]>>",
                "mem::replace",
                "match row.data.as_deref_mut()",
            ],
            &["from_raw_parts", " = reserve::<i8>("],
        );
    }
}

#[test]
fn keep_a_saved_alias_if_a_single_entry_cannot_replace_it() {
    let src = saved_row();
    for input in [
        src.replace("first: Entry, rows:", "first: [Entry; 2], rows:")
            .replace(
                "first: Entry { data: 0 as *mut i8, size: 0 }",
                "first: [Entry { data: 0 as *mut i8, size: 0 }; 2]",
            )
            .replace(
                "else { &mut (*pool).first };",
                "else { &raw mut (*pool).first as *mut Entry };",
            )
            .replace("*row = (*pool).first;", "*row = (*pool).first[0];"),
        src.replace(
            "if i >= (*pool).count",
            "let _old = (*row).size; if i >= (*pool).count",
        ),
        src.replace("i: usize) -> *mut i8", "mut i: usize) -> *mut i8")
            .replace("let used = write", "i += 1; let used = write"),
        src.replace(
            "let mut n = (*row.add(i)).size",
            "let mut n = (*row.add(0)).size",
        ),
        src.replace(
            "if i >= (*pool).count",
            "(*pool).rows = 0 as *mut Entry; if i >= (*pool).count",
        ),
    ] {
        let fixed = normalize(&input);
        assert!(fixed.contains("row.add(i)"), "{fixed}");
        assert!(fixed.contains("result = reserve::<i8>("), "{fixed}");
    }
}

#[test]
fn independent_inline_read_and_repeated_copy_are_not_transfers() {
    let src = saved_row();
    for input in [
        format!("{src}\nunsafe fn observe(pool:*mut Pool)->usize {{ (*pool).first.size }}"),
        format!(
            "{src}\nunsafe fn keep(pool:&mut Pool)->*mut Entry {{
            if !(*pool).rows.is_null() {{ 0 as *mut Entry }} else {{ &mut (*pool).first }}
        }}"
        ),
        src.replace("if new {", "if i > 0 {"),
    ] {
        run_test(
            &normalize(&input),
            &[],
            &["mem::replace", "match row.data.as_deref_mut()"],
        );
    }
}

#[test]
fn a_replacement_can_refresh_a_view_from_the_same_owner_pointer() {
    let src = [
        super::CHECKED_ALLOCATION_WRAPPERS,
        r#"
unsafe fn update(mut owner: *mut *mut i8, other: *mut *mut i8) {
    let mut view = *owner;
    free(*owner as *mut c_void);
    view = reserve::<i8>(8);
    *owner = view;
    puts(view);
}
"#,
    ]
    .concat();
    let normalized = normalize(&src);
    assert!(
        normalized.contains("*owner = reserve::<i8>(8);"),
        "{normalized}"
    );
    for input in [
        src.replace("*owner = view;", "*other = view;"),
        src.replace("view = reserve", "owner = other; view = reserve"),
    ] {
        let normalized = normalize(&input);
        assert!(
            normalized.contains("view = reserve::<i8>(8);"),
            "{normalized}"
        );
    }
}
