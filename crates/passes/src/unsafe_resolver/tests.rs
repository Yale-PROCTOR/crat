use rustc_hash::FxHashSet;

fn run_transformation_test(code: &str, remove_unused: bool, includes: &[&str], excludes: &[&str]) {
    run_with_config(
        code,
        super::Config {
            remove_unused,
            ..Default::default()
        },
        includes,
        excludes,
    );
}

fn run_with_config(code: &str, config: super::Config, includes: &[&str], excludes: &[&str]) {
    run_with_scope(code, config, false, includes, excludes);
}

fn run_with_scope(
    code: &str,
    config: super::Config,
    executable: bool,
    includes: &[&str],
    excludes: &[&str],
) {
    let transformed = utils::compilation::run_compiler_on_str(code, |tcx| {
        super::resolve_unsafe_with_executable_scope(&config, tcx, executable)
    })
    .unwrap();
    utils::compilation::run_compiler_on_str(&transformed, |tcx| {
        utils::type_check(tcx);
    })
    .expect(&transformed);
    for include in includes {
        assert!(
            transformed.contains(include),
            "{transformed}\ndoes not contain \"{include}\"",
        );
    }
    for exclude in excludes {
        assert!(
            !transformed.contains(exclude),
            "{transformed}\ncontains \"{exclude}\"",
        );
    }
}

#[test]
fn ordinary_functions_drop_redundant_unsafe_blocks_and_keep_needed_ones() {
    run_transformation_test(
        r#"
unsafe fn converted(x: i32) -> i32 { x + 1 }
fn callback(x: i32) -> i32 { unsafe { converted(x) } }
fn deref(p: *const i32) -> i32 { unsafe { *p } }
"#,
        false,
        &["unsafe { *p }", "converted(x)"],
        &["unsafe { converted", "unsafe fn converted"],
    );
}

#[test]
fn methods_drop_redundant_unsafe_blocks_and_keep_needed_ones() {
    run_transformation_test(
        r#"
struct Bytes(Box<[u8]>);
impl Bytes {
    fn view(&self) -> &[u8] { unsafe { &self.0 } }
    fn read(&self, p: *const u8) -> u8 { unsafe { *p } }
}
impl Drop for Bytes {
    fn drop(&mut self) { unsafe { drop(std::mem::take(&mut self.0)) } }
}
"#,
        false,
        &["unsafe { *p }", "&self.0", "drop(std::mem::take"],
        &["unsafe { &self", "unsafe { drop"],
    );
}

#[test]
fn main_wrapper_with_cast_exit_status() {
    let code = r#"
unsafe fn run(n: i64) -> i64 { n }
fn main() { unsafe { std::process::exit(run(0) as i32) } }
"#;
    run_transformation_test(code, true, &["exit(run(0) as i32)"], &["unsafe"]);
    run_transformation_test(
        &code.replace("run(0)", "run(*(&0i64 as *const i64))"),
        true,
        &["unsafe {"],
        &["unsafe fn run"],
    );
}

#[test]
fn keep_binding_names_still_prunes_unused_declarations() {
    let code = r#"
fn read() -> i32 { 1 }
fn unused() {}
fn consume(fp: *mut u8) {
    let dead = 0;
    let result = read();
}
fn main() { consume(std::ptr::null_mut()); }
"#;
    run_transformation_test(
        code,
        true,
        &["fn consume(_: *mut u8)", "let _ = read();"],
        &["let dead", "fn unused"],
    );
    run_with_config(
        code,
        super::Config {
            remove_unused: true,
            keep_binding_names: true,
            ..Default::default()
        },
        &["fn consume(fp: *mut u8)", "let result = read();"],
        &["let dead", "fn unused"],
    );
}

#[test]
fn test_transformation_unsafe() {
    let code = r#"
unsafe fn f() -> i32 {
    0
}
unsafe fn g() -> i32 {
    h()
}
unsafe fn h() -> i32 {
    let x = 0;
    let p: *const i32 = &x;
    *p
}
"#;
    run_transformation_test(
        code,
        false,
        &["fn f()", "unsafe fn g()", "unsafe fn h()"],
        &["unsafe fn f()"],
    );
}

#[test]
fn test_transformation_unused() {
    let code = r#"
mod a {
    fn main() {}
    pub fn g() {}
}
mod b {
    use crate::a::g;
    pub fn f() {
        g();
    }
}
"#;
    run_transformation_test(
        code,
        true,
        &["fn main()"],
        &["fn f()", "fn g()", "use crate::a::g;"],
    );
}

#[test]
fn test_transformation_unused_uses() {
    let code = r#"
mod a {
    fn main() {
        g();
    }
    pub fn g() {}
}
mod b {
    use crate::a::g;
    pub fn f() {
        g();
    }
}
"#;
    run_transformation_test(
        code,
        true,
        &["fn main()", "fn g()"],
        &["fn f()", "use crate::a::g;"],
    );
}

#[test]
fn grouped_imports_keep_used_types_and_constants_and_prune_unused_leaves() {
    let code = r#"
mod data {
    pub struct Value;
    pub type Id = usize;
    pub const CAPACITY: Id = 4;
    pub fn obsolete() {}
}
mod app {
    use crate::data::{Value, Id, CAPACITY, obsolete};
    pub fn run() -> (Value, Id) { (Value, CAPACITY) }
}
mod unused {
    use crate::data::{obsolete};
    fn unused() { obsolete(); }
}
fn main() { app::run(); }
"#;
    run_transformation_test(
        code,
        true,
        &["use crate::data::{Value, Id, CAPACITY};"],
        &["obsolete", "mod unused"],
    );
}

#[test]
fn enum_prefix_imports_survive_construction_and_pattern_matching() {
    let code = r#"
mod data {
    pub enum JobStatus { Waiting, Finished(i32) }
    pub struct Job { pub status: JobStatus }
    pub struct Unused;
}
mod app {
    use crate::data::{Job, JobStatus, Unused};
    pub fn reset(job: &mut Job) { job.status = JobStatus::Waiting; }
    pub fn finish(job: &mut Job) { job.status = JobStatus::Finished(7); }
}
mod reports {
    use crate::data::{Job, JobStatus, Unused};
    pub fn result(job: &Job) -> i32 {
        match job.status {
            JobStatus::Waiting => 0,
            JobStatus::Finished(value) => value,
        }
    }
}
fn main() {
    let mut job = data::Job { status: data::JobStatus::Waiting };
    app::reset(&mut job);
    app::finish(&mut job);
    reports::result(&job);
}
"#;
    run_transformation_test(
        code,
        true,
        &["use crate::data::{Job, JobStatus};"],
        &["Unused"],
    );
}

#[test]
fn renamed_enum_and_type_alias_prefix_imports_are_retained() {
    let code = r#"
mod data {
    pub enum State { Ready, Done(i32) }
    pub type Alias = State;
    pub struct Unused;
}
mod app {
    use crate::data::{State as Mode, Alias as StateAlias, Unused};
    pub fn run() -> i32 {
        let ready = Mode::Ready;
        let done = StateAlias::Done(3);
        match (ready, done) {
            (Mode::Ready, StateAlias::Done(value)) => value,
            _ => 0,
        }
    }
}
fn main() { app::run(); }
"#;
    run_transformation_test(
        code,
        true,
        &[
            "State as Mode",
            "Alias as StateAlias",
            "pub type Alias = State;",
        ],
        &["Unused"],
    );
}

#[test]
fn direct_variant_imports_retain_the_enclosing_enum() {
    for (variant, expression, pattern) in [
        ("Ready", "Ready", "Ready"),
        ("Done", "Done(1)", "Done(_)"),
        ("Named", "Named { value: 1 }", "Named { value: _ }"),
    ] {
        let code = format!(
            r#"
mod data {{
    pub enum State {{ Ready, Done(i32), Named {{ value: i32 }} }}
}}
use crate::data::State::{variant};
fn main() {{
    let value = {expression};
    match value {{ {pattern} => {{}}, _ => {{}} }}
}}
"#
        );
        run_transformation_test(
            &code,
            true,
            &[
                "pub enum State",
                &format!("use crate::data::State::{variant};"),
            ],
            &[],
        );
    }
}

#[test]
fn function_local_grouped_io_imports_keep_types_and_traits() {
    let code = r#"
fn main() {
    use std::io::{Read, Seek, SeekFrom, Write};
    let mut stream = std::io::Cursor::new([0u8]);
    stream.write_all(b"a").unwrap();
    stream.seek(SeekFrom::Start(0)).unwrap();
    let mut buffer = [0u8];
    stream.read_exact(&mut buffer).unwrap();
}
"#;
    run_transformation_test(
        code,
        true,
        &["use std::io::{Read, Seek, SeekFrom, Write};"],
        &[],
    );
}

#[test]
fn grouped_imports_used_by_methods_and_closures_remain_in_scope() {
    let code = r#"
mod data {
    pub const VALUE: i32 = 7;
    pub type ResultValue = i32;
}
mod app {
    use crate::data::{VALUE, ResultValue};
    pub struct Receiver;
    impl Receiver {
        pub fn run() -> ResultValue { VALUE + (|| VALUE)() }
    }
}
fn main() { app::Receiver::run(); }
"#;
    run_transformation_test(code, true, &["use crate::data::{VALUE, ResultValue};"], &[]);
}

#[test]
fn nested_import_groups_preserve_self_and_renamed_leaves() {
    let code = r#"
mod data {
    pub const CAPACITY: usize = 4;
    pub mod nested {
        pub struct Value;
        pub fn run() -> usize { 1 }
        pub fn obsolete() {}
    }
}
mod app {
    use crate::data::{self as imported, nested::{Value as Renamed, obsolete}, CAPACITY};
    pub fn run() -> (Renamed, usize) { (Renamed, imported::nested::run() + CAPACITY) }
}
fn main() { app::run(); }
"#;
    run_transformation_test(
        code,
        true,
        &["self as imported", "Value as Renamed", "CAPACITY"],
        &["obsolete"],
    );
}

#[test]
fn grouped_trait_imports_follow_reachable_method_calls() {
    let code = r#"
mod traits {
    pub trait Required { fn value(&self) -> i32 { 7 } }
    pub trait Unused { fn unused(&self) {} }
    pub struct Receiver;
    pub struct UnusedReceiver;
    impl Required for Receiver {}
    impl Unused for UnusedReceiver {}
}
mod app {
    use crate::traits::{Receiver, Required as _, Unused};
    pub fn run() -> i32 { Receiver.value() }
}
fn removed() {
    use crate::traits::{Unused, UnusedReceiver};
    UnusedReceiver.unused();
}
fn main() { app::run(); }
"#;
    run_transformation_test(
        code,
        true,
        &["Required as _", "trait Required", "fn value("],
        &["Unused", "fn removed("],
    );
}

#[test]
fn grouped_reexports_keep_live_types_across_modules() {
    for visibility in ["pub", "pub(crate)"] {
        let code = format!(
            r#"
mod data {{
    pub struct Value {{ pub number: i32 }}
    pub type Alias = Value;
    pub fn obsolete() {{}}
}}
mod facade {{
    {visibility} use crate::data::{{Alias, Value, obsolete}};
}}
fn main() {{
    let value: facade::Value = facade::Alias {{ number: 7 }};
    let _number = value.number;
}}
"#
        );
        run_transformation_test(
            &code,
            true,
            &["use crate::data::{Alias, Value};"],
            &["obsolete"],
        );
    }
}

#[test]
fn private_grouped_imports_remain_visible_to_descendant_modules() {
    for code in [
        r#"
mod data { pub struct Value { pub number: i32 } }
mod facade {
    use crate::data::{Value as Alias};
    mod child {
        pub fn make() -> super::Alias { super::Alias { number: 1 } }
    }
    pub fn run() -> i32 { child::make().number }
}
fn main() { facade::run(); }
"#,
        r#"
mod data { pub struct Value { pub number: i32 } }
use crate::data::{Value as Alias};
mod child {
    pub fn make() -> crate::Alias { crate::Alias { number: 1 } }
}
fn main() { let value = child::make(); let _number = value.number; }
"#,
    ] {
        run_transformation_test(code, true, &["Value as Alias"], &[]);
    }
}

#[test]
fn grouped_globs_keep_live_reexports_and_remove_dead_import_scopes() {
    let code = r#"
mod data { pub fn entry() -> i32 { 1 } }
mod facade { pub use crate::data::*; }
mod app {
    use crate::facade::{self as alias, *};
    pub fn run() -> i32 { entry() + alias::entry() }
}
mod dead { pub fn obsolete() {} }
mod unused { use crate::dead::{*}; }
fn main() { app::run(); }
"#;
    run_transformation_test(
        code,
        true,
        &["self as alias", "pub use crate::data::*;", "fn entry()"],
        &["mod dead", "mod unused", "obsolete"],
    );
}

#[test]
fn nested_enum_globs_preserve_used_variants() {
    let code = r#"
mod data { pub enum Mode { First, Second } }
mod app {
    use crate::data::{Mode::{*}};
    pub fn run() -> crate::data::Mode { First }
}
fn main() { app::run(); }
"#;
    run_transformation_test(code, true, &["use crate::data::Mode::*;"], &[]);
}

#[test]
fn empty_glob_scopes_do_not_leave_dangling_imports() {
    let code = r#"
mod empty {}
use crate::empty::{*};
fn main() {}
"#;
    run_transformation_test(code, true, &["fn main()"], &["empty", "use crate"]);
}

#[test]
fn test_transformation_variant_reexport_used_from_other_module() {
    let code = r#"
mod a {
    pub enum E {
        A,
        B,
    }
    pub use E::A;
    pub use E::B;
}
mod b {
    use crate::a::A;
    pub fn f() -> crate::a::E {
        A
    }
}
fn main() {
    b::f();
}
"#;
    run_transformation_test(
        code,
        true,
        &["pub use E::A;", "fn f() -> crate::a::E"],
        &["pub use E::B;"],
    );
}

#[test]
fn test_transformation_unused_method() {
    let code = r#"
trait A {
    fn f();
    fn g();
}
struct S {}
impl A for S {
    fn f() {}
    fn g() {}
}
fn main() {
    S::g();
}
"#;
    run_transformation_test(
        code,
        true,
        &["fn main()", "fn g()", "trait A", "struct S", "impl A for S"],
        &["fn f()"],
    );
}

#[test]
fn test_transformation_unused_auto_derived() {
    let code = r#"
struct S {
    _x: u32,
}
#[automatically_derived]
impl S {
    fn get_x(&self) -> u32 {
        self._x
    }
    fn set_x(&mut self, val: u32) {
        self._x = val;
    }
}
fn main() {
    let mut s = S { _x: 0 };
    s.set_x(1);
}
"#;
    run_transformation_test(
        code,
        true,
        &["fn main()", "fn get_x(", "fn set_x(", "struct S"],
        &[],
    );
}

fn run_test(code: &str, unsafe_fns: &[&str]) {
    utils::compilation::run_compiler_on_str(code, |tcx| {
        let res: Vec<_> = super::find_unsafe_fns(tcx, &super::Callbacks::default())
            .into_iter()
            .map(|def_id| utils::ir::def_id_to_symbol(def_id, tcx).unwrap())
            .collect();
        let res: FxHashSet<_> = res.iter().map(|s| s.as_str()).collect();
        let expected: FxHashSet<_> = unsafe_fns.iter().cloned().collect();
        assert_eq!(res, expected);
    })
    .unwrap();
}

#[test]
fn test_mutable_static() {
    let code = r#"
static mut X: i32 = 0;
unsafe fn f() -> i32 {
    X += 1;
    X
}
unsafe fn g() -> i32 {
    let mut x = 0;
    x += 1;
    x
}
"#;
    run_test(code, &["f"]);
}

#[test]
fn test_extern_static() {
    let code = r#"
extern "C" {
    static mut X: i32;
}
unsafe fn f() -> i32 {
    X += 1;
    X
}
unsafe fn g() -> i32 {
    let mut x = 0;
    x += 1;
    x
}
"#;
    run_test(code, &["f"]);
}

#[test]
fn test_raw_pointer() {
    let code = r#"
unsafe fn f(x: *mut i32) -> i32 {
    *x += 1;
    *x
}
unsafe fn g(x: *mut i32) -> i32 {
    0
}
"#;
    run_test(code, &["f"]);
}

#[test]
fn test_union_field() {
    let code = r#"
union U {
    x: i32,
    y: f32,
}
unsafe fn f(x: &mut U) -> i32 {
    x.x
}
unsafe fn g(x: &mut U) -> i32 {
    x.x = 0;
    0
}
"#;
    run_test(code, &["f"]);
}

#[test]
fn test_extern_fn() {
    let code = r#"
extern "C" {
    fn h() -> i32;
}
unsafe fn f() -> i32 {
    h()
}
unsafe fn g() -> i32 {
    0
}
"#;
    run_test(code, &["f"]);
}

#[test]
fn test_call() {
    let code = r#"
static mut X: i32 = 0;
unsafe fn f0() -> i32 {
    X
}
unsafe fn f1() -> i32 {
    f0()
}
unsafe fn g0() -> i32 {
    0
}
unsafe fn g1() -> i32 {
    g0()
}
"#;
    run_test(code, &["f0", "f1"]);
}

#[test]
fn test_call_chain() {
    let code = r#"
static mut X: i32 = 0;
unsafe fn f0() -> i32 {
    X
}
unsafe fn f1() -> i32 {
    f0()
}
unsafe fn f2() -> i32 {
    f1()
}
unsafe fn f3() -> i32 {
    f2()
}
unsafe fn g() -> i32 {
    0
}
"#;
    run_test(code, &["f0", "f1", "f2", "f3"]);
}

#[test]
fn test_mutual_recursion() {
    let code = r#"
static mut X: i32 = 0;
unsafe fn f0() -> i32 {
    X
}
unsafe fn f1() -> i32 {
    f0();
    f3()
}
unsafe fn f2() -> i32 {
    f1()
}
unsafe fn f3() -> i32 {
    f2()
}
unsafe fn g() -> i32 {
    0
}
"#;
    run_test(code, &["f0", "f1", "f2", "f3"]);
}

#[test]
fn test_mutual_recursion_safe() {
    let code = r#"
static mut X: i32 = 0;
unsafe fn f() -> i32 {
    X
}
unsafe fn g0() -> i32 {
    g2()
}
unsafe fn g1() -> i32 {
    g0()
}
unsafe fn g2() -> i32 {
    g1()
}
"#;
    run_test(code, &["f"]);
}

#[test]
fn test_call_safe() {
    let code = r#"
static mut X: i32 = 0;
unsafe fn f() -> i32 {
    g();
    X
}
unsafe fn g() -> i32 {
    0
}
"#;
    run_test(code, &["f"]);
}
#[test]
fn test_vararg() {
    let code = r#"
#![feature(c_variadic)]
unsafe extern "C" fn f(mut x: i32, ...) -> i32 {
    x
}
unsafe fn g(mut x: i32) -> i32 {
    x
}
"#;
    run_test(code, &["f"]);
}

#[test]
fn test_transformation_unused_used_attr() {
    let code = r#"
#[used]
static INIT: i32 = 42;
fn main() {}
"#;
    run_transformation_test(code, true, &["fn main()", "#[used]", "static INIT"], &[]);
}

fn run_exposed_test(code: &str, c_exposed_fns: &[&str], includes: &[&str], excludes: &[&str]) {
    let c_exposed_fns: FxHashSet<String> = c_exposed_fns.iter().map(|s| s.to_string()).collect();
    let transformed = utils::compilation::run_compiler_on_str(code, |tcx| {
        let config = super::Config {
            remove_unused: true,
            c_exposed_fns,
            ..Default::default()
        };
        super::resolve_unsafe(&config, tcx)
    })
    .unwrap();
    utils::compilation::run_compiler_on_str(&transformed, |tcx| {
        utils::type_check(tcx);
    })
    .expect(&transformed);
    for include in includes {
        assert!(
            transformed.contains(include),
            "{transformed}\ndoes not contain \"{include}\"",
        );
    }
    for exclude in excludes {
        assert!(
            !transformed.contains(exclude),
            "{transformed}\ncontains \"{exclude}\"",
        );
    }
}

#[test]
fn test_transformation_export_name_exposed() {
    let code = r#"
#[export_name = "exposed"]
fn exposed_0() {}
fn other() {}
fn main() {
    exposed_0();
}
"#;
    run_exposed_test(
        code,
        &["exposed"],
        &["fn exposed_0()", "fn main()"],
        &["fn other()"],
    );
}

fn run_extern_c_test(code: &str, includes: &[&str], excludes: &[&str]) {
    let transformed = utils::compilation::run_compiler_on_str(code, |tcx| {
        let config = super::Config {
            remove_extern_c: true,
            ..Default::default()
        };
        super::resolve_unsafe(&config, tcx)
    })
    .unwrap();
    utils::compilation::run_compiler_on_str(&transformed, |tcx| {
        utils::type_check(tcx);
    })
    .expect(&transformed);
    for include in includes {
        assert!(
            transformed.contains(include),
            "{transformed}\ndoes not contain \"{include}\"",
        );
    }
    for exclude in excludes {
        assert!(
            !transformed.contains(exclude),
            "{transformed}\ncontains \"{exclude}\"",
        );
    }
}

#[test]
fn constant_array_lengths_survive_unsafe_cleanup() {
    let code = r#"
mod dimensions {
    pub const COUNT: u32 = 2;
    pub const fn width() -> usize { COUNT as usize }
}
fn main() {
    const LOCAL: usize = 2;
    let direct = [false; dimensions::COUNT as usize];
    let called = [false; dimensions::width()];
    let closure = || [0u8; LOCAL];
    let inline = [0u8; const { LOCAL + 1 }];
    let _length = direct.len() + called.len() + closure().len() + inline.len();
}
"#;
    run_transformation_test(
        code,
        true,
        &["const COUNT", "const fn width", "const LOCAL"],
        &[],
    );
}

#[test]
fn extern_c_callbacks_in_nested_bodies_keep_their_abi() {
    let code = r#"
const fn count(_: extern "C" fn()) -> usize { 1 }
extern "C" fn in_length() {}
extern "C" fn in_closure() {}
extern "C" fn in_const() {}
extern "C" fn direct() {}
fn main() {
    let values = [false; count(in_length)];
    let callback = || -> extern "C" fn() { in_closure };
    let inline: extern "C" fn() = const { in_const };
    if values[0] { callback()(); }
    inline();
    direct();
}
"#;
    run_extern_c_test(
        code,
        &[
            "extern \"C\" fn in_length",
            "extern \"C\" fn in_closure",
            "extern \"C\" fn in_const",
        ],
        &["extern \"C\" fn direct"],
    );
}

#[test]
fn scalar_callbacks_follow_local_targets_and_their_call_graph() {
    let code = r#"
type Callback = Option<unsafe extern "C" fn(f64) -> f64>;
struct Model { callback: Callback }
unsafe fn helper(x: f64) -> f64 { x + 1.0 }
unsafe extern "C" fn first(x: f64) -> f64 { helper(x) }
extern "C" fn second(x: f64) -> f64 { x }
unsafe fn run(m: &Model) -> f64 { m.callback.unwrap()(1.0) }
unsafe fn caller(flag: bool) -> f64 {
    let mut m = Model { callback: Some(first as unsafe extern "C" fn(f64) -> f64) };
    if flag { m.callback = Some(second); }
    run(&m)
}
"#;
    run_extern_c_test(
        code,
        &[
            "Option<extern \"C\" fn(f64) -> f64>",
            "extern \"C\" fn first",
            "extern \"C\" fn second",
        ],
        &["unsafe"],
    );
}

#[test]
fn optional_callback_default_has_no_target() {
    let code = r#"
type Callback = Option<unsafe extern "C" fn(f64) -> f64>;
struct Model { callback: Callback }
unsafe extern "C" fn identity(x: f64) -> f64 { x }
unsafe fn apply() -> f64 {
    let mut m = Model { callback: <Callback as Default>::default() };
    m.callback = Some(identity);
    m.callback.unwrap()(1.0)
}
"#;
    run_extern_c_test(code, &["Option<extern \"C\" fn(f64) -> f64>"], &["unsafe"]);
    let opaque = format!(
        "struct Other; impl Other {{ unsafe fn default<T>() -> T {{ std::mem::zeroed() }} }}\n{}",
        code.replace("<Callback as Default>::default()", "Other::default()")
    );
    run_extern_c_test(
        &opaque,
        &["Option<unsafe extern \"C\" fn", "unsafe fn apply"],
        &[],
    );
}

#[test]
fn scalar_callbacks_require_every_target_to_be_safe_and_local() {
    let code = r#"
type Callback = Option<unsafe extern "C" fn(i32) -> i32>;
extern "C" fn identity(x: i32) -> i32 { x }
unsafe fn invoke() -> i32 {
    let f: Callback = Some(identity as unsafe extern "C" fn(i32) -> i32);
    f.unwrap()(1)
}
"#;
    for other in [
        r#"extern "C" { fn external(x: i32) -> i32; }
           fn other() { let _f: Callback = Some(external); }"#,
        r#"extern "C" { fn external(x: i32) -> i32; }
           unsafe extern "C" fn uses_ffi(x: i32) -> i32 { external(x) }
           fn other() { let _f: Callback = Some(uses_ffi); }"#,
        r#"fn other(f: Callback) { let _ = f; }"#,
    ] {
        run_extern_c_test(
            &format!("{code}\n{other}"),
            &[
                "Option<unsafe extern \"C\" fn(i32) -> i32>",
                "unsafe fn invoke",
            ],
            &[],
        );
    }
}

const NOTIFICATION: &str = r#"
type Notify = Option<unsafe extern "C" fn()>;
unsafe extern "C" fn notify() {}
static ACTIVE: Notify = unsafe { Some(notify as unsafe extern "C" fn() -> ()) };
unsafe fn invoke(cb: Notify) { Some(cb.expect("callback")).expect("callback")(); }
fn main() { unsafe { invoke(ACTIVE); } }
"#;

#[test]
fn unit_callbacks_follow_immutable_static_initializers() {
    run_extern_c_test(
        NOTIFICATION,
        &[
            "Option<extern \"C\" fn()>",
            "extern \"C\" fn notify",
            "Some(notify as extern \"C\" fn()",
        ],
        &["unsafe"],
    );
    run_extern_c_test(
        r#"
unsafe extern "C" fn notify() {}
static ACTIVE: unsafe extern "C" fn() = notify;
unsafe fn invoke(cb: unsafe extern "C" fn() -> ()) { cb(); }
fn main() { unsafe { invoke(ACTIVE); } }
"#,
        &["static ACTIVE: extern \"C\" fn()", "extern \"C\" fn notify"],
        &["unsafe"],
    );
}

#[test]
fn public_callback_static_requires_executable_scope_and_unused_tables_must_be_pruned() {
    let code = NOTIFICATION.replace("static ACTIVE", "pub static ACTIVE");
    let with_array = format!("{code}\nstatic OTHER: [unsafe extern \"C\" fn(); 1] = [notify];");
    let cfg = super::Config {
        remove_unused: true,
        remove_extern_c: true,
        ..Default::default()
    };
    run_with_scope(
        &with_array,
        cfg.clone(),
        true,
        &["extern \"C\" fn notify"],
        &["unsafe", "OTHER"],
    );
    let blocked = ["Option<unsafe extern \"C\" fn()>", "unsafe fn invoke"];
    run_with_config(&code, cfg.clone(), &blocked, &[]);
    run_with_scope(&with_array, super::Config::default(), true, &blocked, &[]);
    run_with_scope(
        &code,
        super::Config {
            c_exposed_fns: FxHashSet::from_iter(["main".to_string()]),
            ..cfg
        },
        true,
        &blocked,
        &[],
    );
}

#[test]
fn unknown_or_unsafe_unit_callback_retains_indirect_unsafety() {
    for src in [
        NOTIFICATION.replace("static ACTIVE", "static mut ACTIVE"),
        NOTIFICATION.replace("static ACTIVE", "#[no_mangle] static ACTIVE"),
        NOTIFICATION.replace("type Notify", "pub type Notify"),
        NOTIFICATION.replace("unsafe fn invoke", "pub unsafe fn invoke"),
        NOTIFICATION.replace(
            "unsafe extern \"C\" fn notify() {}",
            "extern \"C\" { fn notify(); }",
        ),
        NOTIFICATION.replace(
            "fn notify() {}",
            "fn notify() { unsafe_action(); } extern \"C\" { fn unsafe_action(); }",
        ),
        format!("{NOTIFICATION}\nfn escape() -> Notify {{ ACTIVE }}"),
        format!("{NOTIFICATION}\nextern \"C\" {{ static OTHER: Notify; }}"),
        format!(
            "{NOTIFICATION}\nunsafe fn load(n: usize) {{ let f: Notify = std::mem::transmute(n); f.unwrap()(); }}"
        ),
        format!(
            "{NOTIFICATION}\nunsafe fn load(p: *const u8) {{ let f: Notify = p.cast::<Notify>().read(); f.unwrap()(); }}"
        ),
        format!(
            "{NOTIFICATION}\nunsafe fn load(n: usize) {{ let f = *(n as *const Notify); f.unwrap()(); }}"
        ),
    ] {
        run_extern_c_test(
            &src,
            &["Option<unsafe extern \"C\" fn()>", "unsafe fn invoke"],
            &[],
        );
    }
}

#[test]
fn predicate_accepts_plain_records_by_value_and_distinguishes_struct_identity() {
    let code = r#"
#[repr(C)] struct Rune { code: u32, length: u8 }
unsafe extern "C" fn matches(r: Rune) -> bool { r.code == 32 }
unsafe fn select(r: Rune, f: Option<unsafe extern "C" fn(Rune) -> bool>) -> bool {
    f.expect("test")(r)
}
unsafe fn caller(r: Rune) -> bool {
    select(r, Some(matches as unsafe extern "C" fn(Rune) -> bool))
}
"#;
    let safe = [
        "Option<extern \"C\" fn(Rune) -> bool>",
        "extern \"C\" fn matches",
    ];
    run_extern_c_test(code, &safe, &["unsafe"]);
    run_extern_c_test(
        &format!(
            r#"{code}
            #[repr(C)] struct Other {{ code: u32, length: u8 }}
            extern "C" {{ static FOREIGN: unsafe extern "C" fn(Other) -> bool; }}"#
        ),
        &safe,
        &["unsafe fn select"],
    );
    for src in [
        code.replace("length: u8", "data: *const u8"),
        code.replace("r.code == 32", "*(r.code as *const u8) == 32"),
        code.replace("unsafe fn select", "pub unsafe fn select"),
        format!("{code}\nextern \"C\" {{ static FOREIGN: unsafe extern \"C\" fn(Rune) -> bool; }}"),
    ] {
        run_extern_c_test(
            &src,
            &["Option<unsafe extern \"C\" fn(Rune)", "unsafe fn select"],
            &[],
        );
    }
}

#[test]
fn test_extern_c_fn_ptr_preserved() {
    let code = r#"
extern "C" fn f(x: i32) -> i32 {
    x
}
extern "C" fn g(x: i32) -> i32 {
    x + 1
}
fn main() {
    let p = f as extern "C" fn(i32) -> i32;
    g(0);
}
"#;
    run_extern_c_test(code, &["extern \"C\" fn f"], &["extern \"C\" fn g"]);
}

#[test]
fn test_extern_c_fn_in_static_array_preserved() {
    let code = r#"
extern "C" fn f() {}
extern "C" fn g() {}
const COUNT: usize = 1;
#[used]
static INIT_ARRAY: [extern "C" fn(); COUNT] = [f; COUNT];
fn main() {
    g();
}
"#;
    run_extern_c_test(code, &["extern \"C\" fn f"], &["extern \"C\" fn g"]);
}

#[test]
fn test_extern_c_variadic_preserved() {
    let code = r#"
#![feature(c_variadic)]
unsafe extern "C" fn f(_: i32, ...) {}
"#;
    run_extern_c_test(code, &["extern \"C\" fn f"], &[]);
}

#[test]
fn context_callbacks_follow_private_forwarding_and_keep_their_abi() {
    run_extern_c_test(
        r#"
struct Config { bias: i32 }
unsafe fn score(n: i32, c: &Config) -> i32 { n + c.bias }
unsafe fn apply(f: unsafe fn(i32, &Config) -> i32, c: &Config) -> i32 {
    f(3, c)
}
type Cost = unsafe extern "C" fn(i32, Option<&Config>) -> i32;
unsafe extern "C" fn plain(n: i32, _: Option<&Config>) -> i32 { n }
unsafe extern "C" fn scaled(n: i32, c: Option<&Config>) -> i32 { n * c.unwrap().bias }
unsafe fn invoke(f: Option<Cost>, c: Option<&Config>) -> i32 { f.expect("callback")(2, c) }
unsafe fn forward(g: Option<Cost>, c: Option<&Config>) -> i32 { invoke(g, c) }
unsafe fn run(c: &Config) -> i32 {
    apply(score, c) + forward(Some(plain), None)
        + forward(Some(scaled as unsafe extern "C" fn(i32, Option<&Config>) -> i32), Some(c))
}
"#,
        &[
            "fn apply(f: fn(i32, &Config)",
            "extern \"C\" fn scaled",
            "extern \"C\" fn plain",
        ],
        &["unsafe"],
    );
}

#[test]
fn context_callbacks_require_closed_uses_and_safe_targets() {
    let code = r#"
struct Config { bias: i32 }
type Score = unsafe fn(i32, &Config) -> i32;
unsafe fn score(n: i32, c: &Config) -> i32 { n + c.bias }
unsafe fn apply(f: Score, c: &Config) -> i32 { f(3, c) }
unsafe fn run(c: &Config) -> i32 { apply(score, c) }
"#;
    for other in [
        "unsafe fn other(f: Score, c: &Config) -> i32 { apply(f, c) }",
        "fn handle() { let _p = apply; }",
        "struct Slot { f: Score }",
        r#"extern "C" { static FOREIGN: Score; }"#,
        "trait Provider { fn load(&self) -> Score; }",
        "impl Config { unsafe fn invoke(&self, f: Score) -> i32 { apply(f, self) } }",
        "#[no_mangle] unsafe fn entry(f: Score, c: &Config) -> i32 { apply(f, c) }
         unsafe fn other(c:&Config) -> i32 { entry(score, c) }",
        "unsafe fn bad(n: i32, _: &Config) -> i32 { *(n as *const i32) }
         unsafe fn other(c: &Config) -> i32 { apply(bad, c) }",
        "fn escape(f: Score) -> Score { f }
         fn other() { escape(score); }",
        "unsafe fn other(c: &Config) -> i32 { let f: Score = score; apply(f, c) }",
    ] {
        run_extern_c_test(
            &format!("{code}\n{other}"),
            &["type Score = unsafe fn", "unsafe fn apply"],
            &[],
        );
    }
}

#[test]
fn slice_callbacks_can_return_owned_buffers() {
    let code = r#"
unsafe fn copy(s: &[i8]) -> Option<Vec<i8>> { Some(s.to_vec()) }
unsafe fn none(_: &[i8]) -> Option<Vec<i8>> { None }
unsafe fn apply(s: &[i8], f: Option<unsafe fn(&[i8]) -> Option<Vec<i8>>>) -> Option<Vec<i8>> {
    f.expect("missing callback")(s)
}
type Buffer = Vec<i8>;
struct Caller;
impl Caller {
    fn run(s: &[i8]) {
        unsafe {
            apply(s, Some(copy));
            apply(s, Some(none as unsafe fn(&[i8]) -> Option<Buffer>));
        }
    }
}
"#;
    run_extern_c_test(code, &["Option<fn(&[i8]) -> Option<Vec<i8>>>"], &["unsafe"]);
    run_extern_c_test(
        r#"
type Read = unsafe fn(&[u16]) -> Vec<u16>;
unsafe fn copy(s: &[u16]) -> Vec<u16> { s.to_vec() }
unsafe fn boxed(s: &[u16]) -> Box<[u16]> { Box::from(s) }
unsafe fn apply(read: Read, own: unsafe fn(&[u16]) -> Box<[u16]>, s: &[u16]) {
    read(s);
    own(s);
}
unsafe fn run() { apply(copy, boxed, &[1]); }
"#,
        &[
            "type Read = fn(&[u16]) -> Vec<u16>",
            "own: fn(&[u16]) -> Box<[u16]>",
        ],
        &["unsafe"],
    );
}

#[test]
fn slice_callbacks_require_closed_uses_and_safe_targets() {
    let code = r#"
type Getter = unsafe fn(&[u8]) -> Option<Vec<u8>>;
unsafe fn copy(s: &[u8]) -> Option<Vec<u8>> { Some(s.to_vec()) }
unsafe fn apply(get: Getter, s: &[u8]) -> Option<Vec<u8>> { get(s) }
unsafe fn run(s: &[u8]) { apply(copy, s); }
"#;
    run_extern_c_test(
        &code.replace(
            "type Getter = unsafe fn(&[u8]) -> Option<Vec<u8>>;",
            "type Generic<T> = unsafe fn(&[T]) -> Option<Vec<T>>; type Getter = Generic<u8>;",
        ),
        &["type Generic<T> = unsafe fn", "unsafe fn apply"],
        &[],
    );
    for other in [
        "unsafe fn other(s: &[u8]) { apply(bad, s); }
         unsafe fn bad(s: &[u8]) -> Option<Vec<u8>> { *s.as_ptr(); None }",
        "pub unsafe fn other(f: Getter, s: &[u8]) { apply(f, s); }",
        "struct Slot { get: Getter }",
        "extern \"Rust\" { fn foreign(s: &[u8]) -> Option<Vec<u8>>; }
         unsafe fn other(s: &[u8]) { apply(foreign, s); }",
    ] {
        run_extern_c_test(
            &format!("{code}\n{other}"),
            &["type Getter = unsafe fn", "unsafe fn apply"],
            &[],
        );
    }
}

#[test]
fn end_pointer_callbacks_require_safe_local_targets() {
    let code = r#"
type Parse = unsafe extern "C" fn(&[i8], Option<&mut *mut i8>) -> f64;
unsafe extern "C" fn convert(s: &[i8], out: Option<&mut *mut i8>) -> f64 {
    if let Some(p) = out { *p = s.as_ptr().cast_mut(); }
    0.0
}
unsafe fn call(s: &[i8], f: Option<Parse>) -> f64 {
    let mut end = std::ptr::null_mut();
    f.expect("convert")(s, Some(&mut end))
}
unsafe fn run(s: &[i8]) -> f64 { call(s, Some(convert as Parse)) }
"#;
    run_extern_c_test(
        code,
        &["type Parse = extern \"C\" fn", "f.expect(\"convert\")"],
        &["unsafe"],
    );
    for other in [
        code.replace("unsafe fn call(", "pub unsafe fn call("),
        code.replace("    0.0", "    *s.as_ptr() as f64"),
        format!("{code} struct Escaped {{ f: Parse }}"),
        format!("{code} unsafe fn incoming(f: Option<Parse>) {{ call(&[], f); }}"),
    ] {
        run_extern_c_test(
            &other,
            &["type Parse = unsafe extern \"C\" fn", "unsafe fn call"],
            &[],
        );
    }
}
