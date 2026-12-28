use rustc_hir::def::DefKind;
use rustc_middle::ty::TyCtxt;
use rustc_span::Span;
use utils::unsafety::{self, UnsafeOpKind};

#[derive(Default)]
struct Operations(Vec<(String, Span)>);

impl unsafety::UnsafetyHandler for Operations {
    fn handle_unsafety(&mut self, kind: UnsafeOpKind, span: Span, tcx: TyCtxt<'_>) {
        // Dependency macros such as thread_local! contain their own unsafe
        // implementation. Expressions supplied by the caller keep local spans.
        if tcx.sess.source_map().is_imported(span) {
            return;
        }
        let name = match kind {
            UnsafeOpKind::CallToUnsafeFunction(Some(id))
            | UnsafeOpKind::CallToFunctionWith { function: id, .. } => {
                // Measure what the local code does, independently of which local
                // functions and methods happen to be marked unsafe. A foreign
                // declaration also has a local DefId, but its body is external.
                if id.is_local()
                    && !tcx.is_foreign_item(id)
                    && matches!(tcx.def_kind(id), DefKind::Fn | DefKind::AssocFn)
                {
                    return;
                }
                utils::ir::def_id_to_symbol(id, tcx)
                    .map_or_else(|| tcx.def_path_str(id), |name| name.to_string())
            }
            _ => format!("{kind:?}"),
        };
        self.0.push((name, span));
    }
}

fn operations(tcx: TyCtxt<'_>) -> Vec<(String, Span)> {
    let mut ops = Operations::default();
    for def in tcx.hir_body_owners() {
        // The THIR visitor descends into closures, async bodies and inline consts.
        if !tcx.is_typeck_child(def.to_def_id()) {
            unsafety::check_unsafety(def, &mut ops, tcx);
        }
    }
    ops.0
}

pub fn find_unsafe(show_spans: bool, tcx: TyCtxt<'_>) {
    for (name, span) in operations(tcx) {
        if show_spans {
            println!("{name} {span:?}");
        } else {
            println!("{name}");
        }
    }
}

#[cfg(test)]
mod tests {
    use utils::compilation::run_compiler_on_str;

    use super::*;

    fn analyze(code: &str) -> Vec<(usize, String)> {
        run_compiler_on_str(code, |tcx| {
            let mut ops: Vec<_> = operations(tcx)
                .into_iter()
                .map(|(name, span)| (tcx.sess.source_map().lookup_char_pos(span.lo()).line, name))
                .collect();
            ops.sort();
            ops
        })
        .unwrap()
    }

    #[test]
    fn counts_inside_methods_including_drop_and_trait_defaults() {
        let code = r#"extern "C" { fn duplicate(p: *mut u8) -> *mut u8; fn release(p: *mut u8); }
struct Key(*mut u8);
impl Key {
    unsafe fn copy(p: *mut u8) -> Self { Self(duplicate(p)) }
}
impl Drop for Key {
    fn drop(&mut self) { unsafe { release(self.0) } }
}
trait Read {
    unsafe fn read(&self, p: *mut u8) -> u8 { *p }
    unsafe fn required(&self);
}
impl Read for Key {
    unsafe fn required(&self) { release(self.0); }
}
unsafe fn make(p: *mut u8) -> Key { Key::copy(p) }
unsafe fn call(p: *mut u8) { let k = make(p); k.read(p); k.required(); }"#;
        let expected = [
            (4, "duplicate".into()),
            (7, "release".into()),
            (10, "DerefOfRawPointer".into()),
            (14, "release".into()),
        ];
        assert_eq!(analyze(code), expected);
        assert_eq!(analyze(&code.replace("unsafe ", "")), expected);
    }

    #[test]
    fn traverses_constants_nested_bodies_and_unsafe_function_pointers_once() {
        let code = r#"union Word { a: usize, b: usize }
const C: usize = unsafe { Word { a: 1 }.b };
static S: usize = unsafe { Word { a: 2 }.b };
trait Test { const A: usize = unsafe { Word { a: 3 }.b }; }
impl Test for Word { const A: usize = unsafe { Word { a: 4 }.b }; }
impl Word { const A: usize = unsafe { Word { a: 5 }.b }; }
type Bytes = [u8; unsafe { Word { a: 2 }.b }];
fn run(f: unsafe fn(), p: *const u8) {
    let _ = const { unsafe { Word { a: 6 }.b } };
    let _ = || unsafe { *p };
    let _ = async { unsafe { *p } };
    unsafe { f() };
    unsafe fn inner(p: *const u8) { let _ = *p; }
}"#;
        let mut expected: Vec<_> = [2, 3, 4, 5, 6, 7, 9]
            .into_iter()
            .map(|line| (line, "AccessToUnionField".to_owned()))
            .collect();
        expected.extend([
            (10, "DerefOfRawPointer".into()),
            (11, "DerefOfRawPointer".into()),
            (12, "CallToUnsafeFunction(None)".into()),
            (13, "DerefOfRawPointer".into()),
        ]);
        assert_eq!(analyze(code), expected);
    }

    #[test]
    fn keeps_multiple_operations_on_one_line_and_external_calls() {
        let code = r#"extern "C" { fn new_v1_formatted(); static FOREIGN: u8; }
static mut STATE: u8 = 0;
fn run(p: *mut u8) {
    unsafe { *p = *p + STATE + FOREIGN; }
    unsafe { new_v1_formatted() };
    println!("{:03}", 1);
}"#;
        assert_eq!(
            analyze(code),
            [
                (4, "DerefOfRawPointer".into()),
                (4, "DerefOfRawPointer".into()),
                (4, "UseOfExternStatic".into()),
                (4, "UseOfMutableStatic".into()),
                (5, "new_v1_formatted".into()),
            ]
        );
    }

    #[test]
    fn counts_local_operations_in_macros_but_not_dependency_implementations() {
        let code = r#"extern "C" { fn initial() -> u8; }
thread_local! {
    static VALUE: u8 = unsafe { initial() };
    static OTHER: u8 = const { 1 };
}
macro_rules! read { ($p:expr) => { unsafe { *$p } }; }
struct Buffer(*mut u8);
impl Buffer {
    fn check(&self) {
        assert_eq!(read!(self.0), unsafe { self.0.add(1).read() });
    }
}"#;
        let expected = [
            (3, "initial".into()),
            (6, "DerefOfRawPointer".into()),
            (10, "add".into()),
            (10, "read".into()),
        ];
        assert_eq!(analyze(code), expected);
        assert_eq!(analyze(&code.replace("unsafe ", "")), expected);
    }
}
