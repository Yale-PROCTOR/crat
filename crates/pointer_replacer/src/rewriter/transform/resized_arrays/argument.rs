use super::*;

impl TransformVisitor<'_, '_> {
    // An argument hoisted into a temporary can borrow the field even if the
    // owner is mutable. Check the whole call, including subsequent arguments.
    pub(super) fn borrowed_field_argument(
        &self,
        local: &hir::LetStmt<'_>,
        access: &hir::Expr<'_>,
        binding: HirId,
    ) -> bool {
        let tcx = self.tcx;
        let hir::ExprKind::Field(..) = access.kind else { return false };
        let [path] = path_uses(tcx, Res::Local(binding))[..] else { return false };
        let Some(call) = parent_expr(tcx, path) else { return false };
        let hir::Node::Stmt(decl) = tcx.parent_hir_node(local.hir_id) else { return false };
        let block = match tcx.parent_hir_node(call.hir_id) {
            hir::Node::Block(block) => block.hir_id,
            hir::Node::Stmt(stmt) => tcx.parent_hir_id(stmt.hir_id),
            _ => return false,
        };
        let result = tcx.typeck(binding.owner).expr_ty(call);
        block == tcx.parent_hir_id(decl.hir_id)
            && (result.is_numeric() || result.is_bool() || result.is_unit())
            && hir_called_local_fn(tcx, call).is_some()
            && self.array_use(path, None)
            && !byte_slice_arrays::captured(tcx, binding)
            && uninterrupted_borrow(tcx, access, call.span.hi(), &[])
    }
}

#[cfg(test)]
mod tests {
    fn rewrite(between: &str) -> String {
        let source = r#"
use core::ffi::c_void;
extern "C" {
    fn realloc(p: *mut c_void, n: usize) -> *mut c_void;
    fn free(p: *mut c_void);
}
struct Buffer { data: *mut i8, count: usize }
fn fail() { std::process::abort(); }
unsafe fn grow(p: *mut i8, n: usize) -> *mut i8 {
    let value = realloc(p as *mut c_void, n) as *mut i8;
    if value.is_null() { fail(); }
    return value;
}
unsafe fn inspect(data: *const i8, count: *mut usize) -> i8 {
    *count += 1;
    *data.add(1)
}
unsafe fn read(b: *mut Buffer) -> i8 {
    (*b).data = grow((*b).data, 2);
    *(*b).data.add(1) = 7;
    let saved = (*b).data;
    BETWEEN
    inspect(saved, &mut (*b).count)
}
unsafe fn run() -> i8 {
    let mut b = Buffer { data: 0 as *mut i8, count: 0 };
    let result = read(&mut b);
    free(b.data as *mut c_void);
    result
}
"#
        .replace("BETWEEN", between);
        let (result, _) = utils::compilation::run_compiler_on_str(&source, |tcx| {
            crate::replace_local_borrows(&crate::Config::default(), tcx)
        })
        .unwrap();
        utils::compilation::run_compiler_on_str(&result, utils::type_check).expect(&result);
        result
    }

    #[test]
    fn hoisted_argument_borrows_resized_field_with_sibling() {
        let code = rewrite("");
        assert!(code.contains("data: Option<Box<[i8]>>"), "{code}");
        assert!(code.contains("try_reserve_exact"), "{code}");
        assert!(code.contains("drop("), "{code}");
        assert!(!code.contains("from_raw_parts"), "{code}");
    }

    #[test]
    fn hoisted_argument_cannot_cross_a_resize() {
        let code = rewrite("if (*b).count != 0 { (*b).data = grow((*b).data, 3); return 0; }");
        assert!(code.contains("data: *mut i8"), "{code}");
    }

    #[test]
    fn hoisted_argument_cannot_cross_a_write() {
        let code = rewrite("*(*b).data.add(1) = 9;");
        assert!(code.contains("data: *mut i8"), "{code}");
    }
}
