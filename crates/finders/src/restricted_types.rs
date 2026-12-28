use rustc_hir::{
    self as hir, LangItem,
    def_id::DefId,
    intravisit::{self, Visitor},
};
use rustc_middle::{
    hir::nested_filter,
    ty::{self, TyCtxt},
};
use rustc_span::{Span, sym};

pub fn find(tcx: TyCtxt<'_>) -> Vec<(Span, &'static str)> {
    let mut visitor = RestrictedTypes {
        tcx,
        findings: Vec::new(),
    };
    tcx.hir_visit_all_item_likes_in_crate(&mut visitor);
    visitor
        .findings
        .sort_by_key(|(span, name)| (span.lo(), *name));
    visitor
        .findings
        .dedup_by_key(|(span, name)| (span.lo(), *name));
    visitor.findings
}

struct RestrictedTypes<'tcx> {
    tcx: TyCtxt<'tcx>,
    findings: Vec<(Span, &'static str)>,
}

impl RestrictedTypes<'_> {
    fn check(&mut self, id: DefId, span: Span, start: usize) {
        let name = if self.tcx.is_diagnostic_item(sym::NonNull, id) {
            "NonNull"
        } else if self.tcx.is_lang_item(id, LangItem::MaybeUninit) {
            "MaybeUninit"
        } else {
            return;
        };
        // Prefer an explicit path or the innermost call that produced the type.
        if !self.findings[start..].iter().any(|&(_, ty)| ty == name) {
            self.findings.push((span.source_callsite(), name));
        }
    }
}

impl<'tcx> Visitor<'tcx> for RestrictedTypes<'tcx> {
    type NestedFilter = nested_filter::OnlyBodies;

    fn maybe_tcx(&mut self) -> Self::MaybeTyCtxt {
        self.tcx
    }

    fn visit_path(&mut self, path: &hir::Path<'tcx>, _: hir::HirId) {
        if let Some(id) = path.res.opt_def_id() {
            self.check(id, path.span, self.findings.len());
        }
        intravisit::walk_path(self, path);
    }

    fn visit_expr(&mut self, expr: &'tcx hir::Expr<'tcx>) {
        let start = self.findings.len();
        intravisit::walk_expr(self, expr);
        // Inferred results such as Box::new_uninit() need no explicit type path.
        // Walk type arguments, leaving the private fields of containers alone.
        if matches!(
            expr.kind,
            hir::ExprKind::Call(..) | hir::ExprKind::MethodCall(..)
        ) {
            let result = self.tcx.typeck(expr.hir_id.owner).expr_ty(expr);
            for ty in result.walk().filter_map(|arg| arg.as_type()) {
                if let ty::Adt(adt, _) = ty.kind() {
                    self.check(adt.did(), expr.span, start);
                }
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use utils::compilation::run_compiler_on_str;

    use super::*;

    fn analyze(code: &str) -> Vec<(usize, &'static str)> {
        run_compiler_on_str(code, |tcx| {
            find(tcx)
                .into_iter()
                .map(|(span, name)| (tcx.sess.source_map().lookup_char_pos(span.lo()).line, name))
                .collect()
        })
        .unwrap()
    }

    #[test]
    fn reports_one_explicit_cast_instead_of_each_enclosing_call() {
        let findings = analyze(
            r#"unsafe fn move_bytes(data: *mut u8, n: usize) {
    let bytes = core::slice::from_raw_parts_mut(
        data.cast::<core::mem::MaybeUninit<u8>>(), n);
    bytes.copy_within(..1, 1);
}"#,
        );
        assert_eq!(findings, [(3, "MaybeUninit")]);
    }

    #[test]
    fn resolves_imports_nested_paths_and_constructors() {
        let findings = analyze(
            r#"use std::ptr::NonNull as Ptr;
struct Entry<T> { value: Option<core::mem::MaybeUninit<T>> }
type Link = Option<Ptr<u8>>;
fn make() {
    let _ = Ptr::<u8>::dangling();
    let _ = std::mem::MaybeUninit::<i32>::uninit();
}"#,
        );
        assert_eq!(
            findings,
            [
                (1, "NonNull"),
                (2, "MaybeUninit"),
                (3, "NonNull"),
                (5, "NonNull"),
                (6, "MaybeUninit"),
            ]
        );
    }

    #[test]
    fn finds_inferred_results_and_reports_macro_invocations() {
        let findings = analyze(
            r#"macro_rules! ptr { () => { core::ptr::NonNull::<u8>::dangling() } }
mod nested {
    pub fn run(v: &mut Vec<u8>) {
        let _ = ptr!();
        let _ = Box::<u8>::new_uninit();
        let _ = v.spare_capacity_mut();
    }
}"#,
        );
        assert_eq!(
            findings,
            [(4, "NonNull"), (5, "MaybeUninit"), (6, "MaybeUninit")]
        );
    }

    #[test]
    fn allows_unrelated_names_raw_pointers_and_ordinary_containers() {
        assert!(
            analyze(
                r#"struct NonNull(*mut u8);
type MaybeUninit = Option<NonNull>;
// std::mem::MaybeUninit
fn make() -> Vec<MaybeUninit> {
    let _ = "core::ptr::NonNull";
    vec![Some(NonNull(std::ptr::null_mut()))]
}"#
            )
            .is_empty()
        );
    }
}
