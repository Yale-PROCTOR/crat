use rustc_ast::Expr;
use rustc_ast_pretty::pprust;
use utils::expr;

use super::{
    stream_ty::*,
    visitor::{IndicatorCheck, TransformVisitor},
};

impl TransformVisitor<'_, '_, '_> {
    pub(super) fn transform_fflush<S: StreamExpr>(
        &self,
        stream: &S,
        ic: IndicatorCheck<'_>,
    ) -> Expr {
        let writer = stream.borrow_for(StreamTrait::Write);
        let on_error = self.error_handling_no_eof(ic, stream);
        expr!(
            "match std::io::Write::flush({writer}) {{
            Ok(()) => 0,
            Err(_) => {{ {on_error} -1 }}
        }}"
        )
    }

    pub(super) fn transform_fflush_all(&self, original: &Expr) -> Expr {
        // Native fflush(NULL) still owns the flush of any untranslated streams.
        let stdout = self.transform_fflush(&StdExpr::stdout(), IndicatorCheck::default());
        let stderr = self.transform_fflush(&StdExpr::stderr(), IndicatorCheck::default());
        expr!(
            "({}) | ({}) | ({})",
            pprust::expr_to_string(&stdout),
            pprust::expr_to_string(&stderr),
            pprust::expr_to_string(original)
        )
    }
}
