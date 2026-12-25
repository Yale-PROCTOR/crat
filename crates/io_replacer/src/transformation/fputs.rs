use rustc_ast::Expr;

use super::{
    stream_ty::*,
    visitor::{IndicatorCheck, TransformVisitor},
};

impl TransformVisitor<'_, '_, '_> {
    pub(super) fn transform_fputs<S: StreamExpr>(
        &self,
        stream: &S,
        s: &Expr,
        ic: IndicatorCheck<'_>,
    ) -> Expr {
        let writer = stream.borrow_for(StreamTrait::Write);
        let s = self.c_string_bytes(s);
        self.write_result(ic, format!("::proctor_libc::fputs({s}, {writer})"), stream)
    }

    pub(super) fn transform_puts(&self, s: &Expr, ic: IndicatorCheck<'_>) -> Expr {
        let s = self.c_string_bytes(s);
        self.write_result(ic, format!("::proctor_libc::puts({s})"), &StdExpr::stdout())
    }
}
