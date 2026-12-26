use rustc_ast::Expr;

use super::{
    stream_ty::*,
    visitor::{IndicatorCheck, TransformVisitor},
};

impl TransformVisitor<'_, '_, '_> {
    pub(super) fn transform_fgetc<S: StreamExpr>(
        &self,
        stream: &S,
        ic: IndicatorCheck<'_>,
    ) -> Expr {
        let reader = stream.borrow_for(StreamTrait::Read);
        let read = self.read_result(ic, format!("::proctor_libc::fgetc({reader})"), "___v == -1");
        stream.with_prompt_flush(read)
    }
}
