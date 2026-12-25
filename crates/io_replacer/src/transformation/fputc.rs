use rustc_ast::Expr;
use rustc_ast_pretty::pprust;
use utils::expr;

use super::{
    stream_ty::*,
    visitor::{IndicatorCheck, TransformVisitor},
};

impl TransformVisitor<'_, '_, '_> {
    pub(super) fn transform_fputc<S: StreamExpr>(
        &self,
        stream: &S,
        c: &Expr,
        ic: IndicatorCheck<'_>,
    ) -> Expr {
        let writer = stream.borrow_for(StreamTrait::Write);
        let c = pprust::expr_to_string(c);
        self.write_result(ic, format!("::proctor_libc::fputc({c}, {writer})"), stream)
    }

    pub(super) fn transform_fputwc<S: StreamExpr>(
        &self,
        stream: &S,
        c: &Expr,
        ic: IndicatorCheck<'_>,
    ) -> Expr {
        let writer = stream.borrow_for(StreamTrait::Write);
        let c = pprust::expr_to_string(c);
        let on_error = self.error_handling_no_eof(ic, stream);
        expr!(
            r#"{{
            use std::io::Write;
            let ___c = {c};
            match write!({writer}, "{{}}", std::char::from_u32(___c as u32).unwrap()) {{
                Ok(()) => ___c,
                Err(_) => {{ {on_error} -1 }}
            }}
        }}"#
        )
    }
}
