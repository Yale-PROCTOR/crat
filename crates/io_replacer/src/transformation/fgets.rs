use rustc_ast::Expr;
use rustc_ast_pretty::pprust;
use utils::expr;

use super::{
    stream_ty::*,
    visitor::{IndicatorCheck, TransformVisitor},
};

impl TransformVisitor<'_, '_, '_> {
    pub(super) fn transform_fgets<S: StreamExpr>(
        &self,
        stream: &S,
        s: &Expr,
        n: &Expr,
        ic: IndicatorCheck<'_>,
        as_mut: bool,
    ) -> Expr {
        let reader = stream.borrow_for(StreamTrait::BufRead);
        let n = pprust::expr_to_string(n);
        let buf = if let Some((array, ty)) = self.array_of_as_ptr(s)
            && (ty == self.tcx.types.i8 || ty == self.tcx.types.u8)
        {
            let array = pprust::expr_to_string(array);
            let buf = format!("&mut ({array})[..___len]");
            if ty == self.tcx.types.u8 {
                self.dependencies.bytemuck.set(true);
                format!("bytemuck::cast_slice_mut({buf})")
            } else {
                buf
            }
        } else {
            let s = pprust::expr_to_string(s);
            format!("std::slice::from_raw_parts_mut(({s}) as *mut i8, ___len)")
        };

        let mut setup = String::new();
        let reader = if ic.eof {
            // Count consumed bytes, including embedded NULs, to recognize an
            // unterminated final line without reading an extra byte.
            setup = format!("let mut ___reader = std::io::Read::take({reader}, ___len as u64);");
            "&mut ___reader".to_string()
        } else if matches!(stream.ty().unwrapped(), StreamType::Stdin) {
            format!("&mut {reader}")
        } else {
            reader
        };
        let eof = if ic.eof {
            "___v.as_ref().is_none_or(|s| {
                let remaining = ___reader.limit() as usize;
                remaining > 1 && s[___len - remaining - 1] != 10
            })"
        } else {
            "___len > 1 && ___v.is_none()"
        };
        let result = self.read_result(ic, format!("::proctor_libc::fgets({buf}, {reader})"), eof);
        let result = pprust::expr_to_string(&result);
        let convert = if as_mut {
            "and_then(|s| s.first_mut())"
        } else {
            "map_or(std::ptr::null_mut(), |s| s.as_mut_ptr())"
        };
        stream.with_prompt_flush(expr!(
            "{{
            let ___len = ({n}).max(0) as usize;
            {setup}
            ({result}).{convert}
        }}"
        ))
    }
}
