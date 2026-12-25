use rustc_ast::{Expr, ptr::P};
use rustc_ast_pretty::pprust;
use rustc_span::def_id::LocalDefId;
use utils::expr;

use super::{
    stream_ty::*,
    visitor::{IndicatorCheck, TransformVisitor},
};

impl TransformVisitor<'_, '_, '_> {
    pub(super) fn transform_binary_io<S: StreamExpr>(
        &self,
        stream: &S,
        name: &str,
        args: &[P<Expr>],
        def_id: LocalDefId,
        ic: IndicatorCheck<'_>,
    ) -> Expr {
        let read = name == "fread";
        let size = pprust::expr_to_string(&args[1]);
        let count = pprust::expr_to_string(&args[2]);
        let result_ty = self.tcx.fn_sig(def_id).skip_binder().skip_binder().output();
        let buf = self.binary_buffer(&args[0], read);
        let result = if read {
            let reader = match stream.ty().unwrapped() {
                StreamType::Stdin => format!("&mut {}", stream.borrow_for(StreamTrait::BufRead)),
                StreamType::BufReader(_) => stream.borrow_for(StreamTrait::BufRead),
                StreamType::Impl(bound) | StreamType::Dyn(bound)
                    if bound.contains(StreamTrait::BufRead) =>
                {
                    stream.borrow_for(StreamTrait::BufRead)
                }
                _ => {
                    // Do not lose read-ahead bytes when the temporary buffer is dropped.
                    let reader = stream.borrow_for(StreamTrait::Read);
                    format!(
                        "&mut std::io::BufReader::new(std::io::Read::take({reader}, ___len as u64))"
                    )
                }
            };
            self.read_result(
                ic,
                format!("::proctor_libc::fread::<u8, _>({buf}, {reader})"),
                "___v < ___len",
            )
        } else {
            let writer = stream.borrow_for(StreamTrait::Write);
            self.write_result(
                ic,
                format!("::proctor_libc::fwrite::<u8, _>({buf}, {writer})"),
                stream,
            )
        };
        let result = pprust::expr_to_string(&result);
        expr!(
            "{{
            let ___size = ({size}) as usize;
            let ___len = ___size * (({count}) as usize);
            ({result}).checked_div(___size).unwrap_or(0) as {result_ty}
        }}"
        )
    }

    fn binary_buffer(&self, ptr: &Expr, read: bool) -> String {
        let (borrow, suffix, pointer) = if read {
            ("&mut ", "_mut", "*mut")
        } else {
            ("&", "", "*const")
        };
        if let Some((array, ty)) = self.array_of_as_ptr(ptr)
            && (ty == self.tcx.types.i8 || ty == self.tcx.types.u8)
        {
            let array = pprust::expr_to_string(array);
            let buf = format!("{borrow}({array})[..___len]");
            if ty == self.tcx.types.u8 {
                return buf;
            }
            self.dependencies.bytemuck.set(true);
            return format!("bytemuck::cast_slice{suffix}({buf})");
        }
        let ptr = pprust::expr_to_string(ptr);
        format!(
            "{{
            let ___ptr = ({ptr}) as {pointer} u8;
            if ___len == 0 {{ {borrow}[] }} else {{
                std::slice::from_raw_parts{suffix}(___ptr, ___len)
            }}
        }}"
        )
    }
}
