use rustc_ast::Expr;
use rustc_ast_pretty::pprust;

impl super::TransformVisitor<'_> {
    pub(super) fn c_number_input(&mut self, input: &Expr) -> String {
        self.c_char_slice(input).unwrap_or_else(|| {
            self.bytemuck = true;
            let input = pprust::expr_to_string(input);
            format!(
                "bytemuck::cast_slice(std::ffi::CStr::from_ptr(({input}) as _).to_bytes_with_nul())"
            )
        })
    }

    pub(super) fn transform_strto(
        &mut self,
        name: &str,
        input: &Expr,
        end: &Expr,
        base: Option<&Expr>,
        source: Option<usize>,
    ) -> Expr {
        let input = self.c_number_input(input);
        let end = pprust::expr_to_string(end);
        let base = base.map_or_else(String::new, |arg| {
            format!(", ({}) as i32", pprust::expr_to_string(arg))
        });
        let update = source.map_or_else(String::new, |num| {
            // Use the same Linux errno values as the pass's errno analysis.
            let errors = if name == "strtod" {
                "Err(::proctor_libc::stdlib::StrtoFloatError::OutOfRange) => 34"
            } else {
                "Err(::proctor_libc::stdlib::StrtoIntError::OutOfRange) => 34,
                 Err(::proctor_libc::stdlib::StrtoIntError::InvalidBase) => 22"
            };
            format!("error{num} = match ___status {{ Ok(()) => 0, {errors} }};")
        });
        utils::expr!(
            "{{
                let ___end: *mut *mut i8 = {end};
                let ((___value, ___rest), ___status) = ::proctor_libc::{name}({input}{base});
                if !___end.is_null() {{
                    *___end = ___rest.as_ptr().cast_mut();
                }}
                {update}
                ___value
            }}"
        )
    }
}
