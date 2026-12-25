use std::{fmt::Write as _, ops::Deref};

use rustc_ast::*;
use rustc_ast_pretty::pprust;
use rustc_hir as hir;
use rustc_middle::ty::{IntTy, TyCtxt, TyKind, UintTy};
use utils::{
    expr,
    file::fprintf::{self, Conversion, FlagChar, Width},
};

use super::{
    likely_lit::LikelyLit,
    stream_ty::*,
    visitor::{IndicatorCheck, TransformVisitor},
};

pub(super) fn needs_native_printf<'tcx>(
    tcx: TyCtxt<'tcx>,
    name: &str,
    args: &[hir::Expr<'tcx>],
) -> bool {
    if name.starts_with('v') {
        return true;
    }
    let index = usize::from(name == "fprintf");
    let Some(fmt) = args.get(index) else { return true };
    let typeck = tcx.typeck(fmt.hir_id.owner);
    // An interpreter can pass its entire argument stack as machine words.
    // Literal integer arguments are typed, but an integer-derived format
    // pointer gives us no way to distinguish numbers from string addresses.
    let mut inner = fmt;
    while let hir::ExprKind::Cast(src, _) = inner.kind {
        if typeck.expr_ty(src).is_integral() {
            return true;
        }
        inner = src;
    }
    if matches!(inner.kind, hir::ExprKind::Lit(_)) {
        return false;
    }
    args[index + 1..].iter().any(|arg| {
        let ty = typeck.expr_ty(arg);
        !ty.is_numeric() && !ty.is_raw_ptr()
    })
}

impl TransformVisitor<'_, '_, '_> {
    pub(super) fn transform_fprintf<S: StreamExpr, E: Deref<Target = Expr>>(
        &self,
        stream: &S,
        fmt: &Expr,
        args: &[E],
        ctx: FprintfCtx<'_>,
    ) -> Expr {
        let literal = match LikelyLit::from_expr(fmt) {
            LikelyLit::Lit(lit) => Some(lit),
            LikelyLit::Path(span) => self
                .hir
                .bound_span_to_loc
                .get(&span)
                .and_then(|loc| self.hir.loc_to_binding_span.get(loc))
                .and_then(|span| self.analysis_res.static_span_to_lit.get(span))
                .copied(),
            _ => None,
        };
        let mut specs = vec![];
        if let Some(lit) = literal {
            let buf = utils::unescape_byte_str(lit.as_str());
            if ctx.wide {
                let buf = buf
                    .chunks_exact(4)
                    .map(|c| {
                        u32::from_le_bytes(c.try_into().unwrap())
                            .try_into()
                            .unwrap()
                    })
                    .collect::<Vec<_>>();
                return self.transform_fprintf_lit(stream, &buf, args, ctx);
            }
            let buf = buf.split(|b| *b == 0).next().unwrap();
            if !buf.contains(&b'$') {
                specs = fprintf::parse_specs(buf);
                if std::str::from_utf8(buf).is_ok()
                    && specs.iter().all(|spec| {
                        matches!(
                            spec.conversion,
                            Conversion::Int
                                | Conversion::Unsigned
                                | Conversion::Str
                                | Conversion::Percent
                        ) && spec.flags.is_empty()
                            && spec.width.is_none()
                            && spec.precision.is_none()
                    })
                    && args.len()
                        == specs
                            .iter()
                            .filter(|spec| spec.conversion != Conversion::Percent)
                            .count()
                {
                    return self.transform_fprintf_lit(stream, buf, args, ctx);
                }
            }
        }

        let mut conversions = vec![];
        for spec in specs {
            if spec.width == Some(Width::Asterisk) {
                conversions.push(None);
            }
            if spec.precision == Some(Width::Asterisk) {
                conversions.push(None);
            }
            if spec.conversion != Conversion::Percent {
                conversions.push(Some(spec));
            }
        }
        let mut setup = String::new();
        let mut arguments = String::new();
        for (i, arg) in args.iter().enumerate() {
            let spec = conversions.get(i).and_then(Option::as_ref);
            let next = conversions.get(i + 1).and_then(Option::as_ref);
            let code = pprust::expr_to_string(arg);
            let arg = if next.is_some_and(|s| {
                s.conversion == Conversion::Str && s.precision == Some(Width::Asterisk)
            }) {
                write!(setup, "let ___precision_{i} = ({code}) as i32;").unwrap();
                format!("Int(___precision_{i})")
            } else if spec.is_some_and(|s| s.conversion == Conversion::Pointer) {
                format!("Pointer(({code}) as usize)")
            } else if let Some(spec) = spec
                && spec.conversion == Conversion::Str
            {
                let bytes = match spec.precision {
                    None => self.c_string_bytes(arg),
                    Some(width) => self.signed_byte_slice(arg).unwrap_or_else(|| {
                        let limit = match width {
                            Width::Decimal(n) => format!("{n}usize"),
                            Width::Asterisk => format!("___precision_{} as usize", i - 1),
                        };
                        // A precision-bounded %s may have no terminator. The
                        // allocation can also end at a NUL before the limit.
                        format!(
                            "{{
                            let ___p = ({code}) as *const i8;
                            let mut ___n = 0;
                            while ___n < {limit} {{
                                ___n += 1;
                                if *___p.add(___n - 1) == 0 {{ break; }}
                            }}
                            if ___n == 0 {{ &[] }} else {{ std::slice::from_raw_parts(___p, ___n) }}
                        }}"
                        )
                    }),
                };
                format!("String({bytes})")
            } else {
                self.printf_argument(arg)
            };
            write!(arguments, "::proctor_libc::Argument::{arg}, ").unwrap();
        }
        let fmt = self.c_string_bytes(fmt);
        let call = if stream.ty() == StreamType::Stdout {
            format!("::proctor_libc::printf({fmt}, &[{arguments}])")
        } else {
            let writer = stream.borrow_for(StreamTrait::Write);
            format!("::proctor_libc::fprintf({writer}, {fmt}, &[{arguments}])")
        };
        let result = self.write_result(ctx.ic, call, stream);
        if setup.is_empty() {
            result
        } else {
            expr!("{{ {setup} {} }}", pprust::expr_to_string(&result))
        }
    }

    fn printf_argument(&self, arg: &Expr) -> String {
        let code = pprust::expr_to_string(arg);
        let hir = self
            .ast_to_hir
            .get_expr(utils::ast::unwrap_paren(arg).id, self.tcx)
            .unwrap();
        let ty = self.tcx.typeck(hir.hir_id.owner).expr_ty(hir);
        match ty.kind() {
            TyKind::Int(IntTy::I64 | IntTy::Isize) => format!("Long(({code}) as i64)"),
            TyKind::Int(_) => format!("Int(({code}) as i32)"),
            TyKind::Uint(UintTy::U64 | UintTy::Usize) => format!("ULong(({code}) as u64)"),
            TyKind::Uint(_) => format!("UInt(({code}) as u32)"),
            TyKind::Float(_) => format!("Double(({code}) as f64)"),
            TyKind::RawPtr(pointee, _) if *pointee == self.tcx.types.i8 => {
                format!("String({})", self.c_string_bytes(arg))
            }
            TyKind::RawPtr(..) => format!("Pointer(({code}) as usize)"),
            _ => format!("LongDouble({code})"),
        }
    }

    pub(super) fn transform_fprintf_lit<S: StreamExpr, E: Deref<Target = Expr>>(
        &self,
        stream: &S,
        buf: &[u8],
        args: &[E],
        ctx: FprintfCtx<'_>,
    ) -> Expr {
        let rsfmt = to_rust_format(buf);
        assert!(args.len() >= rsfmt.casts.len());
        let mut new_args = String::new();
        let mut width_args = String::new();
        for (i, (arg, cast)) in args.iter().zip(rsfmt.casts).enumerate() {
            let width_arg_idx =
                rsfmt
                    .width_args
                    .iter()
                    .enumerate()
                    .find_map(|(width_arg_idx, arg_idx)| {
                        if *arg_idx == i {
                            Some(width_arg_idx)
                        } else {
                            None
                        }
                    });
            let args = if let Some(width_arg_idx) = width_arg_idx {
                write!(width_args, "width{width_arg_idx} = ").unwrap();
                &mut width_args
            } else {
                &mut new_args
            };
            let arg_str = pprust::expr_to_string(arg);
            match cast {
                "&str" => {
                    if self.config.assume_to_str_ok {
                        let arg = self.cstr_to_str_expr(arg);
                        write!(args, "{arg}, ").unwrap();
                    } else {
                        let cstr = self.cstr_expr(arg);
                        write!(
                            args,
                            "{{
    let ___s = {cstr};
    if let Ok(___s) = ___s.to_str() {{
        ___s.to_string()
    }} else {{
        ___s.to_bytes().iter().map(|&_b| _b as char).collect()
    }}
}}, "
                        )
                        .unwrap();
                    }
                }
                "String" => write!(
                    args,
                    "{{
    let mut p: *const u8 = {arg_str} as _;
    let mut s: String = String::new();
    loop {{
        let slice = std::slice::from_raw_parts(p, 4);
        let i = u32::from_le_bytes([slice[0], slice[1], slice[2], slice[3]]);
        if i == 0 {{
            break s;
        }}
        s.push(std::char::from_u32(i).unwrap());
        p = p.offset(4);
    }}
}}, "
                )
                .unwrap(),
                _ => write!(args, "({arg_str}) as {cast}, ").unwrap(),
            }
        }
        let stream_str = stream.borrow_for(StreamTrait::Write);
        if ctx.retval_used {
            expr!(
                "{{
    use std::io::Write;
    let string_to_print = std::fmt::format(format_args!(\"{}\", {}{}));
    match write!({}, \"{{}}\", string_to_print) {{
        Ok(_) => string_to_print.len() as i32,
        Err(_) => {{
            {}
            -1
        }}
    }}
}}",
                rsfmt.format,
                new_args,
                width_args,
                stream_str,
                self.error_handling_no_eof(ctx.ic, stream),
            )
        } else {
            expr!(
                "{{
    use std::io::Write;
    match write!({}, \"{}\", {}{}) {{
        Ok(_) => {{}}
        Err(_) => {{
            {}
        }}
    }}
}}",
                stream_str,
                rsfmt.format,
                new_args,
                width_args,
                self.error_handling_no_eof(ctx.ic, stream),
            )
        }
    }
}

#[derive(Debug, Clone, Copy)]
pub(super) struct FprintfCtx<'a> {
    pub(super) wide: bool,
    pub(super) retval_used: bool,
    pub(super) ic: IndicatorCheck<'a>,
}

#[derive(Debug)]
pub(super) struct RustFormat {
    pub(super) format: String,
    pub(super) casts: Vec<&'static str>,
    pub(super) width_args: Vec<usize>,
}

pub(super) fn to_rust_format(mut remaining: &[u8]) -> RustFormat {
    let mut format = String::new();
    let mut casts = vec![];
    let mut width_count = 0;
    let mut width_args = vec![];
    loop {
        let res = fprintf::parse_format(remaining);
        utils::format_rust_str_from_bytes(&mut format, res.prefix).unwrap();
        if let Some(cs) = res.conversion_spec {
            let mut fmt = String::new();
            let mut conv = String::new();
            let mut minus = false;
            for flag in cs.flags {
                match flag {
                    FlagChar::Apostrophe => todo!(),
                    FlagChar::Minus => minus = true,
                    FlagChar::Plus => fmt.push('+'),
                    FlagChar::Space => todo!(),
                    FlagChar::Hash => fmt.push('#'),
                    FlagChar::Zero => fmt.push('0'),
                }
            }
            if let Some(width) = cs.width {
                if minus {
                    fmt.insert(0, '<');
                } else {
                    fmt.insert(0, '>');
                }
                match width {
                    Width::Asterisk => {
                        write!(fmt, "width{width_count}$").unwrap();
                        width_count += 1;
                        width_args.push(casts.len());
                        casts.push("usize");
                    }
                    Width::Decimal(n) => fmt.push_str(&n.to_string()),
                }
            }
            if let Some(precision) = cs.precision {
                fmt.push('.');
                match precision {
                    Width::Asterisk => {
                        fmt.push('*');
                        casts.push("usize");
                    }
                    Width::Decimal(n) => fmt.push_str(&n.to_string()),
                }
            }
            match cs.conversion {
                Conversion::Int | Conversion::Unsigned | Conversion::Char | Conversion::Str => {}
                Conversion::Octal => fmt.push('o'),
                Conversion::Hexadecimal => fmt.push('x'),
                Conversion::HexadecimalUpper => fmt.push('X'),
                Conversion::Double => {
                    if cs.precision.is_none() {
                        fmt.push_str(".6");
                    }
                }
                Conversion::DoubleExp => fmt.push('e'),
                Conversion::DoubleAuto => {}
                Conversion::DoubleHex => {}
                Conversion::Pointer => fmt.push_str("#x"),
                Conversion::Num | Conversion::C | Conversion::S => unimplemented!(),
                Conversion::Percent => conv = "%".to_string(),
            }
            if conv.is_empty() {
                conv.push('{');
                if !fmt.is_empty() {
                    conv.push(':');
                    conv.push_str(&fmt);
                }
                conv.push('}');
            }
            format.push_str(&conv);
            if let Some(cast) = cs.conversion.ty(cs.length) {
                casts.push(cast);
            }
        }
        if let Some(rem) = res.remaining {
            remaining = rem;
        } else {
            break;
        }
    }
    RustFormat {
        format,
        casts,
        width_args,
    }
}
