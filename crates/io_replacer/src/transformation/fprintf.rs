use std::{fmt::Write as _, ops::Deref};

use rustc_ast::{visit::Visitor, *};
use rustc_ast_pretty::pprust;
use rustc_hash::FxHashMap;
use rustc_hir as hir;
use rustc_middle::ty::{IntTy, TyCtxt, TyKind, UintTy};
use rustc_span::{Span, Symbol};
use utils::{
    expr,
    file::{
        api_list,
        fprintf::{self, Conversion, ConversionSpec, LengthMod, Width},
    },
};

use super::{
    hir_ctx::{HirCtx, HirLoc},
    likely_lit::LikelyLit,
    stream_ty::*,
    visitor::{IndicatorCheck, TransformVisitor},
};

pub(super) fn needs_native_printf<'tcx>(
    tcx: TyCtxt<'tcx>,
    hir: &HirCtx,
    name: &str,
    args: &'tcx [hir::Expr<'tcx>],
) -> bool {
    let index = match name {
        "printf" => 0,
        "fprintf" => 1,
        "vprintf" | "vfprintf" | "fwprintf" | "vfwprintf" | "vwprintf" => return true,
        _ => return false,
    };
    let Some(fmt) = args.get(index) else { return true };
    let typeck = tcx.typeck(fmt.hir_id.owner);
    // An interpreter can pass its entire argument stack as machine words.
    // Literal integer arguments are typed, but an integer-derived format
    // pointer gives us no way to distinguish numbers from string addresses.
    let mut inner = fmt.peel_blocks();
    while let hir::ExprKind::Cast(src, _) = inner.kind {
        if typeck.expr_ty(src).is_integral() {
            return true;
        }
        inner = src.peel_blocks();
    }
    if matches!(inner.kind, hir::ExprKind::Lit(_)) {
        return false;
    }
    let args = &args[index + 1..];
    // The address lookup, its key and the arguments may be staged in locals.
    let values = |expr: &'tcx hir::Expr<'tcx>| {
        let expr = expr.peel_blocks();
        let assigned = utils::hir::local_id(expr)
            .into_iter()
            .flat_map(|id| hir.rhs_of_lhs(HirLoc::Local(id)))
            .map(|&(_, id)| tcx.hir_expect_expr(id).peel_blocks());
        std::iter::once(expr).chain(assigned)
    };
    let sources = |exprs: &'tcx [hir::Expr<'tcx>]| {
        exprs
            .iter()
            .flat_map(values)
            .filter_map(|expr| word_source(tcx, expr))
    };
    for mut lookup in values(inner) {
        while let hir::ExprKind::Cast(value, _) = lookup.kind {
            lookup = value.peel_blocks();
        }
        if let hir::ExprKind::Call(_, keys) = lookup.kind
            && sources(keys).any(|key| sources(args).any(|arg| arg == key))
        {
            return true;
        }
    }
    args.iter().any(|arg| {
        let ty = typeck.expr_ty(arg);
        !ty.is_numeric() && !ty.is_raw_ptr()
    })
}

fn word_source<'tcx>(tcx: TyCtxt<'tcx>, expr: &hir::Expr<'tcx>) -> Option<hir::def::Res> {
    use hir::ExprKind as E;
    let ty = tcx.typeck(expr.hir_id.owner).expr_ty(expr);
    if !ty.is_integral() || ty.int_size_and_signed(tcx).0 != tcx.data_layout.pointer_size {
        return None;
    }
    let mut base = match expr.kind {
        E::Cast(value, _) => return word_source(tcx, value),
        E::Call(_, args) => return args.iter().find_map(|arg| word_source(tcx, arg)),
        E::Unary(UnOp::Deref, base) | E::Index(base, ..) => base,
        _ => return None,
    };
    loop {
        base = match base.peel_borrows().kind {
            E::MethodCall(_, receiver, ..) | E::Index(receiver, ..) => receiver,
            E::Path(hir::QPath::Resolved(_, path)) => return Some(path.res),
            _ => return None,
        };
    }
}

#[derive(Debug)]
pub(super) enum PrintfFormat {
    Rust(Vec<u8>),
    Bytes(Vec<ConversionSpec>),
}

// Decide before stream analysis so calls requiring native wide-character
// conversion keep their FILE and all other operations on that stream native.
pub(super) fn collect_formats(krate: &Crate, tcx: TyCtxt<'_>, hir: &mut HirCtx) {
    let mut visitor = FormatVisitor {
        tcx,
        hir,
        statics: FxHashMap::default(),
        calls: vec![],
    };
    visitor.visit_crate(krate);
    let FormatVisitor { statics, calls, .. } = visitor;
    for (span, fmt, wide, arity) in calls {
        let literal = match LikelyLit::from_expr(fmt) {
            LikelyLit::Lit(lit) => Some(lit),
            LikelyLit::Path(span) => hir
                .bound_span_to_loc
                .get(&span)
                .and_then(|loc| hir.loc_to_binding_span.get(loc))
                .and_then(|span| statics.get(span))
                .copied(),
            _ => None,
        };
        let retval_used = hir.retval_used_spans.contains(&span);
        let format = match literal {
            Some(lit) => PrintfFormat::parse(lit, wide, arity, retval_used),
            None if wide => None,
            None => continue,
        };
        if let Some(format) = format {
            hir.printf_formats.insert(fmt.span, format);
        } else {
            hir.native_variadic.insert(span);
        }
    }
}

impl PrintfFormat {
    fn parse(lit: Symbol, wide: bool, arity: usize, retval_used: bool) -> Option<Self> {
        let mut buf = utils::unescape_byte_str(lit.as_str());
        if wide {
            buf = buf
                .chunks_exact(4)
                .map(|c| u32::from_le_bytes(c.try_into().unwrap()))
                .take_while(|&ch| ch != 0)
                .map(|ch| u8::try_from(ch).ok().filter(u8::is_ascii))
                .collect::<Option<_>>()?;
        } else if let Some(end) = buf.iter().position(|&b| b == 0) {
            buf.truncate(end);
        }
        if !wide && needs_wide_conversion(&buf) {
            return None;
        }
        if buf.contains(&b'$') {
            return (!wide).then(|| Self::Bytes(vec![]));
        }
        let specs = fprintf::parse_specs(&buf);
        // wprintf returns a character count. A UTF-8 byte count can differ for %ls.
        let wide_string = wide && !retval_used;
        let simple = std::str::from_utf8(&buf).is_ok()
            && specs.iter().all(|spec| {
                (matches!(
                    spec.conversion,
                    Conversion::Int | Conversion::Unsigned | Conversion::Percent
                ) || (wide_string
                    && spec.conversion == Conversion::Str
                    && spec.length == Some(LengthMod::Long)))
                    && spec.flags.is_empty()
                    && spec.width.is_none()
                    && spec.precision.is_none()
            })
            && arity
                == specs
                    .iter()
                    .filter(|spec| spec.conversion != Conversion::Percent)
                    .count();
        if simple {
            Some(Self::Rust(buf))
        } else if wide {
            None
        } else {
            Some(Self::Bytes(specs))
        }
    }
}

// Check even positional formats, which the static spec parser cannot consume.
fn needs_wide_conversion(buf: &[u8]) -> bool {
    let mut bytes = buf.iter().copied();
    while bytes.any(|b| b == b'%') {
        match bytes.find(|b| *b == b'%' || b.is_ascii_alphabetic()) {
            Some(b'C' | b'S') => return true,
            Some(b'l') if matches!(bytes.next(), Some(b'c' | b's')) => return true,
            _ => {}
        }
    }
    false
}

struct FormatVisitor<'a, 'tcx, 'ast> {
    tcx: TyCtxt<'tcx>,
    hir: &'a HirCtx,
    statics: FxHashMap<Span, Symbol>,
    calls: Vec<(Span, &'ast Expr, bool, usize)>,
}

impl<'ast> Visitor<'ast> for FormatVisitor<'_, '_, 'ast> {
    fn visit_item(&mut self, item: &'ast Item) {
        visit::walk_item(self, item);
        if let ItemKind::Static(box StaticItem {
            ident,
            expr: Some(expr),
            ..
        }) = &item.kind
            && let LikelyLit::Lit(lit) = LikelyLit::from_expr(expr)
        {
            self.statics.insert(ident.span, lit);
        }
    }

    fn visit_expr(&mut self, expr: &'ast Expr) {
        visit::walk_expr(self, expr);
        let ExprKind::Call(_, args) = &expr.kind else { return };
        let Some(id) = self.hir.call_span_to_callee_id.get(&expr.span) else { return };
        let Some(symbol) = utils::ir::def_id_to_symbol(*id, self.tcx) else { return };
        let name = api_list::normalize_api_name(symbol.as_str());
        if matches!(name, "printf" | "fprintf" | "wprintf")
            && !self.hir.native_variadic.contains(&expr.span)
        {
            let index = usize::from(name == "fprintf");
            if let Some(fmt) = args.get(index) {
                self.calls
                    .push((expr.span, fmt, name == "wprintf", args.len() - index - 1));
            }
        }
    }
}

impl TransformVisitor<'_, '_, '_> {
    pub(super) fn transform_fprintf<S: StreamExpr, E: Deref<Target = Expr>>(
        &self,
        stream: &S,
        fmt: &Expr,
        args: &[E],
        ctx: FprintfCtx<'_>,
    ) -> Expr {
        let specs = match self.hir.printf_formats.get(&fmt.span) {
            Some(PrintfFormat::Rust(buf)) => {
                return self.transform_fprintf_lit(stream, buf, args, ctx);
            }
            Some(PrintfFormat::Bytes(specs)) => specs.as_slice(),
            None => &[],
        };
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
        let mut format = String::new();
        let mut new_args = String::new();
        let mut args = args.iter();
        let mut remaining = buf;
        loop {
            let part = fprintf::parse_format(remaining);
            utils::format_rust_str_from_bytes(&mut format, part.prefix).unwrap();
            let Some(spec) = part.conversion_spec else { break };
            remaining = part.remaining.unwrap();
            if spec.conversion == Conversion::Percent {
                format.push('%');
                continue;
            }
            format.push_str("{}");
            let arg_str = pprust::expr_to_string(args.next().unwrap());
            let cast = spec.conversion.ty(spec.length).unwrap();
            match cast {
                "String" => write!(
                    new_args,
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
                _ => write!(new_args, "({arg_str}) as {cast}, ").unwrap(),
            }
        }
        let stream_str = stream.borrow_for(StreamTrait::Write);
        if ctx.retval_used {
            expr!(
                "{{
    use std::io::Write;
    let string_to_print = std::fmt::format(format_args!(\"{}\", {}));
    match write!({}, \"{{}}\", string_to_print) {{
        Ok(_) => string_to_print.len() as i32,
        Err(_) => {{
            {}
            -1
        }}
    }}
}}",
                format,
                new_args,
                stream_str,
                self.error_handling_no_eof(ctx.ic, stream),
            )
        } else {
            expr!(
                "{{
    use std::io::Write;
    match write!({}, \"{}\", {}) {{
        Ok(_) => {{}}
        Err(_) => {{
            {}
        }}
    }}
}}",
                stream_str,
                format,
                new_args,
                self.error_handling_no_eof(ctx.ic, stream),
            )
        }
    }
}

#[derive(Debug, Clone, Copy)]
pub(super) struct FprintfCtx<'a> {
    pub(super) retval_used: bool,
    pub(super) ic: IndicatorCheck<'a>,
}
