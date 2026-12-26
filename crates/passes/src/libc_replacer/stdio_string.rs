use rustc_ast::{Expr, ExprKind, NodeId, ptr::P, token};
use rustc_ast_pretty::pprust;
use rustc_hir::{
    self as hir,
    def::{DefKind, Res},
};
use rustc_middle::ty;
use utils::{
    ast::unwrap_cast_and_paren,
    expr,
    file::{
        fprintf::{Conversion, FlagChar, LengthMod, Width, parse_specs},
        scan::Scan,
    },
};

impl super::TransformVisitor<'_> {
    pub(super) fn constant_c_string(&self, arg: &Expr) -> Option<Vec<u8>> {
        let mut value = unwrap_cast_and_paren(arg);
        if let ExprKind::MethodCall(call) = &value.kind
            && call.seg.ident.as_str() == "as_ptr"
        {
            value = unwrap_cast_and_paren(&call.receiver);
        }
        let mut bytes = if let ExprKind::Lit(lit) = &value.kind
            && lit.kind == token::LitKind::ByteStr
        {
            utils::unescape_byte_str(lit.symbol.as_str())
        } else {
            // C2Rust also emits string constants as signed byte arrays.
            let tcx = self.tcx;
            let expr = self.ast_to_hir.get_expr(value.id, tcx)?;
            let hir::ExprKind::Path(hir::QPath::Resolved(_, path)) = expr.kind else { return None };
            let Res::Def(DefKind::Const, def) = path.res else { return None };
            let ty::Array(elem, _) = tcx.typeck(expr.hir_id.owner).expr_ty(expr).kind() else {
                return None;
            };
            if *elem != tcx.types.i8 && *elem != tcx.types.u8 {
                return None;
            }
            let alloc = tcx.const_eval_poly_to_alloc(def).ok()?;
            let data = tcx.global_alloc(alloc.alloc_id).unwrap_memory().inner();
            data.get_bytes_strip_provenance(&tcx, (rustc_abi::Size::ZERO..data.size()).into())
                .ok()?
                .to_vec()
        };
        bytes.truncate(bytes.iter().position(|&b| b == 0)?);
        Some(bytes)
    }

    fn print_arguments(&mut self, fmt: &Expr, args: &[P<Expr>]) -> Option<(String, String)> {
        let format = self.constant_c_string(fmt)?;
        // Positional arguments (including *m$ widths) need a different
        // argument order. Ordinary dollar signs in the text are literals.
        let mut bytes = format.iter().copied();
        while bytes.any(|b| b == b'%') {
            if bytes.find(|&b| b == b'%' || b == b'$' || b.is_ascii_alphabetic()) == Some(b'$') {
                return None;
            }
        }
        let mut args = args.iter();
        let mut values = Vec::new();
        for spec in parse_specs(&format) {
            if spec.flags.contains(&FlagChar::Apostrophe)
                || spec.length == Some(LengthMod::LongDouble)
            {
                return None;
            }
            for width in [spec.width, spec.precision] {
                if width == Some(Width::Asterisk) {
                    let arg = pprust::expr_to_string(args.next()?);
                    values.push(format!("::proctor_libc::Argument::Int(({arg}) as i32)"));
                }
            }
            if spec.conversion == Conversion::Percent {
                continue;
            }
            let arg = args.next()?;
            let code = pprust::expr_to_string(arg);
            let value = match spec.conversion {
                Conversion::Str if spec.length.is_none() => {
                    format!("String({})", self.c_char_slice(arg)?)
                }
                Conversion::Char if spec.length.is_none() => format!("Int(({code}) as i32)"),
                Conversion::Int => format!("Long(({code}) as i64)"),
                Conversion::Unsigned
                | Conversion::Octal
                | Conversion::Hexadecimal
                | Conversion::HexadecimalUpper => format!("ULong(({code}) as u64)"),
                Conversion::Double
                | Conversion::DoubleExp
                | Conversion::DoubleAuto
                | Conversion::DoubleHex => format!("Double(({code}) as f64)"),
                Conversion::Pointer => format!("Pointer(({code}) as usize)"),
                _ => return None,
            };
            values.push(format!("::proctor_libc::Argument::{value}"));
        }
        if args.next().is_some() {
            return None;
        }
        Some((self.c_char_slice(fmt)?, values.join(", ")))
    }

    pub(super) fn transform_perror(&mut self, arg: &Expr) -> Option<Expr> {
        let prefix = if let Some(bytes) = self.constant_c_string(arg) {
            let mut text = String::from_utf8(bytes).ok()?;
            if !text.is_empty() {
                text.push_str(": ");
            }
            format!("{text:?}")
        } else {
            let bytes = self.c_byte_slice(arg)?;
            format!(
                r#"{{
                let ___prefix = ::std::ffi::CStr::from_bytes_until_nul({bytes})
                    .map(|s| s.to_bytes()).unwrap_or_default();
                let mut ___text = ::std::string::String::from_utf8_lossy(___prefix).into_owned();
                if !___text.is_empty() {{ ___text.push_str(": "); }}
                ___text
            }}"#
            )
        };
        Some(expr!(
            r#"{{
                let ___error = ::std::io::Error::last_os_error().to_string();
                eprintln!("{{}}{{}}", {prefix}, ___error.split(" (os error ").next().unwrap());
            }}"#
        ))
    }

    pub(super) fn transform_gnu_error(&mut self, args: &[P<Expr>]) -> Option<Expr> {
        let [status, errnum, fmt, args @ ..] = args else { return None };
        let status = pprust::expr_to_string(status);
        let errnum = pprust::expr_to_string(errnum);
        let (fmt, values) = self.print_arguments(fmt, args)?;
        // GNU error takes an explicit error number and returns on status zero.
        // A string argument can borrow a temporary CString. Keep the argument
        // expressions alive until fprintf has consumed all of them.
        Some(expr!(
            r#"{{
                let ___status = {status};
                let ___errnum = {errnum};
                match [{values}] {{
                    ___args => {{
                        let _ = ::std::io::Write::flush(&mut ::std::io::stdout());
                        let ___program = ::std::env::args_os().next().unwrap_or_default();
                        let mut ___stderr = ::std::io::stderr().lock();
                        let _ = ::std::io::Write::write_all(&mut ___stderr, ___program.as_encoded_bytes());
                        let _ = ::std::io::Write::write_all(&mut ___stderr, b": ");
                        let _ = ::proctor_libc::fprintf(&mut ___stderr, {fmt}, &___args);
                        if ___errnum != 0 {{
                            let ___error = ::std::io::Error::from_raw_os_error(___errnum).to_string();
                            let ___text = ___error.split(" (os error ").next().unwrap();
                            let _ = ::std::io::Write::write_all(&mut ___stderr, b": ");
                            let _ = ::std::io::Write::write_all(&mut ___stderr, ___text.as_bytes());
                        }}
                        let _ = ::std::io::Write::write_all(&mut ___stderr, b"\n");
                    }}
                }}
                if ___status != 0 {{ ::std::process::exit(___status); }}
            }}"#
        ))
    }

    pub(super) fn transform_err(
        &mut self,
        id: NodeId,
        args: &[P<Expr>],
        with_errno: bool,
    ) -> Option<Expr> {
        let [status, fmt, args @ ..] = args else { return None };
        let status = pprust::expr_to_string(status);
        let (fmt, values) = self.print_arguments(fmt, args)?;
        // errno must be read before the first write. Rust's Display appends
        // an OS error number that err(3) omits.
        let (capture, suffix) = if with_errno {
            let error =
                super::unix::preceding_exec_error(self.tcx, *self.ast_to_hir.local_map.get(&id)?)
                    .unwrap_or_else(|| "::std::io::Error::last_os_error()".to_owned());
            (
                format!("let ___error = {error}.to_string();"),
                r#"eprintln!(": {}", ___error.split(" (os error ").next().unwrap());"#,
            )
        } else {
            (String::new(), "eprintln!();")
        };
        Some(expr!(
            r#"{{
            {capture}
            let ___status = {status};
            let ___program = ::std::env::args().next().unwrap_or_default();
            eprint!("{{}}: ", ___program.rsplit('/').next().unwrap());
            let _ = ::proctor_libc::fprintf(&mut ::std::io::stderr(), {fmt}, &[{values}]);
            {suffix}
            ::std::process::exit(___status)
        }}"#
        ))
    }

    pub(super) fn transform_string_print(&mut self, name: &str, args: &[P<Expr>]) -> Option<Expr> {
        let (dst, size, fmt, args) = match (name, args) {
            ("sprintf", [dst, fmt, args @ ..]) => (dst, None, fmt, args),
            ("snprintf", [dst, size, fmt, args @ ..]) => (dst, Some(size), fmt, args),
            _ => return None,
        };
        let dst = self.c_byte_slice_mut(dst)?;
        let (fmt, values) = self.print_arguments(fmt, args)?;
        let copy = if let Some(size) = size {
            let size = pprust::expr_to_string(size);
            format!(
                "let ___size = ({size}) as usize;
                 let ___dst = {dst};
                 let ___capacity = ___size.min(___dst.len());
                 if ___capacity != 0 {{
                     let ___len = ___bytes.len().min(___capacity - 1);
                     ___dst[..___len].copy_from_slice(&___bytes[..___len]);
                     ___dst[___len] = 0;
                 }}"
            )
        } else {
            format!(
                "let ___dst = {dst};
                 ___dst[..___bytes.len()].copy_from_slice(&___bytes);
                 ___dst[___bytes.len()] = 0;"
            )
        };
        Some(expr!(
            "{{
                let mut ___bytes = Vec::new();
                let (___count, _) = ::proctor_libc::fprintf(&mut ___bytes, {fmt}, &[{values}]);
                {copy}
                ___count
            }}"
        ))
    }

    pub(super) fn transform_sscanf(&mut self, id: NodeId, args: &[P<Expr>]) -> Option<Expr> {
        let call = self.ast_to_hir.get_expr(id, self.tcx)?;
        let rustc_hir::ExprKind::Call(_, hir_args) = call.kind else { return None };
        let scan = Scan::new(self.tcx, "sscanf", hir_args)?;
        let input = self.c_byte_slice(&args[0])?;
        let (call, bytemuck) = scan.call("sscanf", format!("&({input})[..]"), &args[2..]);
        self.bytemuck |= bytemuck;
        Some(call)
    }
}
