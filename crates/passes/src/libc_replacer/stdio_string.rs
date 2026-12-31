use rustc_ast::{Expr, ExprKind, LocalKind, NodeId, Stmt, StmtKind, ptr::P, token};
use rustc_ast_pretty::pprust;
use rustc_hir::{
    self as hir,
    def::{DefKind, Res},
};
use rustc_middle::ty;
use utils::{
    ast::{unwrap_cast_and_paren, unwrap_paren},
    expr,
    file::{
        fprintf::{
            Conversion, FlagChar, ForwardedFormat, LengthMod, Width, integer_argument,
            try_parse_specs,
        },
        scan::{Scan, literal_format},
    },
};

// The I/O pass emits only the error indicators that the program observes.
// A later flush cannot reveal an earlier failed write, even on stderr.
#[derive(Default)]
pub(super) struct StreamErrors {
    stdout: bool,
    stderr: bool,
    discarded: bool,
}

impl StreamErrors {
    pub(super) fn collect(tcx: ty::TyCtxt<'_>) -> Self {
        let mut errors = Self::default();
        for item in tcx.hir_free_items() {
            let id = item.owner_id.to_def_id();
            if !tcx.is_mutable_static(id) || !tcx.visibility(id).is_public() {
                continue;
            }
            let ty = tcx.type_of(id).instantiate_identity();
            match tcx.def_path_str(id).as_str() {
                "c_lib::STDOUT_ERROR" => errors.stdout = ty == tcx.types.i32,
                "c_lib::STDERR_ERROR" => errors.stderr = ty == tcx.types.i32,
                "c_lib::STDOUT_DISCARDED" => errors.discarded = ty == tcx.types.bool,
                _ => {}
            }
        }
        errors
    }
}

impl<'tcx> super::TransformVisitor<'tcx> {
    // A helper can return a borrowed string that pointer immediately turns
    // back into a raw temporary to end the borrow. Recover consecutive,
    // single-use temporaries in argument order so typed_values can release
    // an earlier borrow before the same owner is used again.
    pub(super) fn inline_diagnostic_strings(
        &mut self,
        before: &[Stmt],
        call: &mut Expr,
    ) -> Option<usize> {
        let ExprKind::Call(_, args) = &mut call.kind else { return None };
        let [status, errno, fmt, values @ ..] = args.as_mut_slice() else { return None };
        let first = values.first()?;
        let tcx = self.tcx;
        let hir_call = self.ast_to_hir.get_expr(call.id, tcx)?;
        if utils::hir::foreign_name(tcx, hir_call)?.as_str() != "error"
            || !matches!(unwrap_cast_and_paren(status).kind, ExprKind::Lit(_))
            || !matches!(unwrap_cast_and_paren(errno).kind, ExprKind::Lit(_))
            || utils::ast::has_side_effects(fmt)
        {
            return None;
        }
        let initializer = |stmt: &Stmt, arg: &Expr| {
            let StmtKind::Let(local) = &stmt.kind else { return None };
            let LocalKind::Init(init) = &local.kind else { return None };
            let read = self.ast_to_hir.get_expr(arg.id, tcx)?;
            let id = super::local_id(read)?;
            if self.ast_to_hir.get_let_stmt(local.id, tcx)?.pat.hir_id != id
                || self.uses.locals.get(&id)? != &[read.hir_id]
            {
                return None;
            }
            let (receiver, _) = utils::ir::array_of_as_ptr(init, &self.ast_to_hir, tcx)?;
            let helper = self.ast_to_hir.get_expr(receiver.id, tcx)?;
            (matches!(helper.kind, hir::ExprKind::Call(..))
                && tcx.typeck(id.owner).expr_ty(helper).is_ref())
            .then(|| init.clone())
        };
        let count = before
            .iter()
            .rev()
            .take(values.len())
            .position(|stmt| initializer(stmt, first).is_some())?
            + 1;
        let mut inlined = values.to_vec();
        for (arg, stmt) in inlined.iter_mut().zip(&before[before.len() - count..]) {
            *arg = initializer(stmt, arg)?;
        }
        // Leave native calls and their temporaries intact if a conversion
        // or the format cannot be recovered.
        let bytemuck = self.bytemuck;
        let typed = self.print_arguments(fmt, &inlined);
        self.bytemuck = bytemuck;
        typed?;
        values.swap_with_slice(&mut inlined);
        Some(count)
    }

    pub(super) fn constant_c_string(&self, arg: &Expr) -> Option<Vec<u8>> {
        let value = utils::ir::bytes::byte_string_source(arg);
        let mut bytes = if let ExprKind::Lit(lit) = &value.kind
            && lit.kind == token::LitKind::ByteStr
        {
            utils::unescape_byte_str(lit.symbol.as_str())
        } else {
            // C2Rust also emits string constants as signed byte arrays.
            let tcx = self.tcx;
            let expr = self.ast_to_hir.get_expr(value.id, tcx)?;
            let ty::Array(elem, _) = tcx.typeck(expr.hir_id.owner).expr_ty(expr).kind() else {
                return None;
            };
            if *elem != tcx.types.i8 && *elem != tcx.types.u8 {
                return None;
            }
            match expr.kind {
                hir::ExprKind::Array(values) => values
                    .iter()
                    .map(|v| {
                        let mut e = v;
                        while let hir::ExprKind::Cast(inner, _) = e.kind {
                            e = inner;
                        }
                        let hir::ExprKind::Lit(lit) = e.kind else { return None };
                        match lit.node {
                            rustc_ast::LitKind::Byte(b) => Some(b),
                            rustc_ast::LitKind::Int(n, _) => Some(n.0 as u8),
                            _ => None,
                        }
                    })
                    .collect::<Option<Vec<_>>>()?,
                hir::ExprKind::Path(hir::QPath::Resolved(_, path)) => {
                    let Res::Def(DefKind::Const, def) = path.res else { return None };
                    let alloc = tcx.const_eval_poly_to_alloc(def).ok()?;
                    let data = tcx.global_alloc(alloc.alloc_id).unwrap_memory().inner();
                    data.get_bytes_strip_provenance(
                        &tcx,
                        (rustc_abi::Size::ZERO..data.size()).into(),
                    )
                    .ok()?
                    .to_vec()
                }
                _ => return None,
            }
        };
        bytes.truncate(bytes.iter().position(|&b| b == 0)?);
        Some(bytes)
    }

    fn local_format(&self, local: &hir::Expr<'tcx>) -> Option<&'tcx hir::Expr<'tcx>> {
        let tcx = self.tcx;
        let id = super::local_id(local)?;
        let mut source = None;
        for value in utils::hir::local_values(tcx, id, self.uses.locals.get(&id)?)? {
            for path in value.reads {
                let expr = utils::hir::parent_expr(tcx, path)?;
                if !matches!(expr.kind, hir::ExprKind::MethodCall(m, _, [], _) if m.ident.as_str() == "as_ptr")
                {
                    return None;
                }
                if path == local.hir_id {
                    source = Some(value.source);
                }
            }
        }
        source
    }

    fn print_arguments(&mut self, fmt: &Expr, args: &[P<Expr>]) -> Option<(String, String)> {
        // Use the assignment reaching this call to infer the argument types.
        // Read the actual slice here so conditional selection happens only once.
        if let Some((receiver, _)) = utils::ir::array_of_as_ptr(fmt, &self.ast_to_hir, self.tcx)
            && let Some(local) = self.ast_to_hir.get_expr(receiver.id, self.tcx)
            && let Some(id) = super::local_id(local)
        {
            if let Some(&format) = self.forwarded_formats.get(&id) {
                let values = match format {
                    ForwardedFormat::SameSpecs(text) => self.typed_values(text, args, Some(&[]))?,
                    ForwardedFormat::Integers => args
                        .iter()
                        .map(|arg| {
                            let e = self.ast_to_hir.get_expr(arg.id, self.tcx)?;
                            let ty = self.tcx.typeck(e.hir_id.owner).expr_ty(e);
                            let value = integer_argument(ty, &pprust::expr_to_string(arg))?;
                            Some(format!("::proctor_libc::Argument::{value}"))
                        })
                        .collect::<Option<Vec<_>>>()?
                        .join(", "),
                };
                return Some((self.c_char_slice(fmt)?, values));
            }
            let source = self.local_format(local)?;
            let mut infer = |expr: &'tcx hir::Expr<'tcx>| {
                let lit = literal_format(self.tcx, expr)?;
                self.typed_values(&lit[..lit.iter().position(|&b| b == 0)?], args, None)
            };
            let values = if let hir::ExprKind::If(_, a, Some(b)) = source.kind {
                let hir::ExprKind::Block(a, _) = a.kind else { return None };
                let hir::ExprKind::Block(b, _) = b.kind else { return None };
                let values = infer(a.expr?)?;
                if values != infer(b.expr?)? {
                    return None;
                }
                values
            } else {
                infer(source)?
            };
            return Some((self.c_char_slice(fmt)?, values));
        }
        // Different literal messages may use the same sequence of conversions.
        if let ExprKind::If(cond, yes, Some(no)) = &unwrap_cast_and_paren(fmt).kind
            && let ExprKind::Block(no, None) = &no.kind
            && !utils::ast::has_side_effects(cond)
        {
            let [a] = yes.stmts.as_slice() else { return None };
            let [b] = no.stmts.as_slice() else { return None };
            let (rustc_ast::StmtKind::Expr(a), rustc_ast::StmtKind::Expr(b)) = (&a.kind, &b.kind)
            else {
                return None;
            };
            let (_, args_a) = self.typed_arguments(a, args, None)?;
            let (_, args_b) = self.typed_arguments(b, args, None)?;
            if args_a != args_b {
                return None;
            }
            return Some((self.c_char_slice(fmt)?, args_a));
        }
        self.typed_arguments(fmt, args, None)
    }

    pub(super) fn typed_arguments(
        &mut self,
        fmt: &Expr,
        args: &[P<Expr>],
        fixed: Option<&[P<Expr>]>,
    ) -> Option<(String, String)> {
        // A prior pointer conversion may already pass the literal as an
        // i8 slice. Inspect the bytes before that sign-only conversion.
        let fmt = if let ExprKind::Call(f, args) = &fmt.kind
            && let [bytes] = args.as_slice()
            && let Some(func) = self.ast_to_hir.get_expr(f.id, self.tcx)
            && let ty::FnDef(def, _) = self.tcx.typeck(func.hir_id.owner).expr_ty(func).kind()
            && self.tcx.crate_name(def.krate).as_str() == "bytemuck"
            && self.tcx.item_name(*def).as_str() == "cast_slice"
        {
            bytes
        } else {
            fmt
        };
        let format = self.constant_c_string(fmt)?;
        let values = self.typed_values(&format, args, fixed)?;
        Some((self.c_char_slice(fmt)?, values))
    }

    fn typed_values(
        &mut self,
        format: &[u8],
        args: &[P<Expr>],
        fixed: Option<&[P<Expr>]>,
    ) -> Option<String> {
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
        for spec in try_parse_specs(format)? {
            if spec.flags.contains(&FlagChar::Apostrophe)
                || spec.length == Some(LengthMod::LongDouble)
            {
                return None;
            }
            for width in [spec.width, spec.precision] {
                if width == Some(Width::Asterisk) {
                    let arg = args.next()?;
                    if fixed.is_some() {
                        let e = self.ast_to_hir.get_expr(arg.id, self.tcx)?;
                        if self.tcx.typeck(e.hir_id.owner).expr_ty(e) != self.tcx.types.i32 {
                            return None;
                        }
                    }
                    let arg = pprust::expr_to_string(arg);
                    values.push(format!("::proctor_libc::Argument::Int(({arg}) as i32)"));
                }
            }
            if spec.conversion == Conversion::Percent {
                continue;
            }
            let arg = args.next()?;
            if let Some(fixed) = fixed {
                let e = self.ast_to_hir.get_expr(arg.id, self.tcx)?;
                let ty = self.tcx.typeck(e.hir_id.owner).expr_ty(e);
                match spec.conversion {
                    Conversion::Str => {
                        if args
                            .as_slice()
                            .iter()
                            .any(|arg| utils::ast::has_side_effects(arg))
                            || self.overlaps_mutable_input(e, fixed)
                        {
                            return None;
                        }
                    }
                    Conversion::Pointer if ty.is_raw_ptr() || ty.is_integral() => {}
                    Conversion::Double
                    | Conversion::DoubleExp
                    | Conversion::DoubleAuto
                    | Conversion::DoubleHex
                        if ty.is_floating_point() => {}
                    Conversion::Char
                    | Conversion::Int
                    | Conversion::Unsigned
                    | Conversion::Octal
                    | Conversion::Hexadecimal
                    | Conversion::HexadecimalUpper
                        if ty.is_integral() => {}
                    _ => return None,
                }
            }
            let code = pprust::expr_to_string(arg);
            let value = match spec.conversion {
                Conversion::Str if spec.length.is_none() => {
                    let slice = self.c_char_slice(arg)?;
                    // Two helpers can return strings from different slots of one
                    // mutable owner. Finish the earlier borrow before the next
                    // argument uses that owner. A bounded %s need not have a NUL.
                    if let Some((receiver, _)) =
                        utils::ir::array_of_as_ptr(arg, &self.ast_to_hir, self.tcx)
                        && let ExprKind::Call(_, inputs) = &unwrap_paren(receiver).kind
                        && let Some(call) = self.ast_to_hir.get_expr(receiver.id, self.tcx)
                        && self.tcx.typeck(call.hir_id.owner).expr_ty(call).is_ref()
                        && args.as_slice().iter().any(|later| {
                            self.ast_to_hir
                                .get_expr(later.id, self.tcx)
                                .is_some_and(|e| self.overlaps_mutable_input(e, inputs))
                        })
                    {
                        if spec.precision.is_some() {
                            return None;
                        }
                        format!("String(&::proctor_libc::strdup({slice}))")
                    } else {
                        format!("String({slice})")
                    }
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
        // Some C callers supply the same pointer twice for one conversion.
        // Only discard trailing arguments whose evaluation is inert.
        if args.any(|arg| {
            if fixed.is_none() {
                return true;
            }
            let mut e = unwrap_cast_and_paren(arg);
            if let ExprKind::MethodCall(c) = &e.kind
                && c.seg.ident.as_str() == "as_ptr"
                && c.args.is_empty()
                && let Some(recv) = self
                    .ast_to_hir
                    .get_expr(unwrap_paren(&c.receiver).id, self.tcx)
                && matches!(
                    self.tcx
                        .typeck(recv.hir_id.owner)
                        .expr_ty(recv)
                        .peel_refs()
                        .kind(),
                    ty::Slice(_) | ty::Array(..)
                )
            {
                e = unwrap_cast_and_paren(&c.receiver);
            }
            !matches!(&e.kind, ExprKind::Path(..) | ExprKind::Lit(..))
        }) {
            return None;
        }
        Some(values.join(", "))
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

    pub(super) fn transform_gnu_error(
        &mut self,
        owner: super::LocalDefId,
        args: &[P<Expr>],
    ) -> Option<Expr> {
        let [status, errnum, fmt, args @ ..] = args else { return None };
        let status = pprust::expr_to_string(status);
        let errnum = pprust::expr_to_string(errnum);
        let (fmt, values) = self.print_arguments(fmt, args)?;
        let mut program = "___program.as_encoded_bytes()".to_owned();
        if let Some(name) = self.error_names.get(&owner) {
            program = format!(
                "::std::ffi::CStr::from_bytes_until_nul(::bytemuck::cast_slice({name}))
                    .map_or({program}, |s| s.to_bytes())"
            );
        }
        let flush = if self.stream_errors.stdout {
            let guard = if self.stream_errors.discarded {
                "!crate::c_lib::STDOUT_DISCARDED &&"
            } else {
                ""
            };
            format!(
                "if {guard} ::std::io::Write::flush(&mut ::std::io::stdout()).is_err() {{
                crate::c_lib::STDOUT_ERROR = 1;
            }}"
            )
        } else {
            "let _ = ::std::io::Write::flush(&mut ::std::io::stdout());".to_owned()
        };
        // Accumulate without short-circuiting any of the diagnostic writes.
        let (start, write, result, finish) = if self.stream_errors.stderr {
            (
                "let mut ___failed = false;",
                "___failed |=",
                ".is_err()",
                "if ___failed { crate::c_lib::STDERR_ERROR = 1; }",
            )
        } else {
            ("", "let _ =", "", "")
        };
        let formatted = if self.stream_errors.stderr {
            ".1.is_err()"
        } else {
            ""
        };
        // GNU error takes an explicit error number and returns on status zero.
        // A string argument can borrow a temporary CString. Keep the argument
        // expressions alive until fprintf has consumed all of them.
        Some(expr!(
            r#"{{
                let ___status = {status};
                let ___errnum = {errnum};
                match [{values}] {{
                    ___args => {{
                        {flush}
                        let ___program = ::std::env::args_os().next().unwrap_or_default();
                        let mut ___stderr = ::std::io::stderr().lock();
                        {start}
                        {write} ::std::io::Write::write_all(&mut ___stderr, {program}){result};
                        {write} ::std::io::Write::write_all(&mut ___stderr, b": "){result};
                        {write} ::proctor_libc::fprintf(&mut ___stderr, {fmt}, &___args){formatted};
                        if ___errnum != 0 {{
                            let ___error = ::std::io::Error::from_raw_os_error(___errnum).to_string();
                            let ___text = ___error.split(" (os error ").next().unwrap();
                            {write} ::std::io::Write::write_all(&mut ___stderr, b": "){result};
                            {write} ::std::io::Write::write_all(&mut ___stderr, ___text.as_bytes()){result};
                        }}
                        {write} ::std::io::Write::write_all(&mut ___stderr, b"\n"){result};
                        {finish}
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
        let (body, separator) = if with_errno
            && args.is_empty()
            && self.ast_to_hir.is_null(fmt, self.tcx)
        {
            (String::new(), "")
        } else {
            let (fmt, values) = self.print_arguments(fmt, args)?;
            self.proctor_libc = true;
            (
                format!(
                    "let _ = ::proctor_libc::fprintf(&mut ::std::io::stderr(), {fmt}, &[{values}]);"
                ),
                ": ",
            )
        };
        // errno must be read before the first write. Rust's Display appends
        // an OS error number that err(3) omits.
        let (capture, suffix) = if with_errno {
            let error =
                super::unix::preceding_exec_error(self.tcx, *self.ast_to_hir.local_map.get(&id)?)
                    .unwrap_or_else(|| "::std::io::Error::last_os_error()".to_owned());
            (
                format!("let ___error = {error}.to_string();"),
                format!(
                    r#"eprintln!("{separator}{{}}", ___error.split(" (os error ").next().unwrap());"#
                ),
            )
        } else {
            (String::new(), "eprintln!();".to_owned())
        };
        Some(expr!(
            r#"{{
            {capture}
            let ___status = {status};
            let ___program = ::std::env::args().next().unwrap_or_default();
            eprint!("{{}}: ", ___program.rsplit('/').next().unwrap());
            {body}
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
        if let Some(size) = size
            && self.ast_to_hir.is_null(size, self.tcx)
            && self.ast_to_hir.is_null(dst, self.tcx)
        {
            let (fmt, values) = self.print_arguments(fmt, args)?;
            return Some(expr!(
                "::proctor_libc::fprintf(&mut ::std::io::sink(), {fmt}, &[{values}]).0"
            ));
        }
        let dst = self.c_byte_slice_mut(dst)?;
        let (fmt, values) = self.print_arguments(fmt, args)?;
        Some(Self::write_formatted(
            &dst,
            size.map(|s| &**s),
            &fmt,
            &format!("&[{values}]"),
        ))
    }

    pub(super) fn write_formatted(dst: &str, size: Option<&Expr>, fmt: &str, values: &str) -> Expr {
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
        expr!(
            "{{
                let mut ___bytes = Vec::new();
                let (___count, _) = ::proctor_libc::fprintf(&mut ___bytes, {fmt}, {values});
                {copy}
                ___count
            }}"
        )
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
