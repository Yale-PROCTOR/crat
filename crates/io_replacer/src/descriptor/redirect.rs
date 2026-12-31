//! A descriptor replacement is sufficient for freopen only before any
//! buffering, and only if a failed reopen is immediately fatal. The original
//! FILE and its descriptor remain usable on the successful path.
use rustc_hir::{ExprKind as E, StmtKind as S};
use rustc_middle::mir::TerminatorKind as Term;
use rustc_span::{Span, def_id::DefId};
use utils::{
    file::api_list::{ApiKind, symbol_api_kind},
    hir::{
        block_result, called_function, eval_to_int, foreign_c_symbol, optional_reborrow,
        return_parts, tests_null, unwrap_drop_temps,
    },
    ir::AstToHir,
};

use super::*;

#[derive(Default)]
pub(crate) struct Redirects {
    pub(crate) calls: FxHashSet<Span>,
    tests: FxHashMap<Span, (Expr, bool)>,
}

impl Redirects {
    pub(crate) fn replace(&mut self, span: Span, deps: &mut Dependencies) -> Option<Expr> {
        let (expr, cast) = self.tests.remove(&span)?;
        deps.nix_fs = true;
        if cast {
            deps.bytemuck.set(true);
        }
        Some(expr)
    }
}

pub(crate) fn collect(tcx: TyCtxt<'_>, krate: &Crate, map: &AstToHir) -> Redirects {
    let mut collector = Collector {
        tcx,
        map,
        redirects: Redirects::default(),
        streams: FxHashMap::default(),
    };
    collector.visit_crate(krate);
    collector.redirects
}

struct Collector<'a, 'tcx> {
    tcx: TyCtxt<'tcx>,
    map: &'a AstToHir,
    redirects: Redirects,
    streams: FxHashMap<Span, i32>,
}

impl<'a> Visitor<'a> for Collector<'_, '_> {
    fn visit_expr(&mut self, expr: &'a Expr) {
        if let ExprKind::MethodCall(method) = &expr.kind
            && method.seg.ident.as_str() == "is_null"
            && let ExprKind::Call(_, args) = &unwrap_paren(&method.receiver).kind
            && let [path, _, _] = args.as_slice()
        {
            self.check(expr, path);
        }
        visit::walk_expr(self, expr);
    }
}

impl Collector<'_, '_> {
    fn check(&mut self, ast: &Expr, path: &Expr) -> Option<()> {
        let tcx = self.tcx;
        let test = self.map.get_expr(ast.id, tcx)?;
        let E::MethodCall(_, call, [], _) = test.kind else { return None };
        let E::Call(_, [_, mode, stream]) = call.kind else { return None };
        let number = standard::stream_static(tcx, stream)?;
        if !utils::file::is_file_ptr(tcx.typeck(call.hir_id.owner).expr_ty(call), tcx) {
            return None;
        }
        let mut mode = mode;
        loop {
            match mode.kind {
                E::Cast(inner, _) => mode = inner,
                E::MethodCall(m, inner, [], _)
                    if matches!(m.ident.as_str(), "first" | "as_ptr" | "cast") =>
                {
                    mode = inner
                }
                _ => break,
            }
        }
        let flags = match (number, utils::file::scan::literal_format(tcx, mode)?) {
            (0, b"r\0" | b"rb\0") => "::nix::fcntl::OFlag::O_RDONLY",
            (1, b"w\0" | b"wb\0") => {
                "::nix::fcntl::OFlag::O_WRONLY | ::nix::fcntl::OFlag::O_CREAT | ::nix::fcntl::OFlag::O_TRUNC"
            }
            _ => return None,
        };
        forwards(tcx, call)?;
        fatal_failure(tcx, test)?;
        first_access(tcx, call, number, &self.streams)?;
        let mut cast = false;
        let path = if let ExprKind::MethodCall(method) = &unwrap_paren(path).kind
            && method.seg.ident.as_str() == "first"
            && method.args.is_empty()
        {
            let base = unwrap_paren(&method.receiver);
            let e = self.map.get_expr(base.id, tcx)?;
            let ty = tcx.typeck(e.hir_id.owner).expr_ty(e);
            open::first_path(tcx, ty, &pprust::expr_to_string(base), &mut cast)?
        } else {
            let bytes = utils::ir::bytes::byte_slice(
                path,
                false,
                utils::ir::bytes::ByteAccess::Read,
                self.map,
                tcx,
                &mut cast,
            )?;
            format!("::std::ffi::CStr::from_bytes_until_nul({bytes}).ok()")
        };
        let open = format!(
            "match {path} {{
                Some(___path) => ::nix::fcntl::open(___path, {flags}, ::nix::sys::stat::Mode::from_bits_truncate(0o666)).ok().map(::std::fs::File::from),
                None => {{ ::nix::errno::Errno::EFAULT.set(); None }}
            }}"
        );
        let failed = expr!("({}) < 0", standard::install(&open, number)?);
        self.redirects.tests.insert(ast.span, (failed, cast));
        self.redirects.calls.insert(call.span);
        self.streams.insert(call.span, number);
        Some(())
    }
}

// In `if !(skip || !reopen(...).is_null())`, whenever the call actually
// executes its null result controls the branch, just like a direct test.
fn fatal_failure<'a>(tcx: TyCtxt<'a>, mut e: &'a hir::Expr<'a>) -> Option<()> {
    let mut failure = true;
    loop {
        let p = parent_expr(tcx, e.hir_id)?;
        match p.kind {
            E::DropTemps(_) => {}
            E::Unary(UnOp::Not, _) => failure = !failure,
            E::Binary(op, _, rhs)
                if matches!(op.node, BinOpKind::And | BinOpKind::Or) && rhs.hir_id == e.hir_id => {}
            E::If(test, yes, no) if test.hir_id == e.hir_id => {
                let branch = if failure { yes } else { no? };
                // Keep a recoverable failure native even when a later
                // statement in the same block would exit unconditionally.
                struct MayEscape(bool);
                impl<'tcx> hir::intravisit::Visitor<'tcx> for MayEscape {
                    fn visit_expr(&mut self, e: &'tcx hir::Expr<'tcx>) {
                        if matches!(e.kind, E::Ret(_) | E::Break(..) | E::Continue(_)) {
                            self.0 = true;
                        } else {
                            hir::intravisit::walk_expr(self, e);
                        }
                    }
                }
                let mut escape = MayEscape(false);
                hir::intravisit::Visitor::visit_expr(&mut escape, branch);
                if escape.0 {
                    return None;
                }
                return terminal(tcx, branch);
            }
            _ => return None,
        }
        e = p;
    }
}

fn terminal(tcx: TyCtxt<'_>, e: &hir::Expr<'_>) -> Option<()> {
    match e.kind {
        // C cleanup statements can follow a fatal diagnostic.
        E::Block(block, _) => block
            .stmts
            .iter()
            .filter_map(statement)
            .chain(block.expr)
            .find_map(|statement| terminal(tcx, statement)),
        // Exit preparation can save a constant status across the diagnostic.
        E::If(test, branch, None) => {
            let E::Binary(op, status, zero) = unwrap_drop_temps(test).kind else { return None };
            let hir::Node::LetStmt(l) = tcx.parent_hir_node(local_id(status)?) else { return None };
            if op.node != BinOpKind::Ne
                || eval_to_int(zero, tcx)? != 0
                || !matches!(
                    l.pat.kind,
                    hir::PatKind::Binding(hir::BindingMode::NONE, ..)
                )
                || eval_to_int(l.init?, tcx)? == 0
            {
                return None;
            }
            terminal(tcx, branch)
        }
        E::Call(_, args) => {
            if tcx.typeck(e.hir_id.owner).expr_ty(e).is_never() {
                return Some(());
            }
            let name = foreign_c_symbol(tcx, called_function(e)?)?;
            (name.as_str() == "exit"
                || name.as_str() == "error" && eval_to_int(args.first()?, tcx)? != 0)
                .then_some(())
        }
        _ => None,
    }
}

// Follow only paths which can reach this call. Thus e.g. writing help and
// exiting during option parsing does not disqualify a later redirect. Also
// check callers and returning paths through ordinary helpers. Loops around
// the call, address-taken helpers, and uncertain ordering keep freopen.
fn first_access(
    tcx: TyCtxt<'_>,
    call: &hir::Expr<'_>,
    number: i32,
    streams: &FxHashMap<Span, i32>,
) -> Option<()> {
    let path = crate::single_call_path(tcx, call)?;
    let mut earlier: Vec<_> = path.iter().map(|&(id, span)| (id, Some(span))).collect();
    let mut seen = FxHashSet::default();
    while let Some((owner, position)) = earlier.pop() {
        let body = tcx.optimized_mir(owner);
        let blocks = &body.basic_blocks;
        let pred = blocks.predecessors();
        let mut work = vec![];
        let mut found = false;
        for (id, block) in blocks.iter_enumerated() {
            let term = block.terminator();
            let target = match position {
                Some(span) => {
                    span == term.source_info.span && matches!(term.kind, Term::Call { .. })
                }
                None => matches!(term.kind, Term::Return),
            };
            if target {
                found = true;
                work.extend_from_slice(&pred[id]);
            }
        }
        if !found && position.is_some() {
            return None;
        }
        let mut visited = FxHashSet::default();
        while let Some(id) = work.pop() {
            if !visited.insert(id) {
                continue;
            }
            work.extend_from_slice(&pred[id]);
            let term = blocks[id].terminator();
            let Term::Call { func, .. } = &term.kind else { continue };
            let span = term.source_info.span;
            if position == Some(span) {
                return None;
            }
            if streams.get(&span).is_some_and(|n| *n != number) {
                continue;
            }
            let callee = resolve_call(tcx, func.ty(&body.local_decls, tcx))?;
            if let Some(name) = foreign_c_symbol(tcx, callee) {
                if !unrelated(tcx, span, callee, name, number) {
                    return None;
                }
            } else if let Some(helper) = callee.as_local() {
                if path.iter().any(|&(id, _)| id == helper) {
                    return None;
                }
                if seen.insert(helper) {
                    earlier.push((helper, None));
                }
            } else if tcx.crate_name(callee.krate).as_str() == "std"
                && tcx.def_path_str(callee).starts_with("std::io::")
            {
                return None;
            }
        }
    }
    Some(())
}

// In a closed executable, an indirect C callback in option handling
// can be followed when there is a single local target of that signature.
fn resolve_call<'tcx>(tcx: TyCtxt<'tcx>, ty: rustc_middle::ty::Ty<'tcx>) -> Option<DefId> {
    if let TyKind::FnDef(def, _) = ty.kind() {
        return Some(*def);
    }
    if !ty.is_fn_ptr() {
        return None;
    }
    let signature = ty.fn_sig(tcx);
    if signature.skip_binder().abi.name() != "C" {
        return None;
    }
    let mut targets = tcx.hir_body_owners().filter(|&id| {
        tcx.def_kind(id) == DefKind::Fn && tcx.fn_sig(id).instantiate_identity() == signature
    });
    let unique = targets.next()?;
    targets.next().is_none().then_some(unique.to_def_id())
}

// Earlier diagnostics on another stream do not touch this stream's
// buffer. Keep native calls on ambiguous stream or descriptor use.
fn unrelated(
    tcx: TyCtxt<'_>,
    span: Span,
    callee: DefId,
    name: rustc_span::Symbol,
    number: i32,
) -> bool {
    let signature = tcx.fn_sig(callee).instantiate_identity().skip_binder();
    let stream = signature
        .inputs()
        .iter()
        .position(|&ty| utils::file::is_file_ptr(ty, tcx));
    match symbol_api_kind(name) {
        Some(ApiKind::Operation(_)) => {
            let Some(index) = stream else { return false };
            let call = utils::ir::path_uses(tcx, Res::Def(DefKind::Fn, callee))
                .into_iter()
                .filter_map(|id| parent_expr(tcx, id))
                .find(|e| e.span == span);
            let Some(E::Call(_, args)) = call.map(|e| e.kind) else { return false };
            args.get(index)
                .and_then(|arg| standard::stream_static(tcx, arg))
                .is_some_and(|fd| fd != number)
        }
        Some(ApiKind::StringOperation) => true,
        Some(_) => false,
        None => {
            stream.is_none()
                && !matches!(
                    name.as_str(),
                    "close" | "dup2" | "dup3" | "read" | "write" | "lseek"
                )
        }
    }
}

fn statement<'a>(s: &'a hir::Stmt<'a>) -> Option<&'a hir::Expr<'a>> {
    match s.kind {
        S::Expr(e) | S::Semi(e) => Some(e),
        _ => None,
    }
}

fn forwarded(tcx: TyCtxt<'_>, e: &hir::Expr<'_>, params: &[hir::Param<'_>]) -> Option<()> {
    let E::Call(_, args) = e.kind else { return None };
    let name = foreign_c_symbol(tcx, called_function(e)?)?;
    (name.as_str() == "freopen"
        && args.len() == params.len()
        && args.iter().zip(params).all(|(arg, p)| {
            local_id(optional_reborrow(tcx, arg).unwrap_or(arg)) == Some(p.pat.hir_id)
        }))
    .then_some(())
}

// Some portability wrappers reserve any closed standard descriptors before
// reopening. With the standard descriptors already open, dup2(n,n) succeeds,
// so the protection flags stay false and their conditional work is skipped.
fn forwards(tcx: TyCtxt<'_>, call: &hir::Expr<'_>) -> Option<()> {
    let callee = called_function(call)?;
    if let Some(name) = foreign_c_symbol(tcx, callee) {
        return (name.as_str() == "freopen").then_some(());
    }
    let body = tcx.hir_maybe_body_owned_by(callee.as_local()?)?;
    let [_, _, f] = body.params else { return None };
    let f = f.pat.hir_id;
    let (stmts, result) = return_parts(body)?;
    if stmts.is_empty() {
        return forwarded(tcx, result, body.params);
    }
    if local_id(result)? != f {
        return None;
    }
    let mut flags = FxHashSet::default();
    let mut temps = FxHashSet::default();
    let mut reopened = false;
    let mut saved = None;
    for stmt in stmts {
        if let S::Let(l) = stmt.kind {
            if let Some(value) = l.init
                && eval_to_int(value, tcx).is_none()
            {
                let E::Binary(op, left, right) = value.kind else { return None };
                if op.node != BinOpKind::Ne || eval_to_int(left, tcx)? != eval_to_int(right, tcx)? {
                    return None;
                }
                flags.insert(l.pat.hir_id);
            } else {
                temps.insert(l.pat.hir_id);
            }
            continue;
        }
        let mut e = statement(stmt)?;
        while let E::If(cond, _, Some(other)) = e.kind {
            let E::Binary(and, condition, _) = unwrap_drop_temps(cond).kind else { return None };
            let E::Binary(test, value, zero) = condition.kind else { return None };
            let E::Cast(flag, _) = value.kind else { return None };
            if and.node != BinOpKind::And
                || test.node != BinOpKind::Ne
                || eval_to_int(zero, tcx)? != 0
                || !flags.contains(&local_id(flag)?)
            {
                return None;
            }
            e = other;
        }
        match e.kind {
            E::Match(test, arms, _) if !reopened => {
                if !local_id(test).is_some_and(|id| temps.contains(&id)) {
                    let E::Call(_, [stream]) = test.kind else { return None };
                    if local_id(stream)? != f
                        || foreign_c_symbol(tcx, called_function(test)?)?.as_str() != "fileno"
                    {
                        return None;
                    }
                }
                for arm in arms {
                    if arm.guard.is_some() {
                        return None;
                    }
                    probe(tcx, arm.body, &temps)?;
                }
            }
            E::Block(..) if !reopened => {
                let ([], assignment) = block_result(e)? else { return None };
                let E::Assign(target, inner, _) = assignment.kind else { return None };
                if local_id(target)? != f {
                    return None;
                }
                forwarded(tcx, inner, body.params)?;
                reopened = true;
            }
            E::Assign(dst, src, _)
                if reopened && open::is_errno(tcx, src) && temps.contains(&local_id(dst)?) =>
            {
                saved = local_id(dst);
            }
            E::If(test, then, None) if reopened => {
                if !local_id(unwrap_drop_temps(test)).is_some_and(|id| flags.contains(&id)) {
                    let ([], restore) = block_result(then)? else { return None };
                    let E::Assign(dst, src, _) = restore.kind else { return None };
                    if !tests_null(test, f) || !open::is_errno(tcx, dst) || saved? != local_id(src)?
                    {
                        return None;
                    }
                }
            }
            _ => return None,
        }
    }
    reopened.then_some(())
}

fn probe(tcx: TyCtxt<'_>, e: &hir::Expr<'_>, temps: &FxHashSet<HirId>) -> Option<()> {
    match e.kind {
        E::Block(block, _) => {
            for stmt in block.stmts {
                probe(tcx, statement(stmt)?, temps)?;
            }
            if let Some(value) = block.expr {
                probe(tcx, value, temps)?;
            }
            Some(())
        }
        E::Assign(dst, src, _) if temps.contains(&local_id(dst)?) => {
            eval_to_int(src, tcx).map(|_| ())
        }
        E::If(test, _, None) => {
            let E::Binary(op, call, result) = unwrap_drop_temps(test).kind else { return None };
            let E::Call(_, [a, b]) = call.kind else { return None };
            let fd = eval_to_int(a, tcx)?;
            (op.node == BinOpKind::Ne
                && (0..=2).contains(&fd)
                && fd == eval_to_int(b, tcx)?
                && fd == eval_to_int(result, tcx)?
                && foreign_c_symbol(tcx, called_function(call)?)?.as_str() == "dup2")
                .then_some(())
        }
        _ => None,
    }
}

#[cfg(test)]
mod tests {
    use super::super::tests::run_test;

    const HEADER: &str = r#"
#[repr(C)]
pub struct _IO_FILE { unused: i32 }
type FILE = _IO_FILE;
extern "C" {
    static mut stdin: *mut FILE;
    static mut stdout: *mut FILE;
    fn fileno(fp: *mut FILE) -> i32;
    fn dup2(source: i32, target: i32) -> i32;
    fn close(fd: i32) -> i32;
    fn fgetc(fp: *mut FILE) -> i32;
    fn exit(status: i32) -> !;
    fn __errno_location() -> *mut i32;
    fn freopen(p: *const i8, mode: *const i8, stream: *mut FILE) -> *mut FILE;
}
"#;

    const INPUT: &str = r#"
unsafe fn redirect(path: &[i8]) {
    if freopen(path.as_ptr(), b"rb\0".as_ptr() as *const i8, stdin).is_null() {
        exit(1);
    }
}
"#;

    #[test]
    fn early_input_reuses_stdin_and_preserves_duplicate_errors() {
        let program = format!("{HEADER}{INPUT}");
        let result = run_test(
            &program,
            &[
                "dup2_stdin",
                "O_RDONLY",
                "CStr::from_bytes_until_nul",
                "Errno::set_raw",
            ],
            &["O_CREAT", "freopen(path.as_ptr()"],
        );
        assert!(result.dependencies.nix_fs);
        assert!(result.dependencies.bytemuck.get());
    }

    #[test]
    fn keeps_earlier_access_nonfatal_failures_unsupported_modes_and_escaped_streams() {
        for input in [
            INPUT.replace("unsafe fn redirect", "pub unsafe fn redirect"),
            INPUT.replace("exit(1)", "return"),
            INPUT.replace("exit(1)", "if path.is_empty() { return; } exit(1)"),
            INPUT.replace("rb", "r+"),
            INPUT.replace("stdin", "stdout"),
            INPUT.replace("if freopen", "fgetc(stdin); if freopen"),
            INPUT.replace("if freopen", "close(0); if freopen"),
            INPUT
                .replace("if freopen", "let p = freopen")
                .replace(").is_null()", "); if p.is_null()"),
            format!("{INPUT} unsafe fn caller(path: &[i8]) {{ fgetc(stdin); redirect(path); }}"),
            format!(
                "{INPUT} unsafe fn caller(path: &[i8]) {{ for _ in 0..2 {{ redirect(path); }} }}"
            ),
            format!("{INPUT} unsafe fn caller(path: &[i8]) {{ redirect(path); redirect(path); }}"),
        ] {
            run_test(
                &format!("{HEADER}{input}"),
                &["freopen(path.as_ptr()"],
                &["dup2_stdin"],
            );
        }
    }

    #[test]
    fn only_returning_paths_of_earlier_helpers_can_have_buffered_the_stream() {
        let program = format!(
            "{HEADER}{INPUT}{}",
            r#"
extern "C" {
    static mut stderr: *mut FILE;
    fn fputc(c: i32, out: *mut FILE) -> i32;
}
unsafe extern "C" fn help() {
    fgetc(stdin);
    exit(1);
}
unsafe fn parse(show_help: bool, callback: unsafe extern "C" fn()) {
    if show_help { callback(); }
    fputc(0, stderr);
}
unsafe fn caller(path: &[i8], show_help: bool) {
    parse(show_help, help);
    redirect(path);
}
"#
        );
        run_test(&program, &["dup2_stdin"], &["freopen(path.as_ptr()"]);
        for variant in [
            program.replace("exit(1);\n}", "return;\n}"),
            program.replace("fputc(0, stderr);", "fgetc(stdin);"),
            format!("{program} unsafe extern \"C\" fn other() {{ fgetc(stdin); }}"),
        ] {
            run_test(&variant, &["freopen(path.as_ptr()"], &["dup2_stdin"]);
        }
    }

    #[test]
    fn guarded_output_preserves_full_path_and_creation_mode_through_probes() {
        let program = format!(
            "{HEADER}{}",
            r#"
unsafe fn guarded(path: Option<&i8>, mode: Option<&i8>, mut f: *mut FILE) -> *mut FILE {
    let mut protect = 0 != 0;
    let mut saved = 0;
    match fileno(f) {
        0 => {},
        _ => { if dup2(0, 0) != 0 { protect = 1 != 0; } }
    }
    if protect as i32 != 0 && close(0) < 0 {
        f = std::ptr::null_mut();
    } else {
        f = freopen((path).as_deref().map_or(std::ptr::null::<i8>(), |p| p),
                    (mode).as_deref().map_or(std::ptr::null::<i8>(), |p| p), f);
    }
    saved = *__errno_location();
    if protect { close(0); }
    if f.is_null() { *__errno_location() = saved; }
    return f;
}
unsafe fn setup(path: &[i8], dash: bool) {
    if !(dash || !guarded(path.first(), bytemuck::cast_slice(b"w\0").first(), stdout).is_null()) {
        let status = 1;
        { if status != 0 { std::process::exit(status); } };
        let _cleanup = path.len();
    }
}
"#
        );
        run_test(
            &program,
            &[
                "dup2_stdout",
                "O_WRONLY",
                "O_CREAT",
                "O_TRUNC",
                "0o666",
                "CStr::from_bytes_until_nul",
            ],
            &["guarded(path.first()"],
        );
        for variant in [
            program.replace("0 => {},", "0 => { close(0); },"),
            program.replace("dup2(0, 0)", "dup2(1, 0)"),
            program.replace("let status = 1;", "let status = 0;"),
            program.replace(
                "saved = *__errno_location();",
                "close(0); saved = *__errno_location();",
            ),
        ] {
            run_test(&variant, &["guarded(path.first()"], &["dup2_stdout"]);
        }
    }
}
