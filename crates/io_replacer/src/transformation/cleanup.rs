//! Terminal checks of Rust's two standard writers. Keep the handler (including
//! its EPIPE policy, diagnostics and exit status) and specialize only its calls.
use rustc_hir::{
    self as hir, BinOpKind as Op, Expr, ExprKind as E, QPath, StmtKind as S,
    def::{DefKind, Res},
};
use rustc_middle::ty::{TyCtxt, TyKind};
use rustc_span::{Span, def_id::LocalDefId};
use utils::{
    file::api_list::normalize_api_name,
    hir::{
        block_result, called_function, eval_to_int, foreign_c_symbol, local_id, parent_expr,
        return_parts, unwrap_drop_temps,
    },
};

use super::{
    hir_ctx::{HirCtx, HirLoc},
    transform::LibItem,
    visitor::TransformVisitor,
};

pub(super) struct Cleanup {
    pub(super) discarded_flush: Span,
    stdout: Span,
    stderr: Span,
    pub(super) exits: [Span; 2],
    pub(super) discards: Vec<(Span, Option<Span>)>,
}

// The preprocessor disarms its one-shot hook before invoking this handler.
// Remove only its redundant flush, otherwise the checked flush can miss an
// error that the first one discarded.
fn exit_hook(tcx: TyCtxt<'_>) -> Option<(Span, LocalDefId, hir::HirId)> {
    let root = tcx.hir_free_items().find(|&id| {
        matches!(tcx.hir_item(id).kind, hir::ItemKind::Fn { ident, .. }
            if ident.as_str() == "__crat_before_exit" && tcx.parent(id.owner_id.to_def_id()).is_crate_root())
    })?;
    let ([guard], _) = return_parts(tcx.hir_body_owned_by(root.owner_id.def_id))? else {
        return None;
    };
    let S::Expr(branch) = guard.kind else { return None };
    let E::If(test, action, None) = branch.kind else { return None };
    let E::MethodCall(method, flag, [value, _], _) = unwrap_drop_temps(test).kind else {
        return None;
    };
    let E::Path(QPath::Resolved(_, path)) = flag.kind else { return None };
    let Res::Def(DefKind::Static { .. }, id) = path.res else { return None };
    if method.ident.as_str() != "swap"
        || tcx.item_name(id).as_str() != "__CRAT_ATEXIT"
        || !matches!(value.kind, E::Lit(lit) if matches!(lit.node, rustc_ast::LitKind::Bool(false)))
    {
        return None;
    }
    let ([first], invoke) = block_result(action)? else { return None };
    let S::Let(local) = first.kind else { return None };
    let flush = local.init?;
    let E::Call(f, [writer]) = flush.kind else { return None };
    let TyKind::FnDef(method, _) = *tcx.typeck(f.hir_id.owner).expr_ty(f).kind() else {
        return None;
    };
    let E::AddrOf(_, _, output) = writer.kind else { return None };
    let stdout = called_function(output)?;
    if !matches!(local.pat.kind, hir::PatKind::Wild)
        || tcx.crate_name(method.krate).as_str() != "std"
        || tcx.item_name(method).as_str() != "flush"
        || tcx.crate_name(stdout.krate).as_str() != "std"
        || tcx.item_name(stdout).as_str() != "stdout"
    {
        return None;
    }
    let ([], callback) = block_result(invoke)? else { return None };
    Some((
        flush.span,
        called_function(callback)?.as_local()?,
        callback.hir_id,
    ))
}

pub(crate) fn exit_callback(tcx: TyCtxt<'_>) -> Option<hir::HirId> {
    exit_hook(tcx).map(|(_, _, callback)| callback)
}

pub(super) fn plan(tcx: TyCtxt<'_>, ctx: &HirCtx) -> Option<Cleanup> {
    let (discarded_flush, handler, _) = exit_hook(tcx)?;
    // A native variadic writer may retain its own buffered data even when
    // it reaches stdout or stderr indirectly through a local FILE pointer.
    if ctx.native_variadic.iter().any(|span| {
        ctx.call_span_to_callee_id
            .get(span)
            .and_then(|id| foreign_c_symbol(tcx, id.to_def_id()))
            .is_some_and(|name| normalize_api_name(name.as_str()).ends_with("printf"))
    }) {
        return None;
    }
    let [_] = ctx
        .loc_to_bound_spans
        .get(&HirLoc::Global(handler))?
        .as_slice()
    else {
        return None;
    };
    let ([prefix @ .., first], last) = return_parts(tcx.hir_maybe_body_owned_by(handler)?)? else {
        return None;
    };
    if !prefix.iter().all(inert_binding) {
        return None;
    }
    let S::Expr(first) = first.kind else { return None };
    let (out, out_exit) = check(tcx, first, "stdout")?;
    let (err, err_exit) = check(tcx, last, "stderr")?;
    let close = called_function(out)?;
    if called_function(err)? != close {
        return None;
    }
    checked_close(tcx, ctx, close.as_local()?)?;
    Some(Cleanup {
        discarded_flush,
        stdout: out.span,
        stderr: err.span,
        exits: [out_exit, err_exit],
        discards: ctx
            .callee_span_to_hir_id
            .values()
            .filter_map(|&id| terminal_discard(tcx, ctx, tcx.hir_expect_expr(id)))
            .collect(),
    })
}

// Diagnostic storage can be initialized before checking stdout. Only move
// the hook's first flush past local value construction without calls.
fn inert_binding(stmt: &hir::Stmt<'_>) -> bool {
    fn inert(e: &Expr<'_>) -> bool {
        match e.kind {
            E::Lit(_) => true,
            E::Path(QPath::Resolved(_, p)) => {
                matches!(
                    p.res,
                    Res::Local(_) | Res::Def(DefKind::Const | DefKind::Ctor(..), _)
                )
            }
            E::Cast(v, _) | E::Repeat(v, _) => inert(v),
            E::Array(v) | E::Tup(v) => v.iter().all(inert),
            E::Struct(_, fields, hir::StructTailExpr::None) => fields.iter().all(|f| inert(f.expr)),
            E::Block(b, _) => b.stmts.iter().all(inert_binding) && b.expr.is_some_and(inert),
            _ => false,
        }
    }
    matches!(stmt.kind, S::Let(l) if l.init.is_some_and(inert))
}

fn nonzero<'tcx>(tcx: TyCtxt<'_>, e: &'tcx Expr<'tcx>) -> Option<&'tcx Expr<'tcx>> {
    let E::Binary(op, value, zero) = e.kind else { return None };
    (op.node == Op::Ne && eval_to_int(zero, tcx) == Some(0)).then_some(value)
}

fn check<'tcx>(
    tcx: TyCtxt<'tcx>,
    branch: &'tcx Expr<'tcx>,
    stream: &str,
) -> Option<(&'tcx Expr<'tcx>, Span)> {
    let E::If(test, failure, None) = branch.kind else { return None };
    let mut test = unwrap_drop_temps(test);
    if let E::Binary(op, l, r) = test.kind
        && op.node == Op::And
    {
        // A trailing error policy can inspect errno. A leading condition
        // must be constant true so the operation cannot be skipped.
        test = if stream == "stdout" {
            l
        } else {
            let E::Binary(eq, a, b) = l.kind else { return None };
            if eq.node != Op::Eq || eval_to_int(a, tcx)? != eval_to_int(b, tcx)? {
                return None;
            }
            r
        };
    }
    let call = nonzero(tcx, test)?;
    let E::Call(_, [arg]) = call.kind else { return None };
    let (_, exit) = block_result(failure)?;
    let E::Call(_, [_]) = exit.kind else { return None };
    (is_stream(tcx, arg, stream)
        && foreign_c_symbol(tcx, called_function(exit)?)?.as_str() == "_exit")
        .then_some((call, exit.span))
}

fn is_stream(tcx: TyCtxt<'_>, e: &Expr<'_>, name: &str) -> bool {
    let E::Path(QPath::Resolved(_, path)) = e.kind else { return false };
    let Res::Def(DefKind::Static { .. }, id) = path.res else { return false };
    tcx.is_foreign_item(id)
        && tcx
            .codegen_fn_attrs(id)
            .link_name
            .unwrap_or_else(|| tcx.item_name(id))
            .as_str()
            == name
}

fn purge_stdout(tcx: TyCtxt<'_>, stmt: &hir::Stmt<'_>) -> Option<Span> {
    let S::Semi(call) = stmt.kind else { return None };
    let E::Call(_, [arg]) = call.kind else { return None };
    if !is_stream(tcx, arg, "stdout") {
        return None;
    }
    let id = called_function(call)?;
    if let Some(name) = foreign_c_symbol(tcx, id) {
        return matches!(name.as_str(), "fpurge" | "__fpurge").then_some(call.span);
    }
    // A portability wrapper around the void-returning GNU operation.
    let body = tcx.hir_maybe_body_owned_by(id.as_local()?)?;
    let [fp] = body.params else { return None };
    let ([stmt], zero) = return_parts(body)? else { return None };
    let S::Semi(inner) = stmt.kind else { return None };
    let E::Call(_, [stream]) = inner.kind else { return None };
    (local_id(stream)? == fp.pat.hir_id
        && eval_to_int(zero, tcx)? == 0
        && foreign_c_symbol(tcx, called_function(inner)?)?.as_str() == "__fpurge")
        .then_some(call.span)
}

// A generated GNU diagnostic may guard its exit with a saved status, or
// pass the status to a helper with the same guard. Follow one such call.
fn exits(
    tcx: TyCtxt<'_>,
    ctx: &HirCtx,
    e: &Expr<'_>,
    parameter: Option<hir::HirId>,
) -> Option<Span> {
    match e.kind {
        E::Block(..) => exits(tcx, ctx, block_result(e)?.1, parameter),
        E::If(test, branch, None) => {
            let id = local_id(nonzero(tcx, unwrap_drop_temps(test))?)?;
            if Some(id) == parameter {
                if ctx.rhs_of_lhs(HirLoc::Local(id)).next().is_some() {
                    return None;
                }
            } else {
                let hir::Node::LetStmt(l) = tcx.parent_hir_node(id) else { return None };
                if !matches!(
                    l.pat.kind,
                    hir::PatKind::Binding(hir::BindingMode::NONE, ..)
                ) || eval_to_int(l.init?, tcx)? == 0
                {
                    return None;
                }
            }
            exits(tcx, ctx, branch, parameter)
        }
        E::Call(_, [arg]) if tcx.typeck(e.hir_id.owner).expr_ty(e).is_never() => {
            (tcx.def_path_str(called_function(arg)?) == "__crat_before_exit").then_some(e.span)
        }
        E::Call(_, [status, ..]) if parameter.is_none() && eval_to_int(status, tcx)? != 0 => {
            let body = tcx.hir_maybe_body_owned_by(called_function(e)?.as_local()?)?;
            exits(tcx, ctx, body.value, Some(body.params.first()?.pat.hir_id))?;
            Some(body.value.span)
        }
        _ => None,
    }
}

fn short_stdout_write(tcx: TyCtxt<'_>, block: &hir::Block<'_>) -> Option<()> {
    let branch = parent_expr(tcx, block.hir_id)?;
    let E::If(test, then, _) = parent_expr(tcx, branch.hir_id)?.kind else { return None };
    if then.hir_id != branch.hir_id {
        return None;
    }
    let mut test = unwrap_drop_temps(test);
    if let E::Binary(op, _, rhs) = test.kind
        && op.node == Op::And
    {
        test = rhs;
    }
    let E::Binary(op, call, limit) = test.kind else { return None };
    let E::Call(_, [_, _, count, stream]) = call.kind else { return None };
    let name = foreign_c_symbol(tcx, called_function(call)?)?;
    (op.node == Op::Lt
        && local_id(count)? == local_id(limit)?
        && normalize_api_name(name.as_str()) == "fwrite"
        && is_stream(tcx, stream, "stdout"))
    .then_some(())
}

// A short write can leave bytes pending in Rust's line writer even after
// a failed flush. Only retire those bytes when the program explicitly
// clears the error and terminates. An ordinary clearerr can resume I/O.
fn terminal_discard(
    tcx: TyCtxt<'_>,
    ctx: &HirCtx,
    call: &Expr<'_>,
) -> Option<(Span, Option<Span>)> {
    use utils::file::api_list::{ApiKind, Permission, symbol_api_kind};
    let E::Call(_, [arg]) = call.kind else { return None };
    if !is_stream(tcx, arg, "stdout")
        || normalize_api_name(foreign_c_symbol(tcx, called_function(call)?)?.as_str()) != "clearerr"
    {
        return None;
    }
    let hir::Node::Stmt(stmt) = tcx.parent_hir_node(call.hir_id) else { return None };
    let hir::Node::Block(block) = tcx.parent_hir_node(stmt.hir_id) else { return None };
    let idx = block.stmts.iter().position(|s| s.hir_id == stmt.hir_id)?;
    let (before, after) = block.stmts.split_at(idx);
    let after = &after[1..];
    let purge = before
        .last()
        .and_then(|s| purge_stdout(tcx, s))
        .or_else(|| after.first().and_then(|s| purge_stdout(tcx, s)));
    if purge.is_none() {
        if !before.is_empty() {
            return None;
        }
        short_stdout_write(tcx, block)?;
    }
    let mut reported = false;
    for stmt in after {
        match stmt.kind {
            S::Let(_) if inert_binding(stmt) => continue,
            S::Semi(e) if Some(e.span) == purge => continue,
            S::Semi(e) | S::Expr(e) => {
                let exit = exits(tcx, ctx, e, None);
                // Include nested statements and the body of a forwarded
                // diagnostic. A subsequent ordinary write needs its own check.
                for (span, callee) in &ctx.call_span_to_callee_id {
                    if !e.span.contains(*span) && !exit.is_some_and(|s| s.contains(*span)) {
                        continue;
                    }
                    if let Some(name) = foreign_c_symbol(tcx, callee.to_def_id()) {
                        if matches!(
                            symbol_api_kind(name),
                            Some(
                                ApiKind::StdioOperation
                                    | ApiKind::Operation(Some(Permission::Write))
                            )
                        ) {
                            return None;
                        }
                        reported |= name.as_str() == "error";
                    }
                }
                if exit.is_some() {
                    return reported.then_some((call.span, purge));
                }
                // The report can precede a separate unconditional exit.
                let id = called_function(e)?;
                if let Some(name) = foreign_c_symbol(tcx, id)
                    && name.as_str() != "error"
                {
                    return None;
                }
            }
            _ => return None,
        }
    }
    None
}

// A portability wrapper may check seekability and flush before delegating
// to libc. Require all its stream operations to use the same parameter.
fn close_wrapper(tcx: TyCtxt<'_>, ctx: &HirCtx, wrapper: LocalDefId) -> Option<()> {
    let [stream] = tcx.hir_maybe_body_owned_by(wrapper)?.params else { return None };
    let mut closes = false;
    for id in ctx
        .callee_span_to_hir_id
        .values()
        .filter(|id| id.owner.def_id == wrapper)
    {
        let call = tcx.hir_expect_expr(*id);
        let E::Call(_, args) = call.kind else { return None };
        let did = called_function(call)?;
        let symbol = foreign_c_symbol(tcx, did);
        let name = symbol.unwrap_or_else(|| tcx.item_name(did));
        let api = normalize_api_name(name.as_str());
        match (api, args) {
            ("fclose" | "fileno" | "__freading" | "fflush", [s])
                if local_id(s)? == stream.pat.hir_id && (symbol.is_some() || api == "fflush") =>
            {
                closes |= api == "fclose";
            }
            ("__errno_location", []) if symbol.is_some() => {}
            // Allow a seekability check, never a change to the file offset.
            ("lseek", [_, offset, whence])
                if symbol.is_some()
                    && eval_to_int(offset, tcx)? == 0
                    && eval_to_int(whence, tcx)? == 1 => {}
            _ => return None,
        }
    }
    closes.then_some(())
}

// Recognize the pending/error/fclose protocol on one stream. Retain the
// original helper for any uses with input or owned streams.
fn checked_close(tcx: TyCtxt<'_>, ctx: &HirCtx, id: LocalDefId) -> Option<()> {
    let body = tcx.hir_maybe_body_owned_by(id)?;
    let [stream] = body.params else { return None };
    let ([pending, prior, close, test], success) = return_parts(body)? else { return None };
    let probe = |s: &hir::Stmt<'_>, api: &str| {
        let S::Let(local) = s.kind else { return None };
        let call = nonzero(tcx, local.init?)?;
        let E::Call(_, [arg]) = call.kind else { return None };
        if local_id(arg)? != stream.pat.hir_id {
            return None;
        }
        let did = called_function(call)?;
        if let Some(name) = foreign_c_symbol(tcx, did) {
            if normalize_api_name(name.as_str()) != api {
                return None;
            }
        } else if api == "fclose" {
            close_wrapper(tcx, ctx, did.as_local()?)?;
        } else {
            return None;
        }
        Some(local.pat.hir_id)
    };
    let pending = probe(pending, "__fpending")?;
    let prior = probe(prior, "ferror")?;
    let failed = probe(close, "fclose")?;
    // Previous failure, or close failure except EBADF with no pending data.
    let S::Expr(test) = test.kind else { return None };
    let E::If(condition, failure, None) = test.kind else { return None };
    let E::Binary(or, old, rest) = unwrap_drop_temps(condition).kind else { return None };
    let E::Binary(and, closed, pending_or_errno) = rest.kind else { return None };
    let E::Binary(either, buffered, errno) = pending_or_errno.kind else { return None };
    let E::Binary(ne, code, bad_fd) = errno.kind else { return None };
    let uses = |e: &Expr<'_>, id| {
        let v = nonzero(tcx, e).unwrap_or(e);
        let v = if let E::Cast(v, _) = v.kind { v } else { v };
        local_id(v) == Some(id)
    };
    // Only an earlier error with successful close clears errno.
    let ([reset], result) = block_result(failure)? else { return None };
    let S::Expr(reset) = reset.kind else { return None };
    let E::If(not_closed, assign, None) = reset.kind else { return None };
    let E::Unary(hir::UnOp::Not, v) = unwrap_drop_temps(not_closed).kind else { return None };
    let ([], assign) = block_result(assign)? else { return None };
    let E::Assign(target, zero, _) = assign.kind else { return None };
    let is_errno = |e: &Expr<'_>| {
        matches!(e.kind, E::Unary(hir::UnOp::Deref, p)
        if called_function(p).and_then(|d| foreign_c_symbol(tcx, d)).is_some_and(|s| s.as_str() == "__errno_location"))
    };
    (or.node == Op::Or
        && and.node == Op::And
        && either.node == Op::Or
        && ne.node == Op::Ne
        && uses(old, prior)
        && uses(closed, failed)
        && uses(buffered, pending)
        && is_errno(code)
        && eval_to_int(bad_fd, tcx) == Some(9)
        && local_id(v) == Some(failed)
        && is_errno(target)
        && eval_to_int(zero, tcx) == Some(0)
        && eval_to_int(result, tcx) == Some(-1)
        && eval_to_int(success, tcx) == Some(0))
    .then_some(())
}

impl TransformVisitor<'_, '_, '_> {
    pub(super) fn checked_output(&mut self, span: Span) -> Option<rustc_ast::Expr> {
        let plan = self.cleanup.as_ref()?;
        if let Some((_, purge)) = plan.discards.iter().find(|(clear, _)| *clear == span) {
            self.lib_items
                .borrow_mut()
                .extend([LibItem::StdoutError, LibItem::StdoutDiscarded]);
            let discard = if purge.is_some() {
                "true"
            } else {
                "crate::c_lib::STDOUT_ERROR != 0"
            };
            return Some(utils::expr!(
                "{{
                crate::c_lib::STDOUT_DISCARDED = {discard};
                crate::c_lib::STDOUT_ERROR = 0;
            }}"
            ));
        }
        let (item, stream, flag) = if span == plan.stdout {
            (LibItem::StdoutError, "stdout", "STDOUT_ERROR")
        } else if span == plan.stderr {
            (LibItem::StderrError, "stderr", "STDERR_ERROR")
        } else {
            return None;
        };
        self.dependencies.nix = true;
        self.lib_items.borrow_mut().insert(item);
        // A failed flush supplies its own errno. An earlier write failure
        // alone has no saved error number. Flush even after a prior error,
        // unless the program already discarded the failed output.
        let check = if span == plan.stdout && !plan.discards.is_empty() {
            "if crate::c_lib::STDOUT_DISCARDED && crate::c_lib::STDOUT_ERROR == 0 { 0 } else"
        } else {
            ""
        };
        Some(utils::expr!(
            "{check} {{
            let ___failed = crate::c_lib::{flag} != 0;
            match ::std::io::Write::flush(&mut ::std::io::{stream}()) {{
                Err(e) => {{ ::nix::errno::Errno::set_raw(e.raw_os_error().unwrap_or(0)); -1 }},
                Ok(()) if ___failed => {{ ::nix::errno::Errno::set_raw(0); -1 }},
                Ok(()) => 0,
            }}
        }}"
        ))
    }
}
