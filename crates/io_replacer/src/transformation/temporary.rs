//! Turn a single-use, unlinked temporary stream into a file owner. The caller
//! retains its own copy loop, stream buffering, descriptor handoff and close.
use rustc_ast::{self as ast, ptr::P};
use rustc_ast_pretty::pprust;
use rustc_hash::FxHashMap;
use rustc_hir::{
    self as hir, BinOpKind as Op, Expr, ExprKind as E, StmtKind as S,
    def::{DefKind, Res},
};
use rustc_middle::ty::TyCtxt;
use rustc_span::{Span, def_id::LocalDefId};
use utils::{
    expr,
    file::{api_list::Permission, scan::literal_format},
    hir::{
        block_result, called_function, eval_to_int, foreign_c_symbol, local_id, optional_reborrow,
        parent_expr, return_parts, unwrap_drop_temps,
    },
    ty,
};

use super::{
    hir_ctx::{HirCtx, HirLoc},
    stream_ty::{Pot, StreamType},
    visitor::TransformVisitor,
};

#[derive(Default)]
pub(super) struct Plan {
    helpers: FxHashMap<LocalDefId, String>,
    calls: FxHashMap<Span, bool>,
}

struct Context<'a, 'tcx> {
    tcx: TyCtxt<'tcx>,
    hir: &'a HirCtx,
}

fn truth(tcx: TyCtxt<'_>, e: &Expr<'_>) -> Option<bool> {
    match e.kind {
        E::Lit(l) => match l.node {
            ast::LitKind::Bool(b) => Some(b),
            _ => None,
        },
        E::Binary(op, a, b) if op.node == Op::Ne => {
            Some(eval_to_int(a, tcx)? != eval_to_int(b, tcx)?)
        }
        _ => None,
    }
}

fn strip<'tcx>(mut e: &'tcx Expr<'tcx>) -> &'tcx Expr<'tcx> {
    while let E::Cast(inner, _) = e.kind {
        e = inner;
    }
    e
}

fn cstring<'tcx>(tcx: TyCtxt<'tcx>, e: &'tcx Expr<'tcx>) -> Option<&'tcx str> {
    let bytes = literal_format(tcx, strip(e))?.strip_suffix(&[0])?;
    std::str::from_utf8(bytes)
        .ok()
        .filter(|s| !s.contains('\0'))
}

fn global(e: &Expr<'_>) -> Option<LocalDefId> {
    let E::Path(hir::QPath::Resolved(_, p)) = e.kind else { return None };
    let Res::Def(DefKind::Static { .. }, id) = p.res else { return None };
    id.as_local()
}

fn null_test(e: &Expr<'_>) -> Option<LocalDefId> {
    let E::MethodCall(m, name, [], _) = unwrap_drop_temps(e).kind else { return None };
    (m.ident.as_str() == "is_null").then(|| global(name))?
}

fn is_api(tcx: TyCtxt<'_>, e: &Expr<'_>, api: &str) -> bool {
    called_function(e)
        .and_then(|d| foreign_c_symbol(tcx, d))
        .is_some_and(|s| s.as_str() == api)
}

// A signed C byte array constant supplies the primary fallback. Do not
// silently choose the second directory if the two candidates differ.
fn fallback_dir<'tcx>(
    tcx: TyCtxt<'tcx>,
    first: &'tcx Expr<'tcx>,
    second: &'tcx Expr<'tcx>,
) -> Option<&'tcx str> {
    let E::MethodCall(m, path, [], _) = first.kind else { return None };
    let E::Path(hir::QPath::Resolved(_, p)) = path.kind else { return None };
    let Res::Def(DefKind::Const, id) = p.res else { return None };
    let E::Array(entries) = tcx.hir_maybe_body_owned_by(id.as_local()?)?.value.kind else {
        return None;
    };
    let bytes = literal_format(tcx, strip(second))?;
    if m.ident.as_str() != "as_ptr" || entries.len() != bytes.len() {
        return None;
    }
    for (item, &byte) in entries.iter().zip(bytes) {
        if !matches!(strip(item).kind, E::Lit(l) if l.node == ast::LitKind::Byte(byte)) {
            return None;
        }
    }
    cstring(tcx, second)
}

fn template_format<'tcx>(tcx: TyCtxt<'tcx>, fmt: &'tcx Expr<'tcx>) -> Option<()> {
    // A conditional leading slash may be skipped with a one-byte offset.
    let mut fmt = strip(fmt);
    if let E::AddrOf(_, _, expr) = fmt.kind {
        let E::Unary(hir::UnOp::Deref, ptr) = expr.kind else { return None };
        let E::MethodCall(m, base, [_], _) = ptr.kind else { return None };
        if m.ident.as_str() != "offset" {
            return None;
        }
        fmt = base;
    }
    (cstring(tcx, fmt)? == "/%.*sXXXXXX").then_some(())
}

fn enclosing_if<'tcx>(tcx: TyCtxt<'tcx>, e: &Expr<'_>) -> Option<&'tcx Expr<'tcx>> {
    tcx.hir_parent_iter(e.hir_id).find_map(|(_, node)| {
        let hir::Node::Expr(branch) = node else { return None };
        matches!(branch.kind, E::If(..)).then_some(branch)
    })
}

// Crat renders a nullable byte view as an empty slice or a raw slice.
// Verify both uses borrow the generated name, including the unlink path.
fn name_view(tcx: TyCtxt<'_>, branch: &Expr<'_>, name: LocalDefId) -> Option<()> {
    let E::If(test, _, Some(bytes)) = branch.kind else { return None };
    let ([], view) = block_result(bytes)? else { return None };
    let E::Call(_, [ptr, _]) = view.kind else { return None };
    let id = called_function(view)?;
    (null_test(test)? == name
        && global(ptr)? == name
        && tcx.crate_name(id.krate).as_str() == "core"
        && tcx.item_name(id).as_str() == "from_raw_parts")
        .then_some(())
}

fn temp_creation(tcx: TyCtxt<'_>, creator: &Expr<'_>, name: LocalDefId) -> Option<()> {
    let E::Call(_, [arg]) = creator.kind else { return None };
    let E::MethodCall(method, path, [], _) = arg.kind else { return None };
    if method.ident.as_str() != "as_mut" || global(path)? != name {
        return None;
    }
    let body = tcx.hir_maybe_body_owned_by(called_function(creator)?.as_local()?)?;
    let [param] = body.params else { return None };
    let ([], wrap) = return_parts(body)? else { return None };
    crate::descriptor::safer(tcx, wrap)?;
    let E::Call(_, [create]) = wrap.kind else { return None };
    let E::Call(_, [arg]) = create.kind else { return None };
    (is_api(tcx, create, "mkstemp") && local_id(optional_reborrow(tcx, arg)?)? == param.pat.hir_id)
        .then_some(())
}

// The success path must unlink the template unconditionally. A cleanup
// registration, delayed unlink or other side effect requires the original.
fn unlinks(tcx: TyCtxt<'_>, call: &Expr<'_>) -> Option<()> {
    let body = tcx.hir_maybe_body_owned_by(called_function(call)?.as_local()?)?;
    let ([], unlink) = return_parts(body)? else { return None };
    let E::Call(_, [path]) = unlink.kind else { return None };
    let E::MethodCall(method, arg, [], _) = path.kind else { return None };
    (is_api(tcx, unlink, "unlink")
        && method.ident.as_str() == "as_ptr"
        && local_id(arg)? == body.params.first()?.pat.hir_id)
        .then_some(())
}

impl<'tcx> Context<'_, 'tcx> {
    fn calls(&self, owner: LocalDefId) -> impl Iterator<Item = &'tcx Expr<'tcx>> + '_ {
        self.hir
            .callee_span_to_hir_id
            .values()
            .filter(move |site| site.owner.def_id == owner)
            .map(|&site| self.tcx.hir_expect_expr(site))
    }

    fn text(&self, span: Span) -> Option<String> {
        if span.is_dummy() || span.from_expansion() {
            return None;
        }
        // This also rejects cross-file spans.
        self.tcx.sess.source_map().span_to_snippet(span).ok()
    }

    // The template search checks an environment-selected directory and
    // falls back to a fixed directory. Only a null directory argument and
    // a short, literal basename prefix use that policy unchanged.
    fn directory(&self, search: &'tcx Expr<'tcx>) -> Option<(&'tcx str, &'tcx str, &'tcx str)> {
        let tcx = self.tcx;
        let E::Call(_, [_, _, dir, prefix, allow]) = search.kind else { return None };
        let E::AddrOf(_, _, dir) = dir.kind else { return None };
        let E::Array([]) = dir.kind else { return None };
        let prefix = cstring(tcx, prefix)?;
        if !truth(tcx, allow)? || prefix.is_empty() || prefix.len() > 5 || prefix.contains('/') {
            return None;
        }
        let fun = called_function(search)?.as_local()?;
        let mut env = None;
        let mut fallback = None;
        let mut format = false;
        for call in self.calls(fun) {
            let E::Call(_, args) = call.kind else { continue };
            match args {
                [key] if is_api(tcx, call, "secure_getenv") || is_api(tcx, call, "getenv") => {
                    if env.replace(cstring(tcx, key)?).is_some() {
                        return None;
                    }
                }
                [first, path] if is_api(tcx, call, "strcmp") => {
                    if fallback.replace(fallback_dir(tcx, first, path)?).is_some() {
                        return None;
                    }
                }
                [_, fmt, _, _] if is_api(tcx, call, "sprintf") => {
                    template_format(tcx, fmt)?;
                    format = true;
                }
                _ => {
                    let id = called_function(call)?;
                    if let Some(sym) = foreign_c_symbol(tcx, id) {
                        if !matches!(sym.as_str(), "__errno_location" | "memcpy" | "strlen") {
                            return None;
                        }
                    } else if let Some(local) = id.as_local() {
                        // Directory tests may read metadata, with no other C effects.
                        let mut checks = self.calls(local);
                        if !is_api(tcx, checks.next()?, "stat") || checks.next().is_some() {
                            return None;
                        }
                    }
                }
            }
        }
        format.then_some((env?, fallback?, prefix))
    }

    fn helper(&self, id: LocalDefId) -> Option<String> {
        let tcx = self.tcx;
        let body = tcx.hir_maybe_body_owned_by(id)?;
        let [output, filename] = body.params else { return None };
        let ([prefix @ .., create, publish, export], success) = return_parts(body)? else {
            return None;
        };
        let (S::Expr(create), S::Semi(publish), S::Expr(export)) =
            (create.kind, publish.kind, export.kind)
        else {
            return None;
        };
        let E::Assign(dst, stream, _) = publish.kind else { return None };
        let E::Unary(hir::UnOp::Deref, ptr) = dst.kind else { return None };
        let E::If(test, _, None) = export.kind else { return None };
        let E::Unary(hir::UnOp::Not, query) = unwrap_drop_temps(test).kind else { return None };
        let E::MethodCall(m, base, [], _) = query.kind else { return None };
        if local_id(ptr)? != output.pat.hir_id
            || !truth(tcx, success)?
            || m.ident.as_str() != "is_none"
            || local_id(base)? != filename.pat.hir_id
        {
            return None;
        }
        let E::If(missing, first, Some(_)) = create.kind else { return None };
        let name = null_test(missing)?;
        let stream = global(stream)?;
        for slot in [name, stream] {
            if !matches!(
                tcx.hir_parent_iter(tcx.local_def_id_to_hir_id(slot))
                    .next()?
                    .1,
                hir::Node::Stmt(_)
            ) || eval_to_int(tcx.hir_body_owned_by(slot).value, tcx)? != 0
            {
                return None;
            }
        }
        let mut setup = String::new();
        for stmt in prefix {
            match stmt.kind {
                S::Let(_) => setup.push_str(&self.text(stmt.span)?),
                S::Item(id) if [name, stream].contains(&id.owner_id.def_id) => (),
                _ => return None,
            }
        }
        self.create(first, name, stream, &setup)
    }

    fn create(
        &self,
        first: &'tcx Expr<'tcx>,
        name: LocalDefId,
        stream: LocalDefId,
        setup: &str,
    ) -> Option<String> {
        let tcx = self.tcx;
        let id = first.hir_id.owner.def_id;
        let mut directory = None;
        let mut name_error = None;
        let mut writer = None;
        for call in self.calls(id).filter(|e| first.span.contains(e.span)) {
            let E::Call(_, args) = call.kind else { continue };
            match args {
                [_, _, _, _, _] => {
                    if directory.replace((call, self.directory(call)?)).is_some() {
                        return None;
                    }
                }
                [_, err, _] if is_api(tcx, call, "error") && matches!(err.kind, E::If(..)) => {
                    if name_error.replace(self.text(call.span)?).is_some() {
                        return None;
                    }
                }
                [fd, modes] if is_api(tcx, call, "fdopen") => {
                    if writer.is_some() {
                        return None;
                    }
                    let E::If(_, a, Some(b)) = modes.kind else { return None };
                    for choice in [a, b] {
                        let ([], s) = block_result(choice)? else { return None };
                        if !matches!(cstring(tcx, s)?, "w+" | "w+b") {
                            return None;
                        }
                    }
                    let E::Assign(target, _, _) = parent_expr(tcx, call.hir_id)?.kind else {
                        return None;
                    };
                    if global(target)? != stream {
                        return None;
                    }
                    writer = Some((local_id(fd)?, call));
                }
                _ => {}
            }
        }
        let (search, (key, fallback, prefix)) = directory?;
        let name_error = name_error?;
        let (fd, open) = writer?;
        let hir::Node::LetStmt(let_fd) = tcx.parent_hir_node(fd) else { return None };
        let creator = let_fd.init?;
        temp_creation(tcx, creator, name)?;
        let E::If(test, failed, Some(ok)) = enclosing_if(tcx, open)?.kind else { return None };
        let E::Binary(cmp, check, zero) = unwrap_drop_temps(test).kind else { return None };
        if cmp.node != Op::Lt || local_id(check)? != fd || eval_to_int(zero, tcx)? != 0 {
            return None;
        }
        let ([_], check) = block_result(ok)? else { return None };
        let E::If(check, rejected, Some(created)) = check.kind else { return None };
        if null_test(check)? != stream {
            return None;
        }
        let ([action], stop) = block_result(created)? else { return None };
        let S::Semi(unlink) = action.kind else { return None };
        let E::Call(_, [path, fp]) = unlink.kind else { return None };
        name_view(tcx, path, name)?;
        if global(fp)? != stream || !matches!(stop.kind, E::Break(..)) {
            return None;
        }
        unlinks(tcx, unlink)?;

        // Replacing the creator drops its raw allocation and stdio setup.
        // Decline additional work, including a second creation or unlink
        // helper. The fdopen failure diagnostics are unreachable with File.
        for e in self.calls(id).filter(|e| first.span.contains(e.span)) {
            if [search, creator, open, unlink]
                .iter()
                .any(|c| c.hir_id == e.hir_id)
                || failed.span.contains(e.span)
                || rejected.span.contains(e.span)
            {
                continue;
            }
            let id = called_function(e)?;
            if let Some(sym) = foreign_c_symbol(tcx, id) {
                if sym.as_str() == "error" {
                    // Only the name builder's failure branches may disappear.
                    let E::If(_, branch, None) = enclosing_if(tcx, e)?.kind else { return None };
                    let ([stmt], result) = block_result(branch)? else { return None };
                    if branch.span.hi() > creator.span.lo()
                        || !matches!(stmt.kind, S::Semi(call) if call.hir_id == e.hir_id)
                        || truth(tcx, result)?
                    {
                        return None;
                    }
                } else if !matches!(sym.as_str(), "realloc" | "free" | "__errno_location") {
                    return None;
                }
            } else if !matches!(tcx.crate_name(id.krate).as_str(), "core" | "bytemuck") {
                return None;
            }
        }
        for lhs in self
            .hir
            .lhs_to_rhs
            .keys()
            .filter(|s| first.span.contains(**s))
        {
            if let Some(HirLoc::Global(target)) = self.hir.bound_span_to_loc.get(lhs)
                && ![stream, name].contains(target)
            {
                return None;
            }
        }

        let diagnostic = self.diagnostic(failed, name)?;
        Some(file_owner(
            (key, fallback, prefix),
            setup,
            &name_error,
            &diagnostic,
        ))
    }

    fn diagnostic(&self, failed: &'tcx Expr<'tcx>, name: LocalDefId) -> Option<String> {
        let tcx = self.tcx;
        let id = failed.hir_id.owner.def_id;
        // Keep the program's diagnostics and quoting calls in the original
        // module. Replace only the temporary raw view inside the error path.
        let mut views = self
            .calls(id)
            .filter(|e| failed.span.contains(e.span))
            .filter_map(|e| {
                let branch = enclosing_if(tcx, e)?;
                name_view(tcx, branch, name)?;
                Some(branch.span)
            });
        let view = views.next()?;
        if views.next().is_some() || view.from_expansion() || !failed.span.contains(view) {
            return None;
        }
        let begin = self.text(failed.span.with_hi(view.lo()))?;
        let end = self.text(failed.span.with_lo(view.hi()))?;
        Some(format!(
            "{begin}::bytemuck::cast_slice::<_, i8>(&___bytes){end}"
        ))
    }
}

// The original FILE layer is redundant here. mkstemp supplies a read/write
// owner at position zero and no name escapes. Keep the fallible operations
// in order, including reservation of the standard descriptor numbers.
fn file_owner(
    (key, fallback, prefix): (&str, &str, &str),
    setup: &str,
    name_error: &str,
    diagnostic: &str,
) -> String {
    let file = crate::descriptor::safer_file("Some(___fd)");
    let filename = format!("{prefix}XXXXXX");
    format!("{{
            {setup}
            let ___dir = ::std::env::var_os({key:?})
                .map(::std::path::PathBuf::from).filter(|d| d.is_dir())
                .unwrap_or_else(|| ::std::path::PathBuf::from({fallback:?}));
            let ___template = ___dir.join({filename:?});
            let ___valid = ___dir.is_dir();
            if !___valid || ___template.as_os_str().len() >= ::nix::libc::PATH_MAX as usize {{
                let ___err = if ___valid {{::nix::errno::Errno::EINVAL}} else {{::nix::errno::Errno::ENOENT}};
                ___err.set();
                {name_error};
                ___err.set();
                return None;
            }}
            let ___opened = ::nix::unistd::mkstemp(&___template).and_then(|(___fd, ___path)| {{
                let ___file = {file}.ok_or_else(::nix::errno::Errno::last)?;
                let _ = ::nix::unistd::unlink(&___path);
                Ok(___file)
            }});
            match ___opened {{
                Ok(f) => Some(f),
                Err(___err) => {{
                    let mut ___bytes = ___template.as_os_str().as_encoded_bytes().to_vec();
                    ___bytes.push(0);
                    ___err.set();
                    {diagnostic}
                    ___err.set();
                    None
                }}
            }}
        }}")
}

pub(super) fn plan(tcx: TyCtxt<'_>, hir: &HirCtx, pots: &FxHashMap<HirLoc, Pot<'_>>) -> Plan {
    let ctx = Context { tcx, hir };
    let mut plan = Plan::default();
    for &site in hir.callee_span_to_hir_id.values() {
        let call = tcx.hir_expect_expr(site);
        let E::Call(_, [out, none]) = call.kind else { continue };
        let E::AddrOf(_, hir::Mutability::Mut, place) = out.kind else { continue };
        let E::Path(hir::QPath::Resolved(_, path)) = none.kind else { continue };
        let Res::Def(DefKind::Ctor(..), ctor) = path.res else { continue };
        if !tcx.is_lang_item(tcx.parent(ctor), hir::LangItem::OptionNone) {
            continue;
        }
        let Some(local) = local_id(place) else { continue };
        // On failure the C helper leaves a fresh, null output untouched.
        let hir::Node::LetStmt(binding) = tcx.parent_hir_node(local) else { continue };
        if !binding
            .init
            .is_some_and(|init| utils::hir::is_null_pointer(tcx, strip(init)))
        {
            continue;
        }
        let Some(pot) = pots.get(&HirLoc::Local(local)) else { continue };
        if !pot.permissions.contains(Permission::Close)
            || hir
                .rhs_of_lhs(HirLoc::Local(local))
                .any(|(_, id)| !utils::hir::is_null_pointer(tcx, strip(tcx.hir_expect_expr(*id))))
        {
            continue;
        }
        let buffered = match pot.ty {
            StreamType::Option(StreamType::BufWriter(StreamType::File)) => true,
            StreamType::Option(StreamType::File) => false,
            _ => continue,
        };
        let Some(id) = called_function(call).and_then(|id| id.as_local()) else { continue };
        if call.span.from_expansion()
            || tcx.def_span(id).from_expansion()
            || tcx.visibility(id).is_public()
            || tcx.codegen_fn_attrs(id).contains_extern_indicator()
            || utils::ir::path_uses(tcx, Res::Def(DefKind::Fn, id.to_def_id())).len() != 1
            || crate::single_call_path(tcx, call).is_none()
        {
            continue;
        }
        if let Some(body) = ctx.helper(id) {
            plan.helpers.insert(id, body);
            plan.calls.insert(call.span, buffered);
        }
    }
    plan
}

impl TransformVisitor<'_, '_, '_> {
    pub(super) fn temporary_stream(&self, e: &ast::Expr) -> Option<ast::Expr> {
        let buffered = *self.temporary.calls.get(&e.span)?;
        let ast::ExprKind::Call(f, args) = &e.kind else { return None };
        let ast::ExprKind::AddrOf(_, _, slot) = &args.first()?.kind else { return None };
        let f = pprust::expr_to_string(f);
        let slot = pprust::expr_to_string(slot);
        let convert = if buffered {
            ".map(::std::io::BufWriter::new)"
        } else {
            ""
        };
        Some(expr!("{{ {slot} = {f}(){convert}; {slot}.is_some() }}"))
    }

    pub(super) fn temporary_helper(&mut self, item: &mut ast::Item) -> bool {
        let ast::ItemKind::Fn(f) = &mut item.kind else { return false };
        let Some(id) = self.ast_to_hir.global_map.get(&item.id) else { return false };
        let Some(body) = self.temporary.helpers.remove(id) else { return false };
        let ast::ExprKind::Block(block, _) = expr!("{body}").kind else { unreachable!() };
        f.body = Some(block);
        f.sig.decl.inputs.clear();
        f.sig.decl.output = ast::FnRetTy::Ty(P(ty!("Option<::std::fs::File>")));
        self.dependencies.nix_fs = true;
        self.dependencies.rustix_features.push("fs");
        self.dependencies.bytemuck.set(true);
        true
    }
}

#[cfg(test)]
mod tests {
    use crate::tests::run_test;

    const STREAM: &str = r#"
extern "C" {
    fn secure_getenv(key: *const i8) -> *mut i8;
    fn strcmp(a: *const i8, b: *const i8) -> i32;
    fn mkstemp(p: *mut i8) -> i32;
    fn unlink(p: *const i8) -> i32;
    fn fcntl(fd: i32, cmd: i32, ...) -> i32;
    fn close(fd: i32) -> i32;
    fn __errno_location() -> *mut i32;
    fn error(status: i32, err: i32, fmt: *const i8, ...);
    fn notice();
}
const FALLBACK: [i8; 5] = [b'/' as i8, b't' as i8, b'm' as i8, b'p' as i8, b'\0' as i8];
unsafe fn choose(out: &mut [i8], size: usize, dir: &[i8], prefix: &[i8], env: bool) -> i32 {
    let mut p = secure_getenv(b"WORKDIR\0" as *const u8 as *const i8);
    if p.is_null() && strcmp(FALLBACK.as_ptr(), b"/tmp\0" as *const u8 as *const i8)==0 {
        p = FALLBACK.as_ptr() as *mut i8;
    }
    sprintf(out.as_mut_ptr(), b"/%.*sXXXXXX\0" as *const u8 as *const i8, 4, prefix.as_ptr());
    0
}
unsafe fn keep_free(mut fd: i32) -> i32 {
    if 0 <= fd && fd <= 2 {
        let copy = fcntl(fd, 0, 3);
        let old = *__errno_location();
        close(fd);
        *__errno_location() = old;
        fd = copy;
    }
    fd
}
unsafe fn create(mut path: Option<&mut i8>) -> i32 {
    keep_free(mkstemp(path.as_deref_mut().map_or(std::ptr::null_mut::<i8>(), |x| x)))
}
unsafe fn hide(path: &[i8], stream: *mut FILE) {
    unlink(path.as_ptr());
}
unsafe fn spool(out: *mut *mut FILE, mut path: Option<&mut *mut i8>) -> bool {
    static mut NAME: *mut i8 = 0 as *mut i8;
    static mut STREAM: *mut FILE = 0 as *mut FILE;
    if NAME.is_null() {
        'new: {
            let mut buf = [0i8; 1024];
            if choose(&mut buf, 1024, &[], bytemuck::cast_slice(b"work\0"), true) != 0 {
                error(0, if *__errno_location() == 22 { 36 } else { *__errno_location() },
                    b"bad path\0" as *const u8 as *const i8);
                return false;
            }
            NAME = buf.as_mut_ptr();
            let fd = create(NAME.as_mut());
            if fd < 0 {
                error(0, *__errno_location(), b"bad file %s\0" as *const u8 as *const i8,
                    if NAME.is_null() { &[] } else { std::slice::from_raw_parts(NAME, 1024) }.as_ptr());
            } else {
                STREAM = fdopen(fd, if 0 != 0 {
                    b"w+b\0" as *const u8 as *const i8
                } else { b"w+\0" as *const u8 as *const i8 });
                if STREAM.is_null() {
                    close(fd);
                    unlink(NAME);
                } else {
                    hide(if NAME.is_null(){ &[] } else { std::slice::from_raw_parts(NAME, 1024) }, STREAM);
                    break 'new;
                }
            }
            return false;
        }
    } else { return false; }
    *out = STREAM;
    if !path.is_none() { *path.unwrap() = NAME; }
    true
}
unsafe fn run() -> i32 {
    let mut fp = 0 as *mut FILE;
    if !spool(&raw mut fp, None) { return -1; }
    fwrite(b"x" as *const u8 as *const libc::c_void, 1, 1, fp);
    fclose(fp)
}
"#;

    #[test]
    fn unlinking_temporary_keeps_directory_prefix_and_creation_diagnostics() {
        run_test(
            STREAM,
            &[
                "::nix::unistd::mkstemp",
                "var_os(\"WORKDIR\")",
                "workXXXXXX",
                "bad file %s",
                "fcntl_dupfd_cloexec",
                "spool().map(",
            ],
            &["static mut STREAM"],
        );
    }

    #[test]
    fn unbuffered_owner_can_be_closed_directly() {
        let code = STREAM.replace(
            r#"fwrite(b"x" as *const u8 as *const libc::c_void, 1, 1, fp);"#,
            "",
        );
        run_test(
            &code,
            &["::nix::unistd::mkstemp"],
            &["static mut STREAM", "spool().map("],
        );
    }

    #[test]
    fn reusable_named_or_observable_streams_keep_their_helper() {
        for code in [
            format!("{STREAM} unsafe fn repeat() {{ loop {{run();}} }}"),
            format!("{STREAM} unsafe fn twice() {{ run(); run(); }}"),
            STREAM.replace("let fd = create", "notice(); let fd = create"),
            STREAM.replace(
                "if fd < 0",
                r#"error(0, 0, b"notice\0".as_ptr() as *const i8); if fd < 0"#,
            ),
            STREAM.replace("unlink(path.as_ptr());", "notice(); unlink(path.as_ptr());"),
            STREAM.replace("}, STREAM);", "}, STREAM); notice();"),
            STREAM.replace(
                "let fd = create",
                "static mut SAVED:*mut i8=0 as *mut i8; SAVED = NAME; let fd = create",
            ),
            STREAM.replace(
                "spool(&raw mut fp, None)",
                "spool(&raw mut fp, Some(&mut std::ptr::null_mut()))",
            ),
            STREAM.replace("b\"w+", "b\"a+"),
            STREAM.replace("b\"/tmp", "b\"/run"),
        ] {
            run_test(&code, &["static mut STREAM"], &["::nix::unistd::mkstemp"]);
        }
    }
}
