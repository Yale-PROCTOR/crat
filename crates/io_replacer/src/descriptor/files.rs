//! Recover descriptor owners and follow borrows across direct calls. A
//! parameter must change at every call site, including callers reached only
//! through another helper. Commit a connected set of edits together.

use rustc_hir::ExprKind as E;

use super::*;

fn static_destination(tcx: TyCtxt<'_>, mut expr: &hir::Expr<'_>) -> bool {
    let types = tcx.typeck(expr.hir_id.owner);
    loop {
        match expr.kind {
            E::Path(hir::QPath::Resolved(_, path)) => {
                return matches!(path.res, Res::Def(DefKind::Static { .. }, _))
                    && types.expr_ty(expr).is_raw_ptr();
            }
            E::AddrOf(_, _, place) => {
                let E::Unary(UnOp::Deref, base) = place.kind else { return false };
                expr = base;
            }
            E::MethodCall(method, base, [_], _)
                if matches!(method.ident.as_str(), "offset" | "add") =>
            {
                expr = base;
            }
            E::Cast(base, _) => expr = base,
            _ => return false,
        }
    }
}

#[derive(Clone, Copy)]
enum Handle {
    File,
    // The owner can be a named file or a standard stream. The outer option
    // distinguishes a failed open from a successful choice of either one.
    Mixed { standard: &'static str, lazy: bool },
    Pair,
    Borrow,
}

impl Handle {
    fn ty(self) -> Ty {
        match self {
            Self::File => utils::ty!("Option<::std::fs::File>"),
            Self::Mixed {
                standard,
                lazy: true,
            } => {
                utils::ty!(
                    "Option<Result<::std::fs::File, ::std::sync::LazyLock<::std::io::{standard}>>>"
                )
            }
            Self::Mixed { standard, .. } => {
                utils::ty!("Option<Result<::std::fs::File, ::std::io::{standard}>>")
            }
            Self::Pair => utils::ty!("[Option<::std::os::fd::OwnedFd>;2]"),
            Self::Borrow => utils::ty!("::std::os::fd::BorrowedFd<'_>"),
        }
    }

    fn borrow(self, name: &str) -> String {
        match self {
            Self::File | Self::Pair => {
                format!("::std::os::fd::AsFd::as_fd({name}.as_ref().unwrap())")
            }
            Self::Mixed { lazy, .. } => {
                let stream = if lazy { "&**s" } else { "s" };
                format!(
                    "match {name}.as_ref().unwrap() {{
                        Ok(f) => ::std::os::fd::AsFd::as_fd(f),
                        Err(s) => ::std::os::fd::AsFd::as_fd({stream})
                    }}"
                )
            }
            Self::Borrow => name.to_owned(),
        }
    }

    fn raw_fd(self, name: &str) -> Expr {
        let view = self.borrow(name);
        expr!("::std::os::fd::AsRawFd::as_raw_fd(&({view}))")
    }
}

#[derive(Default)]
struct Plan {
    handles: FxHashMap<HirId, Handle>,
    pending: Vec<HirId>,
    borrows: Vec<(HirId, HirId, String)>,
    edits: FxHashMap<HirId, Expr>,
    transfers: FxHashMap<HirId, Expr>,
    anchored: bool,
}

fn standard(n: i32) -> Option<&'static str> {
    Some(match n {
        0 => "Stdin",
        1 => "Stdout",
        2 => "Stderr",
        _ => return None,
    })
}

fn peel<'a>(tcx: TyCtxt<'_>, mut e: &'a hir::Expr<'a>) -> &'a hir::Expr<'a> {
    while let E::Cast(inner, _) = e.kind
        && tcx.typeck(e.hir_id.owner).expr_ty(e) == tcx.types.i32
    {
        e = inner;
    }
    e
}

fn pipe_call(tcx: TyCtxt<'_>, id: HirId) -> Option<HirId> {
    let parent = parent_expr(tcx, id)?;
    let E::MethodCall(method, _, [], _) = parent.kind else { return None };
    if method.ident.as_str() != "as_mut_ptr" {
        return None;
    }
    let call = parent_expr(tcx, parent.hir_id)?;
    matches!(foreign_name(tcx, call)?.as_str(), "pipe" | "pipe2").then_some(call.hir_id)
}

fn pipe_index(tcx: TyCtxt<'_>, e: &hir::Expr<'_>) -> Option<i32> {
    let E::Index(_, idx, _) = e.kind else { return None };
    let index = utils::hir::eval_to_int(idx, tcx)?;
    matches!(index, 0 | 1).then_some(index)
}

// The error path may skip an earlier close. When that close immediately
// invalidates its local, the final cleanup can still inspect the owner.
fn invalidated_after_close(tcx: TyCtxt<'_>, call: HirId, place: HirId) -> bool {
    let Some(binding) = local_id(tcx.hir_expect_expr(place)) else { return false };
    let hir::Node::Stmt(stmt) = tcx.parent_hir_node(call) else { return false };
    let hir::Node::Block(block) = tcx.parent_hir_node(stmt.hir_id) else { return false };
    let mut stmts = block.stmts.iter().skip_while(|s| s.hir_id != stmt.hir_id);
    let Some(hir::StmtKind::Semi(next)) = stmts.nth(1).map(|s| s.kind) else { return false };
    matches!(next.kind, E::Assign(lhs, rhs, _) if local_id(lhs) == Some(binding) && negative_one(rhs))
}

impl TransformVisitor<'_> {
    pub(super) fn collect_files(&mut self, calls: &Calls<'_>) {
        let tcx = self.tcx;
        let mut roots = FxHashSet::default();
        for &id in calls.args.keys() {
            let hir::Node::Expr(call) = tcx.hir_node(id) else { continue };
            let Some(name) = foreign_name(tcx, call) else { continue };
            let E::Call(_, [first, ..]) = call.kind else { continue };
            let binding = match name.as_str() {
                "open" => {
                    let source = parent_expr(tcx, id)
                        .filter(|e| matches!(e.kind, E::Cast(..)))
                        .unwrap_or(call);
                    match tcx.parent_hir_node(source.hir_id) {
                        hir::Node::LetStmt(stmt) => Some(stmt.pat.hir_id),
                        hir::Node::Expr(hir::Expr {
                            kind: E::Assign(lhs, _, _),
                            ..
                        }) => fields::binding(tcx, lhs),
                        _ => None,
                    }
                }
                "pipe" | "pipe2" => {
                    let E::MethodCall(_, base, [], _) = first.kind else { continue };
                    local_id(base)
                }
                "read" | "write" | "isatty" | "fstat" | "fstatfs" | "ioctl" | "lseek"
                | "fchdir" | "ftruncate" | "fcntl" | "posix_fadvise" | "copy_file_range"
                | "dup2" => local_id(peel(tcx, first)),
                _ => None,
            };
            if let Some(binding) = binding {
                roots.insert(binding);
            }
        }
        for root in roots {
            if self.file_types.contains_key(&root) {
                continue;
            }
            let mut plan = Plan::default();
            plan.pending.push(root);
            let saved = (
                self.nix,
                self.nix_fs,
                self.bytemuck,
                self.rustix_features.clone(),
            );
            if self.file_plan(calls, &mut plan).is_none() {
                (self.nix, self.nix_fs, self.bytemuck, self.rustix_features) = saved;
                continue;
            }
            self.file_records
                .extend(plan.handles.keys().filter_map(|&id| {
                    matches!(tcx.hir_node(id), hir::Node::Field(_)).then_some(id.owner.def_id)
                }));
            self.file_types
                .extend(plan.handles.into_iter().map(|(id, kind)| (id, kind.ty())));
            self.replacements.extend(plan.edits);
            self.transfers.extend(plan.transfers);
        }
    }

    fn file_plan(&mut self, calls: &Calls<'_>, plan: &mut Plan) -> Option<()> {
        let tcx = self.tcx;
        while let Some(binding) = plan.pending.pop() {
            if plan.handles.contains_key(&binding) {
                continue;
            }
            let slot = match tcx.hir_node(binding) {
                hir::Node::Field(field) => {
                    if tcx.type_of(field.def_id).instantiate_identity() != tcx.types.i32 {
                        return None;
                    }
                    Some(fields::record(tcx, field)?)
                }
                hir::Node::Item(item)
                    if matches!(item.kind, hir::ItemKind::Static(Mutability::Mut, ..)) =>
                {
                    let id = item.owner_id.def_id;
                    let init = tcx.hir_body_owned_by(id).value;
                    if tcx.visibility(id).is_public()
                        || tcx.codegen_fn_attrs(id).contains_extern_indicator()
                        || tcx.type_of(id).instantiate_identity() != tcx.types.i32
                        || utils::hir::eval_to_int(init, tcx) != Some(0)
                    {
                        return None;
                    }
                    let target = Res::Def(tcx.def_kind(id), id.to_def_id());
                    Some((init, utils::ir::path_uses(tcx, target)))
                }
                _ => None,
            };
            if let Some((init, uses)) = slot {
                let kind = self.owner(Some(init), &uses, calls, plan)?;
                plan.handles.insert(binding, kind);
                for id in uses {
                    self.file_use(kind, true, id, true, calls, plan)?;
                }
                continue;
            }
            let uses = self.uses.locals.get(&binding)?.clone();
            let (kind, mutable) = match tcx.parent_hir_node(binding) {
                hir::Node::Param(_) => {
                    let did = binding.owner.def_id;
                    if tcx.typeck(did).node_type(binding) != tcx.types.i32
                        || tcx.def_kind(did) != DefKind::Fn
                    {
                        return None;
                    }
                    let index = tcx
                        .hir_body_owned_by(did)
                        .params
                        .iter()
                        .position(|p| p.pat.hir_id == binding)?;
                    for id in direct_calls(tcx, did, None)? {
                        let E::Call(_, args) = tcx.hir_expect_expr(id).kind else { return None };
                        let arg = args.get(index)?;
                        let ast = calls.args.get(&id)?.get(index)?;
                        if let Some(view) = self.descriptor(ast) {
                            plan.edits
                                .insert(arg.hir_id, expr!("::std::os::fd::AsFd::as_fd({view})"));
                            plan.anchored = true;
                        } else {
                            self.file_alias(arg, calls, plan)?;
                        }
                    }
                    (Handle::Borrow, false)
                }
                hir::Node::LetStmt(stmt) => {
                    let hir::PatKind::Binding(mode, _, _, None) = stmt.pat.kind else {
                        return None;
                    };
                    (self.file_local(stmt, &uses, calls, plan)?, mode.1.is_mut())
                }
                _ => return None,
            };
            plan.handles.insert(binding, kind);
            for &id in &uses {
                self.file_use(kind, mutable, id, Some(&id) == uses.last(), calls, plan)?;
            }
        }
        for (id, base, name) in &plan.borrows {
            plan.edits
                .insert(*id, expr!("{}", plan.handles.get(base)?.borrow(name)));
        }
        plan.anchored.then_some(())
    }

    fn file_alias(&self, arg: &hir::Expr<'_>, calls: &Calls<'_>, plan: &mut Plan) -> Option<()> {
        let tcx = self.tcx;
        let e = peel(tcx, arg);
        let (base, suffix) = if let E::Index(base, ..) = e.kind {
            (base, format!("[{}]", pipe_index(tcx, e)?))
        } else {
            (e, String::new())
        };
        let binding = fields::binding(tcx, base)?;
        plan.pending.push(binding);
        plan.borrows.push((
            arg.hir_id,
            binding,
            format!("{}{suffix}", fields::place(tcx, base, calls)?),
        ));
        Some(())
    }

    fn file_local(
        &mut self,
        stmt: &hir::LetStmt<'_>,
        uses: &[HirId],
        calls: &Calls<'_>,
        plan: &mut Plan,
    ) -> Option<Handle> {
        let tcx = self.tcx;
        let binding = stmt.pat.hir_id;
        let ty = tcx.typeck(binding.owner).node_type(binding);
        if let TyKind::Array(elem, len) = ty.kind()
            && *elem == tcx.types.i32
            && len.try_to_target_usize(tcx) == Some(2)
            && let Some(id) = uses.iter().find_map(|&id| pipe_call(tcx, id))
        {
            let name = tcx.hir_name(binding);
            let pipe = match *calls.args.get(&id)? {
                [_] => "pipe()".to_owned(),
                [_, flags] => {
                    self.nix_fs = true;
                    format!(
                        "pipe2(::nix::fcntl::OFlag::from_bits_retain({}))",
                        pprust::expr_to_string(flags)
                    )
                }
                _ => return None,
            };
            if let Some(init) = stmt.init {
                if !matches!(init.kind, E::Repeat(..) | E::Array(_)) {
                    return None;
                }
                plan.edits.insert(init.hir_id, expr!("[None, None]"));
            }
            plan.edits.insert(
                id,
                expr!(
                    "match ::nix::unistd::{pipe} {{
                Ok((r,w)) => {{ {name}=[Some(r),Some(w)]; 0i32 }},
                Err(_) => -1i32
            }}"
                ),
            );
            plan.anchored = true;
            self.nix = true;
            return Some(Handle::Pair);
        }
        if ty != tcx.types.i32 && ty != tcx.types.i64 {
            return None;
        }
        if let Some(init) = stmt.init
            && let Some(view) = calls.views.get(&init.hir_id)
        {
            let E::Call(_, [stream]) = init.kind else { return None };
            self.check_alias(stream, uses)?;
            let stream = self.descriptor(view)?;
            plan.edits
                .insert(init.hir_id, expr!("::std::os::fd::AsFd::as_fd({stream})"));
            plan.anchored = true;
            return Some(Handle::Borrow);
        }
        self.owner(stmt.init, uses, calls, plan)
    }

    // Don't hold a local borrow across another use of the source, especially
    // a close, reassignment, or a buffered operation on the original stream.
    fn check_alias(&self, source: &hir::Expr<'_>, uses: &[HirId]) -> Option<()> {
        let tcx = self.tcx;
        let binding = local_id(source)?;
        let end = uses.iter().map(|&id| tcx.hir_span(id).hi()).max()?;
        if self.uses.locals.get(&binding)?.iter().any(|&id| {
            let pos = tcx.hir_span(id).lo();
            source.span.hi() <= pos && pos < end
        }) {
            return None;
        }
        Some(())
    }

    fn owner(
        &mut self,
        init: Option<&hir::Expr<'_>>,
        uses: &[HirId],
        calls: &Calls<'_>,
        plan: &mut Plan,
    ) -> Option<Handle> {
        let tcx = self.tcx;
        let mut sources = Vec::new();
        for &id in uses {
            if let Some(e) = parent_expr(tcx, id)
                && let E::Assign(lhs, rhs, _) = e.kind
                && lhs.hir_id == id
            {
                sources.push(rhs);
            }
        }
        // Standard streams need a const initializer in a static slot.
        let lazy =
            init.is_some_and(|e| matches!(tcx.parent_hir_node(e.hir_id), hir::Node::Item(_)));
        if let Some(init) = init {
            if sources.is_empty() && !matches!(init.kind, E::Call(..) | E::Cast(..)) {
                self.check_alias(init, uses)?;
                self.file_alias(init, calls, plan)?;
                return Some(Handle::Borrow);
            }
            // A zero initializer can itself denote stdin when the open
            // occurs only in one arm of a conditional.
            let block = |id| {
                tcx.hir_parent_iter(id)
                    .find_map(|(id, node)| matches!(node, hir::Node::Block(_)).then_some(id))
            };
            let placeholder = !lazy
                && matches!(init.kind,E::Lit(_) if utils::hir::eval_to_int(init,tcx)==Some(0))
                && (matches!(tcx.parent_hir_node(init.hir_id), hir::Node::ExprField(_))
                    || sources
                        .first()
                        .is_some_and(|src| block(init.hir_id) == block(src.hir_id)));
            if !sources.is_empty() && (negative_one(init) || placeholder) {
                plan.edits.insert(init.hir_id, expr!("None"));
            } else {
                sources.push(init);
            }
        }
        let mut kind = Handle::File;
        let mut opens = Vec::new();
        for e in sources {
            let value = if let E::Cast(value, _) = e.kind {
                value
            } else {
                e
            };
            if foreign_name(tcx, value).is_some_and(|n| n.as_str() == "open") {
                opens.push((e.hir_id, *calls.args.get(&value.hir_id)?));
            } else if let Some(standard) = utils::hir::eval_to_int(e, tcx).and_then(standard) {
                if matches!(kind,Handle::Mixed { standard: other, .. } if other!=standard) {
                    return None;
                }
                kind = Handle::Mixed { standard, lazy };
                let function = standard.to_lowercase();
                let stream = if lazy {
                    expr!("Some(Err(::std::sync::LazyLock::new(::std::io::{function})))")
                } else {
                    expr!("Some(Err(::std::io::{function}()))")
                };
                plan.edits.insert(e.hir_id, stream);
            } else if negative_one(e) {
                plan.edits.insert(e.hir_id, expr!("None"));
            } else {
                return None;
            }
        }
        if opens.is_empty() {
            return None;
        }
        for (id, args) in opens {
            let [path, flags, rest @ ..] = args else { return None };
            // An unresolved C string (e.g. a raw argv element) does not
            // prevent owning the file returned by open.
            let path = if let Some(bytes) = self.c_byte_slice(path) {
                format!("::std::ffi::CStr::from_bytes_until_nul({bytes}).unwrap()")
            } else {
                let arg = self.ast_to_hir.get_expr(unwrap_paren(path).id, tcx)?;
                let TyKind::RawPtr(elem, _) = tcx.typeck(arg.hir_id.owner).expr_ty(arg).kind()
                else {
                    return None;
                };
                if *elem != tcx.types.i8 && *elem != tcx.types.u8 {
                    return None;
                }
                format!(
                    "::std::ffi::CStr::from_ptr(({}) as _)",
                    pprust::expr_to_string(path)
                )
            };
            let mode = match rest {
                // A two-argument call cannot supply the mode required for creation.
                [] if self
                    .ast_to_hir
                    .constant_int(flags, tcx)
                    .is_none_or(|n| n & (0o100 | 0o20000000) == 0) =>
                {
                    "::nix::sys::stat::Mode::empty()".to_string()
                }
                [mode] => format!(
                    "::nix::sys::stat::Mode::from_bits_truncate(({}) as _)",
                    pprust::expr_to_string(mode)
                ),
                _ => return None,
            };
            let flags = pprust::expr_to_string(flags);
            let mixed = if matches!(kind, Handle::Mixed { .. }) {
                ".map(Ok)"
            } else {
                ""
            };
            plan.edits.insert(
                id,
                expr!(
                    "::nix::fcntl::open(
                {path},
                ::nix::fcntl::OFlag::from_bits_retain({flags}), {mode}
            ).ok().map(::std::fs::File::from){mixed}"
                ),
            );
        }
        plan.anchored = true;
        self.nix_fs = true;
        Some(kind)
    }

    fn file_use(
        &mut self,
        kind: Handle,
        mutable: bool,
        id: HirId,
        last: bool,
        calls: &Calls<'_>,
        plan: &mut Plan,
    ) -> Option<()> {
        let tcx = self.tcx;
        let mut name = fields::place(tcx, tcx.hir_expect_expr(id), calls)?;
        let mut value = id;
        if matches!(kind, Handle::Pair) {
            if let Some(call) = pipe_call(tcx, id) {
                return plan.edits.contains_key(&call).then_some(());
            }
            let index = parent_expr(tcx, id)?;
            name.push_str(&format!("[{}]", pipe_index(tcx, index)?));
            value = index.hir_id;
        }
        if let Some(cast) = parent_expr(tcx, value)
            && matches!(cast.kind, E::Cast(..))
            && tcx.typeck(id.owner).expr_ty(cast) == tcx.types.i32
        {
            value = cast.hir_id;
        }
        if let hir::Node::LetStmt(alias) = tcx.parent_hir_node(value) {
            plan.pending.push(alias.pat.hir_id);
            return Some(());
        }
        let parent = parent_expr(tcx, value)?;
        if matches!(parent.kind,E::Assign(dst,_,_) if dst.hir_id==value)
            && matches!(kind, Handle::File | Handle::Mixed { .. })
        {
            return Some(());
        }
        if let Some(test) = error_test(parent, value)
            && !matches!(kind, Handle::Borrow)
        {
            let method = if test { "is_none" } else { "is_some" };
            plan.edits.insert(parent.hir_id, expr!("{name}.{method}()"));
            return Some(());
        }
        // A redirection may skip closing its source if it is already the target.
        if let E::Binary(op, lhs, rhs) = parent.kind
            && matches!(op.node, hir::BinOpKind::Eq | hir::BinOpKind::Ne)
            && matches!(kind, Handle::Pair | Handle::Borrow)
        {
            let target = if lhs.hir_id == value { rhs } else { lhs };
            standard(utils::hir::eval_to_int(target, tcx)?)?;
            plan.edits.insert(value, kind.raw_fd(&name));
            return Some(());
        }
        let E::Call(f, args) = parent.kind else { return None };
        let index = args.iter().position(|arg| arg.hir_id == value)?;
        let call_id = parent.hir_id;
        let Some(op) = foreign_name(tcx, parent) else {
            let E::Path(hir::QPath::Resolved(_, path)) = f.kind else { return None };
            let Res::Def(DefKind::Fn, did) = path.res else { return None };
            if tcx.is_foreign_item(did) {
                return None;
            }
            let param = tcx.hir_body_owned_by(did.as_local()?).params.get(index)?;
            plan.pending.push(param.pat.hir_id);
            return Some(());
        };
        if matches!(
            (op.as_str(), index),
            (
                "posix_spawn_file_actions_adddup2" | "posix_spawn_file_actions_addclose",
                1
            ) | ("tcgetattr" | "tcsetattr", 0)
        ) {
            plan.edits.insert(value, kind.raw_fd(&name));
            return Some(());
        }
        if index != 0 {
            return None;
        }
        let take = if mutable {
            format!("{name}.take()")
        } else {
            name.clone()
        };
        let replacement = match op.as_str() {
            "fdopen"
                if matches!(kind, Handle::File) && last && calls.transfers.contains(&call_id) =>
            {
                plan.transfers.insert(call_id, expr!("{take}"));
                return Some(());
            }
            "close"
                if !matches!(kind, Handle::Borrow)
                    && (last
                        || matches!(kind, Handle::Pair)
                        || (mutable && invalidated_after_close(tcx, call_id, id))) =>
            {
                if !matches!(kind, Handle::Mixed { .. })
                    && matches!(tcx.parent_hir_node(call_id),hir::Node::Stmt(stmt) if matches!(stmt.kind,hir::StmtKind::Semi(_)))
                {
                    expr!("drop({take})")
                } else {
                    self.nix = true;
                    let close = if let Handle::Mixed { lazy, .. } = kind {
                        let stream = if lazy { "&*stream" } else { "&stream" };
                        format!("match file {{
                            Ok(file)=>::nix::unistd::close(file),
                            Err(stream)=>::nix::unistd::close(::std::os::fd::AsRawFd::as_raw_fd({stream})),
                        }}")
                    } else {
                        "::nix::unistd::close(file)".to_owned()
                    };
                    expr!(
                        "{take}.map_or_else(|| {{ ::nix::errno::Errno::EBADF.set(); -1i32 }},
                        |file| {close}.map_or(-1, |_| 0))"
                    )
                }
            }
            name_op => {
                let [_, rest @ ..] = *calls.args.get(&call_id)? else { return None };
                let ty = tcx.typeck(id.owner).expr_ty(parent);
                let file = kind.borrow(&name);
                let operation = if name_op == "isatty" && rest.is_empty() {
                    self.nix_fs = true;
                    expr!("::nix::unistd::isatty({file}).unwrap_or(false) as i32")
                } else if name_op == "read"
                    && matches!(kind, Handle::File)
                    && let E::Path(hir::QPath::Resolved(_, path)) = f.kind
                    && path.segments.len() == 1
                    && path.segments[0].ident.as_str() == "read"
                    && let [buf, count] = rest
                    && let Some(dst) = self
                        .ast_to_hir
                        .get_expr(utils::ast::unwrap_cast_and_paren(buf).id, tcx)
                    && static_destination(tcx, dst)
                {
                    // This may be uninitialized storage. Keep the raw read until
                    // the static pass can establish an initialized slice owner.
                    expr!(
                        "read(::std::os::fd::AsRawFd::as_raw_fd({name}.as_ref().unwrap()), {}, {})",
                        pprust::expr_to_string(buf),
                        pprust::expr_to_string(count)
                    )
                } else {
                    self.descriptor_operation(&file, name_op, rest, ty, false)?
                };
                if matches!(kind, Handle::File | Handle::Mixed { .. })
                    && !matches!(tcx.hir_expect_expr(id).kind, E::Field(..))
                {
                    self.nix = true;
                    let invalid = match name_op {
                        "isatty" => "0",
                        "posix_fadvise" => "::nix::errno::Errno::EBADF as i32",
                        _ => "-1",
                    };
                    expr!(
                        "if {name}.is_none() {{
                        ::nix::errno::Errno::EBADF.set();
                        {invalid}
                    }} else {{ {} }}",
                        pprust::expr_to_string(&operation)
                    )
                } else {
                    operation
                }
            }
        };
        plan.edits.insert(call_id, replacement);
        Some(())
    }
}

// A converted fdopen may already sit inside a buffer constructor. Replace
// only the generated raw conversion when its original descriptor is owned.
fn is_transfer(expr: &Expr) -> bool {
    matches!(&expr.kind,ExprKind::Call(f,args) if pprust::expr_to_string(f)=="Some"
         && matches!(args.as_slice(),[arg] if matches!(&arg.kind,ExprKind::Call(callee,_) if pprust::expr_to_string(callee)=="std::os::fd::FromRawFd::from_raw_fd")))
}

pub(super) fn has_transfer(expr: &Expr) -> bool {
    struct Find(bool);
    impl<'ast> Visitor<'ast> for Find {
        fn visit_expr(&mut self, e: &'ast Expr) {
            if is_transfer(e) {
                self.0 = true;
            } else {
                visit::walk_expr(self, e)
            }
        }
    }
    let mut find = Find(false);
    find.visit_expr(expr);
    find.0
}

pub(super) fn replace_transfer(expr: &mut Expr, replacement: &Expr) {
    struct Replace<'a>(&'a Expr);
    impl MutVisitor for Replace<'_> {
        fn visit_expr(&mut self, e: &mut Expr) {
            if is_transfer(e) {
                *e = self.0.clone()
            } else {
                mut_visit::walk_expr(self, e)
            }
        }
    }
    Replace(replacement).visit_expr(expr);
}

#[test]
fn private_static_borrows_standard_input_or_an_open_file() {
    use super::tests::run_test;

    let code = r#"
extern "C" {
    fn open(path: *const i8, flags: i32, ...) -> i32;
    fn read(fd: i32, buf: *mut u8, n: usize) -> isize;
    fn close(fd: i32) -> i32;
}
static mut SOURCE: i32 = 0;
unsafe fn pull(fd: i32, buf: &mut [u8]) -> isize {
    read(fd, buf.as_mut_ptr(), buf.len())
}
mod reader {
    pub unsafe fn next(buf: &mut [u8]) -> isize {
        super::pull(super::SOURCE, buf)
    }
}
unsafe fn run(path: &[i8], buf: &mut [u8]) -> isize {
    if path.is_empty() { return reader::next(buf); }
    SOURCE = open(path.as_ptr(), 0);
    if SOURCE < 0 { return -1; }
    let count = reader::next(buf);
    let result = close(SOURCE);
    SOURCE = 0;
    if result < 0 { return -1; }
    count
}
"#;
    let result = run_test(
        code,
        &[
            "super::SOURCE.as_ref().unwrap()",
            "::std::os::fd::BorrowedFd",
            "::nix::unistd::read",
            "SOURCE.is_none()",
            "SOURCE.take()",
            "::nix::unistd::close(file)",
        ],
        &["close(SOURCE)", "from_raw_fd"],
    );
    assert_eq!(
        result
            .code
            .matches("LazyLock::new(::std::io::stdin)")
            .count(),
        2
    );
    for unsupported in [
        code.replace("static mut", "pub static mut"),
        code.replace("static mut", "#[no_mangle] static mut"),
        format!("{code} unsafe fn expose() -> *mut i32 {{ &raw mut SOURCE }}"),
    ] {
        run_test(
            &unsupported,
            &["SOURCE: i32", "close(SOURCE)"],
            &["BorrowedFd", "::nix::"],
        );
    }
}
