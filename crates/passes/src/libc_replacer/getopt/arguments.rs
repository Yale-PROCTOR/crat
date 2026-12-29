//! Keep the mutable order of argv separate from the borrowed argument bytes.

use super::*;

fn is_argument_pointer(e: &hir::Expr<'_>, root: HirId) -> bool {
    let E::MethodCall(m, recv, _, _) = peel(e).kind else { return false };
    match m.ident.as_str() {
        "as_ptr" => local_id(recv) == Some(root),
        "map_or" => matches!(recv.kind, E::MethodCall(m, r, [], _)
            if m.ident.as_str() == "as_deref" && local_id(r) == Some(root)),
        _ => false,
    }
}

fn statement(tcx: TyCtxt<'_>, id: HirId) -> Option<HirId> {
    let body = tcx.hir_body_owned_by(id.owner.def_id);
    let E::Block(block, _) = body.value.kind else { return None };
    tcx.hir_parent_iter(id).find_map(|(p, node)| {
        (matches!(node, hir::Node::Stmt(_)) && tcx.parent_hir_id(p) == block.hir_id).then_some(p)
    })
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Argv {
    Slice,
    Shared,
    First,
    Cursor,
    Reader,
}

fn argv_type(tcx: TyCtxt<'_>, id: HirId) -> Option<Argv> {
    let ty = tcx.typeck(id.owner).node_type(id);
    let (kind, elem) = match ty.kind() {
        TyKind::Ref(_, inner, m) => {
            let TyKind::Slice(elem) = inner.kind() else { return None };
            (
                if m.is_mut() {
                    Argv::Slice
                } else {
                    Argv::Shared
                },
                *elem,
            )
        }
        TyKind::Adt(adt, args) if utils::ir::is_option(adt.did(), tcx) => {
            let TyKind::Ref(_, elem, Mutability::Mut) = args.type_at(0).kind() else { return None };
            (Argv::First, *elem)
        }
        TyKind::Adt(adt, args) => {
            let kind = match tcx.item_name(adt.did()).as_str() {
                "SliceCursorMut" => Argv::Cursor,
                "SliceCursor" => Argv::Reader,
                _ => return None,
            };
            (kind, args.types().next()?)
        }
        _ => return None,
    };
    matches!(elem.kind(), TyKind::RawPtr(b, m) if *b == tcx.types.i8 && (m.is_mut() || kind == Argv::Shared)).then_some(kind)
}

// A shared consumer may add or remove const on the words in argv.
fn slot_cast(tcx: TyCtxt<'_>, id: HirId) -> Option<&hir::Expr<'_>> {
    let cast = parent_expr(tcx, id)?;
    let E::Cast(source, _) = cast.kind else { return None };
    let typeck = tcx.typeck(id.owner);
    [source, cast]
        .into_iter()
        .all(|e| spawn::is_vector(tcx, typeck.expr_ty(e)))
        .then_some(cast)
}

impl Sites<'_> {
    pub(super) fn arguments(
        &self,
        tcx: TyCtxt<'_>,
        plan: &mut Plan,
        wrapper_call: HirId,
        to_scanner: Option<HirId>,
        scanner_argv: &hir::Expr<'_>,
        exports: &[String],
    ) -> Option<String> {
        let scan = tcx.parent_hir_id(scanner_argv.hir_id);
        let owner = scan.owner.def_id;
        let entry = to_scanner.unwrap_or(scan).owner.def_id;
        let mut chain = vec![(entry, wrapper_call, to_scanner.unwrap_or(scan))];
        if let Some(to_scanner) = to_scanner {
            chain.push((owner, to_scanner, scan));
        }
        let mut scanner_args = None;
        for (f, caller, call) in chain {
            let argv = binding(tcx.hir_body_owned_by(f).params.get(1)?)?;
            let name = tcx.hir_name(argv);
            let kind = argv_type(tcx, argv)?;
            let lifetime = if f != entry { "'___args " } else { "" };
            let (ty, view) = match kind {
                Argv::Slice | Argv::First => (format!("&mut [&{lifetime}[i8]]"), name.to_string()),
                Argv::Cursor => (
                    format!("crate::slice_cursor::SliceCursorMut<'_, &{lifetime}[i8]>"),
                    format!("{name}.as_slice_mut()"),
                ),
                _ => return None,
            };
            if kind == Argv::First {
                let E::Call(_, [_, arg, ..]) = tcx.hir_expect_expr(caller).kind else {
                    return None;
                };
                let E::MethodCall(m, receiver, [], _) = arg.kind else { return None };
                if m.ident.as_str() != "first_mut" {
                    return None;
                }
                plan.edits
                    .insert(arg.hir_id, expr!("{}", self.text(receiver)?));
            }
            plan.function(f).argv = Some((1, ty));
            if f == owner {
                if !is_argument_pointer(scanner_argv, argv) {
                    return None;
                }
                scanner_args = Some(view);
            } else {
                let E::Call(_, [_, slots, ..]) = tcx.hir_expect_expr(call).kind else {
                    return None;
                };
                let mut slots = slots;
                while let E::MethodCall(m, receiver, [], _) = slots.kind
                    && matches!(
                        m.ident.as_str(),
                        "first_mut" | "as_slice_mut" | "as_deref_mut"
                    )
                {
                    slots = receiver;
                }
                if local_id(slots) != Some(argv) {
                    return None;
                }
            }
            let scan_stmt = statement(tcx, call);
            let end = scan_stmt.map_or(tcx.hir_body_owned_by(f).value.span.hi(), |s| {
                tcx.hir_span(s).hi()
            });
            let mut escapes = vec![];
            let mut reads = vec![];
            let mut forwarded = vec![];
            for id in path_uses(tcx, Res::Local(argv)) {
                if tcx.hir_parent_iter(id).any(|(p, _)| p == call) {
                    continue;
                }
                let usage = parent_expr(tcx, id)?;
                match usage.kind {
                    E::MethodCall(m, _, [_], _) if m.ident.as_str() == "seek" => {}
                    E::Index(..) => reads.push(element(tcx, usage)?),
                    _ => {
                        if let Some((f, position)) = forwarded_slot(tcx, id, exports) {
                            forwarded.push((id, f, position));
                        } else if tcx.hir_span(id).lo() >= end {
                            escapes.push(id);
                        } else {
                            return None;
                        }
                    }
                }
            }
            let mut project = !escapes.is_empty();
            if let [id] = escapes.as_slice()
                && f != entry
                && let Some(rest) = self.returned_slots(tcx, *id, caller, exports)
            {
                let slots = match kind {
                    Argv::Cursor => {
                        "crate::slice_cursor::SliceCursorMut<'___slots, &'___args [i8]>"
                    }
                    Argv::Slice => "&'___slots mut [&'___args [i8]]",
                    _ => return None,
                };
                let fun = plan.function(f);
                fun.returns_slots = true;
                fun.argv = Some((1, slots.to_owned()));
                for (consumer, edits) in rest.functions {
                    plan.function(consumer).argv = edits.argv;
                }
                plan.edits.extend(rest.edits);
                plan.views.extend(rest.views);
                plan.locals.extend(rest.locals);
                project = false;
            }
            if project {
                // Existing code can consume or retain an entire array of raw
                // pointers after the scan. Project its final order only once.
                let source = match kind {
                    Argv::Cursor => format!("{name}.as_slice()"),
                    Argv::Slice => name.to_string(),
                    _ => return None,
                };
                let image = pointer_slots(&source);
                let storage = if f == entry {
                    utils::stmt!("let mut ___arg_ptrs = {image};")
                } else {
                    // The helper may return a pointer into the slot array.
                    plan.function(entry)
                        .prefix
                        .push(utils::stmt!("let mut ___arg_ptrs = Vec::new();"));
                    plan.args
                        .entry(caller)
                        .or_default()
                        .push(expr!("&mut ___arg_ptrs"));
                    plan.function(f)
                        .params
                        .push(utils::param!("___arg_ptrs: &mut Vec<*mut i8>"));
                    utils::stmt!("*___arg_ptrs = {image};")
                };
                let borrow = "&mut ___arg_ptrs[..]";
                let shadow = if kind == Argv::Cursor {
                    utils::stmt!(
                        "let mut {name} = crate::slice_cursor::SliceCursorMut::new({borrow});"
                    )
                } else {
                    utils::stmt!("let mut {name} = {borrow};")
                };
                plan.function(f).project = Some((scan_stmt?, vec![storage, shadow]));
            }
            for (id, callee, position) in forwarded {
                if !project || tcx.hir_span(id).lo() < end {
                    self.consumer(tcx, plan, callee, position, exports)?;
                }
            }
            for read in reads {
                if project && read.span.lo() >= end {
                    continue;
                }
                if let Some(assignment) = parent_expr(tcx, read.hir_id)
                    && let E::Assign(dst, src, _) = assignment.kind
                    && let E::Index(a, _, _) = dst.kind
                    && let E::Index(b, _, _) = src.kind
                    && local_id(a) == Some(argv)
                    && local_id(b) == Some(argv)
                {
                    continue;
                }
                if let hir::Node::LetStmt(decl) = tcx.parent_hir_node(read.hir_id) {
                    // A legacy option parser can edit a word in place, then
                    // replace that slot and advance past it before the scan.
                    let E::Index(_, index, _) = read.kind else { return None };
                    let n = errno::eval_to_int(index, tcx)?;
                    let block = tcx.parent_hir_id(tcx.parent_hir_id(decl.hir_id));
                    if read.span.lo() >= end || !path_uses(tcx, Res::Local(argv)).iter().any(|&id| {
                        let Some(dst) = parent_expr(tcx, id) else { return false };
                        matches!(dst.kind, E::Index(_, i, _) if errno::eval_to_int(i, tcx) == Some(n))
                            && dst.span.lo() >= read.span.hi() && dst.span.hi() < end
                            && parent_expr(tcx, dst.hir_id).is_some_and(|e|
                                matches!(e.kind, E::Assign(lhs, _, _) if lhs.hir_id == dst.hir_id)
                                && tcx.parent_hir_id(tcx.parent_hir_id(e.hir_id)) == block)
                    }) {
                        return None;
                    }
                    let view = self.view_text(read)?;
                    plan.copies.insert(
                        decl.hir_id,
                        utils::stmt!("let mut ___word = ({view}).to_vec();"),
                    );
                    plan.edits
                        .insert(read.hir_id, expr!("___word.as_mut_ptr()"));
                    continue;
                }
                self.read_view(tcx, plan, read.hir_id, self.view_text(read)?, false)?;
            }
        }
        scanner_args
    }

    // The scanner returns a suffix of its caller's slots. Keep their lifetime
    // distinct from the argument bytes stored by Getopt. Only commit if every
    // downstream consumer can retain the nested slice.
    fn returned_slots(
        &self,
        tcx: TyCtxt<'_>,
        id: HirId,
        caller: HirId,
        exports: &[String],
    ) -> Option<Plan> {
        let mut plan = Plan::default();
        let name = self.text(tcx.hir_expect_expr(id))?;
        let first = parent_expr(tcx, id)?;
        let E::MethodCall(m, _, [], _) = first.kind else { return None };
        let add = parent_expr(tcx, first.hir_id)?;
        let E::MethodCall(step, _, [index], _) = add.kind else { return None };
        let index = self.view_text(index)?;
        let (ret, view) = match (m.ident.as_str(), step.ident.as_str()) {
            ("as_deref_mut", "offset_by") => {
                let ptr = parent_expr(tcx, add.hir_id)?;
                if !matches!(ptr.kind, E::MethodCall(m, _, [], _) if m.ident.as_str() == "as_mut_ptr")
                {
                    return None;
                }
                (ptr, expr!("{name}.offset_by({index}).into_slice_mut()"))
            }
            ("as_mut_ptr", "add" | "offset") => (add, expr!("&{name}[({index}) as usize..]")),
            _ => return None,
        };
        let ret = slot_cast(tcx, ret.hir_id).unwrap_or(ret);
        if !matches!(parent_expr(tcx, ret.hir_id)?.kind, E::Ret(_)) {
            return None;
        }
        let write = parent_expr(tcx, caller)?;
        let E::Assign(dst, _, _) = write.kind else { return None };
        let slot = local_id(dst)?;
        let hir::Node::LetStmt(decl) = tcx.parent_hir_node(slot) else { return None };
        if !unix::is_null_pointer(tcx, peel(decl.init?)) {
            return None;
        }
        plan.edits.insert(ret.hir_id, view);
        plan.argument_slice(decl.hir_id);
        let mut uses = path_uses(tcx, Res::Local(slot))
            .into_iter()
            .filter(|u| *u != dst.hir_id);
        while let Some(test) = uses.next() {
            let (guard, ptr) = self.raw_view(tcx, test)?;
            if uses.next()? != ptr {
                return None;
            }
            plan.edits.insert(guard, expr!("{}", tcx.hir_name(slot)));
            let (f, pos) = argument_receiver(tcx, guard, exports)?;
            self.consumer(tcx, &mut plan, f, pos, exports)?;
        }
        Some(plan)
    }

    fn consumer(
        &self,
        tcx: TyCtxt<'_>,
        plan: &mut Plan,
        f: LocalDefId,
        position: usize,
        exports: &[String],
    ) -> Option<()> {
        let root = binding(tcx.hir_body_owned_by(f).params.get(position)?)?;
        let ty = match argv_type(tcx, root)? {
            Argv::Shared => "&[&[i8]]",
            Argv::Slice => "&mut [&[i8]]",
            Argv::Reader => "crate::slice_cursor::SliceCursor<'_, &[i8]>",
            _ => return None,
        };
        if plan
            .function(f)
            .argv
            .replace((position, ty.to_owned()))
            .is_some()
        {
            return None;
        }
        self.consumer_uses(tcx, plan, root, None, exports)
    }

    fn consumer_uses(
        &self,
        tcx: TyCtxt<'_>,
        plan: &mut Plan,
        root: HirId,
        binding: Option<HirId>,
        exports: &[String],
    ) -> Option<()> {
        // Include captures inside closures, such as a borrowed socket operation.
        for id in self
            .nodes
            .keys()
            .copied()
            .filter(|&id| local_id(tcx.hir_expect_expr(id)) == Some(root))
        {
            if Some(id) == binding {
                continue;
            }
            let use_ = parent_expr(tcx, id)?;
            if let Some(spawns) = self.spawns {
                if spawns.command_use(tcx, root, id) {
                    continue;
                }
                let arg = match use_.kind {
                    E::Call(..) => Some(id),
                    E::MethodCall(m, _, [], _) if m.ident.as_str() == "as_ptr" => Some(use_.hir_id),
                    _ => None,
                };
                if let Some(arg) = arg
                    && spawns.borrows(arg)
                {
                    argument_receiver(tcx, arg, exports)?;
                    plan.edits.insert(arg, expr!("{}", tcx.hir_name(root)));
                    continue;
                }
            }
            match use_.kind {
                E::Assign(dst, rhs, _) if dst.hir_id == id => {
                    let E::AddrOf(_, _, view) = rhs.kind else { return None };
                    if !matches!(view.kind, E::Index(a, _, _) if local_id(a) == Some(root)) {
                        return None;
                    }
                }
                E::Assign(dst, _, _) => {
                    let alias = local_id(dst)?;
                    let hir::Node::LetStmt(decl) = tcx.parent_hir_node(alias) else { return None };
                    if argv_type(tcx, alias)? != Argv::Shared
                        || !matches!(decl.init?.kind, E::AddrOf(_, _, a) if matches!(a.kind, E::Array([])))
                        || !plan.argument_slice(decl.hir_id)
                    {
                        return None;
                    }
                    self.consumer_uses(tcx, plan, alias, Some(dst.hir_id), exports)?;
                }
                E::Call(..) => {
                    let (f, pos) = argument_receiver(tcx, id, exports)?;
                    self.consumer(tcx, plan, f, pos, exports)?;
                }
                E::MethodCall(m, _, [], _) if m.ident.as_str() == "as_ptr" => {
                    let ptr = slot_cast(tcx, use_.hir_id).unwrap_or(use_);
                    let view = parent_expr(tcx, ptr.hir_id)?;
                    let (source, 2_000_000, false) = spawn::slice_view(tcx, view)? else {
                        return None;
                    };
                    if source.hir_id != ptr.hir_id {
                        return None;
                    }
                    let (f, pos) = argument_receiver(tcx, view.hir_id, exports)?;
                    self.consumer(tcx, plan, f, pos, exports)?;
                    plan.edits
                        .insert(view.hir_id, expr!("{}", tcx.hir_name(root)));
                }
                E::Index(..) => {
                    if tcx.typeck(root.owner).expr_ty(use_).is_slice()
                        && let Some(b) = parent_expr(tcx, use_.hir_id)
                        && let Some(a) = parent_expr(tcx, b.hir_id)
                        && matches!(a.kind, E::Assign(dst, _, _) if local_id(dst) == Some(root))
                    {
                        continue;
                    }
                    let read = element(tcx, use_)?;
                    let view = self.view_text(read)?;
                    if let Some(write) = parent_expr(tcx, read.hir_id)
                        && let E::Assign(dst, value, _) = write.kind
                        && dst.hir_id == read.hir_id
                        && unix::is_null_pointer(tcx, peel(value))
                    {
                        // The empty slice denotes NULL. An empty argument contains one NUL.
                        plan.edits.insert(write.hir_id, expr!("{view} = &[]"));
                    } else {
                        self.read_view(tcx, plan, read.hir_id, view, false)?;
                    }
                }
                _ => return None,
            }
        }
        Some(())
    }

    pub(super) fn option_value(
        &self,
        tcx: TyCtxt<'_>,
        plan: &mut Plan,
        id: HirId,
        write: bool,
    ) -> Option<()> {
        if write {
            let assign = parent_expr(tcx, id)?;
            let E::Assign(lhs, value, _) = assign.kind else { return None };
            let E::MethodCall(m, base, [n], _) = value.kind else { return None };
            if !matches!(m.ident.as_str(), "offset" | "add")
                || path(lhs)? != path(base)?
                || errno::eval_to_int(n, tcx)? < 0
            {
                return None;
            }
            let n = self.view_text(n)?;
            plan.edits.insert(
                assign.hir_id,
                expr!("___options.optarg = Some(&___options.optarg.unwrap()[({n}) as usize..])"),
            );
            return Some(());
        }
        self.read_view(
            tcx,
            plan,
            id,
            "___options.optarg.unwrap_or_default()".to_owned(),
            true,
        )
    }

    pub(super) fn raw_view(&self, tcx: TyCtxt<'_>, id: HirId) -> Option<(HirId, HirId)> {
        let usage = parent_expr(tcx, id)?;
        let condition = parent_expr(tcx, usage.hir_id)?;
        let guard = parent_expr(tcx, condition.hir_id)?;
        let (test, ptr, 2_000_000, false) = spawn::checked_view(tcx, guard)? else { return None };
        let ptr = match ptr.kind {
            E::Cast(src, _) if slot_cast(tcx, src.hir_id).is_some() => src,
            _ => ptr,
        };
        (test.hir_id == id && self.text(ptr)? == self.text(test)?)
            .then_some((guard.hir_id, ptr.hir_id))
    }

    fn read_view(
        &self,
        tcx: TyCtxt<'_>,
        plan: &mut Plan,
        id: HirId,
        view: String,
        optional: bool,
    ) -> Option<()> {
        let usage = parent_expr(tcx, id)?;
        let empty = if optional {
            "___options.optarg.is_none()".to_string()
        } else {
            format!("({view}).is_empty()")
        };
        let (target, replacement) = match usage.kind {
            E::MethodCall(m, _, [], _) if m.ident.as_str() == "is_null" => {
                if let Some((guard, _)) = self.raw_view(tcx, id) {
                    (guard, expr!("{view}"))
                } else {
                    (usage.hir_id, expr!("{empty}"))
                }
            }
            E::MethodCall(m, _, [], _) if m.ident.as_str() == "as_ref" => {
                (usage.hir_id, expr!("({view}).first()"))
            }
            E::MethodCall(m, _, [n], _) if matches!(m.ident.as_str(), "offset" | "add") => {
                let read = parent_expr(tcx, usage.hir_id)?;
                if optional
                    && let E::Assign(dst, _, _) = read.kind
                    && path(dst)? == path(tcx.hir_expect_expr(id))?
                {
                    return Some(());
                }
                if !matches!(read.kind, E::Unary(hir::UnOp::Deref, _)) {
                    return None;
                }
                let n = self.view_text(n)?;
                (read.hir_id, expr!("({view})[({n}) as usize]"))
            }
            E::Unary(hir::UnOp::Deref, _) => (usage.hir_id, expr!("({view})[0]")),
            E::MethodCall(_, receiver, _, _) if receiver.hir_id == id => return None,
            E::Assign(dst, _, _) if dst.hir_id == id => return None,
            _ => {
                plan.views.insert(id, view.clone());
                let ptr = if optional {
                    expr!(
                        "___options.optarg.map_or(::std::ptr::null_mut(), |s| s.as_ptr().cast_mut())"
                    )
                } else {
                    expr!(
                        "match {view} {{ [] => ::std::ptr::null_mut(), s => s.as_ptr().cast_mut() }}"
                    )
                };
                (id, ptr)
            }
        };
        if matches!(parent_expr(tcx, target).map(|e| e.kind),
            Some(E::Assign(dst, _, _) | E::AssignOp(_, dst, _)) if dst.hir_id == target)
            || matches!(
                parent_expr(tcx, target).map(|e| e.kind),
                Some(E::AddrOf(_, Mutability::Mut, _))
            )
        {
            return None;
        }
        plan.edits.insert(target, replacement);
        Some(())
    }
}

fn element<'tcx>(
    tcx: TyCtxt<'tcx>,
    indexed: &'tcx hir::Expr<'tcx>,
) -> Option<&'tcx hir::Expr<'tcx>> {
    let mut elem = indexed;
    if tcx.typeck(elem.hir_id.owner).expr_ty(elem).is_slice() {
        let borrow = parent_expr(tcx, elem.hir_id)?;
        let indexed = parent_expr(tcx, borrow.hir_id)?;
        if !matches!(borrow.kind, E::AddrOf(..)) || !matches!(indexed.kind, E::Index(..)) {
            return None;
        }
        elem = indexed;
    }
    tcx.typeck(elem.hir_id.owner)
        .expr_ty(elem)
        .is_raw_ptr()
        .then_some(elem)
}

// Follow one direct helper that consumes this argument array as a slice
// or via a read-only cursor. Require a unique caller before changing its type.
fn forwarded_slot(tcx: TyCtxt<'_>, id: HirId, exports: &[String]) -> Option<(LocalDefId, usize)> {
    let arg = parent_expr(tcx, id)?;
    match arg.kind {
        E::Call(_, [_])
            if matches!(tcx.typeck(id.owner).expr_ty(arg).kind(),
            TyKind::Adt(adt, _) if tcx.item_name(adt.did()).as_str() == "SliceCursor") => {}
        E::MethodCall(m, _, [], _) if matches!(m.ident.as_str(), "as_slice" | "as_slice_mut") => {}
        _ => return None,
    }
    argument_receiver(tcx, arg.hir_id, exports)
}

fn argument_receiver(
    tcx: TyCtxt<'_>,
    id: HirId,
    exports: &[String],
) -> Option<(LocalDefId, usize)> {
    let call = parent_expr(tcx, id)?;
    let E::Call(callee, args) = call.kind else { return None };
    let Res::Def(DefKind::Fn, def) = path(callee)? else { return None };
    let f = def.as_local()?;
    if tcx.is_foreign_item(def)
        || only_caller(tcx, f)? != call.hir_id
        || crate::exposed(tcx, f, exports)
    {
        return None;
    }
    Some((f, args.iter().position(|a| a.hir_id == id)?))
}

fn pointer_slots(view: &str) -> String {
    format!(
        "{view}.iter().map(|s| if s.is_empty() {{ ::std::ptr::null_mut() }}
        else {{ s.as_ptr().cast_mut() }}).collect::<Vec<_>>()"
    )
}
