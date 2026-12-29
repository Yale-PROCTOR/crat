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
    matches!(elem.kind(), TyKind::RawPtr(b, Mutability::Mut) if *b == tcx.types.i8).then_some(kind)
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
            let mut project = false;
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
                            project = true;
                        } else {
                            return None;
                        }
                    }
                }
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
                    self.consumer(tcx, plan, callee, position)?;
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

    fn consumer(
        &self,
        tcx: TyCtxt<'_>,
        plan: &mut Plan,
        f: LocalDefId,
        position: usize,
    ) -> Option<()> {
        let root = binding(tcx.hir_body_owned_by(f).params.get(position)?)?;
        let ty = match argv_type(tcx, root)? {
            Argv::Shared => "&[&[i8]]",
            Argv::Slice => "&mut [&[i8]]",
            Argv::Reader => "crate::slice_cursor::SliceCursor<'_, &[i8]>",
            _ => return None,
        };
        plan.function(f).argv = Some((position, ty.to_owned()));
        for id in path_uses(tcx, Res::Local(root)) {
            let use_ = parent_expr(tcx, id)?;
            match use_.kind {
                E::Assign(dst, rhs, _) if dst.hir_id == id => {
                    let E::AddrOf(_, _, view) = rhs.kind else { return None };
                    if !matches!(view.kind, E::Index(a, _, _) if local_id(a) == Some(root)) {
                        return None;
                    }
                }
                E::Index(..) => {
                    if tcx.typeck(f).expr_ty(use_).is_slice()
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
                if let Some(condition) = parent_expr(tcx, usage.hir_id)
                    && let E::DropTemps(_) = condition.kind
                    && let Some(guard) = parent_expr(tcx, condition.hir_id)
                    && let E::If(cond, yes, Some(no)) = guard.kind
                    && cond.hir_id == condition.hir_id
                    && empty_slice(yes)
                    && let E::Block(block, _) = no.kind
                    && block.stmts.is_empty()
                    && let Some(other) = block.expr
                    && let E::Call(f, [ptr, len]) = other.kind
                    && errno::eval_to_int(len, tcx) == Some(2_000_000)
                    && let TyKind::FnDef(def, _) = tcx.typeck(f.hir_id.owner).expr_ty(f).kind()
                    && tcx.item_name(*def).as_str() == "from_raw_parts"
                    && self.text(ptr)? == self.text(tcx.hir_expect_expr(id))?
                {
                    (guard.hir_id, expr!("{view}"))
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
    let call = parent_expr(tcx, arg.hir_id)?;
    let E::Call(callee, args) = call.kind else { return None };
    let Res::Def(DefKind::Fn, def) = path(callee)? else { return None };
    let f = def.as_local()?;
    if only_caller(tcx, f)? != call.hir_id || crate::exposed(tcx, f, exports) {
        return None;
    }
    Some((f, args.iter().position(|a| a.hir_id == arg.hir_id)?))
}

fn empty_slice(e: &hir::Expr<'_>) -> bool {
    matches!(e.kind, E::Block(b, _) if b.stmts.is_empty() && b.expr.is_some_and(|e|
        matches!(e.kind, E::AddrOf(_, _, slice) if matches!(slice.kind, E::Array([])))))
}

fn pointer_slots(view: &str) -> String {
    format!(
        "{view}.iter().map(|s| if s.is_empty() {{ ::std::ptr::null_mut() }}
        else {{ s.as_ptr().cast_mut() }}).collect::<Vec<_>>()"
    )
}
