//! Preserve the byte lengths of read-only C strings saved during option parsing.

use super::*;

#[derive(Clone, Default)]
pub(super) struct Strings {
    globals: FxHashSet<LocalDefId>,
    arrays: FxHashSet<LocalDefId>,
    returns: FxHashSet<LocalDefId>,
    pub(super) error_names: FxHashMap<LocalDefId, String>,
}

impl Strings {
    pub(super) fn item(&self, id: LocalDefId, item: &mut Item) {
        match &mut item.kind {
            ItemKind::Static(s) if self.globals.contains(&id) => {
                s.ty = P(utils::ty!("&'static [i8]"));
                s.expr = Some(P(expr!("&[]")));
            }
            ItemKind::Static(s) if self.arrays.contains(&id) => s.mutability = Mutability::Not,
            ItemKind::Fn(f) if self.returns.contains(&id) => {
                f.sig.decl.output = FnRetTy::Ty(P(utils::ty!("&'static [i8]")));
            }
            _ => {}
        }
    }
}

fn use_of(tcx: TyCtxt<'_>, id: HirId) -> Option<&hir::Expr<'_>> {
    for (_, node) in tcx.hir_parent_iter(id) {
        match node {
            hir::Node::Block(_) => {}
            hir::Node::Expr(e) if matches!(e.kind, E::Cast(..)) => {}
            hir::Node::Expr(e) => return Some(e),
            _ => return None,
        }
    }
    None
}

fn global(e: &hir::Expr<'_>) -> Option<LocalDefId> {
    let Res::Def(DefKind::Static { .. }, def) = path(e)? else { return None };
    def.as_local()
}

fn private_callee(tcx: TyCtxt<'_>, call: &hir::Expr<'_>) -> Option<LocalDefId> {
    let E::Call(callee, _) = call.kind else { return None };
    let Res::Def(DefKind::Fn, def) = path(callee)? else { return None };
    let f = def.as_local()?;
    (!tcx.is_foreign_item(def)
        && !crate::exposed(tcx, f, &[])
        && only_caller(tcx, f)? == call.hir_id)
        .then_some(f)
}

impl Sites<'_> {
    pub(super) fn stored_strings(
        &self,
        tcx: TyCtxt<'_>,
        plan: &mut Plan,
        reachable: &FxHashSet<LocalDefId>,
    ) {
        for id in plan.views.keys().copied().collect::<Vec<_>>() {
            let Some(usage) = use_of(tcx, id) else { continue };
            let mut edits;
            let result = match usage.kind {
                E::Call(_, [arg])
                    if matches!(arg.kind, E::Index(_, n, _)
                    if errno::eval_to_int(n, tcx) == Some(0)) =>
                {
                    edits = plan.clone();
                    self.invocation_name(tcx, &mut edits, usage, reachable)
                }
                E::Assign(dst, _, _)
                    if global(dst).is_some_and(|def| !plan.stored.globals.contains(&def)) =>
                {
                    edits = plan.clone();
                    self.stored_global(tcx, &mut edits, dst, reachable)
                }
                E::Assign(dst, _, _) if matches!(dst.kind, E::Index(..)) => {
                    edits = plan.clone();
                    self.stored_array(tcx, &mut edits, dst, reachable)
                }
                _ => continue,
            };
            if result.is_some() {
                *plan = edits;
            }
        }
    }

    fn stored_global(
        &self,
        tcx: TyCtxt<'_>,
        plan: &mut Plan,
        dst: &hir::Expr<'_>,
        reachable: &FxHashSet<LocalDefId>,
    ) -> Option<()> {
        let def = global(dst)?;
        if tcx.is_foreign_item(def.to_def_id())
            || crate::exposed(tcx, def, &[])
            || !matches!(tcx.type_of(def).instantiate_identity().kind(),
                TyKind::RawPtr(elem, Mutability::Not) if *elem == tcx.types.i8)
            || !unix::is_null_pointer(tcx, peel(tcx.hir_body_owned_by(def).value))
        {
            return None;
        }
        self.string_slots(tcx, plan, path_uses(tcx, path(dst)?), None, reachable)?;
        plan.stored.globals.insert(def);
        Some(())
    }

    // A local array of option strings can borrow argv for the whole scan.
    // Only replace the element type when every use accesses one slot.
    fn stored_array(
        &self,
        tcx: TyCtxt<'_>,
        plan: &mut Plan,
        dst: &hir::Expr<'_>,
        reachable: &FxHashSet<LocalDefId>,
    ) -> Option<()> {
        let E::Index(base, _, _) = dst.kind else { return None };
        let local = local_id(base)?;
        let hir::Node::LetStmt(decl) = tcx.parent_hir_node(local) else { return None };
        let E::Repeat(init, _) = decl.init?.kind else { return None };
        let ty = tcx.typeck(local.owner).expr_ty(base);
        let TyKind::Array(elem, n) = ty.kind() else { return None };
        if plan.locals.contains_key(&decl.hir_id)
            || !matches!(elem.kind(), TyKind::RawPtr(t, Mutability::Not) if *t == tcx.types.i8)
            || !unix::is_null_pointer(tcx, peel(init))
        {
            return None;
        }
        let n = n.try_to_target_usize(tcx)?;
        let slots = path_uses(tcx, Res::Local(local))
            .into_iter()
            .map(|id| {
                let index = parent_expr(tcx, id)?;
                matches!(index.kind, E::Index(a, _, _) if a.hir_id == id).then_some(index.hir_id)
            })
            .collect::<Option<Vec<_>>>()?;
        self.string_slots(tcx, plan, slots, Some(local), reachable)?;
        plan.locals.insert(
            decl.hir_id,
            (utils::ty!("[&[i8]; {n}]"), expr!("[&[]; {n}]")),
        );
        Some(())
    }

    fn string_slots(
        &self,
        tcx: TyCtxt<'_>,
        plan: &mut Plan,
        slots: Vec<HirId>,
        array: Option<HirId>,
        reachable: &FxHashSet<LocalDefId>,
    ) -> Option<()> {
        let same_array = |e: &hir::Expr<'_>| {
            matches!(e.kind, E::Index(a, _, _)
            if array.is_some() && local_id(a) == array)
        };
        let mut uses = slots.into_iter();
        while let Some(id) = uses.next() {
            let usage = use_of(tcx, id)?;
            // A diagnostic in an uncalled allocation wrapper still reads the
            // saved string. It needs its length, but no option-parser state.
            if !reachable.contains(&id.owner.def_id) && !is_cstr_from_ptr(tcx, usage) {
                return None;
            }
            let name = self.text(tcx.hir_expect_expr(id))?;
            match usage.kind {
                E::Assign(lhs, value, _) if lhs.hir_id == id => {
                    if same_array(value) {
                        continue;
                    }
                    let view = if array.is_some()
                        && let Some(view) = plan.views.get(&peel(value).hir_id)
                    {
                        expr!("{view}")
                    } else {
                        self.stored_value(tcx, plan, peel(value))?
                    };
                    plan.edits.insert(value.hir_id, view);
                }
                E::Assign(lhs, value, _) if same_array(lhs) && value.hir_id == id => {}
                E::MethodCall(m, _, [], _) if m.ident.as_str() == "is_null" => {
                    if let E::Index(_, index, _) = tcx.hir_expect_expr(id).kind {
                        errno::eval_to_int(index, tcx)?;
                    }
                    if let Some((guard, ptr)) = self.raw_view(tcx, id) {
                        if uses.next()? != ptr {
                            return None;
                        }
                        bound_terminator(tcx, plan, guard);
                        plan.edits.insert(guard, expr!("{name}"));
                    } else {
                        plan.edits.insert(usage.hir_id, expr!("{name}.is_empty()"));
                    }
                }
                E::MethodCall(m, _, _, _)
                    if matches!(m.ident.as_str(), "as_ref" | "add" | "offset") =>
                {
                    self.read_view(tcx, plan, id, name, false)?;
                }
                E::Unary(hir::UnOp::Deref, _) => {
                    self.read_view(tcx, plan, id, name, false)?;
                }
                // Keep pointer identity for comparisons against a built-in
                // string. Equal user-provided bytes need not mean the same mode.
                E::Binary(op, _, _)
                    if matches!(op.node, hir::BinOpKind::Eq | hir::BinOpKind::Ne) =>
                {
                    plan.edits.insert(
                        id,
                        expr!("(match {name} {{ [] => ::std::ptr::null(), s => s.as_ptr() }})"),
                    );
                }
                E::Call(_, _)
                    if is_cstr_from_ptr(tcx, usage) || read_only_string_arg(tcx, usage, id) =>
                {
                    plan.views.insert(id, name.clone());
                    plan.edits.insert(id, expr!("{name}.as_ptr()"));
                }
                E::Array(_)
                    if self
                        .spawns
                        .is_some_and(|p| p.option_arguments.contains(&id)) =>
                {
                    // Keep a valid pointer if a different launch operand
                    // prevents converting the entire argument vector.
                    plan.views.insert(id, name.clone());
                    plan.edits.insert(
                        id,
                        expr!("(match {name} {{ [] => ::std::ptr::null(), s => s.as_ptr() }})"),
                    );
                }
                _ => return None,
            }
        }
        Some(())
    }

    fn stored_value(
        &self,
        tcx: TyCtxt<'_>,
        plan: &mut Plan,
        value: &hir::Expr<'_>,
    ) -> Option<Expr> {
        if unix::is_null_pointer(tcx, value) {
            return Some(expr!("&[]"));
        }
        if let Some(view) = plan.views.get(&value.hir_id) {
            // The parser borrows argv. Keep a process-lifetime copy only for
            // values retained by the executable after the scan.
            return Some(expr!("({view}).to_vec().leak()"));
        }
        match value.kind {
            E::Lit(lit) if matches!(&lit.node, LitKind::ByteStr(bytes, _) if bytes.contains(&0)) => {
                Some(expr!("::bytemuck::cast_slice({})", self.text(value)?))
            }
            E::MethodCall(m, array, [], _) if m.ident.as_str() == "as_ptr" => {
                let def = global(array)?;
                if tcx.is_foreign_item(def.to_def_id())
                    || crate::exposed(tcx, def, &[])
                    || !matches!(tcx.type_of(def).instantiate_identity().kind(),
                        TyKind::Array(elem, _) if *elem == tcx.types.i8)
                    || !path_uses(tcx, path(array)?).into_iter().all(|id| {
                        match parent_expr(tcx, id).map(|e| e.kind) {
                            Some(E::AddrOf(_, Mutability::Not, _)) => true,
                            Some(E::MethodCall(m, _, [], _)) => m.ident.as_str() == "as_ptr",
                            _ => false,
                        }
                    })
                {
                    return None;
                }
                plan.stored.arrays.insert(def);
                Some(expr!("&{}", self.text(array)?))
            }
            E::MethodCall(m, option, [null, convert], _) if m.ident.as_str() == "map_or" => {
                let E::MethodCall(m, binding, [], _) = option.kind else { return None };
                let E::Closure(c) = convert.kind else { return None };
                let body = tcx.hir_body(c.body);
                if m.ident.as_str() != "as_deref"
                    || !unix::is_null_pointer(tcx, peel(null))
                    || local_id(peel(body.value))? != super::binding(body.params.first()?)?
                {
                    return None;
                }
                self.stored_environment(tcx, plan, binding)
            }
            E::Call(_, args)
                if args.iter().all(|a| {
                    matches!(a.kind, E::Lit(_) | E::Path(..)) && !plan.edits.contains_key(&a.hir_id)
                }) =>
            {
                self.boxed_result(tcx, plan, private_callee(tcx, value)?)?;
                Some(expr!("{}", self.text(value)?))
            }
            _ => None,
        }
    }

    fn stored_environment(
        &self,
        tcx: TyCtxt<'_>,
        plan: &mut Plan,
        binding: &hir::Expr<'_>,
    ) -> Option<Expr> {
        let local = local_id(binding)?;
        let hir::Node::LetStmt(decl) = tcx.parent_hir_node(local) else { return None };
        if let Some(init) = decl.init
            && !matches!(path(init)?, Res::Def(DefKind::Ctor(..), def)
                if tcx.is_lang_item(tcx.parent(def), hir::LangItem::OptionNone))
        {
            return None;
        }
        let name = self.text(binding)?;
        let mut found = false;
        for id in path_uses(tcx, Res::Local(local)) {
            if id == binding.hir_id {
                continue;
            }
            let usage = parent_expr(tcx, id)?;
            match usage.kind {
                E::MethodCall(m, _, [], _) if matches!(m.ident.as_str(), "is_none" | "is_some") => {
                }
                E::Assign(lhs, rhs, _) if lhs.hir_id == id && !found => {
                    let E::MethodCall(m, call, [], _) = rhs.kind else { return None };
                    if m.ident.as_str() != "as_ref" || foreign_name(tcx, call)?.as_str() != "getenv"
                    {
                        return None;
                    }
                    let E::Call(_, [key]) = call.kind else { return None };
                    let E::Lit(lit) = peel(key).kind else { return None };
                    let LitKind::ByteStr(bytes, _) = &lit.node else { return None };
                    let key = std::ffi::CStr::from_bytes_until_nul(bytes)
                        .ok()?
                        .to_str()
                        .ok()?;
                    plan.edits.insert(
                        rhs.hir_id,
                        expr!(
                            "::std::env::var_os({key:?}).map(|s| {{
                            let mut bytes = s.into_encoded_bytes();
                            bytes.push(0);
                            ::bytemuck::cast_slice::<u8, i8>(bytes.leak())
                        }})"
                        ),
                    );
                    found = true;
                }
                _ => return None,
            }
        }
        found.then_some(())?;
        plan.locals.insert(
            decl.hir_id,
            (utils::ty!("Option<&'static [i8]>"), expr!("None")),
        );
        Some(expr!("{name}.unwrap_or_default()"))
    }

    // A private producer already leaks a boxed slice for a raw return.
    // Preserve the allocation and the exact length on the way out.
    fn boxed_result(&self, tcx: TyCtxt<'_>, plan: &mut Plan, f: LocalDefId) -> Option<()> {
        let E::Block(block, _) = tcx.hir_body_owned_by(f).value.kind else { return None };
        if block.expr.is_some() {
            return None;
        }
        let mut found = false;
        for &id in self.nodes.keys().filter(|id| id.owner.def_id == f) {
            let E::Ret(Some(value)) = tcx.hir_expect_expr(id).kind else { continue };
            if unix::is_null_pointer(tcx, peel(value)) {
                plan.edits.insert(value.hir_id, expr!("&[]"));
                continue;
            }
            let E::MethodCall(m, owner, [null, convert], _) = value.kind else { return None };
            let E::Closure(c) = convert.kind else { return None };
            let body = tcx.hir_body(c.body);
            let E::MethodCall(ptr, leak, [], _) = body.value.kind else { return None };
            let E::Call(func, [arg]) = leak.kind else { return None };
            let TyKind::FnDef(def, _) = tcx.typeck(func.hir_id.owner).expr_ty(func).kind() else {
                return None;
            };
            if m.ident.as_str() != "map_or"
                || !unix::is_null_pointer(tcx, peel(null))
                || ptr.ident.as_str() != "as_ptr"
                || tcx.crate_name(def.krate).as_str() != "alloc"
                || tcx.item_name(*def).as_str() != "leak"
                || local_id(arg)? != binding(body.params.first()?)?
            {
                return None;
            }
            let name = self.text(owner)?;
            plan.edits.insert(
                value.hir_id,
                expr!("{name}.map_or(&[] as &[i8], |s| Box::leak(s))"),
            );
            found = true;
        }
        found.then_some(())?;
        plan.stored.returns.insert(f);
        Some(())
    }
}

// Keep the slice for a fixed const char* input, even when the call
// itself must still use the C ABI. GNU error also takes variadic strings.
fn read_only_string_arg(tcx: TyCtxt<'_>, call: &hir::Expr<'_>, id: HirId) -> bool {
    let Some(name) = foreign_name(tcx, call) else { return false };
    let E::Call(callee, args) = call.kind else { return false };
    let Some(index) = args.iter().position(|arg| peel(arg).hir_id == id) else { return false };
    let sig = tcx
        .typeck(call.hir_id.owner)
        .expr_ty(callee)
        .fn_sig(tcx)
        .skip_binder();
    if matches!(name.as_str(), "memcpy" | "memmove" | "memcmp") && index == 1 {
        return true;
    }
    match sig.inputs().get(index) {
        Some(ty) => {
            matches!(ty.kind(), TyKind::RawPtr(elem, Mutability::Not) if *elem == tcx.types.i8)
        }
        None => name.as_str() == "error",
    }
}

// A parser may advance across both an escape byte and its following NUL.
// The next sentinel check must stop at the end of a recovered slice.
fn bound_terminator(tcx: TyCtxt<'_>, plan: &mut Plan, guard: HirId) -> Option<()> {
    let call = parent_expr(tcx, guard)?;
    let E::Call(_, args) = call.kind else { return None };
    let def = private_callee(tcx, call)?;
    let pos = args.iter().position(|a| a.hir_id == guard)?;
    let param = binding(tcx.hir_body_owned_by(def).params.get(pos)?)?;
    let name = tcx.hir_name(param);
    for id in path_uses(tcx, Res::Local(param)) {
        if let Some(index) = parent_expr(tcx, id)
            && let E::Index(base, n, _) = index.kind && base.hir_id == id
            && errno::eval_to_int(n, tcx) == Some(0) && tcx.typeck(def).expr_ty(index) == tcx.types.i8
            && let Some(test) = parent_expr(tcx, index.hir_id)
            && let E::Binary(op, _, rhs) = test.kind
            && op.node == hir::BinOpKind::Ne && errno::eval_to_int(rhs, tcx) == Some(0)
            && tcx.hir_parent_iter(test.hir_id).any(|(_, n)|
                matches!(n, hir::Node::Expr(e) if matches!(e.kind, E::Loop(_, _, hir::LoopSource::While, _))))
        {
            plan.edits.insert(index.hir_id, expr!("{name}.first().copied().unwrap_or_default()"));
        }
    }
    Some(())
}

impl Sites<'_> {
    // GNU executable initializers save argv[0] in a Rust static and also
    // write the libc invocation names. Route translated error() calls to
    // that same local string when the foreign globals have no other users.
    fn invocation_name(
        &self,
        tcx: TyCtxt<'_>,
        plan: &mut Plan,
        call: &hir::Expr<'_>,
        reachable: &FxHashSet<LocalDefId>,
    ) -> Option<()> {
        let E::Call(_, [arg]) = call.kind else { return None };
        let f = private_callee(tcx, call)?;
        let root = binding(tcx.hir_body_owned_by(f).params.first()?)?;
        let name = tcx.hir_name(root);
        let mut stored = None;
        let mut invocation = false;
        let mut suffix = None;
        for id in path_uses(tcx, Res::Local(root)) {
            let usage = use_of(tcx, id)?;
            match usage.kind {
                E::Assign(dst, rhs, _) if dst.hir_id == id => {
                    let base = suffix?;
                    if local_id(rhs) != Some(base)
                        && !matches!(rhs.kind, E::MethodCall(m, ptr, [_], _) if
                             m.ident.as_str() == "offset" && local_id(ptr) == Some(base))
                    {
                        return None;
                    }
                }
                E::Assign(dst, _, _) => {
                    let slot = global(dst)?;
                    if tcx.is_foreign_item(slot.to_def_id()) {
                        match tcx.item_name(slot.to_def_id()).as_str() {
                            "program_invocation_name" => invocation = true,
                            "program_invocation_short_name" => {}
                            _ => return None,
                        }
                        if path_uses(tcx, path(dst)?) != [dst.hir_id]
                            || !matches!(tcx.parent_hir_node(usage.hir_id),
                                hir::Node::Stmt(s) if matches!(s.kind, hir::StmtKind::Semi(_)))
                        {
                            return None;
                        }
                        plan.skip.insert(usage.hir_id);
                    } else {
                        if stored.replace(slot).is_some() {
                            return None;
                        }
                        plan.views.insert(id, name.to_string());
                        self.stored_global(tcx, plan, dst, reachable)?;
                    }
                }
                E::MethodCall(m, _, [], _) if m.ident.as_str() == "is_null" => {
                    plan.edits.insert(usage.hir_id, expr!("{name}.is_empty()"));
                }
                E::Call(_, [_, ch]) if foreign_name(tcx, usage)?.as_str() == "strrchr" => {
                    let hir::Node::LetStmt(decl) = tcx.parent_hir_node(usage.hir_id) else {
                        return None;
                    };
                    let [test, ptr] = *path_uses(tcx, Res::Local(decl.pat.hir_id)) else {
                        return None;
                    };
                    let (guard, raw) = self.raw_view(tcx, test)?;
                    let hir::Node::Block(b) = tcx.parent_hir_node(guard) else { return None };
                    if raw != ptr || b.stmts.len() != 1 {
                        return None;
                    }
                    let ch = self.text(ch)?;
                    plan.edits.insert(
                        tcx.parent_hir_id(b.hir_id),
                        expr!("::proctor_libc::strrchr({name}, {ch}).unwrap_or_default()"),
                    );
                }
                E::Block(block, _) if block.expr.is_some_and(|e| e.hir_id == id) => {
                    let choice = parent_expr(tcx, usage.hir_id)?;
                    let E::If(_, yes, Some(no)) = choice.kind else { return None };
                    let E::Block(block, _) = yes.kind else { return None };
                    let ptr = block.expr?;
                    let E::MethodCall(m, bytes, [], _) = ptr.kind else { return None };
                    if no.hir_id != usage.hir_id
                        || m.ident.as_str() != "as_ptr"
                        || !tcx.typeck(f).expr_ty(bytes).is_slice()
                    {
                        return None;
                    }
                    plan.edits
                        .insert(ptr.hir_id, expr!("&({})", self.text(bytes)?));
                    let E::Assign(dst, _, _) = parent_expr(tcx, choice.hir_id)?.kind else {
                        return None;
                    };
                    let base = local_id(dst)?;
                    self.argument_suffix(tcx, plan, base, root, dst.hir_id)?;
                    suffix = Some(base);
                }
                E::MethodCall(m, ptr, [_], _)
                    if m.ident.as_str() == "offset_from" && local_id(peel(ptr)) == suffix => {}
                _ => return None,
            }
        }
        invocation.then_some(())?;
        let stored = stored?;
        let path = format!("crate::{}", tcx.def_path_str(stored));
        for &owner in reachable {
            if tcx.visibility(stored).is_accessible_from(owner, tcx) {
                plan.stored.error_names.insert(owner, path.clone());
            }
        }
        plan.function(f).argv = Some((0, "&[i8]".to_string()));
        plan.edits
            .insert(arg.hir_id, expr!("{}", plan.views.get(&arg.hir_id)?));
        Some(())
    }

    // Preserve a selected suffix as a slice. Its distance from the original
    // argument is the difference in lengths, including for a look-behind.
    fn argument_suffix(
        &self,
        tcx: TyCtxt<'_>,
        plan: &mut Plan,
        base: HirId,
        root: HirId,
        write: HirId,
    ) -> Option<()> {
        let hir::Node::LetStmt(decl) = tcx.parent_hir_node(base) else { return None };
        if !unix::is_null_pointer(tcx, peel(decl.init?)) {
            return None;
        }
        plan.locals
            .insert(decl.hir_id, (utils::ty!("&[i8]"), expr!("&[]")));
        let name = tcx.hir_name(base);
        let source = tcx.hir_name(root);
        for id in path_uses(tcx, Res::Local(base)) {
            if id == write {
                continue;
            }
            let usage = use_of(tcx, id)?;
            let (id, view, usage) = match usage.kind {
                E::MethodCall(m, _, [p], _)
                    if m.ident.as_str() == "offset_from" && local_id(p) == Some(root) =>
                {
                    plan.edits.insert(
                        usage.hir_id,
                        expr!("({source}.len() - {name}.len()) as isize"),
                    );
                    continue;
                }
                E::MethodCall(m, _, [n], _) if m.ident.as_str() == "offset" => {
                    let view = if let E::Unary(hir::UnOp::Neg, n) = peel(n).kind {
                        format!(
                            "&{source}[{source}.len() - {name}.len() - {}..]",
                            self.text(n)?
                        )
                    } else {
                        format!("&{name}[{} as usize..]", self.text(n)?)
                    };
                    plan.edits.insert(usage.hir_id, expr!("{view}"));
                    (usage.hir_id, view, use_of(tcx, usage.hir_id)?)
                }
                _ => (id, name.to_string(), usage),
            };
            match usage.kind {
                E::Call(_, [_, key, _])
                    if foreign_name(tcx, usage)?.as_str() == "strncmp"
                        && string_literal(self.nodes.get(&key.hir_id)?).is_some() =>
                {
                    plan.views.insert(id, view);
                }
                E::Assign(dst, _, _) if local_id(dst) == Some(root) => {}
                _ => return None,
            }
        }
        Some(())
    }
}
