//! An executable can copy environ into a private table and replace individual
//! entries before spawning a child. Keep the parent's environment untouched.
use rustc_hir::ExprKind as E;
use utils::hir::is_null_pointer;

use super::{spawn::base, variadic::CallArgs, *};

#[derive(Default)]
struct Plan {
    types: FxHashMap<HirId, Ty>,
    edits: FxHashMap<HirId, Expr>,
}

fn operation(tcx: TyCtxt<'_>, mut id: HirId) -> Option<&hir::Expr<'_>> {
    loop {
        let e = parent_expr(tcx, id)?;
        match e.kind {
            E::Call(..) | E::Assign(..) => return Some(e),
            E::MethodCall(_, recv, ..)
            | E::Index(recv, ..)
            | E::AddrOf(_, _, recv)
            | E::Cast(recv, _)
                if recv.hir_id == id =>
            {
                id = e.hir_id
            }
            _ => return None,
        }
    }
}

fn pointer_source(mut e: &hir::Expr<'_>) -> HirId {
    loop {
        e = match e.kind {
            E::Cast(arg, _) => arg,
            E::MethodCall(m, arg, [], _)
                if matches!(m.ident.as_str(), "as_ptr" | "cast_mut" | "cast") =>
            {
                arg
            }
            _ => return e.hir_id,
        };
    }
}

fn inherited_entry(tcx: TyCtxt<'_>, e: &hir::Expr<'_>) -> Option<(Res, HirId)> {
    let E::Unary(hir::UnOp::Deref, ptr) = e.kind else { return None };
    let E::MethodCall(m, env, [index], _) = ptr.kind else { return None };
    let E::Path(hir::QPath::Resolved(_, path)) = env.kind else { return None };
    let index = if let E::Cast(i, _) = index.kind {
        i
    } else {
        index
    };
    (m.ident.as_str() == "offset" && spawn::inherited(tcx, env))
        .then_some((path.res, local_id(index)?))
}

// Preserve the loop body and read a single snapshot on its first test.
fn count_test(tcx: TyCtxt<'_>, id: HirId) -> Option<HirId> {
    let index = parent_expr(tcx, id)?;
    let access = if matches!(index.kind, E::Cast(..)) {
        parent_expr(tcx, index.hir_id)?
    } else {
        index
    };
    let deref = parent_expr(tcx, access.hir_id)?;
    inherited_entry(tcx, deref)?;
    let test = parent_expr(tcx, deref.hir_id)?;
    matches!(test.kind, E::MethodCall(m, _, [], _) if m.ident.as_str() == "is_null")
        .then_some(test.hir_id)
}

impl TransformVisitor<'_> {
    pub(super) fn collect_child_environments(&mut self, krate: &Crate, exports: &[String]) {
        let tcx = self.tcx;
        let mut sites = tcx
            .hir_body_owners()
            .filter(|&f| tcx.def_kind(f) == DefKind::Fn)
            .flat_map(|f| spawn::calls(tcx, f))
            .filter(|e| {
                foreign_name(tcx, e)
                    .is_some_and(|name| matches!(name.as_str(), "posix_spawn" | "posix_spawnp"))
            });
        let Some(site) = sites.next() else { return };
        if sites.next().is_some() {
            return;
        }
        let args = variadic::call_arguments(krate, &self.ast_to_hir);
        let old = self.bytemuck;
        if let Some(plan) = self.child_environment(site, &args, exports) {
            self.environment_types.extend(plan.types);
            self.replacements.extend(plan.edits);
            self.bytemuck = true;
            self.proctor_libc = true;
        } else {
            self.bytemuck = old;
        }
    }

    fn child_environment(
        &mut self,
        site: &hir::Expr<'_>,
        args: &CallArgs<'_>,
        exports: &[String],
    ) -> Option<Plan> {
        let tcx = self.tcx;
        let E::Call(_, [.., env]) = site.kind else { return None };
        let table = base(env)?;
        let hir::Node::LetStmt(stmt) = tcx.parent_hir_node(table) else { return None };
        let TyKind::Adt(adt, _) = tcx.typeck(table.owner).node_type(table).kind() else {
            return None;
        };
        let optional = utils::ir::is_option(adt.did(), tcx)
            && matches!(stmt.init?.kind, E::Path(hir::QPath::Resolved(_, path)) if path.segments.last()?.ident.as_str() == "None");
        if !optional && !tcx.is_diagnostic_item(rustc_span::sym::Vec, adt.did()) {
            return None;
        }
        let mut plan = Plan::default();
        let mut allocation = None;
        let mut copy = None;
        let mut stores = Vec::new();
        let mut checked = false;
        let mut updates = Vec::new();
        for &use_id in self.uses.locals.get(&table)? {
            if let E::MethodCall(m, _, [], _) = parent_expr(tcx, use_id)?.kind
                && matches!(m.ident.as_str(), "is_none" | "take")
            {
                checked |= m.ident.as_str() == "is_none";
                continue;
            }
            let op = operation(tcx, use_id)?;
            match op.kind {
                E::Assign(lhs, rhs, _)
                    if optional && lhs.hir_id == use_id && allocation.is_none() =>
                {
                    let E::Call(_, [values]) = rhs.kind else { return None };
                    let E::MethodCall(m, _, [], _) = values.kind else { return None };
                    if m.ident.as_str() != "into_boxed_slice" {
                        return None;
                    }
                    allocation = Some(rhs);
                }
                E::Assign(lhs, rhs, _)
                    if matches!(lhs.kind, E::Index(..)) && base(lhs) == Some(table) =>
                {
                    stores.push(rhs)
                }
                E::Call(_, _)
                    if op.hir_id == site.hir_id
                        && tcx.hir_parent_iter(use_id).any(|(p, _)| p == env.hir_id) => {}
                E::Call(_, [dst, source, length])
                    if copy.is_none()
                        && base(dst) == Some(table)
                        && foreign_name(tcx, op)?.as_str() == "memcpy"
                        && spawn::inherited(tcx, source) =>
                {
                    let E::MethodCall(m, count, [_], _) = length.kind else { return None };
                    if m.ident.as_str() != "wrapping_mul" {
                        return None;
                    }
                    copy = Some((op.hir_id, local_id(count)?));
                }
                E::Call(_, [dest, n, entry, _]) if base(dest) == Some(table) => {
                    let helper = spawn::local_callee(tcx, op)?;
                    updates.push((op.hir_id, helper, base(n)?, entry));
                }
                _ => return None,
            }
        }
        if optional && (!checked || allocation.is_none()) {
            return None;
        }
        if copy.is_none() && updates.is_empty() {
            return self.filtered_environment(env, table, allocation, &stores, args);
        }
        let [end] = stores.as_slice() else { return None };
        if !is_null_pointer(tcx, end) || updates.is_empty() {
            return None;
        }
        let (copy, count) = copy?;
        let test = self
            .uses
            .locals
            .get(&count)?
            .iter()
            .find_map(|&id| count_test(tcx, id))?;
        let name = tcx.hir_name(table);
        let n = tcx.hir_name(count);
        let inherited = spawn::inherited_environment();
        let extra = updates.len();
        plan.types
            .insert(table, utils::ty!("Option<Vec<::std::ffi::CString>>"));
        plan.edits.insert(
            test,
            expr!("{n} == {name}.get_or_insert_with(|| {inherited}).len()"),
        );
        plan.edits.insert(
            tcx.parent_hir_id(allocation?.hir_id),
            expr!("if {name}.as_mut().unwrap().try_reserve({extra}).is_err() {{ {name} = None; }}"),
        );
        plan.edits.insert(
            copy,
            expr!(
                "{name}.as_mut().unwrap().resize_with({n} + {extra}, ::std::ffi::CString::default)"
            ),
        );
        plan.edits.insert(
            tcx.parent_hir_id(end.hir_id),
            expr!("{name}.as_mut().unwrap().truncate({n})"),
        );
        plan.edits
            .insert(env.hir_id, expr!("&{name}.as_ref().unwrap()[..]"));
        let mut helpers = FxHashSet::default();
        for &(id, helper, counter, entry) in &updates {
            if count != counter || id.owner != site.hir_id.owner {
                return None;
            }
            if helpers.insert(helper) {
                if crate::exposed(tcx, helper, exports)
                    || variadic::direct_calls(tcx, helper)?
                        .iter()
                        .any(|id| !updates.iter().any(|u| u.0 == *id))
                {
                    return None;
                }
                self.entry_helper(helper, args, &mut plan)?;
            }
            let (out, _) = spawn::null_checked_slice(tcx, entry)?;
            self.formatted_buffer(out, entry, args, &mut plan)?;
            let name = tcx.hir_name(out);
            plan.edits
                .insert(entry.hir_id, expr!("bytemuck::cast_slice(&{name})"));
        }
        Some(plan)
    }

    // Keep the original indexing and filter predicates. A null slot ends the
    // table even if unused capacity or an empty C string follows it.
    fn filtered_environment(
        &mut self,
        env: &hir::Expr<'_>,
        table: HirId,
        allocation: Option<&hir::Expr<'_>>,
        stores: &[&hir::Expr<'_>],
        args: &CallArgs<'_>,
    ) -> Option<Plan> {
        let tcx = self.tcx;
        let mut plan = Plan::default();
        let mut source = None;
        let mut terminated = false;
        for &value in stores {
            let replacement = if is_null_pointer(tcx, value) {
                terminated = true;
                expr!("None")
            } else if let Some((path, index)) = inherited_entry(tcx, value) {
                if *source.get_or_insert(path) != path {
                    return None;
                }
                let index = tcx.hir_name(index);
                expr!("Some(___inherited[{index} as usize].as_c_str())")
            } else {
                let E::MethodCall(m, bytes, [], _) = value.kind else { return None };
                let buffer = local_id(bytes)?;
                let (last, previous) = self.uses.locals.get(&buffer)?.split_last()?;
                if !matches!(m.ident.as_str(), "as_ptr" | "as_mut_ptr")
                    || !matches!(tcx.typeck(buffer.owner).node_type(buffer).kind(),
                        TyKind::Array(elem, _) if *elem == tcx.types.i8)
                    || *last != bytes.hir_id
                {
                    return None;
                }
                for &id in previous {
                    let call = operation(tcx, id)?;
                    let E::Call(_, [dst, ..]) = call.kind else { return None };
                    if base(dst) != Some(buffer)
                        || !matches!(foreign_name(tcx, call)?.as_str(), "sprintf" | "snprintf")
                    {
                        return None;
                    }
                }
                let buffer = tcx.hir_name(buffer);
                expr!(
                    "Some(::std::ffi::CStr::from_bytes_until_nul(::bytemuck::cast_slice(&{buffer})).unwrap())"
                )
            };
            plan.edits.insert(value.hir_id, replacement);
        }
        if !terminated {
            return None;
        }

        let name = tcx.hir_name(table);
        let table_view = if let Some(alloc) = allocation {
            let [values] = *args.get(&alloc.hir_id)? else { return None };
            let len = spawn::table_size(values)?;
            plan.types
                .insert(table, utils::ty!("Option<Vec<Option<&::std::ffi::CStr>>>"));
            plan.edits.insert(
                alloc.hir_id,
                expr!(
                    "{{
                        let ___len = {len};
                        let mut ___entries = Vec::new();
                        if ___entries.try_reserve_exact(___len).is_err() {{ None }} else {{
                            ___entries.resize(___len, None);
                            Some(___entries)
                        }}
                    }}"
                ),
            );
            format!("{name}.as_deref().unwrap()")
        } else {
            let hir::Node::LetStmt(stmt) = tcx.parent_hir_node(table) else { return None };
            let E::Call(f, [init, _]) = stmt.init?.kind else { return None };
            let TyKind::FnDef(def, _) = tcx.typeck(table.owner).expr_ty(f).kind() else {
                return None;
            };
            if tcx.crate_name(def.krate).as_str() != "alloc"
                || tcx.item_name(*def).as_str() != "from_elem"
                || !is_null_pointer(tcx, init)
            {
                return None;
            }
            plan.types
                .insert(table, utils::ty!("Vec<Option<&::std::ffi::CStr>>"));
            plan.edits.insert(init.hir_id, expr!("None"));
            name.to_string()
        };
        plan.edits.insert(env.hir_id, expr!(
            "&{table_view}.iter().copied().map_while(::std::convert::identity).collect::<Vec<_>>()"
        ));

        // Both the count and the filtered copies must see the same entries.
        // Leave key and length expressions to the ordinary string rewrite.
        let mut entries = utils::ir::path_uses(tcx, source?)
            .into_iter()
            .filter(|id| id.owner == table.owner)
            .map(|id| {
                let entry = parent_expr(tcx, parent_expr(tcx, id)?.hir_id)?;
                let (_, index) = inherited_entry(tcx, entry)?;
                Some((entry.hir_id, tcx.hir_name(index)))
            });
        let (first, count) = entries.next()??;
        let test = parent_expr(tcx, first)?;
        if !matches!(test.kind, E::MethodCall(m, _, [], _) if m.ident.as_str() == "is_null") {
            return None;
        }
        let count_loop = tcx.hir_parent_iter(first).find_map(|(id, node)| {
            let hir::Node::Expr(e) = node else { return None };
            let E::Loop(body, _, hir::LoopSource::While, _) = e.kind else { return None };
            let E::If(cond, ..) = body.expr?.kind else { return None };
            matches!(utils::hir::unwrap_drop_temps(cond).kind,
                E::Unary(hir::UnOp::Not, t) if t.hir_id == test.hir_id)
            .then_some(id)
        })?;
        let hir::Node::Stmt(stmt) = tcx.parent_hir_node(count_loop) else { return None };
        let block = tcx.parent_hir_id(stmt.hir_id);
        plan.edits
            .insert(test.hir_id, expr!("{count} as usize == ___inherited.len()"));
        let mut views = FxHashMap::default();
        for entry in entries {
            let (id, index) = entry?;
            if !tcx.hir_parent_iter(id).any(|(p, _)| p == block) {
                return None;
            }
            if plan.edits.contains_key(&id) {
                continue;
            }
            let call = parent_expr(tcx, id)?;
            let E::Call(_, [first, _, _]) = call.kind else { return None };
            if first.hir_id != id || foreign_name(tcx, call)?.as_str() != "strncmp" {
                return None;
            }
            let [_, key, _] = *args.get(&call.hir_id)? else { return None };
            self.c_char_slice(key)?;
            views.insert(id, format!(
                "::bytemuck::cast_slice::<_, i8>(___inherited[{index} as usize].as_bytes_with_nul())"
            ));
        }
        if views.is_empty() {
            return None;
        }
        let inherited = spawn::inherited_environment();
        self.before_statements
            .insert(count_loop, utils::stmt!("let ___inherited = {inherited};"));
        self.option_views.extend(views);
        Some(plan)
    }

    // Change the table element, preserving the helper's own search, key
    // length, insertion order and count updates.
    fn entry_helper(&self, helper: LocalDefId, args: &CallArgs<'_>, plan: &mut Plan) -> Option<()> {
        let tcx = self.tcx;
        let [env, _, value, _] = tcx.hir_body_owned_by(helper).params else { return None };
        let entry = value.pat.hir_id;
        let name = tcx.hir_name(entry);
        plan.types
            .insert(env.pat.hir_id, utils::ty!("&mut [::std::ffi::CString]"));
        for &id in self.uses.locals.get(&env.pat.hir_id)? {
            let op = operation(tcx, id)?;
            match op.kind {
                E::Call(_, [a, b, _])
                    if foreign_name(tcx, op)?.as_str() == "strncmp"
                        && base(a) == Some(env.pat.hir_id)
                        && base(b) == Some(entry) =>
                {
                    let [element, _, len] = *args.get(&op.hir_id)? else { return None };
                    let element = pprust::expr_to_string(element);
                    let len = pprust::expr_to_string(len);
                    plan.edits.insert(op.hir_id, expr!("::proctor_libc::strncmp(bytemuck::cast_slice(({element}).as_bytes_with_nul()), {name}, {len})"));
                }
                E::Assign(dst, rhs, _)
                    if base(dst) == Some(env.pat.hir_id) && base(rhs) == Some(entry) =>
                {
                    plan.edits.insert(rhs.hir_id, expr!("::std::ffi::CStr::from_bytes_until_nul(bytemuck::cast_slice({name})).unwrap().to_owned()"));
                }
                _ => return None,
            }
        }
        Some(())
    }

    pub(super) fn collect_formatted_buffers(&mut self, krate: &Crate, exports: &[String]) {
        let tcx = self.tcx;
        if !tcx
            .hir_crate_items(())
            .foreign_items()
            .any(|i| tcx.item_name(i.owner_id.to_def_id()).as_str() == "asprintf")
        {
            return;
        }
        let args = variadic::call_arguments(krate, &self.ast_to_hir);
        for f in tcx.hir_body_owners() {
            if tcx.def_kind(f) != DefKind::Fn || crate::exposed(tcx, f, exports) {
                continue;
            }
            let sig = tcx.fn_sig(f).instantiate_identity().skip_binder();
            for (index, ty) in sig.inputs().iter().enumerate() {
                if !matches!(ty.kind(), TyKind::RawPtr(t, _) if *t == tcx.types.i8)
                    && !matches!(ty.peel_refs().kind(), TyKind::Slice(t) if *t == tcx.types.i8)
                {
                    continue;
                }
                let old = self.bytemuck;
                if let Some(plan) = self.formatted_parameter(f, index, &args) {
                    self.environment_types.extend(plan.types);
                    self.replacements.extend(plan.edits);
                    self.proctor_libc = true;
                } else {
                    self.bytemuck = old;
                }
            }
        }
    }

    // A helper that only copies and releases a temporary can borrow its
    // bytes. Keep the allocation in the caller on every return path.
    fn formatted_parameter(
        &mut self,
        helper: LocalDefId,
        index: usize,
        args: &CallArgs<'_>,
    ) -> Option<Plan> {
        let tcx = self.tcx;
        let param = tcx.hir_body_owned_by(helper).params.get(index)?.pat.hir_id;
        let mut plan = Plan::default();
        let mut released = false;
        for id in self.uses.locals.get(&param)?.clone() {
            let call = operation(tcx, id)?;
            let E::Call(_, values) = call.kind else { return None };
            let edit = match (foreign_name(tcx, call)?.as_str(), values) {
                ("free", [ptr]) if pointer_source(ptr) == id => {
                    released = true;
                    expr!("()")
                }
                ("memcpy", [_, src, _])
                    if pointer_source(src) == id
                        && matches!(tcx.parent_hir_node(call.hir_id), hir::Node::Stmt(_)) =>
                {
                    let [dst, _, n] = *args.get(&call.hir_id)? else { return None };
                    let dst = self.c_byte_slice_mut(dst)?;
                    let n = pprust::expr_to_string(n);
                    let name = tcx.hir_name(param);
                    expr!(
                        "{{
                        let (___dst, ___n) = ({dst}, ({n}) as usize);
                        ___dst[..___n].copy_from_slice(&{name}[..___n]);
                    }}"
                    )
                }
                _ => return None,
            };
            plan.edits.insert(call.hir_id, edit);
        }
        if !released {
            return None;
        }
        plan.types.insert(param, utils::ty!("&[u8]"));
        for site in variadic::direct_calls(tcx, helper)? {
            let E::Call(_, values) = tcx.hir_expect_expr(site).kind else { return None };
            let entry = values.get(index)?;
            let out = local_id(entry).or_else(|| Some(spawn::null_checked_slice(tcx, entry)?.0))?;
            self.formatted_buffer(out, entry, args, &mut plan)?;
            let name = tcx.hir_name(out);
            plan.edits.insert(entry.hir_id, expr!("&{name}"));
        }
        Some(plan)
    }

    // The pointer pass can only give an allocated string an estimated
    // extent. Keep the real length and the trailing NUL with its owner.
    fn formatted_buffer(
        &mut self,
        out: HirId,
        entry: &hir::Expr<'_>,
        args: &CallArgs<'_>,
        plan: &mut Plan,
    ) -> Option<()> {
        let tcx = self.tcx;
        let hir::Node::LetStmt(stmt) = tcx.parent_hir_node(out) else { return None };
        if !is_null_pointer(tcx, stmt.init?) {
            return None;
        }
        let name = tcx.hir_name(out);
        let mut formatted = false;
        for id in self.uses.locals.get(&out)?.clone() {
            if id == entry.hir_id || tcx.hir_parent_iter(id).any(|(e, _)| e == entry.hir_id) {
                continue;
            }
            let call = operation(tcx, id)?;
            let E::Call(_, [dst, ..]) = call.kind else { return None };
            let rewrite = match foreign_name(tcx, call)?.as_str() {
                "asprintf" if matches!(dst.kind, E::AddrOf(_, Mutability::Mut, slot) if slot.hir_id == id) =>
                {
                    let [_, fmt, rest @ ..] = *args.get(&call.hir_id)? else { return None };
                    let (fmt, values) = self.typed_arguments(fmt, rest, None)?;
                    formatted = true;
                    expr!("{{
                        {name}.clear();
                        let (___count, _) = ::proctor_libc::fprintf(&mut {name}, {fmt}, &[{values}]);
                        {name}.push(0);
                        ___count
                    }}")
                }
                "free" if pointer_source(dst) == id => expr!("drop({name})"),
                _ => return None,
            };
            plan.edits.insert(call.hir_id, rewrite);
        }
        if !formatted {
            return None;
        }
        plan.types.insert(out, utils::ty!("Vec<u8>"));
        plan.edits.insert(stmt.init?.hir_id, expr!("Vec::new()"));
        Some(())
    }
}
