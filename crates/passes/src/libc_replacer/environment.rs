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

// Preserve the loop body and read a single snapshot on its first test.
fn count_test(tcx: TyCtxt<'_>, id: HirId) -> Option<HirId> {
    let index = parent_expr(tcx, id)?;
    let access = if matches!(index.kind, E::Cast(..)) {
        parent_expr(tcx, index.hir_id)?
    } else {
        index
    };
    let E::MethodCall(m, env, [_], _) = access.kind else { return None };
    let deref = parent_expr(tcx, access.hir_id)?;
    let test = parent_expr(tcx, deref.hir_id)?;
    if spawn::inherited(tcx, env)
        && m.ident.as_str() == "offset"
        && matches!(deref.kind, E::Unary(hir::UnOp::Deref, _))
        && matches!(test.kind, E::MethodCall(m, _, [], _) if m.ident.as_str() == "is_null")
    {
        Some(test.hir_id)
    } else {
        None
    }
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
        if sites.next().is_some() || !spawn::empty_spawn(tcx, site) {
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
        if !utils::ir::is_option(adt.did(), tcx)
            || !matches!(stmt.init?.kind, E::Path(hir::QPath::Resolved(_, path)) if path.segments.last()?.ident.as_str() == "None")
        {
            return None;
        }
        let mut plan = Plan::default();
        let mut allocation = None;
        let mut copy = None;
        let mut end = None;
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
                E::Assign(lhs, rhs, _) if lhs.hir_id == use_id && allocation.is_none() => {
                    let E::Call(_, [values]) = rhs.kind else { return None };
                    let E::MethodCall(m, _, [], _) = values.kind else { return None };
                    if m.ident.as_str() != "into_boxed_slice" {
                        return None;
                    }
                    allocation = Some(op.hir_id);
                }
                E::Assign(_, rhs, _) if end.is_none() && is_null_pointer(tcx, rhs) => {
                    end = Some(op.hir_id)
                }
                E::Call(_, _) if op.hir_id == site.hir_id => {}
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
        if extra == 0 || !checked {
            return None;
        }
        plan.types
            .insert(table, utils::ty!("Option<Vec<::std::ffi::CString>>"));
        plan.edits.insert(
            test,
            expr!("{n} == {name}.get_or_insert_with(|| {inherited}).len()"),
        );
        plan.edits.insert(
            allocation?,
            expr!("if {name}.as_mut().unwrap().try_reserve({extra}).is_err() {{ {name} = None; }}"),
        );
        plan.edits.insert(
            copy,
            expr!(
                "{name}.as_mut().unwrap().resize_with({n} + {extra}, ::std::ffi::CString::default)"
            ),
        );
        plan.edits
            .insert(end?, expr!("{name}.as_mut().unwrap().truncate({n})"));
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
            self.formatted_entry(entry, args, &mut plan)?;
        }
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

    // The pointer pass can only give an allocated string an estimated
    // extent. Keep the real length and the trailing NUL with its owner.
    fn formatted_entry(
        &mut self,
        entry: &hir::Expr<'_>,
        args: &CallArgs<'_>,
        plan: &mut Plan,
    ) -> Option<()> {
        let tcx = self.tcx;
        let E::If(cond, _, Some(other)) = entry.kind else { return None };
        let E::Block(block, _) = other.kind else { return None };
        let E::Call(func, [src, _]) = block.expr?.kind else { return None };
        let TyKind::FnDef(def, _) = tcx.typeck(func.hir_id.owner).expr_ty(func).kind() else {
            return None;
        };
        if def.is_local() || tcx.item_name(*def).as_str() != "from_raw_parts" {
            return None;
        }
        let E::MethodCall(m, ptr, [], _) = utils::hir::unwrap_drop_temps(cond).kind else {
            return None;
        };
        let out = local_id(ptr)?;
        let hir::Node::LetStmt(stmt) = tcx.parent_hir_node(out) else { return None };
        if m.ident.as_str() != "is_null"
            || local_id(src) != Some(out)
            || !is_null_pointer(tcx, stmt.init?)
        {
            return None;
        }
        let name = tcx.hir_name(out);
        let mut formatted = false;
        for id in self.uses.locals.get(&out)?.clone() {
            if tcx.hir_parent_iter(id).any(|(e, _)| e == entry.hir_id) {
                continue;
            }
            let call = operation(tcx, id)?;
            let E::Call(_, [dst, ..]) = call.kind else { return None };
            if base(dst) != Some(out) {
                return None;
            }
            let rewrite = match foreign_name(tcx, call)?.as_str() {
                "asprintf" => {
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
                "free" => expr!("drop({name})"),
                _ => return None,
            };
            plan.edits.insert(call.hir_id, rewrite);
        }
        if !formatted {
            return None;
        }
        plan.types.insert(out, utils::ty!("Vec<u8>"));
        plan.edits.insert(stmt.init?.hir_id, expr!("Vec::new()"));
        plan.edits
            .insert(entry.hir_id, expr!("bytemuck::cast_slice(&{name})"));
        Some(())
    }
}
