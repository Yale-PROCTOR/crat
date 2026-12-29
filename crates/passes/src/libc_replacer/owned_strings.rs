//! Follow owned byte buffers through format helpers and consumers. Commit each
//! changed global and its local producers only if every use has a safe view.
use rustc_hir::ExprKind as E;
use utils::{
    hir::{eval_to_int, is_null_pointer},
    ir::{AstToHir, path_uses},
};

use super::*;

#[derive(Default)]
struct Sites<'ast> {
    nodes: FxHashMap<HirId, &'ast Expr>,
}

struct Collect<'a, 'ast>(&'a AstToHir, Sites<'ast>);

impl<'ast> Visitor<'ast> for Collect<'_, 'ast> {
    fn visit_expr(&mut self, e: &'ast Expr) {
        if let Some(&id) = self.0.local_map.get(&e.id) {
            self.1.nodes.insert(id, e);
        }
        visit::walk_expr(self, e);
    }
}

impl Sites<'_> {
    fn ast(&self, e: &hir::Expr<'_>) -> Option<&Expr> {
        self.nodes.get(&e.hir_id).copied()
    }

    fn text(&self, e: &hir::Expr<'_>) -> Option<String> {
        Some(pprust::expr_to_string(self.ast(e)?))
    }

    fn args(&self, e: &hir::Expr<'_>) -> Option<&[P<Expr>]> {
        let ExprKind::Call(_, args) = &unwrap_paren(self.ast(e)?).kind else { return None };
        Some(args)
    }

    // A private formatter must return one local through every path. Only
    // direct callers storing the result in this same owner may share the edit.
    fn returned_buffer(&self, tcx: TyCtxt<'_>, f: LocalDefId, owner: HirId) -> Option<HirId> {
        for id in path_uses(tcx, Res::Def(DefKind::Fn, f.to_def_id())) {
            let call = parent_expr(tcx, id)?;
            let E::Call(callee, _) = call.kind else { return None };
            let E::Assign(dst, _, _) = parent_expr(tcx, call.hir_id)?.kind else { return None };
            if callee.hir_id != id || local_id(dst) != Some(owner) {
                return None;
            }
        }
        let mut returns = self
            .nodes
            .iter()
            .filter(|(id, e)| id.owner.def_id == f && matches!(e.kind, ExprKind::Ret(..)));
        let (&id, _) = returns.next()?;
        let E::Ret(Some(output)) = tcx.hir_expect_expr(id).kind else { return None };
        let E::Block(body, _) = tcx.hir_body_owned_by(f).value.kind else { return None };
        if body.expr.is_some() || returns.next().is_some() {
            return None;
        }
        local_id(output)
    }
}

#[derive(Default)]
struct Plan {
    edits: FxHashMap<HirId, Expr>,
    views: FxHashMap<HirId, String>,
    globals: FxHashMap<LocalDefId, (Ty, Expr)>,
    omit: FxHashSet<HirId>,
    buffers: FxHashSet<HirId>,
    words: FxHashSet<HirId>,
    returns: FxHashSet<LocalDefId>,
}

impl Plan {
    // Rust allocation errors do not leave a null value in the destination.
    fn drop_allocation_check(&mut self, tcx: TyCtxt<'_>, id: HirId) -> Option<()> {
        let cond = parent_expr(tcx, id)?;
        let check = parent_expr(tcx, cond.hir_id)?;
        if !matches!(cond.kind, E::DropTemps(_))
            || !matches!(check.kind, E::If(c, _, None) if c.hir_id == cond.hir_id)
        {
            return None;
        }
        self.omit.insert(check.hir_id);
        Some(())
    }
}

struct Types<'a> {
    map: &'a AstToHir,
    plan: Plan,
}

impl MutVisitor for Types<'_> {
    fn visit_item(&mut self, item: &mut Item) {
        if let Some(id) = self.map.global_map.get(&item.id) {
            if let ItemKind::Static(global) = &mut item.kind
                && let Some((ty, init)) = self.plan.globals.remove(id)
            {
                global.ty = P(ty);
                global.expr = Some(P(init));
            }
            if let ItemKind::Fn(f) = &mut item.kind
                && self.plan.returns.contains(id)
            {
                f.sig.decl.output = FnRetTy::Ty(P(utils::ty!("Box<[i8]>")));
            }
        }
        mut_visit::walk_item(self, item);
    }

    fn flat_map_stmt(&mut self, stmt: Stmt) -> smallvec::SmallVec<[Stmt; 1]> {
        if let StmtKind::Semi(e) | StmtKind::Expr(e) = &stmt.kind
            && let Some(id) = self.map.local_map.get(&e.id)
            && self.plan.omit.contains(id)
        {
            return smallvec::smallvec![];
        }
        mut_visit::walk_flat_map_stmt(self, stmt)
    }

    fn visit_local(&mut self, local: &mut Local) {
        if let Some(id) = self.map.local_map.get(&local.pat.id) {
            if self.plan.buffers.contains(id) {
                local.ty = Some(P(utils::ty!("Box<[i8]>")));
                local.kind = LocalKind::Init(P(expr!("Box::default()")));
            } else if self.plan.words.contains(id) {
                local.ty = Some(P(utils::ty!("&[i8]")));
            }
        }
        mut_visit::walk_local(self, local);
    }
}

fn peel<'a>(mut e: &'a hir::Expr<'a>) -> &'a hir::Expr<'a> {
    while let E::Cast(inner, _) = e.kind {
        e = inner;
    }
    e
}

// On glibc, REG_EXTENDED=1 can be combined with REG_ICASE=2 and REG_NEWLINE=4.
fn extended_flags(tcx: TyCtxt<'_>, flags: &hir::Expr<'_>) -> Option<()> {
    let extended = |e| matches!(eval_to_int(e, tcx)?, 1 | 3 | 5 | 7).then_some(());
    let Some(id) = local_id(flags) else { return extended(flags) };
    let hir::Node::LetStmt(stmt) = tcx.parent_hir_node(id) else { return None };
    extended(stmt.init?)?;
    for use_id in path_uses(tcx, Res::Local(id)) {
        if use_id == flags.hir_id {
            continue;
        }
        let E::AssignOp(op, dst, rhs) = parent_expr(tcx, use_id)?.kind else { return None };
        if dst.hir_id != use_id
            || op.node != hir::AssignOpKind::BitOrAssign
            || !(0..=7).contains(&eval_to_int(rhs, tcx)?)
        {
            return None;
        }
    }
    Some(())
}

impl TransformVisitor<'_> {
    pub(super) fn recover_owned_strings(
        &mut self,
        krate: &mut Crate,
        exports: &[String],
        spawns: Option<&spawn::Plan>,
    ) -> bool {
        let tcx = self.tcx;
        if !tcx.hir_crate_items(()).foreign_items().any(|i| {
            matches!(
                tcx.item_name(i.owner_id.to_def_id()).as_str(),
                "regcomp" | "posix_spawn" | "posix_spawnp"
            )
        }) {
            return false;
        }
        let mut regex = false;
        let mut plans = vec![];
        let mut collect = Collect(&self.ast_to_hir, Sites::default());
        collect.visit_crate(krate);
        let sites = collect.1;
        for global in tcx.hir_body_owners() {
            let kind @ DefKind::Static {
                mutability: Mutability::Mut,
                ..
            } = tcx.def_kind(global)
            else {
                continue;
            };
            let ty = tcx.type_of(global).instantiate_identity();
            let strings = matches!(ty.kind(), TyKind::RawPtr(t, _) if matches!(
                t.kind(), TyKind::RawPtr(c, _) if *c == tcx.types.i8
            ));
            if !strings && !ty.is_adt() {
                continue;
            }
            let uses = path_uses(tcx, Res::Def(kind, global.to_def_id()));
            let mut plan = Plan::default();
            let saved = (self.proctor_libc, self.bytemuck);
            if strings
                && let Some(spawns) = spawns
                && self
                    .command_table(&sites, global, &uses, spawns, &mut plan)
                    .is_some()
            {
                plan.globals.insert(
                    global,
                    (utils::ty!("Vec<::std::ffi::CString>"), expr!("Vec::new()")),
                );
            } else if !strings
                && self
                    .regex_record(&sites, &uses, exports, &mut plan)
                    .is_some()
            {
                plan.globals.insert(
                    global,
                    (utils::ty!("Option<::regex::bytes::Regex>"), expr!("None")),
                );
                regex = true;
            } else {
                (self.proctor_libc, self.bytemuck) = saved;
                continue;
            }
            plans.push(plan);
        }
        for plan in plans {
            let mut apply = Types {
                map: &self.ast_to_hir,
                plan,
            };
            apply.visit_crate(krate);
            self.replacements.extend(apply.plan.edits);
            self.option_views.extend(apply.plan.views);
        }
        regex
    }

    // Byte regexes approximate locale handling and use leftmost-first matching.
    fn regex_record(
        &mut self,
        sites: &Sites<'_>,
        uses: &[HirId],
        exports: &[String],
        plan: &mut Plan,
    ) -> Option<()> {
        let tcx = self.tcx;
        let mut compiled = false;
        let mut executed = false;
        for &id in uses {
            let name = sites.text(tcx.hir_expect_expr(id))?;
            let addr = parent_expr(tcx, id)?;
            let E::AddrOf(..) = addr.kind else { return None };
            let call = parent_expr(tcx, addr.hir_id)?;
            let E::Call(_, [record, rest @ ..]) = call.kind else { return None };
            if record.hir_id != addr.hir_id {
                return None;
            }
            let code = match (foreign_name(tcx, call)?.as_str(), rest) {
                ("regcomp", [pat, flags]) => {
                    let bytes = if let Some(bytes) = self.c_byte_slice(sites.ast(pat)?) {
                        bytes
                    } else {
                        let binding = local_id(pat)?;
                        self.pattern_buffer(sites, binding, call.hir_id, exports, plan)?;
                        self.bytemuck = true;
                        format!(
                            "::bytemuck::cast_slice::<_, u8>(&{}[..])",
                            tcx.hir_name(binding)
                        )
                    };
                    extended_flags(tcx, flags)?;
                    let flags = sites.text(flags)?;
                    let unicode = self.regex_locale(sites, id.owner.def_id, plan)?;
                    compiled = true;
                    expr!(
                        "{{
                        let ___flags = {flags};
                        let ___pattern = ::std::ffi::CStr::from_bytes_until_nul({bytes}).unwrap();
                        {name} = ::regex::bytes::RegexBuilder::new(&___pattern.to_string_lossy())
                            .unicode({unicode})
                            .case_insensitive(___flags & 2 != 0)
                            .multi_line(___flags & 4 != 0)
                            .dot_matches_new_line(___flags & 4 == 0)
                            .build().ok();
                        {name}.is_none() as i32
                    }}"
                    )
                }
                ("regexec", [input, count, output, flags])
                    if eval_to_int(count, tcx) == Some(1) && eval_to_int(flags, tcx) == Some(0) =>
                {
                    let E::AddrOf(_, Mutability::Mut, dst) = output.kind else { return None };
                    let binding = local_id(dst)?;
                    let TyKind::Adt(adt, _) = tcx.typeck(id.owner).expr_ty(dst).kind() else {
                        return None;
                    };
                    if !adt.is_struct()
                        || !["rm_so", "rm_eo"].into_iter().all(|n| {
                            adt.non_enum_variant()
                                .fields
                                .iter()
                                .any(|f| f.name.as_str() == n)
                        })
                    {
                        return None;
                    }
                    let dst = tcx.hir_name(binding);
                    let bytes = self.c_byte_slice(sites.ast(input)?)?;
                    executed = true;
                    expr!(
                        "{name}.as_ref().unwrap()
                        .find(::std::ffi::CStr::from_bytes_until_nul({bytes}).unwrap().to_bytes())
                        .map_or(1i32, |m| {{
                            {dst}.rm_so = m.start() as _;
                            {dst}.rm_eo = m.end() as _;
                            0i32
                        }})"
                    )
                }
                _ => return None,
            };
            plan.edits.insert(call.hir_id, code);
        }
        (compiled && executed).then_some(())
    }

    fn regex_locale(
        &self,
        sites: &Sites<'_>,
        f: LocalDefId,
        plan: &mut Plan,
    ) -> Option<&'static str> {
        let tcx = self.tcx;
        let E::Block(body, _) = tcx.hir_body_owned_by(f).value.kind else { return None };
        for stmt in body.stmts {
            if let hir::StmtKind::Semi(call) = stmt.kind
                && foreign_name(tcx, call).is_some_and(|name| name.as_str() == "setlocale")
            {
                let E::Call(_, [category, locale]) = call.kind else { return None };
                if eval_to_int(category, tcx) != Some(0)
                    || !self.constant_c_string(sites.ast(locale)?)?.is_empty()
                {
                    return None;
                }
                plan.omit.insert(call.hir_id);
                return Some(
                    r#"{
                    let locale = ["LC_ALL", "LC_CTYPE", "LANG"].into_iter()
                        .find_map(|k| ::std::env::var(k).ok().filter(|s| !s.is_empty()))
                        .unwrap_or_default().to_ascii_lowercase();
                    locale.contains("utf-8") || locale.contains("utf8")
                }"#,
                );
            }
        }
        Some("false")
    }

    fn pattern_buffer(
        &mut self,
        sites: &Sites<'_>,
        root: HirId,
        consumer: HirId,
        exports: &[String],
        plan: &mut Plan,
    ) -> Option<()> {
        let tcx = self.tcx;
        let mut pending = vec![root];
        while let Some(binding) = pending.pop() {
            if !plan.buffers.insert(binding) {
                continue;
            }
            let hir::Node::LetStmt(stmt) = tcx.parent_hir_node(binding) else { return None };
            let ty = tcx.typeck(binding.owner).node_type(binding);
            if !is_null_pointer(tcx, peel(stmt.init?))
                || !matches!(ty.kind(), TyKind::RawPtr(c, Mutability::Mut) if *c == tcx.types.i8)
            {
                return None;
            }
            let mut assigned = false;
            for id in path_uses(tcx, Res::Local(binding)) {
                let mut parent = parent_expr(tcx, id)?;
                if matches!(parent.kind, E::Cast(..)) {
                    parent = parent_expr(tcx, parent.hir_id)?;
                }
                match parent.kind {
                    E::Assign(lhs, rhs, _) if lhs.hir_id == id => {
                        assigned = true;
                        let source = peel(rhs);
                        if let Some(f) = spawn::local_callee(tcx, source) {
                            if binding != root || crate::exposed(tcx, f, exports) {
                                return None;
                            }
                            if plan.returns.insert(f) {
                                pending.push(sites.returned_buffer(tcx, f, root)?);
                            }
                            continue;
                        }
                        let E::Call(_, [input]) = source.kind else { return None };
                        let value = match foreign_name(tcx, source)?.as_str() {
                            "malloc" => expr!(
                                "::std::iter::repeat_n(0i8, {}).collect::<Box<[_]>>()",
                                sites.text(input)?
                            ),
                            "strdup" => {
                                let bytes = self.c_char_slice(sites.ast(input)?)?;
                                expr!("Box::<[i8]>::from({bytes})")
                            }
                            _ => return None,
                        };
                        plan.edits.insert(rhs.hir_id, value);
                    }
                    E::Ret(_) if binding != root => {}
                    E::MethodCall(method, _, [], _) if method.ident.as_str() == "is_null" => {
                        plan.drop_allocation_check(tcx, parent.hir_id)?;
                    }
                    E::Call(..) if parent.hir_id == consumer => {}
                    E::Call(_, args) => {
                        let code = match foreign_name(tcx, parent)?.as_str() {
                            "free" if binding == root => expr!("drop({})", tcx.hir_name(binding)),
                            "snprintf" if args.first()?.hir_id == id => {
                                self.format_into_buffer(sites, parent, binding)?
                            }
                            _ => return None,
                        };
                        plan.edits.insert(parent.hir_id, code);
                    }
                    _ => return None,
                }
            }
            if !assigned {
                return None;
            }
        }
        Some(())
    }

    fn format_into_buffer(
        &mut self,
        sites: &Sites<'_>,
        call: &hir::Expr<'_>,
        binding: HirId,
    ) -> Option<Expr> {
        let tcx = self.tcx;
        let [_, len, fmt, args @ ..] = sites.args(call)? else { return None };
        // A local literal can also be used to compute the allocation size.
        let fmt = if let Some((array, _)) = utils::ir::array_of_as_ptr(fmt, &self.ast_to_hir, tcx)
            && let Some(arg) = self.ast_to_hir.get_expr(array.id, tcx)
            && let Some(local) = local_id(arg)
            && let hir::Node::LetStmt(stmt) = tcx.parent_hir_node(local)
            && self.uses.locals.get(&local)?.iter().all(|&id| {
                matches!(
                    parent_expr(tcx, id).map(|e| e.kind),
                    Some(E::MethodCall(m, _, [], _)) if m.ident.as_str() == "as_ptr"
                )
            }) {
            sites.ast(stmt.init?)?
        } else {
            fmt
        };
        let (fmt, values) = self.typed_arguments(fmt, args, None)?;
        let name = tcx.hir_name(binding);
        let dst = format!("::bytemuck::cast_slice_mut::<_,u8>(&mut {name}[..])");
        self.bytemuck = true;
        self.proctor_libc = true;
        Some(Self::write_formatted(
            &dst,
            Some(len),
            &fmt,
            &format!("&[{values}]"),
        ))
    }

    fn command_table(
        &mut self,
        sites: &Sites<'_>,
        global: LocalDefId,
        uses: &[HirId],
        spawns: &spawn::Plan,
        plan: &mut Plan,
    ) -> Option<()> {
        let tcx = self.tcx;
        if !is_null_pointer(tcx, peel(tcx.hir_body_owned_by(global).value)) {
            return None;
        }
        let mut allocated = false;
        let mut borrowed = false;
        for &id in uses {
            let name = sites.text(tcx.hir_expect_expr(id))?;
            let parent = parent_expr(tcx, id)?;
            let reader = spawns.reads_table(id.owner.def_id, global);
            if let Some(&arg) = spawns.table_args.get(&id) {
                borrowed = true;
                plan.edits.insert(arg, expr!("&{name}[..]"));
                continue;
            }
            match parent.kind {
                E::Assign(lhs, rhs, _) if !reader && lhs.hir_id == id => {
                    let call = peel(rhs);
                    let E::Call(_, [count, _]) = call.kind else { return None };
                    if foreign_name(tcx, call)?.as_str() != "calloc" {
                        return None;
                    }
                    allocated = true;
                    plan.edits.insert(
                        rhs.hir_id,
                        expr!("Vec::with_capacity({})", sites.text(count)?),
                    );
                }
                E::MethodCall(method, _, [], _)
                    if !reader && method.ident.as_str() == "is_null" =>
                {
                    plan.drop_allocation_check(tcx, parent.hir_id)?;
                }
                E::MethodCall(method, _, [idx], _)
                    if matches!(method.ident.as_str(), "offset" | "add") =>
                {
                    let index = sites.text(idx)?;
                    let deref = parent_expr(tcx, parent.hir_id)?;
                    if reader && let E::Cast(..) = deref.kind {
                        let call = parent_expr(tcx, deref.hir_id)?;
                        let E::Call(_, [dst, src, _]) = call.kind else { return None };
                        if !spawns.is_shell(dst)
                            || src.hir_id != deref.hir_id
                            || foreign_name(tcx, call)?.as_str() != "memcpy"
                        {
                            return None;
                        }
                        let [to, _, size] = sites.args(call)? else { return None };
                        let (array, elem) = utils::ir::array_of_as_ptr(to, &self.ast_to_hir, tcx)?;
                        let n = self.get_len_from_size(size, elem, id.owner.def_id)?;
                        let dst = pprust::expr_to_string(array);
                        let len = pprust::expr_to_string(&n);
                        plan.edits.insert(call.hir_id, expr!("{{
                            let ___count = {len};
                            ({dst})[..___count].copy_from_slice(&___command[({index}) as usize..][..___count])
                        }}"));
                        continue;
                    }
                    let E::Unary(hir::UnOp::Deref, _) = deref.kind else { return None };
                    let word = format!("___command[({index}) as usize]");
                    if reader {
                        if let Some((view, n)) =
                            tcx.hir_parent_iter(deref.hir_id).find_map(|(_, node)| {
                                let hir::Node::Expr(e) = node else { return None };
                                let (table, n) = spawn::command_view(tcx, e)?;
                                (global == table).then_some((e, n))
                            })
                        {
                            let hir::Node::LetStmt(l) = tcx.parent_hir_node(view.hir_id) else {
                                return None;
                            };
                            plan.words.insert(l.pat.hir_id);
                            plan.edits.insert(view.hir_id, expr!("___command[{n}]"));
                            continue;
                        }
                        if let hir::Node::Block(block) = tcx.parent_hir_node(deref.hir_id) {
                            let tail = parent_expr(tcx, block.hir_id)?;
                            let branch = parent_expr(tcx, tail.hir_id)?;
                            let E::If(cond, yes, Some(no)) = branch.kind else { return None };
                            let E::Block(body, _) = yes.kind else { return None };
                            let assign = parent_expr(tcx, branch.hir_id)?;
                            let E::Assign(dst, _, _) = assign.kind else { return None };
                            if !block.stmts.is_empty()
                                || !body.stmts.is_empty()
                                || tail.hir_id != no.hir_id
                                || !spawns.is_shell(dst)
                            {
                                return None;
                            }
                            let test = sites.text(utils::hir::unwrap_drop_temps(cond))?;
                            let bytes = self.c_char_slice(sites.ast(body.expr?)?)?;
                            let dst = sites.text(dst)?;
                            plan.edits.insert(
                                assign.hir_id,
                                expr!("{dst} = if {test} {{ {bytes} }} else {{ {word} }}"),
                            );
                            continue;
                        }
                    }
                    let usage = parent_expr(tcx, deref.hir_id)?;
                    if !reader
                        && let E::Assign(dst, rhs, _) = usage.kind
                        && dst.hir_id == deref.hir_id
                    {
                        let bytes = self.c_byte_slice(sites.ast(rhs)?)?;
                        // Arguments form a contiguous prefix. A write to an existing
                        // slot can override a default argument. nix adds the sentinel.
                        let code = expr!("{{
                            let ___index = ({index}) as usize;
                            let ___arg = ::std::ffi::CStr::from_bytes_until_nul({bytes}).unwrap().to_owned();
                            if ___index == Vec::len(&{name}) {{
                                Vec::push(&mut {name}, ___arg);
                            }} else {{
                                {name}[___index] = ___arg;
                            }}
                        }}");
                        plan.edits.insert(usage.hir_id, code);
                    } else if reader
                        && matches!(usage.kind, E::MethodCall(m, _, [], _) if m.ident.as_str() == "is_null")
                    {
                        plan.edits.insert(usage.hir_id, expr!("{word}.is_empty()"));
                    } else if reader
                        && let E::Assign(dst, _, _) = usage.kind
                        && spawns.is_shell(dst)
                    {
                        plan.edits
                            .insert(usage.hir_id, expr!("{} = {word}", sites.text(dst)?));
                    } else if let E::Call(_, [_, path, _, _, argv, _]) = usage.kind
                        && path.hir_id == deref.hir_id
                        && spawn::table_id(argv) == Some(global)
                        && matches!(
                            foreign_name(tcx, usage)?.as_str(),
                            "posix_spawn" | "posix_spawnp"
                        )
                    {
                        let value = if reader {
                            expr!(
                                "::std::ffi::CStr::from_bytes_until_nul(::bytemuck::cast_slice({word})).unwrap()"
                            )
                        } else {
                            expr!("::std::ffi::CString::as_c_str(&{name}[({index}) as usize])")
                        };
                        plan.edits.insert(deref.hir_id, value);
                    } else if matches!(foreign_name(tcx, usage)?.as_str(), "err" | "errx")
                        && let [_, fmt, _] = sites.args(usage)?
                        && self.constant_c_string(fmt)? == b"%s"
                    {
                        self.bytemuck = true;
                        plan.views.insert(
                            deref.hir_id,
                            format!(
                                "::bytemuck::cast_slice::<_,i8>(
                            ::std::ffi::CString::as_bytes_with_nul(&{name}[({index}) as usize]))"
                            ),
                        );
                    } else {
                        return None;
                    }
                }
                _ => return None,
            }
        }
        (allocated && borrowed).then_some(())
    }
}
