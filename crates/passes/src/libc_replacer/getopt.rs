//! Recover GNU option scans rooted in C2Rust's executable argument vector.
//! Each scan borrows argument bytes independently of the order of its slots.

use rustc_hir::ExprKind as E;
use rustc_span::Symbol;
use utils::ir::{AstToHir, path_uses};

use super::*;

mod arguments;
mod stored;

#[derive(Default)]
struct Sites<'a> {
    spawns: Option<&'a spawn::Plan>,
    scans: Vec<HirId>,
    globals: FxHashMap<LocalDefId, Vec<(HirId, Symbol)>>,
    state_paths: FxHashMap<NodeId, Symbol>,
    calls: FxHashMap<LocalDefId, Vec<LocalDefId>>,
    nodes: FxHashMap<HirId, &'a Expr>,
}

struct Collect<'a, 'tcx> {
    tcx: TyCtxt<'tcx>,
    map: &'a AstToHir,
    sites: Sites<'a>,
}

impl<'a> Visitor<'a> for Collect<'a, '_> {
    fn visit_expr(&mut self, e: &'a Expr) {
        if let Some(h) = self.map.get_expr(e.id, self.tcx) {
            let id = h.hir_id;
            let owner = id.owner.def_id;
            self.sites.nodes.insert(id, e);
            if let E::Path(hir::QPath::Resolved(_, p)) = h.kind
                && let Res::Def(DefKind::Static { .. }, def) = p.res
                && self.tcx.is_foreign_item(def)
                && let name = self.tcx.item_name(def)
                && matches!(name.as_str(), "optarg" | "optind" | "opterr" | "optopt")
            {
                self.sites
                    .globals
                    .entry(owner)
                    .or_default()
                    .push((id, name));
                self.sites.state_paths.insert(e.id, name);
            }
            if let E::Call(callee, _) = h.kind
                && let E::Path(hir::QPath::Resolved(_, p)) = callee.kind
                && let Res::Def(DefKind::Fn, def) = p.res
            {
                if self.tcx.is_foreign_item(def)
                    && matches!(self.tcx.item_name(def).as_str(), "getopt" | "getopt_long")
                {
                    self.sites.scans.push(id);
                } else if let Some(f) = def.as_local() {
                    self.sites.calls.entry(owner).or_default().push(f);
                }
            }
        }
        visit::walk_expr(self, e);
    }
}

#[derive(Clone, Default)]
struct Plan {
    // Functions that declare, mutably borrow or only read the same parser.
    functions: FxHashMap<LocalDefId, Function>,
    args: FxHashMap<HirId, Vec<Expr>>,
    edits: FxHashMap<HirId, Expr>,
    skip: FxHashSet<HirId>,
    copies: FxHashMap<HirId, Stmt>,
    views: FxHashMap<HirId, String>,
    locals: FxHashMap<HirId, (Ty, Expr)>,
    stored: stored::Strings,
}

#[derive(Clone, Default)]
struct Function {
    argv: Option<(usize, String)>,
    prefix: Vec<Stmt>,
    params: Vec<Param>,
    lifetime: bool,
    returns_slots: bool,
    wrapper: bool,
    project: Option<(HirId, Vec<Stmt>)>,
}

fn peel<'a>(mut e: &'a hir::Expr<'a>) -> &'a hir::Expr<'a> {
    while let E::Cast(inner, _) | E::DropTemps(inner) = e.kind {
        e = inner;
    }
    e
}

fn path(e: &hir::Expr<'_>) -> Option<Res> {
    let E::Path(hir::QPath::Resolved(_, p)) = peel(e).kind else { return None };
    Some(p.res)
}

fn binding(p: &hir::Param<'_>) -> Option<HirId> {
    let hir::PatKind::Binding(_, id, _, None) = p.pat.kind else { return None };
    Some(id)
}

fn string_literal(expr: &Expr) -> Option<String> {
    let lit = utils::ast::unwrap_cast_and_paren(expr);
    matches!(&lit.kind, ExprKind::Lit(t) if t.kind == token::LitKind::ByteStr)
        .then(|| pprust::expr_to_string(lit))
}

impl Sites<'_> {
    fn text(&self, e: &hir::Expr<'_>) -> Option<String> {
        self.nodes.get(&e.hir_id).map(|e| pprust::expr_to_string(e))
    }

    // A rewritten indexed expression may contain another parser access,
    // in particular the next operand is commonly selected by optind.
    fn view_text(&self, e: &hir::Expr<'_>) -> Option<String> {
        struct State<'a> {
            paths: &'a FxHashMap<NodeId, Symbol>,
            supported: bool,
        }
        impl MutVisitor for State<'_> {
            fn visit_expr(&mut self, e: &mut Expr) {
                if let Some(name) = self.paths.get(&e.id) {
                    if name.as_str() == "optarg" {
                        // A nested pointer operation needs its own borrow plan.
                        self.supported = false;
                    } else {
                        *e = expr!("___options.{name}");
                    }
                } else {
                    mut_visit::walk_expr(self, e);
                }
            }
        }
        let mut e = (*self.nodes.get(&e.hir_id)?).clone();
        let mut state = State {
            paths: &self.state_paths,
            supported: true,
        };
        state.visit_expr(&mut e);
        state.supported.then(|| pprust::expr_to_string(&e))
    }

    fn entry(&self, tcx: TyCtxt<'_>, scan: HirId, exports: &[String]) -> Option<Plan> {
        let mut plan = Plan::default();
        let owner = scan.owner.def_id;
        let call = tcx.hir_expect_expr(scan);
        let E::Call(_, [argc, argv, short, rest @ ..]) = call.kind else { return None };
        let name = foreign_name(tcx, call)?;
        let short = string_literal(self.nodes.get(&short.hir_id)?)?;
        local_id(argc)?;
        let argc = self.text(argc)?;
        let (entry, to_scanner, wrapper_call) = {
            let caller = only_caller(tcx, owner)?;
            let parent = caller.owner.def_id;
            if tcx.item_name(parent.to_def_id()).as_str() == "main" {
                (owner, None, caller)
            } else {
                (parent, Some(caller), only_caller(tcx, parent)?)
            }
        };
        let wrapper = wrapper_call.owner.def_id;
        if tcx.item_name(wrapper.to_def_id()).as_str() != "main"
            || crate::exposed(tcx, entry, exports)
            || crate::exposed(tcx, owner, exports)
        {
            return None;
        }
        self.wrapper(tcx, wrapper_call, &mut plan)?;
        let mut reachable = FxHashSet::default();
        let mut pending = vec![entry];
        while let Some(f) = pending.pop() {
            if reachable.insert(f)
                && let Some(children) = self.calls.get(&f)
            {
                pending.extend(children.iter().copied());
            }
        }
        if self
            .scans
            .iter()
            .any(|&id| id != scan && reachable.contains(&id.owner.def_id))
        {
            return None;
        }
        plan.function(entry).prefix.push(utils::stmt!(
            "let mut ___options = ::proctor_libc::Getopt::new();"
        ));
        if let Some(to_scanner) = to_scanner {
            let fun = plan.function(owner);
            fun.lifetime = true;
            fun.params.push(utils::param!(
                "___options: &mut ::proctor_libc::Getopt<'___args>"
            ));
            plan.args
                .entry(to_scanner)
                .or_default()
                .push(expr!("&mut ___options"));
        }
        for (&f, uses) in &self.globals {
            if !reachable.contains(&f) {
                continue;
            }
            if f != entry && f != owner {
                plan.read_state(tcx, f, entry, owner, exports, &reachable)?;
            }
            for &(id, name) in uses {
                let write = matches!(parent_expr(tcx, id).map(|e| e.kind),
                    Some(E::Assign(lhs, _, _) | E::AssignOp(_, lhs, _)) if lhs.hir_id == id);
                if write && f != entry && f != owner
                    || matches!(parent_expr(tcx, id).map(|e| e.kind), Some(E::AddrOf(..)))
                {
                    return None;
                }
                if name.as_str() == "optarg" {
                    self.option_value(tcx, &mut plan, id, write)?;
                } else {
                    plan.edits.insert(id, expr!("___options.{name}"));
                }
            }
        }
        let slots = self.arguments(tcx, &mut plan, wrapper_call, to_scanner, argv, exports)?;
        if exports.is_empty() {
            self.stored_strings(tcx, &mut plan, &reachable);
        }
        let mut invoke = format!(
            "___options.{name}(&mut {slots}[..{argc} as usize], ::bytemuck::cast_slice({short})"
        );
        let mut effects = String::new();
        match (name.as_str(), rest) {
            ("getopt", []) => {}
            ("getopt_long", [table, index]) => {
                self.table(tcx, &mut plan, table, &mut effects)?;
                invoke.push_str(", &___long_options");
                if !unix::is_null_pointer(tcx, peel(index)) {
                    let E::AddrOf(_, Mutability::Mut, place) = peel(index).kind else {
                        return None;
                    };
                    local_id(place)?;
                    let out = self.text(place)?;
                    effects += &format!(
                        "if let Some(___index) = ___options.longindex {{ {out} = ___index; }}"
                    );
                }
            }
            _ => return None,
        }
        invoke.push(')');
        plan.edits.insert(
            scan,
            if effects.is_empty() {
                expr!("{invoke}")
            } else {
                expr!("{{ let ___code = {invoke}; {effects} ___code }}")
            },
        );
        Some(plan)
    }

    // Keep the original invocation (including the argc expression and exit),
    // replacing only the canonical Vec<CString::into_raw()> setup.
    fn wrapper(&self, tcx: TyCtxt<'_>, call: HirId, plan: &mut Plan) -> Option<()> {
        let f = call.owner.def_id;
        let body = tcx.hir_body_owned_by(f);
        let E::Block(block, _) = body.value.kind else { return None };
        let [start, fill, end, ..] = block.stmts else { return None };
        let hir::StmtKind::Expr(iteration) = fill.kind else { return None };
        let ExprKind::ForLoop { iter, body, .. } = &self.nodes.get(&peel(iteration).hir_id)?.kind
        else {
            return None;
        };
        let ExprKind::Call(func, args) = &iter.kind else { return None };
        let ExprKind::Path(_, path) = &func.kind else { return None };
        if !args.is_empty()
            || path.segments.last()?.ident.as_str() != "args"
            || body.stmts.len() != 1
        {
            return None;
        }
        let E::Call(_, [_, args, ..]) = tcx.hir_expect_expr(call).kind else { return None };
        let hir::StmtKind::Let(decl) = start.kind else { return None };
        let hir::PatKind::Binding(_, storage, name, None) = decl.pat.kind else { return None };
        let ty = tcx.typeck(f).node_type(storage);
        let TyKind::Adt(adt, _) = ty.kind() else { return None };
        if tcx.item_name(adt.did()).as_str() != "Vec" {
            return None;
        }
        let mut pushed = false;
        let mut terminal = false;
        let mut passed = false;
        for id in path_uses(tcx, Res::Local(storage)) {
            let e = parent_expr(tcx, id)?;
            match e.kind {
                E::MethodCall(m, _, [v], _) if m.ident.as_str() == "push" => {
                    if let E::MethodCall(m, s, [], _) = v.kind
                        && m.ident.as_str() == "into_raw"
                        && let TyKind::Adt(adt, _) = tcx.typeck(f).expr_ty(s).kind()
                        && tcx.item_name(adt.did()).as_str() == "CString"
                        && !terminal
                    {
                        pushed = true;
                    } else if unix::is_null_pointer(tcx, peel(v))
                        && pushed
                        && !terminal
                        && tcx.parent_hir_id(e.hir_id) == end.hir_id
                    {
                        terminal = true;
                    } else {
                        return None;
                    }
                }
                E::MethodCall(m, _, [], _) if m.ident.as_str() == "len" => {}
                E::AddrOf(_, Mutability::Mut, _)
                    if terminal
                        && !passed
                        && (args.hir_id == e.hir_id
                            || tcx.hir_parent_iter(id).any(|(p, _)| p == args.hir_id)) =>
                {
                    passed = true;
                }
                _ => return None,
            }
        }
        if !passed || block.stmts.len() + usize::from(block.expr.is_some()) != 4 {
            return None;
        }
        let fun = plan.function(f);
        fun.wrapper = true;
        fun.prefix.extend([
            utils::stmt!(
                "let ___buffers: Vec<_> = ::std::env::args_os()
                .map(|s| ::std::ffi::CString::new(s.into_encoded_bytes()).unwrap()).collect();"
            ),
            utils::stmt!(
                "let mut {name}: Vec<&[i8]> = ___buffers.iter()
                .map(|s| ::bytemuck::cast_slice(s.as_bytes_with_nul())).collect();"
            ),
            utils::stmt!("{name}.push(&[]);"),
        ]);
        Some(())
    }

    fn table(
        &self,
        tcx: TyCtxt<'_>,
        plan: &mut Plan,
        table: &hir::Expr<'_>,
        effects: &mut String,
    ) -> Option<()> {
        let E::MethodCall(m, array, [], _) = peel(table).kind else { return None };
        if m.ident.as_str() != "as_ptr" {
            return None;
        }
        let res = path(array)?;
        if path_uses(tcx, res).len() != 1 {
            return None;
        }
        let init = match res {
            Res::Local(id) => {
                let hir::Node::LetStmt(decl) = tcx.parent_hir_node(id) else { return None };
                plan.skip.insert(decl.hir_id);
                decl.init?
            }
            Res::Def(DefKind::Static { .. }, def) => tcx.hir_body_owned_by(def.as_local()?).value,
            _ => return None,
        };
        let E::Array(items) = init.kind else { return None };
        let mut options = String::new();
        let mut flags = Vec::new();
        for (index, entry) in items.iter().enumerate() {
            let mut e = entry;
            // C2Rust wraps struct literals in a temporary binding.
            if let E::Block(block, _) = e.kind {
                let [stmt] = block.stmts else { return None };
                let hir::StmtKind::Let(l) = stmt.kind else { return None };
                if local_id(block.expr?) != Some(l.pat.hir_id) {
                    return None;
                }
                e = l.init?;
            }
            let E::Struct(_, fields, _) = e.kind else { return None };
            let field = |key| {
                fields
                    .iter()
                    .find(|f| f.ident.as_str() == key)
                    .map(|f| f.expr)
            };
            let name = field("name")?;
            if index + 1 == items.len() {
                if !unix::is_null_pointer(tcx, peel(name)) {
                    return None;
                }
                continue;
            }
            let name = string_literal(self.nodes.get(&name.hir_id)?)?;
            let policy = match errno::eval_to_int(field("has_arg")?, tcx)? {
                0 => "None",
                1 => "Required",
                2 => "Optional",
                _ => return None,
            };
            let flag = peel(field("flag")?);
            let flag = if unix::is_null_pointer(tcx, flag) {
                "None".to_string()
            } else {
                let E::AddrOf(_, Mutability::Mut, target) = flag.kind else { return None };
                let id = path(target)?;
                let slot = if let Some(slot) = flags.iter().position(|x| *x == id) {
                    slot
                } else {
                    let dest = self.text(target)?;
                    let slot = flags.len();
                    flags.push(id);
                    *effects += &format!(
                        "if let Some(({slot}, ___flag)) = ___options.flag {{ {dest} = ___flag; }}"
                    );
                    slot
                };
                format!("Some({slot})")
            };
            let val = field("val")?;
            if !matches!(peel(val).kind, E::Lit(..)) && errno::eval_to_int(val, tcx).is_none() {
                return None;
            }
            let val = self.text(val)?;
            options += &format!(
                "::proctor_libc::LongOption {{
                name: ::bytemuck::cast_slice({name}),
                has_arg: ::proctor_libc::OptionArgument::{policy},
                flag: {flag}, val: {val} }},"
            );
        }
        plan.function(table.hir_id.owner.def_id)
            .prefix
            .push(utils::stmt!("let ___long_options = [{options}];"));
        Some(())
    }
}

fn only_caller(tcx: TyCtxt<'_>, f: LocalDefId) -> Option<HirId> {
    let [id] = *path_uses(tcx, Res::Def(DefKind::Fn, f.to_def_id())) else { return None };
    let call = parent_expr(tcx, id)?;
    matches!(call.kind, E::Call(callee, _) if callee.hir_id == id).then_some(call.hir_id)
}

impl Plan {
    fn argument_slice(&mut self, id: HirId) -> bool {
        self.locals
            .insert(id, (utils::ty!("&[&[i8]]"), expr!("&[]")))
            .is_none()
    }

    fn function(&mut self, f: LocalDefId) -> &mut Function {
        self.functions.entry(f).or_default()
    }

    fn read_state(
        &mut self,
        tcx: TyCtxt<'_>,
        f: LocalDefId,
        entry: LocalDefId,
        owner: LocalDefId,
        exports: &[String],
        reachable: &FxHashSet<LocalDefId>,
    ) -> Option<()> {
        if f == entry || f == owner || !self.function(f).params.is_empty() {
            return Some(());
        }
        if crate::exposed(tcx, f, exports) || tcx.generics_of(f).count() != 0 {
            return None;
        }
        self.function(f)
            .params
            .push(utils::param!("___options: &::proctor_libc::Getopt<'_>"));
        for id in path_uses(tcx, Res::Def(DefKind::Fn, f.to_def_id())) {
            let call = parent_expr(tcx, id)?;
            if !matches!(call.kind, E::Call(callee, _) if callee.hir_id == id) {
                return None;
            }
            let caller = id.owner.def_id;
            if !reachable.contains(&caller) {
                return None;
            }
            self.read_state(tcx, caller, entry, owner, exports, reachable)?;
            self.args
                .entry(call.hir_id)
                .or_default()
                .push(expr!("&___options"));
        }
        Some(())
    }
}

struct Apply<'a> {
    map: &'a AstToHir,
    plan: Plan,
}

impl MutVisitor for Apply<'_> {
    fn visit_item(&mut self, item: &mut Item) {
        if let Some(id) = self.map.global_map.get(&item.id) {
            self.plan.stored.item(*id, item);
        }
        if let ItemKind::Fn(f) = &mut item.kind
            && let Some(body) = &mut f.body
            && let Some(id) = self.map.global_map.get(&item.id)
            && let Some(mut edits) = self.plan.functions.remove(id)
        {
            if let Some((pos, argv)) = edits.argv {
                f.sig.decl.inputs[pos].ty = P(utils::ty!("{argv}"));
            }
            if edits.lifetime {
                f.generics.params.insert(0, utils::ty_param!("'___args"));
            }
            if edits.returns_slots {
                f.generics.params.insert(0, utils::ty_param!("'___slots"));
                f.sig.decl.output = FnRetTy::Ty(P(utils::ty!("&'___slots [&'___args [i8]]")));
            }
            f.sig.decl.inputs.extend(edits.params);
            if edits.wrapper {
                body.stmts.drain(..3);
            }
            if let Some((after, stmts)) = edits.project {
                let index = body
                    .stmts
                    .iter()
                    .position(|s| self.map.local_map.get(&s.id) == Some(&after))
                    .unwrap();
                body.stmts.splice(index + 1..index + 1, stmts);
            }
            body.stmts.splice(..0, edits.prefix.drain(..));
        }
        mut_visit::walk_item(self, item);
    }

    fn visit_local(&mut self, local: &mut Local) {
        if let Some(id) = self.map.local_map.get(&local.id)
            && let Some((ty, init)) = self.plan.locals.remove(id)
        {
            local.ty = Some(P(ty));
            local.kind = LocalKind::Init(P(init));
        }
        mut_visit::walk_local(self, local);
    }

    fn flat_map_stmt(&mut self, stmt: Stmt) -> smallvec::SmallVec<[Stmt; 1]> {
        if let StmtKind::Semi(e) = &stmt.kind
            && let Some(id) = self.map.local_map.get(&e.id)
            && self.plan.skip.contains(id)
        {
            return smallvec::smallvec![];
        }
        if let StmtKind::Let(local) = &stmt.kind
            && let Some(id) = self.map.local_map.get(&local.id)
        {
            if self.plan.skip.contains(id) {
                return smallvec::smallvec![];
            }
            if let Some(copy) = self.plan.copies.remove(id) {
                let mut stmts = mut_visit::walk_flat_map_stmt(self, stmt);
                stmts.insert(0, copy);
                return stmts;
            }
        }
        mut_visit::walk_flat_map_stmt(self, stmt)
    }

    fn visit_expr(&mut self, expr: &mut Expr) {
        if let Some(id) = self.map.local_map.get(&expr.id) {
            if let Some(mut replacement) = self.plan.edits.remove(id) {
                if self.plan.views.contains_key(id) {
                    replacement.id = expr.id;
                }
                *expr = replacement;
                return;
            }
            if let ExprKind::Call(_, args) = &mut expr.kind
                && let Some(extra) = self.plan.args.remove(id)
            {
                args.extend(extra.into_iter().map(P));
            }
        }
        mut_visit::walk_expr(self, expr);
    }
}

impl TransformVisitor<'_> {
    pub(super) fn recover_getopt(
        &mut self,
        krate: &mut Crate,
        exports: &[String],
        spawns: Option<&spawn::Plan>,
    ) {
        if !self.tcx.hir_crate_items(()).foreign_items().any(|i| {
            matches!(
                self.tcx.item_name(i.owner_id.to_def_id()).as_str(),
                "getopt" | "getopt_long"
            )
        }) {
            return;
        }
        let plans = {
            let mut find = Collect {
                tcx: self.tcx,
                map: &self.ast_to_hir,
                sites: Sites {
                    spawns,
                    ..Sites::default()
                },
            };
            find.visit_crate(krate);
            let sites = find.sites;
            let plans = sites
                .scans
                .iter()
                .filter_map(|&call| sites.entry(self.tcx, call, exports))
                .collect::<Vec<_>>();
            // An untracked user, for instance an indirect callback, would
            // observe a different parser. Independent executable roots can
            // each have their own plan.
            if sites
                .globals
                .keys()
                .any(|f| !plans.iter().any(|p| p.functions.contains_key(f)))
            {
                return;
            }
            plans
        };
        for plan in plans {
            let mut apply = Apply {
                map: &self.ast_to_hir,
                plan,
            };
            apply.visit_crate(krate);
            self.option_views.extend(apply.plan.views);
            self.error_names.extend(apply.plan.stored.error_names);
            self.proctor_libc = true;
            self.bytemuck = true;
        }
    }
}
