//! Translate one environment-based initialization and its character consumers
//! together. An unsupported consumer must continue to see native locale state.
use rustc_hir::{ExprKind as E, def_id::DefId};
use utils::hir::{eval_to_int, foreign_c_symbol};

use super::*;

mod multibyte;
mod numeric;
#[cfg(test)]
mod tests;

// glibc LC_* categories and nl_langinfo item.
const CTYPE: i32 = 0;
const MESSAGES: i32 = 5;
const ALL: i32 = 6;
const CODESET: i32 = 14;

#[derive(Default)]
struct Sites<'ast> {
    nodes: FxHashMap<HirId, &'ast Expr>,
    paths: FxHashMap<DefId, Vec<HirId>>,
}

struct Collect<'a, 'ast, 'tcx>(&'a TransformVisitor<'tcx>, Sites<'ast>);

impl<'ast> Visitor<'ast> for Collect<'_, 'ast, '_> {
    fn visit_expr(&mut self, e: &'ast Expr) {
        if let Some(h) = self.0.ast_to_hir.get_expr(e.id, self.0.tcx) {
            self.1.nodes.insert(h.hir_id, e);
            if let E::Path(hir::QPath::Resolved(_, path)) = h.kind
                && let Res::Def(DefKind::Fn, id) = path.res
            {
                self.1.paths.entry(id).or_default().push(h.hir_id);
            }
        }
        visit::walk_expr(self, e);
    }
}

impl Sites<'_> {
    fn args(&self, e: &hir::Expr<'_>) -> Option<&[P<Expr>]> {
        let ExprKind::Call(_, args) = &unwrap_paren(self.nodes.get(&e.hir_id)?).kind else {
            return None;
        };
        Some(args)
    }

    fn calls<'tcx>(&self, tcx: TyCtxt<'tcx>, id: DefId) -> Option<Vec<&'tcx hir::Expr<'tcx>>> {
        self.paths
            .get(&id)?
            .iter()
            .map(|&path| {
                let call = parent_expr(tcx, path)?;
                (matches!(call.kind, E::Call(f, _) if f.hir_id == path)
                    && self.nodes.contains_key(&call.hir_id))
                .then_some(call)
            })
            .collect()
    }

    // A category is often forwarded through several layers of private helpers.
    // Specialize only if every call supplies the same constant.
    fn category(
        &self,
        v: &TransformVisitor<'_>,
        arg: &hir::Expr<'_>,
        exports: &[String],
        seen: &mut FxHashSet<HirId>,
    ) -> Option<i32> {
        let tcx = v.tcx;
        if let Some(category) = eval_to_int(arg, tcx) {
            return Some(category);
        }
        let id = local_id(arg)?;
        let f = id.owner.def_id;
        if !seen.insert(id)
            || tcx.def_kind(f) != DefKind::Fn
            || crate::exposed(tcx, f, exports)
            || v.uses.locals.get(&id)?.iter().any(|&u| {
                utils::hir::is_lhs(tcx.hir_expect_expr(u), tcx)
                    || matches!(parent_expr(tcx, u).map(|e| &e.kind), Some(E::AddrOf(..)))
            })
        {
            return None;
        }
        let position = tcx
            .hir_body_owned_by(f)
            .params
            .iter()
            .position(|p| p.pat.hir_id == id)?;
        let mut value = None;
        for call in self.calls(tcx, f.to_def_id())? {
            let E::Call(_, args) = call.kind else { return None };
            let category = self.category(v, args.get(position)?, exports, seen)?;
            if value.replace(category).is_some_and(|prev| prev != category) {
                return None;
            }
        }
        seen.remove(&id);
        value
    }
}

fn character_api(name: &str) -> bool {
    matches!(
        name,
        "setlocale"
            | "nl_langinfo"
            | "__ctype_get_mb_cur_max"
            | "mbrtoc32"
            | "mbsinit"
            | "iswprint"
            | "iswblank"
    )
}

#[derive(Default)]
struct Plan {
    setup: Option<(HirId, i32)>,
    names: Vec<(HirId, i32)>,
    codesets: Vec<HirId>,
    characters: Vec<(HirId, String)>,
    multibyte: bool,
    regex: FxHashSet<LocalDefId>,
}

impl Plan {
    fn collect(
        v: &TransformVisitor<'_>,
        sites: &Sites<'_>,
        exports: &[String],
        numeric: bool,
    ) -> Option<Self> {
        let tcx = v.tcx;
        let mut plan = Self::default();
        let mut native = false;
        for &def in sites.paths.keys() {
            let Some(symbol) = foreign_c_symbol(tcx, def) else { continue };
            let name = symbol.as_str();
            match name {
                _ if character_api(name) => {}
                "regcomp" | "regexec" => {
                    for call in sites.calls(tcx, def)? {
                        if !v.replacements.contains_key(&call.hir_id) {
                            native = true;
                        } else if name == "regcomp" {
                            plan.regex.insert(call.hir_id.owner.def_id);
                        }
                    }
                    continue;
                }
                "uselocale" => return None,
                // Byte ctype and integer parsing retain Crat's ASCII behavior.
                "strtod" | "strtod_l" if numeric => continue,
                "strtod" | "strtod_l" | "strtof" | "strtold" | "atof" | "localeconv"
                | "strcoll" | "strxfrm" | "gettext" | "dgettext" | "dcgettext" | "ngettext"
                | "dngettext" | "dcngettext" | "strftime" | "strptime" | "rpmatch" | "btowc"
                | "wctob" | "mblen" => {
                    native = true;
                    continue;
                }
                _ if ["mbr", "mbs", "mbto", "wcr", "wcs", "wct", "isw", "tow"]
                    .iter()
                    .any(|prefix| name.starts_with(prefix)) =>
                {
                    native = true;
                    continue;
                }
                _ => continue,
            }
            for call in sites.calls(tcx, def)? {
                let id = call.hir_id;
                let E::Call(_, args) = call.kind else { return None };
                let output = tcx.typeck(id.owner).expr_ty(call);
                if matches!(name, "setlocale" | "nl_langinfo")
                    && !matches!(output.kind(), TyKind::RawPtr(c, _) if *c == tcx.types.i8)
                {
                    return None;
                }
                match (name, args) {
                    ("setlocale", [category, _]) => {
                        let [_, value] = sites.args(call)? else { return None };
                        if v.ast_to_hir.is_null(value, tcx) {
                            let category =
                                sites.category(v, category, exports, &mut FxHashSet::default())?;
                            if !matches!(category, CTYPE | MESSAGES) {
                                return None;
                            }
                            plan.names.push((id, category));
                        } else {
                            let category = eval_to_int(category, tcx)?;
                            if !matches!(category, ALL | CTYPE | MESSAGES)
                                || !discards_call_result(tcx, id)
                                || !v.constant_c_string(value)?.is_empty()
                                || plan.setup.replace((id, category)).is_some()
                                || v.replacements.contains_key(&id)
                            {
                                return None;
                            }
                        }
                    }
                    ("nl_langinfo", [item]) if eval_to_int(item, tcx) == Some(CODESET) => {
                        plan.codesets.push(id);
                    }
                    ("__ctype_get_mb_cur_max", []) if output == tcx.types.usize => {
                        plan.characters.push((id, "mb_cur_max()".into()))
                    }
                    ("iswprint" | "iswblank", [wc]) if output == tcx.types.i32 => {
                        // A nested decoder may need different arguments once
                        // its state is borrowed. Do not bake in the old call.
                        let arg = sites.nodes.get(&wc.hir_id)?;
                        if utils::ast::has_side_effects(arg) {
                            return None;
                        }
                        let value = pprust::expr_to_string(arg);
                        plan.characters
                            .push((id, format!("{name}(({value}) as u32)")));
                    }
                    ("mbrtoc32" | "mbsinit", _) => plan.multibyte = true,
                    _ => return None,
                }
            }
        }
        (plan.setup.is_none() || !native).then_some(plan)
    }
}

// A query can run before initialization. Capture the environment at the
// original setlocale call, including distinct CTYPE and MESSAGES selections.
pub(super) fn rewrite(v: &mut TransformVisitor<'_>, krate: &mut Crate, exports: &[String]) {
    if !v.tcx.hir_crate_items(()).foreign_items().any(|item| {
        let def = item.owner_id.to_def_id();
        v.tcx.def_kind(def) == DefKind::Fn
            && foreign_c_symbol(v.tcx, def).is_some_and(|s| {
                character_api(s.as_str()) || matches!(s.as_str(), "newlocale" | "strtod_l")
            })
    }) {
        return;
    }
    let mut collect = Collect(v, Sites::default());
    collect.visit_crate(krate);
    let sites = collect.1;
    let numeric = numeric::rewrite(v, &sites);
    let Some(plan) = Plan::collect(v, &sites, exports, numeric) else { return };
    let active = |category| plan.setup.is_some_and(|(_, c)| c == ALL || c == category);
    let mut items = vec![];
    let mut setup = String::new();
    let mut views = Views::default();
    let characters = plan.multibyte || !plan.characters.is_empty() || !plan.codesets.is_empty();
    let mode = if characters && active(CTYPE) {
        items.push(P(utils::item!(
            "static __CRAT_CTYPE: ::std::sync::OnceLock<::proctor_libc::CharacterMode> = ::std::sync::OnceLock::new();"
        )));
        setup.push_str("crate::__CRAT_CTYPE.get_or_init(::proctor_libc::CharacterMode::from_env);");
        "crate::__CRAT_CTYPE.get().copied().unwrap_or_default()"
    } else {
        "::proctor_libc::CharacterMode::C"
    };

    for (category, name) in [(CTYPE, "LC_CTYPE"), (MESSAGES, "LC_MESSAGES")] {
        if !plan.names.iter().any(|&(_, c)| c == category) {
            continue;
        }
        let value = if active(category) {
            items.push(P(utils::item!(
                "static __CRAT_{name}: ::std::sync::OnceLock<Vec<i8>> = ::std::sync::OnceLock::new();"
            )));
            setup.push_str(&format!(
                "crate::__CRAT_{name}.get_or_init(|| ::proctor_libc::locale_name({name:?}));"
            ));
            format!("crate::__CRAT_{name}.get().map_or(&[b'C' as i8, 0][..], Vec::as_slice)")
        } else {
            "&[b'C' as i8, 0][..]".to_string()
        };
        for &(id, c) in &plan.names {
            if c == category {
                views.query(v, &sites, exports, id, &value);
            }
        }
    }
    for id in plan.codesets {
        views.query(v, &sites, exports, id, &format!("{mode}.codeset()"));
    }
    if plan.multibyte && !multibyte::rewrite(v, &mut items, mode, exports, &sites) {
        return;
    }
    for (id, method) in plan.characters {
        v.replacements.insert(id, expr!("{mode}.{method}"));
    }
    if let Some((id, category)) = plan.setup
        && (!setup.is_empty() || category == CTYPE && plan.regex.contains(&id.owner.def_id))
    {
        v.replacements.insert(id, expr!("{{ {setup} }}"));
    }
    v.proctor_libc |= characters || !setup.is_empty();
    if !views.returns.is_empty() {
        Returns(&v.ast_to_hir, views.returns).visit_crate(krate);
    }
    v.binding_types.extend(views.types);
    v.replacements.extend(views.edits);
    v.option_views.extend(views.bytes);
    krate.items.extend(items);
}

struct Returns<'a>(&'a utils::ir::AstToHir, FxHashSet<LocalDefId>);

impl MutVisitor for Returns<'_> {
    fn visit_item(&mut self, item: &mut Item) {
        if let ItemKind::Fn(f) = &mut item.kind
            && let Some(id) = self.0.global_map.get(&item.id)
            && self.1.contains(id)
        {
            f.sig.decl.output = FnRetTy::Ty(P(utils::ty!("&'static [i8]")));
        }
        mut_visit::walk_item(self, item);
    }
}

#[derive(Default)]
struct Views {
    types: FxHashMap<HirId, Ty>,
    edits: FxHashMap<HirId, Expr>,
    bytes: FxHashMap<HirId, String>,
    returns: FxHashSet<LocalDefId>,
}

// The pointer pass may already have built a null-checked slice with a
// placeholder length. Use the real NUL-terminated bytes at that boundary.
fn checked_block(tcx: TyCtxt<'_>, id: HirId) -> Option<HirId> {
    let hir::Node::LetStmt(local) = tcx.parent_hir_node(id) else { return None };
    let hir::Node::Stmt(stmt) = tcx.parent_hir_node(local.hir_id) else { return None };
    let hir::Node::Block(block) = tcx.parent_hir_node(stmt.hir_id) else { return None };
    let (read, 2_000_000) = spawn::null_checked_slice(tcx, block.expr?)? else { return None };
    (block.stmts.len() == 1 && read == local.pat.hir_id).then(|| tcx.parent_hir_id(block.hir_id))
}

fn binding(tcx: TyCtxt<'_>, id: HirId) -> Option<HirId> {
    match tcx.parent_hir_node(id) {
        hir::Node::LetStmt(local) => Some(local.pat.hir_id),
        hir::Node::Expr(hir::Expr {
            kind: E::Assign(lhs, _, _),
            ..
        }) => local_id(lhs),
        _ => None,
    }
}

fn static_bytes(tcx: TyCtxt<'_>, e: &hir::Expr<'_>) -> bool {
    match e.kind {
        E::AddrOf(_, _, a) => matches!(a.kind, E::Array([])),
        E::Call(f, [arg]) => {
            let TyKind::FnDef(def, _) = tcx.typeck(f.hir_id.owner).expr_ty(f).kind() else {
                return false;
            };
            tcx.crate_name(def.krate).as_str() == "bytemuck"
                && tcx.item_name(*def).as_str() == "cast_slice"
                && matches!(arg.kind, E::Lit(lit) if matches!(lit.node, LitKind::ByteStr(..)))
        }
        _ => false,
    }
}

// A private query helper may substitute static fallback strings. Its return
// type can be changed when all its callers and all writes are accounted for.
fn returned_view(
    v: &TransformVisitor<'_>,
    sites: &Sites<'_>,
    source: HirId,
    exports: &[String],
) -> Option<(HirId, HirId, Vec<HirId>)> {
    let tcx = v.tcx;
    let f = source.owner.def_id;
    if tcx.def_kind(f) != DefKind::Fn || crate::exposed(tcx, f, exports) {
        return None;
    }
    let local = binding(tcx, source)?;
    let hir::Node::LetStmt(decl) = tcx.parent_hir_node(local) else { return None };
    if !matches!(decl.pat.kind, hir::PatKind::Binding(_, _, _, None)) {
        return None;
    }
    let (_, ret) = utils::hir::return_parts(tcx.hir_body_owned_by(f))?;
    if sites.nodes.iter().any(|(id, e)| {
        id.owner.def_id == f && matches!(e.kind, ExprKind::Ret(..))
            && !matches!(tcx.hir_expect_expr(*id).kind, E::Ret(Some(value)) if value.hir_id == ret.hir_id)
    }) {
        return None;
    }
    if let E::MethodCall(method, receiver, [], _) = ret.kind
        && method.ident.as_str() == "as_ptr"
        && local_id(receiver) == Some(local)
    {
        if decl
            .init
            .is_some_and(|init| init.hir_id != source && !static_bytes(tcx, init))
        {
            return None;
        }
        for &id in v.uses.locals.get(&local)? {
            let e = parent_expr(tcx, id)?;
            if let E::Assign(lhs, rhs, _) = e.kind
                && lhs.hir_id == id
                && rhs.hir_id != source
                && !static_bytes(tcx, rhs)
            {
                return None;
            }
            if matches!(e.kind, E::AddrOf(_, Mutability::Mut, _)) {
                return None;
            }
        }
    } else if local_id(ret) != Some(local)
        || decl.init?.hir_id != source
        || v.uses.locals.get(&local)?.as_slice() != [ret.hir_id]
    {
        return None;
    }
    let calls = sites
        .calls(tcx, f.to_def_id())?
        .into_iter()
        .map(|e| e.hir_id)
        .collect();
    Some((local, ret.hir_id, calls))
}

impl Views {
    fn query(
        &mut self,
        v: &TransformVisitor<'_>,
        sites: &Sites<'_>,
        exports: &[String],
        id: HirId,
        value: &str,
    ) {
        let source = checked_block(v.tcx, id).unwrap_or(id);
        if let Some((local, ret, calls)) = returned_view(v, sites, source, exports) {
            self.returns.insert(id.owner.def_id);
            self.edits.insert(source, expr!("{value}"));
            self.types.insert(local, utils::ty!("&'static [i8]"));
            self.edits.insert(ret, expr!("{}", v.tcx.hir_name(local)));
            for call in calls {
                self.result(v, call, pprust::expr_to_string(sites.nodes[&call]));
            }
        } else {
            self.result(v, id, value.to_owned());
        }
    }

    fn result(&mut self, v: &TransformVisitor<'_>, id: HirId, value: String) {
        let tcx = v.tcx;
        if let Some(block) = checked_block(tcx, id) {
            self.edits.insert(block, expr!("{value}"));
            return;
        }
        if let Some(local) = binding(tcx, id)
            && tcx.typeck(local.owner).node_type(local).is_raw_ptr()
            && let Some(uses) = v.uses.locals.get(&local)
            && let Some(values) = utils::hir::local_values(tcx, local, uses)
            && values.iter().all(|part| {
                part.source.hir_id == id
                    || part.reads.is_empty() && utils::hir::is_null_pointer(tcx, part.source)
            })
            && !uses
                .iter()
                .any(|&path| matches!(parent_expr(tcx, path).map(|e| &e.kind), Some(E::AddrOf(..))))
        {
            self.types.insert(local, utils::ty!("&'static [i8]"));
            self.edits.insert(id, expr!("{value}"));
            for part in values {
                if part.source.hir_id != id {
                    self.edits.insert(part.source.hir_id, expr!("&[]"));
                }
                for path in part.reads {
                    self.read(tcx, path, local);
                }
            }
        } else {
            self.pointer(tcx, id, value);
        }
    }

    fn pointer(&mut self, tcx: TyCtxt<'_>, id: HirId, value: String) {
        let ptr = if tcx.typeck(id.owner).node_type(id).is_mutable_ptr() {
            "as_ptr().cast_mut()"
        } else {
            "as_ptr()"
        };
        self.edits.insert(id, expr!("({value}).{ptr}"));
        self.bytes.insert(id, value);
    }

    fn read(&mut self, tcx: TyCtxt<'_>, path: HirId, local: HirId) {
        let name = tcx.hir_name(local);
        if let Some(parent) = parent_expr(tcx, path) {
            if utils::hir::tests_null(parent, local) {
                self.edits.insert(parent.hir_id, expr!("{name}.is_empty()"));
                return;
            }
            if let Some((source, 2_000_000, false)) = spawn::slice_view(tcx, parent)
                && source.hir_id == path
            {
                self.edits.insert(parent.hir_id, expr!("{name}"));
                return;
            }
        }
        self.pointer(tcx, path, name.to_string());
    }
}
