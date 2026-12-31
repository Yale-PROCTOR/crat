//! Remove unnecessary `unsafe`.

use rustc_ast::{
    self as ast, DUMMY_NODE_ID,
    mut_visit::{self, MutVisitor as _},
    ptr::P,
};
use rustc_ast_pretty::pprust;
use rustc_hash::{FxHashMap, FxHashSet};
use rustc_hir::{
    self as hir, HirId,
    def::{DefKind, Res},
    def_id::{DefId, LocalModDefId},
    intravisit::{self, VisitorExt},
};
use rustc_index::bit_set::ChunkedBitSet;
use rustc_middle::{hir::nested_filter, thir, ty::TyCtxt};
use rustc_span::{Span, def_id::LocalDefId, symbol::sym};
use serde::Deserialize;
use smallvec::smallvec;
use utils::{path, unsafety};

mod callbacks;
use callbacks::Callbacks;

#[derive(Clone, Debug, Default, Deserialize)]
#[serde(default)]
pub struct Config {
    pub remove_unused: bool,
    pub keep_binding_names: bool,
    pub remove_no_mangle: bool,
    pub remove_extern_c: bool,
    pub replace_pub: bool,

    pub c_exposed_fns: FxHashSet<String>,
}

pub fn resolve_unsafe(config: &Config, tcx: TyCtxt<'_>) -> String {
    resolve_unsafe_with_executable_scope(config, tcx, false)
}

pub fn resolve_unsafe_with_executable_scope(
    config: &Config,
    tcx: TyCtxt<'_>,
    executable: bool,
) -> String {
    let mut krate = utils::ast::expanded_ast(tcx);
    let ast_to_hir = utils::ast::make_ast_to_hir(&mut krate, tcx);
    utils::ast::remove_unnecessary_items_from_ast(&mut krate);

    let mut visitor = HirVisitor {
        tcx,
        mains: vec![],
        fns: vec![],
        uses: vec![],
        used: FxHashMap::default(),
        used_locals: FxHashSet::default(),
        item_mods: FxHashMap::default(),
        extern_c_fn_ptrs: FxHashSet::default(),
        callbacks: Callbacks::default(),
        used_attr_items: vec![],
    };
    tcx.hir_visit_all_item_likes_in_crate(&mut visitor);
    let mut used = visitor.used;

    // trait method calls are not resolved in HIR, so we visit THIR
    for def_id in tcx.hir_body_owners() {
        let trait_imports = tcx.used_trait_imports(def_id);
        used.entry(def_id).or_default().extend(
            visitor
                .uses
                .iter()
                .filter_map(|(import, _)| trait_imports.contains(import).then_some(*import)),
        );
        let (thir, expr_id) = tcx.thir_body(def_id).unwrap();
        let thir = thir.borrow();
        let mut visitor = ThirVisitor {
            thir: &thir,
            callees: vec![],
        };
        use thir::visit::Visitor as _;
        visitor.visit_expr(&thir[expr_id]);
        used.entry(def_id).or_default().extend(visitor.callees);
    }

    let mut entries = visitor.mains;
    for f in visitor.fns {
        let name = tcx.item_name(f.to_def_id());
        let has_exposed_export_name = tcx.get_attrs(f.to_def_id(), sym::export_name).any(|attr| {
            attr.value_str()
                .is_some_and(|s| config.c_exposed_fns.contains(s.as_str()))
        });
        if config.c_exposed_fns.contains(name.as_str()) || has_exposed_export_name {
            entries.push(f);
        }
    }
    entries.extend(visitor.used_attr_items);

    let used_items: FxHashSet<_> = entries
        .iter()
        .flat_map(|def_id| utils::graph::reachable_vertices(&used, *def_id))
        .collect();

    let mut def_ids = vec![];
    for ids in used.values() {
        def_ids.extend(ids.iter().copied());
    }
    for def_id in def_ids {
        used.entry(def_id).or_default();
    }

    let used_inv = utils::graph::inverse(&used);
    let removable_uses: FxHashSet<_> = visitor
        .uses
        .iter()
        .filter_map(|(use_def_id, def_ids)| {
            if def_ids.is_empty() || used_items.contains(use_def_id) {
                return None;
            }
            let hir::ItemKind::Use(_, kind) = tcx.hir_expect_item(*use_def_id).kind else {
                unreachable!()
            };
            if matches!(kind, hir::UseKind::ListStem) {
                return None;
            }
            let glob_targets;
            let def_ids = if matches!(kind, hir::UseKind::Glob) {
                glob_targets = def_ids.iter().try_fold(Vec::new(), |mut targets, scope| {
                    for child in tcx.module_children_local(scope.as_local()?) {
                        targets.push(child.res.opt_def_id()?);
                    }
                    Some(targets)
                })?;
                &glob_targets
            } else {
                def_ids
            };
            let visibility = tcx.visibility(use_def_id.to_def_id());
            let is_reexport = visibility
                != rustc_middle::ty::Visibility::Restricted(
                    visitor.item_mods[use_def_id].to_local_def_id().to_def_id(),
                );
            // Every imported definition must be local and have no reachable
            // user in the import's visibility scope before the leaf is removed.
            def_ids
                .iter()
                .all(|def_id| {
                    def_id.as_local().is_some_and(|def_id| {
                        let used_in_scope = used_inv.get(&def_id).is_some_and(|using_items| {
                            using_items.iter().any(|item| {
                                used_items.contains(item)
                                    && visibility.is_accessible_from(
                                        tcx.parent_module_from_def_id(*item)
                                            .to_local_def_id()
                                            .to_def_id(),
                                        tcx,
                                    )
                            })
                        });
                        let used_variant_reexport =
                            matches!(tcx.def_kind(def_id), DefKind::Ctor(..) | DefKind::Variant)
                                && used_inv.get(&def_id).is_some_and(|using_items| {
                                    using_items.iter().any(|item| used_items.contains(item))
                                });
                        !(used_in_scope
                            || used_variant_reexport
                            || is_reexport && used_items.contains(&def_id))
                    })
                })
                .then_some(*use_def_id)
        })
        .collect();

    visitor.callbacks.resolve_inputs(
        tcx,
        executable && config.c_exposed_fns.is_empty(),
        config.remove_unused.then_some(&used_items),
    );
    let unsafe_fns = find_unsafe_fns(tcx, &visitor.callbacks);
    let safe_callbacks = visitor.callbacks.safe_signatures(&unsafe_fns);

    let mut visitor = AstVisitor {
        tcx,
        ast_to_hir,
        unsafe_fns,
        safe_callbacks,
        used_items,
        used_locals: visitor.used_locals,
        removable_uses,
        extern_c_fn_ptrs: visitor.extern_c_fn_ptrs,
        config,
    };
    visitor.visit_crate(&mut krate);

    pprust::crate_to_string_for_macros(&krate)
}

struct AstVisitor<'tcx, 'a> {
    tcx: TyCtxt<'tcx>,
    ast_to_hir: utils::ir::AstToHir,
    unsafe_fns: FxHashSet<LocalDefId>,
    safe_callbacks: FxHashSet<callbacks::Signature>,
    used_items: FxHashSet<LocalDefId>,
    used_locals: FxHashSet<HirId>,
    removable_uses: FxHashSet<LocalDefId>,
    extern_c_fn_ptrs: FxHashSet<LocalDefId>,
    config: &'a Config,
}

impl AstVisitor<'_, '_> {
    fn retain_use_tree(&self, tree: &mut ast::UseTree, id: ast::NodeId) -> bool {
        if let ast::UseTreeKind::Nested { items, .. } = &mut tree.kind {
            items.retain_mut(|(tree, id)| self.retain_use_tree(tree, *id));
            !items.is_empty()
        } else {
            self.ast_to_hir
                .global_map
                .get(&id)
                .is_none_or(|def_id| !self.removable_uses.contains(def_id))
        }
    }
}

impl mut_visit::MutVisitor for AstVisitor<'_, '_> {
    fn visit_ty(&mut self, ty: &mut ast::Ty) {
        if let ast::TyKind::BareFn(bare) = &mut ty.kind
            && !self.safe_callbacks.is_empty()
            && let Some(hir_ty) = self.ast_to_hir.get_ty(ty.id, self.tcx)
            && let Some(sig) = callbacks::signature(self.tcx, hir_ty)
            && self.safe_callbacks.contains(&sig)
        {
            bare.safety = ast::Safety::Default;
        }
        mut_visit::walk_ty(self, ty);
    }

    fn flat_map_foreign_item(
        &mut self,
        item: P<ast::ForeignItem>,
    ) -> smallvec::SmallVec<[P<ast::ForeignItem>; 1]> {
        if self.config.remove_unused
            && let Some(def_id) = self.ast_to_hir.global_map.get(&item.id)
            && !self.used_items.contains(def_id)
        {
            return smallvec![];
        }
        mut_visit::walk_flat_map_foreign_item(self, item)
    }

    fn flat_map_assoc_item(
        &mut self,
        item: P<ast::AssocItem>,
        ctxt: ast::visit::AssocCtxt,
    ) -> smallvec::SmallVec<[P<ast::AssocItem>; 1]> {
        if self.config.remove_unused
            && let Some(def_id) = self.ast_to_hir.global_map.get(&item.id)
            && !self.used_items.contains(def_id)
        {
            return smallvec![];
        }
        mut_visit::walk_flat_map_assoc_item(self, item, ctxt)
    }

    fn flat_map_item(&mut self, mut item: P<ast::Item>) -> smallvec::SmallVec<[P<ast::Item>; 1]> {
        if self.config.remove_unused {
            let id = item.id;
            if let ast::ItemKind::Use(tree) = &mut item.kind
                && !self.retain_use_tree(tree, id)
            {
                return smallvec![];
            }
        }
        if self.config.remove_unused
            && let Some(def_id) = self.ast_to_hir.global_map.get(&item.id)
        {
            match &item.kind {
                ast::ItemKind::ExternCrate(..)
                | ast::ItemKind::Mod(..)
                | ast::ItemKind::ForeignMod(..)
                | ast::ItemKind::GlobalAsm(..)
                | ast::ItemKind::MacroDef(..)
                | ast::ItemKind::Delegation(..)
                | ast::ItemKind::DelegationMac(..) => {}
                ast::ItemKind::Use(tree) => {
                    if matches!(tree.kind, ast::UseTreeKind::Simple(None))
                        && tree.prefix.segments.last().unwrap().ident.name == sym::libc
                    {
                        return smallvec![];
                    }
                }
                _ => {
                    if !self.used_items.contains(def_id) {
                        return smallvec![];
                    }
                }
            }
        }
        let mut items = mut_visit::walk_flat_map_item(self, item);
        items.retain(|item| match &item.kind {
            ast::ItemKind::Mod(_, _, ast::ModKind::Loaded(items, _, _, _)) => !items.is_empty(),
            ast::ItemKind::ForeignMod(md) => !md.items.is_empty(),
            _ => true,
        });
        items
    }

    fn visit_item(&mut self, item: &mut ast::Item) {
        mut_visit::walk_item(self, item);

        let is_exposed_fn = if let ast::ItemKind::Fn(box ast::Fn {
            ident, sig, body, ..
        }) = &mut item.kind
        {
            let has_exposed_export_name = item.attrs.iter().any(|attr| {
                attr.has_name(sym::export_name)
                    && attr
                        .value_str()
                        .is_some_and(|s| self.config.c_exposed_fns.contains(s.as_str()))
            });
            let is_exposed_fn =
                self.config.c_exposed_fns.contains(ident.name.as_str()) || has_exposed_export_name;

            if self.config.replace_pub
                && item.vis.kind.is_pub()
                && !is_exposed_fn
                && ident.name != sym::main
            {
                item.vis.kind = ast::VisibilityKind::Restricted {
                    path: ast::ptr::P::new(path!("crate")),
                    id: DUMMY_NODE_ID,
                    shorthand: true,
                };
            }

            if self.config.remove_extern_c
                && !is_exposed_fn
                && !sig.decl.c_variadic()
                && !self
                    .ast_to_hir
                    .global_map
                    .get(&item.id)
                    .is_some_and(|def_id| self.extern_c_fn_ptrs.contains(def_id))
            {
                sig.header.ext = ast::Extern::None;
            }

            if let Some(def_id) = self.ast_to_hir.global_map.get(&item.id) {
                if !self.unsafe_fns.contains(def_id)
                    && matches!(sig.header.safety, ast::Safety::Unsafe(_))
                {
                    sig.header.safety = ast::Safety::Default;
                }

                let hir::Node::Item(hir_item) = self.tcx.hir_node_by_def_id(*def_id) else {
                    panic!()
                };
                let hir::ItemKind::Fn { body, .. } = hir_item.kind else { panic!() };
                let body = self.tcx.hir_body(body);
                for (param, hparam) in sig.decl.inputs.iter_mut().zip(body.params) {
                    if !self.config.keep_binding_names
                        && let hir::PatKind::Binding(_, hir_id, _, _) = hparam.pat.kind
                        && !self.used_locals.contains(&hir_id)
                    {
                        param.pat.kind = ast::PatKind::Wild;
                    }
                }
            }

            if let Some(body) = body
                && ident.name == sym::main
                && let Some(main_id) = self.ast_to_hir.global_map.get(&item.id)
                && !self.unsafe_fns.contains(main_id)
                && let [.., stmt] = &mut body.stmts[..]
                && let ast::StmtKind::Expr(expr0) = &mut stmt.kind
                && let ast::ExprKind::Block(block, _) = &mut expr0.kind
                && let [stmt] = &mut block.stmts[..]
                && let ast::StmtKind::Expr(expr1) = &mut stmt.kind
                && let ast::ExprKind::Call(_, args) = &expr1.kind
                && let [arg] = &args[..]
                && let ast::ExprKind::Call(callee, _) = &utils::ast::unwrap_cast_and_paren(arg).kind
                && let Some(hir_callee) = self.ast_to_hir.get_expr(callee.id, self.tcx)
                && let hir::ExprKind::Path(hir::QPath::Resolved(_, path)) = &hir_callee.kind
                && let Res::Def(_, def_id) = path.res
                && let Some(def_id) = def_id.as_local()
                && !self.unsafe_fns.contains(&def_id)
            {
                **expr0 = utils::ast::take_expr(expr1);
            }

            is_exposed_fn
        } else {
            false
        };

        if self.config.remove_no_mangle && !is_exposed_fn {
            item.attrs.retain(|attr| {
                let ast::AttrKind::Normal(normal) = &attr.kind else { return true };
                normal.item.path.segments.last().unwrap().ident.name != sym::no_mangle
            });
        }
    }

    fn visit_expr(&mut self, expr: &mut ast::Expr) {
        if let ast::ExprKind::Block(block, _) = &mut expr.kind
            && matches!(block.rules, ast::BlockCheckMode::Unsafe(..))
            && let Some(id) = self.ast_to_hir.local_map.get(&expr.id)
            && let owner = id.owner.def_id
            && (matches!(self.tcx.def_kind(owner), DefKind::Fn | DefKind::AssocFn)
                || callbacks::static_signature(self.tcx, owner)
                    .is_some_and(|sig| self.safe_callbacks.contains(&sig)))
            && !self.unsafe_fns.contains(&owner)
        {
            block.rules = ast::BlockCheckMode::Default;
        }
        mut_visit::walk_expr(self, expr);
    }

    fn flat_map_stmt(&mut self, s: ast::Stmt) -> smallvec::SmallVec<[ast::Stmt; 1]> {
        let mut stmts = mut_visit::walk_flat_map_stmt(self, s);
        stmts.retain(|stmt| {
            let unused = if let Some(hir_stmt) = self.ast_to_hir.get_stmt(stmt.id, self.tcx)
                && let hir::StmtKind::Let(hir_let_stmt) = hir_stmt.kind
                && let hir::PatKind::Binding(_, hir_id, _, _) = hir_let_stmt.pat.kind
            {
                !self.used_locals.contains(&hir_id)
            } else {
                false
            };
            if unused {
                let ast::StmtKind::Let(local) = &mut stmt.kind else { panic!() };
                match &mut local.kind {
                    ast::LocalKind::Decl => false,
                    ast::LocalKind::Init(e) => {
                        if utils::ast::has_side_effects(e) {
                            if !self.config.keep_binding_names {
                                local.pat.kind = ast::PatKind::Wild;
                            }
                            true
                        } else {
                            false
                        }
                    }
                    ast::LocalKind::InitElse(_, _) => true,
                }
            } else {
                true
            }
        });
        stmts
    }
}

struct HirVisitor<'tcx> {
    tcx: TyCtxt<'tcx>,
    mains: Vec<LocalDefId>,
    fns: Vec<LocalDefId>,
    uses: Vec<(LocalDefId, Vec<DefId>)>,
    used: FxHashMap<LocalDefId, FxHashSet<LocalDefId>>,
    used_locals: FxHashSet<HirId>,
    item_mods: FxHashMap<LocalDefId, LocalModDefId>,
    extern_c_fn_ptrs: FxHashSet<LocalDefId>,
    used_attr_items: Vec<LocalDefId>,
    callbacks: Callbacks,
}

impl HirVisitor<'_> {
    fn add_item_mod(&mut self, def_id: LocalDefId) {
        self.item_mods
            .insert(def_id, self.tcx.parent_module_from_def_id(def_id));
    }
}

impl<'tcx> intravisit::Visitor<'tcx> for HirVisitor<'tcx> {
    type NestedFilter = nested_filter::OnlyBodies;

    fn maybe_tcx(&mut self) -> Self::MaybeTyCtxt {
        self.tcx
    }

    fn visit_foreign_item(&mut self, item: &'tcx hir::ForeignItem<'tcx>) {
        self.add_item_mod(item.owner_id.def_id);
        if matches!(item.kind, hir::ForeignItemKind::Fn(..)) {
            self.callbacks
                .observe_signature(self.tcx, item.owner_id.def_id);
        }
        intravisit::walk_foreign_item(self, item);
    }

    fn visit_item(&mut self, item: &'tcx hir::Item<'tcx>) {
        self.add_item_mod(item.owner_id.def_id);
        match item.kind {
            hir::ItemKind::Fn { ident, .. } => {
                self.callbacks
                    .observe_signature(self.tcx, item.owner_id.def_id);
                self.fns.push(item.owner_id.def_id);
                if ident.name == sym::main {
                    self.mains.push(item.owner_id.def_id);
                }
            }
            hir::ItemKind::Impl(imp) => {
                if let Some(of_trait) = imp.of_trait
                    && let Some(def_id) = of_trait.trait_def_id()
                {
                    if let Some(def_id) = def_id.as_local() {
                        // if a trait is used, then the impl is considered used
                        self.used
                            .entry(def_id)
                            .or_default()
                            .insert(item.owner_id.def_id);
                    } else {
                        // if a trait is not local, all the associated items are considered used
                        self.used
                            .entry(item.owner_id.def_id)
                            .or_default()
                            .extend(imp.items.iter().map(|id| id.id.owner_id.def_id));
                    }
                }

                let mut visitor = HirTyVisitor {
                    tcx: self.tcx,
                    def_ids: vec![],
                };
                visitor.visit_ty_unambig(imp.self_ty);
                for def_id in visitor.def_ids {
                    // if a type is used, then the impl is considered used
                    self.used
                        .entry(def_id)
                        .or_default()
                        .insert(item.owner_id.def_id);
                }

                for item_ref in imp.items {
                    let assoc_item = self.tcx.hir_impl_item(item_ref.id);
                    // if an associated item is used, then the impl is considered used
                    self.used
                        .entry(assoc_item.owner_id.def_id)
                        .or_default()
                        .insert(item.owner_id.def_id);
                    if let Some(trait_item_def_id) = item_ref.trait_item_def_id
                        && let Some(trait_item_def_id) = trait_item_def_id.as_local()
                    {
                        // if an associated item is used, then the corresponding trait item is
                        // considered used, and vice versa
                        self.used
                            .entry(assoc_item.owner_id.def_id)
                            .or_default()
                            .insert(trait_item_def_id);
                        self.used
                            .entry(trait_item_def_id)
                            .or_default()
                            .insert(assoc_item.owner_id.def_id);
                    }
                }

                if imp.of_trait.is_none()
                    && self.tcx.is_automatically_derived(item.owner_id.to_def_id())
                {
                    let item_ids: Vec<LocalDefId> =
                        imp.items.iter().map(|r| r.id.owner_id.def_id).collect();
                    for &a in &item_ids {
                        for &b in &item_ids {
                            if a != b {
                                self.used.entry(a).or_default().insert(b);
                            }
                        }
                    }
                }
            }
            hir::ItemKind::Trait(_, _, _, _, _, items) => {
                for item_ref in items {
                    // if an associated item is used, then the trait is considered used
                    self.used
                        .entry(item_ref.id.owner_id.def_id)
                        .or_default()
                        .insert(item.owner_id.def_id);
                }
            }
            hir::ItemKind::Use(path, _) => {
                let def_ids: Vec<_> = [path.res.value_ns, path.res.type_ns, path.res.macro_ns]
                    .into_iter()
                    .filter_map(|res| {
                        if let Some(Res::Def(_, def_id)) = res {
                            Some(def_id)
                        } else {
                            None
                        }
                    })
                    .collect();
                self.uses.push((item.owner_id.def_id, def_ids));
            }
            _ => {}
        }
        if self.tcx.has_attr(item.owner_id.def_id, sym::used) {
            self.used_attr_items.push(item.owner_id.def_id);
        }
        intravisit::walk_item(self, item)
    }

    fn visit_variant(&mut self, variant: &'tcx hir::Variant<'tcx>) {
        self.used
            .entry(variant.def_id)
            .or_default()
            .insert(variant.hir_id.owner.def_id);
        intravisit::walk_variant(self, variant);
    }

    fn visit_variant_data(&mut self, vd: &'tcx hir::VariantData<'tcx>) {
        if let Some((_, hir_id, def_id)) = vd.ctor() {
            // if a constructor is used, then the struct is considered used
            self.used
                .entry(def_id)
                .or_default()
                .insert(hir_id.owner.def_id);
        }
        intravisit::walk_struct_def(self, vd)
    }

    fn visit_path(&mut self, path: &hir::Path<'tcx>, hir_id: HirId) {
        for segment in path.segments {
            if let Res::Def(_, def_id) = segment.res
                && let Some(def_id) = def_id.as_local()
            {
                self.used
                    .entry(hir_id.owner.def_id)
                    .or_default()
                    .insert(def_id);
            }
        }
        match path.res {
            Res::Def(_, def_id) => {
                if let Some(def_id) = def_id.as_local() {
                    self.used
                        .entry(hir_id.owner.def_id)
                        .or_default()
                        .insert(def_id);
                }
            }
            Res::Local(hir_id) => {
                self.used_locals.insert(hir_id);
            }
            _ => {}
        }
        intravisit::walk_path(self, path)
    }

    fn visit_expr(&mut self, expr: &'tcx hir::Expr<'tcx>) {
        self.callbacks.observe(self.tcx, expr);
        if let hir::ExprKind::Cast(inner, ty) = expr.kind
            && let hir::TyKind::BareFn(bare_fn_ty) = ty.kind
            && !bare_fn_ty.abi.is_rustic_abi()
            && let hir::ExprKind::Path(ref qpath) = inner.kind
            && let hir::QPath::Resolved(_, path) = qpath
            && let Res::Def(_, def_id) = path.res
            && let Some(def_id) = def_id.as_local()
        {
            self.extern_c_fn_ptrs.insert(def_id);
        }
        // Also detect implicit coercions to extern C function pointers
        // (e.g., functions placed in static arrays of fn pointers).
        if let hir::ExprKind::Path(ref qpath) = expr.kind
            && let hir::QPath::Resolved(_, path) = qpath
            && let Res::Def(DefKind::Fn | DefKind::AssocFn, def_id) = path.res
            && let Some(def_id) = def_id.as_local()
        {
            let owner = self.tcx.hir_enclosing_body_owner(expr.hir_id);
            let typeck = self.tcx.typeck(owner);
            if let Some(adjusted_ty) = typeck.expr_ty_adjusted_opt(expr)
                && let rustc_middle::ty::TyKind::FnPtr(_, hdr) = adjusted_ty.kind()
                && !hdr.abi.is_rustic_abi()
            {
                self.extern_c_fn_ptrs.insert(def_id);
            }
        }
        intravisit::walk_expr(self, expr);
    }
}

struct HirTyVisitor<'tcx> {
    tcx: TyCtxt<'tcx>,
    def_ids: Vec<LocalDefId>,
}

impl<'tcx> intravisit::Visitor<'tcx> for HirTyVisitor<'tcx> {
    type NestedFilter = nested_filter::OnlyBodies;

    fn maybe_tcx(&mut self) -> Self::MaybeTyCtxt {
        self.tcx
    }

    fn visit_path(&mut self, path: &hir::Path<'tcx>, _: HirId) {
        if let Res::Def(_, def_id) = path.res
            && let Some(def_id) = def_id.as_local()
        {
            self.def_ids.push(def_id);
        }
        intravisit::walk_path(self, path)
    }
}

struct ThirVisitor<'thir, 'tcx> {
    thir: &'thir thir::Thir<'tcx>,
    callees: Vec<LocalDefId>,
}

impl<'thir, 'tcx> thir::visit::Visitor<'thir, 'tcx> for ThirVisitor<'thir, 'tcx> {
    fn thir(&self) -> &'thir thir::Thir<'tcx> {
        self.thir
    }

    fn visit_expr(&mut self, expr: &'thir thir::Expr<'tcx>) {
        match expr.ty.kind() {
            rustc_middle::ty::TyKind::FnDef(def_id, _)
            | rustc_middle::ty::TyKind::Closure(def_id, _) => {
                if let Some(def_id) = def_id.as_local() {
                    self.callees.push(def_id);
                }
            }
            _ => {}
        }
        thir::visit::walk_expr(self, expr);
    }
}

#[derive(Default)]
struct UnsafetyHandler {
    callees: FxHashSet<LocalDefId>,
    indirect: Vec<Span>,
    is_unsafe: bool,
}

impl unsafety::UnsafetyHandler for UnsafetyHandler {
    fn handle_unsafety(&mut self, kind: unsafety::UnsafeOpKind, span: Span, tcx: TyCtxt<'_>) {
        if let unsafety::UnsafeOpKind::CallToUnsafeFunction(None) = kind {
            self.indirect.push(span);
            return;
        }
        if let unsafety::UnsafeOpKind::CallToUnsafeFunction(Some(def_id)) = kind
            && let Some(def_id) = def_id.as_local()
            && let hir::Node::Item(item) = tcx.hir_node_by_def_id(def_id)
            && matches!(item.kind, hir::ItemKind::Fn { .. })
        {
            self.callees.insert(def_id);
            return;
        }
        self.is_unsafe = true;
    }
}

fn find_unsafe_fns(tcx: TyCtxt<'_>, callbacks: &Callbacks) -> FxHashSet<LocalDefId> {
    let mut call_graph = FxHashMap::default();
    let mut self_unsafe_fns = FxHashSet::default();
    for def_id in tcx.hir_body_owners() {
        // A callback initializer may itself contain an unsafe block. Check
        // its operations before dropping that block along with the cast.
        let function = matches!(tcx.def_kind(def_id), DefKind::Fn | DefKind::AssocFn);
        if !function && callbacks::static_signature(tcx, def_id).is_none() {
            continue;
        }
        let mut handler = UnsafetyHandler::default();
        unsafety::check_unsafety(def_id, &mut handler, tcx);
        for span in handler.indirect {
            if let Some(targets) = callbacks.targets(span) {
                handler.callees.extend(targets);
            } else {
                handler.is_unsafe = true;
            }
        }
        call_graph.insert(def_id, handler.callees);
        if handler.is_unsafe || (function && tcx.fn_sig(def_id).skip_binder().c_variadic()) {
            self_unsafe_fns.insert(def_id);
        }
    }

    let sccs: utils::graph::Sccs<_, true> = utils::graph::sccs_copied(&call_graph);

    let mut is_scc_unsafe = ChunkedBitSet::new_empty(sccs.scc_elems.len());
    for scc_id in sccs.post_order() {
        if !is_scc_unsafe.contains(scc_id) {
            let scc = &sccs.scc_elems[scc_id];
            if scc.intersection(&self_unsafe_fns).next().is_some() {
                is_scc_unsafe.insert(scc_id);
            } else {
                continue;
            }
        }
        for pred in sccs.predecessors(scc_id) {
            is_scc_unsafe.insert(*pred);
        }
    }

    let mut unsafe_fns: FxHashSet<LocalDefId> = FxHashSet::default();
    for scc_id in is_scc_unsafe.iter() {
        unsafe_fns.extend(&sccs.scc_elems[scc_id]);
    }
    unsafe_fns
}

#[cfg(test)]
mod tests;
