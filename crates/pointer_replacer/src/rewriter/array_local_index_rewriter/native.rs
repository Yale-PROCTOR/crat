//! Cursors over a native sequence, including Vec fields whose as_ptr call
//! has no allocation identity in the raw-pointer flow graph.
use super::*;

pub(super) fn collect(
    krate: &Crate,
    ast_to_hir: &AstToHir,
    tcx: TyCtxt<'_>,
    plan: &mut RewritePlan,
) {
    let mut collector = Collector {
        tcx,
        ast_to_hir,
        candidates: FxHashMap::default(),
        distances: FxHashSet::default(),
        reassigned: FxHashSet::default(),
        roots: FxHashMap::default(),
    };
    collector.visit_crate(krate);
    let mut groups: FxHashMap<BaseCursorKey, Vec<BindingRewrite>> = FxHashMap::default();
    for cursor in collector.candidates.into_values() {
        if !collector.reassigned.contains(&cursor.base_hir_id) {
            groups
                .entry(base_cursor_key(cursor.base_hir_id, &cursor.base_name))
                .or_default()
                .push(cursor);
        }
    }
    let mut names = FxHashMap::default();
    for group in groups.into_values() {
        // Independent suffix borrows work for most cursors. Keep positions
        // when a distance is observed or when a writer shares its sequence.
        let distance = group
            .iter()
            .any(|r| collector.distances.contains(&r.source_hir_id));
        let shared_writer = group.len() > 1
            && group
                .iter()
                .any(|r| r.ptr_mut && collector.reassigned.contains(&r.source_hir_id));
        if !distance && !shared_writer {
            continue;
        }
        for mut cursor in group {
            let f = cursor.source_hir_id.owner.def_id;
            let used = names.entry(f).or_insert_with(|| {
                let mut used = binding_names_in_body(tcx, f);
                if let Some(indices) = plan.index_names_by_fn.get(&f) {
                    used.extend(indices.iter().cloned());
                }
                used
            });
            cursor.index_name = fresh_index_name(&cursor.source_name, used);
            plan.by_hir_id.entry(cursor.source_hir_id).or_insert(cursor);
        }
    }
}

struct Collector<'a, 'tcx> {
    tcx: TyCtxt<'tcx>,
    ast_to_hir: &'a AstToHir,
    candidates: FxHashMap<HirId, BindingRewrite>,
    distances: FxHashSet<HirId>,
    reassigned: FxHashSet<HirId>,
    roots: FxHashMap<(hir::OwnerId, Symbol), HirId>,
}

impl Collector<'_, '_> {
    fn path(&self, expr: &Expr) -> Option<BasePath> {
        let mut path = unwrap_paren(expr);
        let mut steps = Vec::new();
        loop {
            match &path.kind {
                ExprKind::Field(base, name) => {
                    steps.push(BaseStep::Field(name.name.to_string()));
                    path = unwrap_paren(base);
                }
                ExprKind::Unary(UnOp::Deref, base) => {
                    steps.push(BaseStep::Deref);
                    path = unwrap_paren(base);
                }
                _ => break,
            }
        }
        steps.reverse();
        let root = hir_id_of_ast_expr(self.ast_to_hir, self.tcx, path.id)?;
        Some(BasePath { root, steps })
    }

    fn cursor(&self, id: HirId, init: &Expr) -> Option<BindingRewrite> {
        let typeck = self.tcx.typeck(id.owner);
        let ptr = typeck.node_type(id);
        let ty::RawPtr(_, m) = ptr.kind() else { return None };
        let origin = match &unwrap_paren(init).kind {
            ExprKind::MethodCall(call)
                if matches!(call.seg.ident.as_str(), "offset" | "add") && call.args.len() == 1 =>
            {
                if contains_planned_local_use(
                    &call.args[0],
                    self.ast_to_hir,
                    self.tcx,
                    &self.candidates,
                ) {
                    return None;
                }
                unwrap_paren(&call.receiver)
            }
            _ => unwrap_paren(init),
        };
        if let Some(source) = direct_local_hir_id(self.ast_to_hir, self.tcx, origin) {
            let parent = self.candidates.get(&source)?;
            return Some(BindingRewrite {
                source_hir_id: id,
                source_name: self.tcx.hir_name(id).to_string(),
                ptr_ty: utils::ir::mir_ty_to_string(ptr, self.tcx),
                ptr_mut: m.is_mut(),
                group_member_hir_ids: FxHashSet::from_iter([source]),
                ..parent.clone()
            });
        }
        let ExprKind::MethodCall(method) = &origin.kind else { return None };
        if !matches!(method.seg.ident.as_str(), "as_ptr" | "as_mut_ptr") || !method.args.is_empty()
        {
            return None;
        }
        let base = &method.receiver;
        let base_path = self.path(base)?;
        let hir_base = self.ast_to_hir.get_expr(base.id, self.tcx)?;
        let ty = typeck.expr_ty(hir_base).peel_refs();
        match ty.kind() {
            ty::Slice(_) | ty::Array(..) => {}
            ty::Adt(adt, _) if self.tcx.is_diagnostic_item(rustc_span::sym::Vec, adt.did()) => {}
            _ => return None,
        }
        Some(BindingRewrite {
            source_hir_id: id,
            source_name: self.tcx.hir_name(id).to_string(),
            index_name: String::new(),
            representation: BindingRepresentation::NativeIndex,
            has_index_benefit: false,
            moves: false,
            base_hir_id: base_path.root,
            base_name: pprust::expr_to_string(base),
            field_base: !base_path.steps.is_empty(),
            base_path,
            base_index_name: None,
            base_is_raw_ptr: false,
            nullable_array_cursor: false,
            nullable: false,
            ptr_ty: utils::ir::mir_ty_to_string(ptr, self.tcx),
            ptr_mut: m.is_mut(),
            base_proxy_hir_ids: FxHashSet::default(),
            group_member_hir_ids: FxHashSet::default(),
            base_live: false,
        })
    }

    fn distance(&mut self, lhs: &Expr, rhs: &Expr) {
        let Some(id) = direct_local_hir_id(self.ast_to_hir, self.tcx, lhs) else { return };
        let Some(cursor) = self.candidates.get(&id) else { return };
        if receiver_is_field_base_as_ptr(
            unwrap_paren(rhs),
            self.ast_to_hir,
            self.tcx,
            &cursor.base_path,
        ) || direct_local_hir_id(self.ast_to_hir, self.tcx, rhs)
            .and_then(|other| self.candidates.get(&other))
            .is_some_and(|other| other.base_path == cursor.base_path)
        {
            self.distances.insert(id);
        }
    }
}

impl AstVisitor<'_> for Collector<'_, '_> {
    fn visit_pat(&mut self, pat: &Pat) {
        // Rendering a base by name after a shadow would select a different
        // sequence. Include bindings introduced by destructuring and match.
        if let Some(pat) = self.ast_to_hir.get_pat(pat.id, self.tcx)
            && let hir::PatKind::Binding(_, id, name, _) = pat.kind
            && let Some(&root) = self.roots.get(&(id.owner, name.name))
            && id != root
        {
            self.reassigned.insert(root);
        }
        visit::walk_pat(self, pat);
    }

    fn visit_local(&mut self, local: &rustc_ast::Local) {
        if let LocalKind::Init(init) = &local.kind
            && let Some(stmt) = self.ast_to_hir.get_let_stmt(local.id, self.tcx)
            && let hir::PatKind::Binding(_, id, _, None) = stmt.pat.kind
            && let Some(cursor) = self.cursor(id, init)
        {
            let root = cursor.base_hir_id;
            self.roots
                .insert((root.owner, self.tcx.hir_name(root)), root);
            self.candidates.insert(id, cursor);
        }
        visit::walk_local(self, local);
    }

    fn visit_expr(&mut self, expr: &Expr) {
        match &expr.kind {
            ExprKind::MethodCall(method)
                if method.seg.ident.as_str() == "offset_from" && method.args.len() == 1 =>
            {
                self.distance(&method.receiver, &method.args[0]);
                self.distance(&method.args[0], &method.receiver);
            }
            // A method can rebind a slice via &mut &[T] or replace the
            // vector allocation, even with no explicit assignment.
            ExprKind::MethodCall(method) if method.seg.ident.as_str() != "as_mut_ptr" => {
                if let Some(path) = self.path(&method.receiver)
                    && self
                        .roots
                        .contains_key(&(path.root.owner, self.tcx.hir_name(path.root)))
                    && let Some(recv) = self.ast_to_hir.get_expr(method.receiver.id, self.tcx)
                    && let ty::Ref(_, pointee, Mutability::Mut) = self
                        .tcx
                        .typeck(recv.hir_id.owner)
                        .expr_ty_adjusted(recv)
                        .kind()
                    && !matches!(pointee.kind(), ty::Slice(_) | ty::Array(..))
                {
                    self.reassigned.insert(path.root);
                }
            }
            ExprKind::Assign(lhs, _, _)
            | ExprKind::AssignOp(_, lhs, _)
            | ExprKind::AddrOf(_, Mutability::Mut, lhs) => {
                if let Some(path) = self.path(lhs) {
                    self.reassigned.insert(path.root);
                }
            }
            _ => {}
        }
        visit::walk_expr(self, expr);
    }
}
