//! Keep read-only literal tables as byte strings. An empty string still
//! contains its NUL, so an empty slice can stand for a null entry.
use super::*;

impl<'tcx> TransformVisitor<'_, 'tcx> {
    pub(super) fn infer_literal_tables(
        &mut self,
        program: &RustProgram<'tcx>,
        exposed: &FxHashSet<String>,
    ) {
        let tcx = self.tcx;
        for did in tcx.hir_body_owners() {
            if let kind @ DefKind::Static { .. } = tcx.def_kind(did)
                && !self.byte_slice_arrays.tables.contains_key(&did)
                && table_type(tcx, tcx.type_of(did).instantiate_identity()) == Some(true)
            {
                self.try_literal_table(Res::Def(kind, did.to_def_id()), exposed);
            }
        }
        // An inline array has no static to start from. Trace the receiving
        // parameter back to every caller before changing its signature.
        for &did in &program.functions {
            for param in tcx.hir_body_owned_by(did).params {
                if let hir::PatKind::Binding(_, id, _, None) = param.pat.kind
                    && !self.byte_slice_arrays.table_bindings.contains(&id)
                    && table_type(tcx, tcx.typeck(did).node_type(id)) == Some(false)
                {
                    self.try_literal_table(Res::Local(id), exposed);
                }
            }
        }
    }

    // Commit a whole connected component or leave it alone. In particular,
    // a reader can be shared by multiple different literal tables.
    fn try_literal_table(&mut self, root: Res, exposed: &FxHashSet<String>) {
        let tcx = self.tcx;
        let mut plan = Tables::default();
        if plan.follow(self, root).is_none()
            || !plan.has_literal
            || plan.bindings.iter().any(|id| {
                matches!(tcx.parent_hir_node(*id), hir::Node::Param(_))
                    && is_c_exposed_fn(tcx, id.owner.def_id, exposed)
            })
        {
            return;
        }
        let arrays = &mut self.byte_slice_arrays;
        arrays.tables.extend(plan.statics);
        arrays.table_bindings.extend(plan.bindings);
        arrays.reads.extend(plan.replacements.keys().copied());
        arrays.replacements.extend(plan.replacements);
        if plan.cast {
            self.bytemuck.set(true);
        }
    }
}

#[derive(Default)]
struct Tables {
    statics: FxHashMap<LocalDefId, Expr>,
    bindings: FxHashSet<HirId>,
    replacements: FxHashMap<HirId, Expr>,
    has_literal: bool,
    cast: bool,
}

fn table_type<'tcx>(tcx: TyCtxt<'tcx>, ty: ty::Ty<'tcx>) -> Option<bool> {
    let (ty::RawPtr(elem, _) | ty::Array(elem, _)) = ty.kind() else { return None };
    matches!(elem.kind(), ty::RawPtr(byte, _) if *byte == tcx.types.i8)
        .then_some(matches!(ty.kind(), ty::Array(..)))
}

fn literal_table(tcx: TyCtxt<'_>, expr: &hir::Expr<'_>) -> Option<Expr> {
    let hir::ExprKind::Array(values) = expr.kind else { return None };
    let mut entries = Vec::new();
    for value in values {
        let lit = hir_unwrap_casts(value);
        if let hir::ExprKind::Lit(l) = lit.kind
            && matches!(&l.node, LitKind::ByteStr(s, _) if s.last() == Some(&0))
        {
            entries.push(tcx.sess.source_map().span_to_snippet(lit.span).ok()?);
        } else if hir_is_null_like_ptr_arg(tcx, value) {
            entries.push("&[]".to_string());
        } else {
            return None;
        }
    }
    Some(utils::expr!("&[{}]", entries.join(", ")))
}

impl Tables {
    fn input(&mut self, v: &TransformVisitor<'_, '_>, expr: &hir::Expr<'_>) -> Option<Expr> {
        let tcx = v.tcx;
        if hir_is_null_like_ptr_arg(tcx, expr) {
            return Some(utils::expr!("&[]"));
        }
        let expr = match expr.kind {
            hir::ExprKind::Block(block, _) if block.stmts.is_empty() => block.expr?,
            _ => expr,
        };
        let expr = hir_unwrap_casts(expr);
        let base = match expr.kind {
            hir::ExprKind::MethodCall(method, base, [], _) if method.ident.as_str() == "as_ptr" => {
                base
            }
            _ => expr,
        };
        if matches!(base.kind, hir::ExprKind::Array(_)) {
            table_type(tcx, tcx.typeck(base.hir_id.owner).expr_ty(base))?;
            self.has_literal = true;
            return literal_table(tcx, base);
        }
        let hir::ExprKind::Path(hir::QPath::Resolved(_, path)) = base.kind else { return None };
        self.follow(v, path.res)?;
        Some(utils::expr!("{}", hir_expr_snippet(tcx, base)?))
    }

    fn follow(&mut self, v: &TransformVisitor<'_, '_>, res: Res) -> Option<()> {
        let tcx = v.tcx;
        let array = match res {
            Res::Def(DefKind::Static { .. }, def) => {
                let did = def.as_local()?;
                if self.statics.contains_key(&did) {
                    return Some(());
                }
                if [rustc_span::sym::no_mangle, rustc_span::sym::export_name]
                    .into_iter()
                    .any(|a| tcx.get_attrs(def, a).next().is_some())
                {
                    return None;
                }
                let array = table_type(tcx, tcx.type_of(def).instantiate_identity())?;
                let init = tcx.hir_maybe_body_owned_by(did)?.value;
                let new = self.input(v, init)?;
                self.statics.insert(did, new);
                array
            }
            Res::Local(id) => {
                if !self.bindings.insert(id) {
                    return Some(());
                }
                if captured(tcx, id) {
                    return None;
                }
                let array = table_type(tcx, tcx.typeck(id.owner).node_type(id))?;
                match tcx.parent_hir_node(id) {
                    hir::Node::LetStmt(stmt) => {
                        if let Some(init) = stmt.init {
                            let value = self.input(v, init)?;
                            self.replacements.insert(init.hir_id, value);
                        }
                    }
                    hir::Node::Param(_) if !array => self.callers(v, id)?,
                    _ => return None,
                }
                array
            }
            _ => return None,
        };
        for path in path_uses(tcx, res) {
            self.use_site(v, path, array)?;
        }
        Some(())
    }

    fn callers(&mut self, v: &TransformVisitor<'_, '_>, id: HirId) -> Option<()> {
        let tcx = v.tcx;
        let did = id.owner.def_id;
        if v.sig_decs.data.get(&did)?.signature_locked {
            return None;
        }
        let index = tcx
            .hir_body_owned_by(did)
            .params
            .iter()
            .position(|p| p.pat.hir_id == id)?;
        let callers = path_uses(tcx, Res::Def(DefKind::Fn, did.to_def_id()));
        if callers.is_empty() {
            return None;
        }
        for caller in callers {
            let call = parent_expr(tcx, caller)?;
            let hir::ExprKind::Call(func, args) = call.kind else { return None };
            if func.hir_id != caller {
                return None;
            }
            let arg = args.get(index)?;
            let value = self.input(v, arg)?;
            self.replacements.insert(arg.hir_id, value);
        }
        Some(())
    }

    fn use_site(&mut self, v: &TransformVisitor<'_, '_>, path: HirId, array: bool) -> Option<()> {
        let tcx = v.tcx;
        let owner = path.owner.to_def_id();
        if let kind @ DefKind::Static { .. } = tcx.def_kind(owner) {
            return self.follow(v, Res::Def(kind, owner));
        }
        let name = hir_expr_snippet(tcx, tcx.hir_expect_expr(path))?;
        let mut base = path;
        if array {
            let expr = parent_expr(tcx, path)?;
            if let hir::ExprKind::Index(_, index, _) = expr.kind
                && matches!(index.kind, hir::ExprKind::Path(_) | hir::ExprKind::Lit(_))
            {
                return self.read(
                    v,
                    expr,
                    &format!("{name}[{}]", hir_expr_snippet(tcx, index)?),
                );
            }
            let hir::ExprKind::MethodCall(method, _, [], _) = expr.kind else { return None };
            if method.ident.as_str() != "as_ptr" {
                return None;
            }
            base = expr.hir_id;
        }
        if let Some(read) = element(tcx, base) {
            let index = match read.kind {
                hir::ExprKind::Unary(_, ptr) if ptr.hir_id == base => "0".to_string(),
                _ => argument_index(tcx, read)?,
            };
            return self.read(v, read, &format!("{name}[{index}]"));
        }
        while let Some(cast) = parent_expr(tcx, base)
            && matches!(cast.kind, hir::ExprKind::Cast(..))
        {
            base = cast.hir_id;
        }
        if let hir::Node::LetStmt(local) = tcx.parent_hir_node(base)
            && let hir::PatKind::Binding(_, id, _, None) = local.pat.kind
        {
            return self.follow(v, Res::Local(id));
        }
        let outer = parent_expr(tcx, base)?;
        match outer.kind {
            hir::ExprKind::Call(_, args) => {
                let callee = hir_called_local_fn(tcx, outer)?;
                let index = args.iter().position(|arg| arg.hir_id == base)?;
                self.follow(
                    v,
                    Res::Local(callee_input_param_binding(tcx, callee, index)?),
                )?;
            }
            hir::ExprKind::MethodCall(method, _, [], _) if method.ident.as_str() == "is_null" => {
                self.replacements
                    .insert(outer.hir_id, utils::expr!("{name}.is_empty()"));
            }
            hir::ExprKind::Assign(..) | hir::ExprKind::MethodCall(..) => {
                let assign = if matches!(outer.kind, hir::ExprKind::Assign(..)) {
                    outer
                } else {
                    parent_expr(tcx, outer.hir_id)?
                };
                let hir::ExprKind::Assign(lhs, rhs, _) = assign.kind else { return None };
                let dst = hir_unwrapped_local_id(lhs)?;
                self.follow(v, Res::Local(dst))?;
                let dest = tcx.hir_name(dst);
                let new = if let hir::ExprKind::MethodCall(method, receiver, [n], _) = rhs.kind
                    && matches!(method.ident.as_str(), "add" | "offset")
                    && hir_unwrapped_local_id(receiver) == Some(dst)
                    && let hir::ExprKind::Lit(lit) = n.kind
                    && let LitKind::Int(n, _) = lit.node
                {
                    let step = n.0;
                    utils::expr!("{dest} = &{dest}[{step}..]")
                } else {
                    let value = self.input(v, rhs)?;
                    utils::expr!("{dest} = {}", pprust::expr_to_string(&value))
                };
                self.replacements.insert(assign.hir_id, new);
            }
            _ => return None,
        }
        Some(())
    }

    fn read(
        &mut self,
        v: &TransformVisitor<'_, '_>,
        read: &hir::Expr<'_>,
        value: &str,
    ) -> Option<()> {
        let tcx = v.tcx;
        let expr = parent_expr(tcx, read.hir_id)?;
        let replacement = match expr.kind {
            hir::ExprKind::MethodCall(method, _, [], _) if method.ident.as_str() == "is_null" => {
                utils::expr!("{value}.is_empty()")
            }
            hir::ExprKind::Assign(lhs, rhs, _)
                if rhs.hir_id == read.hir_id
                    && v.effective_ptr_kind(hir_unwrapped_local_id(lhs)?)
                        == Some(PtrKind::Slice(false)) =>
            {
                self.cast = true;
                utils::expr!(
                    "{} = bytemuck::cast_slice({value})",
                    hir_expr_snippet(tcx, lhs)?
                )
            }
            hir::ExprKind::Call(_, args) => {
                let new = if let Some(callee) = hir_called_local_fn(tcx, expr) {
                    let index = args.iter().position(|arg| arg.hir_id == read.hir_id)?;
                    if *v.sig_decs.data.get(&callee)?.input_decs.get(index)?
                        != Some(PtrKind::Slice(false))
                    {
                        return None;
                    }
                    self.cast = true;
                    utils::expr!("bytemuck::cast_slice({value})")
                } else {
                    string_read(tcx, read.hir_id)?;
                    utils::expr!("{value}.as_ptr() as *const i8")
                };
                self.replacements.insert(read.hir_id, new);
                return Some(());
            }
            _ => return None,
        };
        self.replacements.insert(expr.hir_id, replacement);
        Some(())
    }
}
