//! Keep NUL-terminated argument buffers owned by the caller and borrow both
//! levels of the array when every access reads an individual C string.

use super::*;

mod delimiter;
mod static_tables;

#[derive(Default)]
pub(super) struct ByteSliceArrays {
    pub(super) tables: FxHashMap<LocalDefId, Expr>,
    pub(super) table_bindings: FxHashSet<HirId>,
    pub(super) storage: FxHashSet<HirId>,
    pub(super) parameters: FxHashSet<HirId>,
    borrowed_strings: FxHashSet<HirId>,
    pub(super) calls: FxHashMap<HirId, HirId>,
    pub(super) reads: FxHashSet<HirId>,
    pub(super) saved_strings: FxHashSet<LocalDefId>,
    pub(super) suffixes: FxHashSet<HirId>,
    pub(super) replacements: FxHashMap<HirId, Expr>,
    pub(super) executions: FxHashMap<HirId, Stmt>,
    pub(super) split_statements: FxHashMap<HirId, Option<Stmt>>,
}

fn element(tcx: TyCtxt<'_>, path: HirId) -> Option<&hir::Expr<'_>> {
    let mut read = parent_expr(tcx, path)?;
    if let hir::ExprKind::MethodCall(method, base, [_], _) = read.kind
        && matches!(method.ident.as_str(), "offset" | "add")
        && base.hir_id == path
    {
        read = parent_expr(tcx, read.hir_id)?;
    }
    let hir::ExprKind::Unary(hir::UnOp::Deref, _) = read.kind else { return None };
    Some(read)
}

fn string_read(tcx: TyCtxt<'_>, read: HirId) -> Option<()> {
    let call = parent_expr(tcx, read)?;
    let hir::ExprKind::Call(_, args) = call.kind else { return None };
    if hir_called_local_fn(tcx, call).is_some() {
        return None;
    }
    let ty = tcx
        .typeck(read.owner)
        .expr_ty_adjusted(tcx.hir_expect_expr(read));
    let readonly =
        matches!(ty.kind(), ty::RawPtr(inner, Mutability::Not) if *inner == tcx.types.i8);
    if readonly {
        return Some(());
    }
    // A variadic argument has no const qualifier. Only accept literal
    // formats whose conversions all read narrow strings.
    let fmt = if hir_call_matches_foreign_name(tcx, call, "printf") {
        args.first()?
    } else if hir_call_matches_foreign_name(tcx, call, "err")
        || hir_call_matches_foreign_name(tcx, call, "fprintf")
    {
        args.get(1)?
    } else {
        return None;
    };
    if let hir::ExprKind::Lit(lit) = hir_unwrap_casts(fmt).kind
        && let LitKind::ByteStr(bytes, _) = &lit.node
        && bytes
            .split(|b| *b == b'%')
            .skip(1)
            .all(|spec| spec.starts_with(b"s"))
    {
        return Some(());
    }
    None
}

fn element_index(read: &hir::Expr<'_>) -> Option<u128> {
    let hir::ExprKind::Unary(_, ptr) = read.kind else { return None };
    if matches!(
        ptr.kind,
        hir::ExprKind::Path(_) | hir::ExprKind::Unary(hir::UnOp::Deref, _)
    ) {
        return Some(0);
    }
    let hir::ExprKind::MethodCall(_, _, [index], _) = ptr.kind else { return None };
    let hir::ExprKind::Lit(lit) = index.kind else { return None };
    let LitKind::Int(n, _) = lit.node else { return None };
    Some(n.0)
}

fn argument_index(tcx: TyCtxt<'_>, read: &hir::Expr<'_>) -> Option<String> {
    if let Some(index) = element_index(read) {
        return Some(index.to_string());
    }
    let hir::ExprKind::Unary(_, ptr) = read.kind else { return None };
    let hir::ExprKind::MethodCall(_, _, [index], _) = ptr.kind else { return None };
    let index = match index.kind {
        hir::ExprKind::Cast(inner, _) => inner,
        _ => index,
    };
    let hir::ExprKind::Path(hir::QPath::Resolved(_, path)) = index.kind else { return None };
    let Res::Local(binding) = path.res else { return None };
    Some(format!("{} as usize", tcx.hir_name(binding)))
}

impl ByteSliceArrays {
    // A saved string needs its own storage since it outlives the argument borrow.
    fn save_string(&mut self, tcx: TyCtxt<'_>, dst: &hir::Expr<'_>) -> Option<()> {
        let hir::ExprKind::Path(hir::QPath::Resolved(_, path)) = dst.kind else { return None };
        let Res::Def(DefKind::Static { .. }, did) = path.res else { return None };
        let did = did.as_local()?;
        if !hir_is_null_like_ptr_arg(tcx, tcx.hir_body_owned_by(did).value) {
            return None;
        }
        for use_id in path_uses(tcx, path.res) {
            if use_id != dst.hir_id {
                string_read(tcx, use_id)?;
                self.reads.insert(use_id);
                self.replacements.insert(
                    use_id,
                    utils::expr!("{}.as_ptr()", tcx.item_name(did.to_def_id())),
                );
            }
        }
        self.saved_strings.insert(did);
        Some(())
    }

    // After taking a suffix, only allow string reads and an execvp call
    // using its first element as the program and the same suffix as argv.
    fn command_suffix(&mut self, tcx: TyCtxt<'_>, dst: &hir::Expr<'_>) -> Option<()> {
        let binding = hir_unwrapped_local_id(dst)?;
        let hir::Node::LetStmt(stmt) = tcx.parent_hir_node(binding) else { return None };
        if !hir_is_null_like_ptr_arg(tcx, stmt.init?) {
            return None;
        }
        let name = tcx.hir_name(binding);
        for use_id in path_uses(tcx, Res::Local(binding)) {
            if use_id == dst.hir_id {
                continue;
            }
            if let Some(read) = element(tcx, use_id) {
                string_read(tcx, read.hir_id)?;
                self.reads.insert(read.hir_id);
                continue;
            }
            let mut call = parent_expr(tcx, use_id)?;
            if let hir::ExprKind::Cast(..) = call.kind {
                call = parent_expr(tcx, call.hir_id)?;
            }
            let hir::ExprKind::Call(_, [file, args]) = call.kind else { return None };
            let hir::ExprKind::Unary(hir::UnOp::Deref, ptr) = file.kind else { return None };
            let base = match ptr.kind {
                hir::ExprKind::MethodCall(method, base, _, _)
                    if matches!(method.ident.as_str(), "offset" | "add") =>
                {
                    base
                }
                _ => ptr,
            };
            if !hir_call_matches_foreign_name(tcx, call, "execvp")
                || hir_unwrap_casts(args).hir_id != use_id
                || hir_unwrapped_local_id(base) != Some(binding)
                || element_index(file)? != 0
                || !matches!(
                    tcx.parent_hir_node(call.hir_id),
                    hir::Node::Stmt(hir::Stmt {
                        kind: hir::StmtKind::Semi(_),
                        ..
                    })
                )
            {
                return None;
            }
            // The final empty slice is the sentinel. An empty argument
            // contains one NUL byte and must be passed to the command.
            self.executions.insert(call.hir_id, utils::stmt!(
                "let ___exec_error = {{
                    let mut ___args = {name}[..{name}.len() - 1].iter().map(|s|
                        <::std::ffi::OsStr as ::std::os::unix::ffi::OsStrExt>::from_bytes(bytemuck::cast_slice(&s[..s.len() - 1])));
                    ::std::os::unix::process::CommandExt::exec(
                        ::std::process::Command::new(___args.next().unwrap()).args(___args))
                }};"
            ));
        }
        self.suffixes.insert(binding);
        Some(())
    }

    fn record_parameter(
        &mut self,
        visitor: &TransformVisitor<'_, '_>,
        callee: LocalDefId,
    ) -> Option<()> {
        let tcx = visitor.tcx;
        let param = callee_input_param_binding(tcx, callee, 1)?;
        let sig = visitor.sig_decs.data.get(&callee)?;
        let ty::RawPtr(inner, _) = tcx.typeck(callee).node_type(param).kind() else { return None };
        let paths = path_uses(tcx, Res::Local(param));
        // A second caller may have only a raw pointer array available.
        if sig.signature_locked
            || !matches!(inner.kind(), ty::RawPtr(byte, _) if *byte == tcx.types.i8)
            || (!paths.is_empty()
                && !matches!(
                    sig.input_decs[1],
                    Some(PtrKind::Slice(_) | PtrKind::SliceCursor(_))
                ))
            || path_uses(tcx, Res::Def(DefKind::Fn, callee.to_def_id())).len() != 1
            || !self.parameters.insert(param)
        {
            return None;
        }
        for path in paths {
            if let Some(call) = parent_expr(tcx, path)
                && let hir::ExprKind::Call(_, [_, arg]) = call.kind
                && arg.hir_id == path
                && let Some(next) = hir_called_local_fn(tcx, call)
            {
                self.record_parameter(visitor, next)?;
                self.reads.insert(path);
            } else {
                self.record_use(visitor, param, path)?;
            }
        }
        Some(())
    }

    fn record_use(
        &mut self,
        visitor: &TransformVisitor<'_, '_>,
        param: HirId,
        path: HirId,
    ) -> Option<()> {
        let tcx = visitor.tcx;
        let array = tcx.hir_name(param);
        let Some(read) = element(tcx, path) else {
            // Both occurrences in argv = argv.offset(n) refer to the same suffix.
            let mut assign = parent_expr(tcx, path)?;
            if matches!(assign.kind, hir::ExprKind::MethodCall(..)) {
                assign = parent_expr(tcx, assign.hir_id)?;
            }
            let hir::ExprKind::Assign(lhs, rhs, _) = assign.kind else { return None };
            let hir::ExprKind::MethodCall(method, base, [n], _) = rhs.kind else { return None };
            if hir_unwrapped_local_id(lhs) != Some(param)
                || hir_unwrapped_local_id(base) != Some(param)
                || !matches!(method.ident.as_str(), "offset" | "add")
            {
                return None;
            }
            let hir::ExprKind::Lit(lit) = n.kind else { return None };
            let LitKind::Int(n, _) = lit.node else { return None };
            let step = n.0;
            self.replacements
                .insert(assign.hir_id, utils::expr!("{array} = &{array}[{step}..]"));
            return Some(());
        };
        if let Some(byte) = element(tcx, read.hir_id) {
            if !matches!(visitor.expr_ctx(byte), ExprCtx::Rvalue) {
                return None;
            }
            let i = argument_index(tcx, read)?;
            let j = element_index(byte)?;
            self.replacements
                .insert(byte.hir_id, utils::expr!("{array}[{i}][{j}]"));
            return Some(());
        }
        if let hir::Node::LetStmt(local) = tcx.parent_hir_node(read.hir_id)
            && let hir::PatKind::Binding(_, id, _, _) = local.pat.kind
        {
            if visitor.effective_ptr_kind(id) != Some(PtrKind::Slice(false)) {
                if visitor.forced_raw_bindings.contains(&id) {
                    return None;
                }
                for use_id in path_uses(tcx, Res::Local(id)) {
                    string_read(tcx, use_id)?;
                }
                self.borrowed_strings.insert(id);
            }
            self.reads.insert(read.hir_id);
            return Some(());
        }
        if string_read(tcx, read.hir_id).is_some() {
            self.reads.insert(read.hir_id);
            return Some(());
        }
        let mut parent = parent_expr(tcx, read.hir_id)?;
        let suffix = matches!(parent.kind, hir::ExprKind::AddrOf(..));
        if suffix {
            parent = parent_expr(tcx, parent.hir_id)?;
            if matches!(parent.kind, hir::ExprKind::Cast(..)) {
                parent = parent_expr(tcx, parent.hir_id)?;
            }
        }
        let hir::ExprKind::Assign(lhs, rhs, _) = parent.kind else { return None };
        let hir::ExprKind::Path(hir::QPath::Resolved(_, dest)) = lhs.kind else { return None };
        let [segment] = dest.segments else { return None };
        let name = segment.ident;
        let index = argument_index(tcx, read)?;
        let assignment = if suffix {
            self.command_suffix(tcx, lhs)?;
            utils::expr!("{name} = &{array}[{index}..]")
        } else {
            if rhs.hir_id != read.hir_id {
                return None;
            }
            if let Res::Local(id) = dest.res {
                if visitor.effective_ptr_kind(id) != Some(PtrKind::Slice(false)) {
                    return self.split_argument(visitor, param, parent, id, read);
                }
                utils::expr!("{name} = {array}[{index}]")
            } else {
                self.save_string(tcx, lhs)?;
                utils::expr!("{name} = {array}[{index}].to_vec()")
            }
        };
        self.replacements.insert(parent.hir_id, assignment);
        Some(())
    }
}

impl<'tcx> TransformVisitor<'_, 'tcx> {
    // A literal table needs no pointer storage if its only uses pass
    // indexed entries as read-only strings.
    pub(super) fn literal_string_table(&mut self, local: &mut Local) -> Option<()> {
        let LocalKind::Init(init) = &mut local.kind else { return None };
        let ExprKind::Array(values) = &mut init.kind else { return None };
        let tcx = self.tcx;
        let stmt = self.ast_to_hir.get_let_stmt(local.id, tcx)?;
        let hir::PatKind::Binding(_, id, _, None) = stmt.pat.kind else { return None };
        let ty::Array(elem, _) = tcx.typeck(id.owner).node_type(id).kind() else { return None };
        if !matches!(elem.kind(), ty::RawPtr(inner, _) if *inner == tcx.types.i8)
            || values.is_empty()
            || !values.iter().all(|value| {
                matches!(&unwrap_cast_and_paren(value).kind,
                ExprKind::Lit(lit) if lit.kind == token::LitKind::ByteStr)
            })
        {
            return None;
        }
        let mut reads = Vec::new();
        for path in path_uses(tcx, Res::Local(id)) {
            let read = parent_expr(tcx, path)?;
            let hir::ExprKind::Index(base, ..) = read.kind else { return None };
            if base.hir_id != path {
                return None;
            }
            string_read(tcx, read.hir_id)?;
            reads.push(read.hir_id);
        }
        self.byte_slice_arrays.reads.extend(reads);
        local.ty = Some(P(utils::ty!("[&[u8]; {}]", values.len())));
        for value in values {
            **value = unwrap_cast_and_paren(value).clone();
        }
        Some(())
    }

    pub(super) fn infer_byte_slice_arrays(
        &mut self,
        program: &RustProgram<'tcx>,
        exposed: &FxHashSet<String>,
    ) {
        self.infer_static_tables(exposed);
        for &did in &program.functions {
            if self.tcx.item_name(did.to_def_id()).as_str() == "main" {
                self.try_argument_vector(did);
            }
        }
    }

    fn try_argument_vector(&mut self, did: LocalDefId) -> Option<()> {
        let tcx = self.tcx;
        let body = tcx.hir_body_owned_by(did);
        let hir::ExprKind::Block(block, _) = body.value.kind else { return None };
        let hir::StmtKind::Let(local) = block.stmts.first()?.kind else { return None };
        let hir::PatKind::Binding(_, storage, _, _) = local.pat.kind else { return None };
        let typeck = tcx.typeck(did);
        let ty::Adt(vector, _) = typeck.node_type(storage).kind() else { return None };
        let hir::ExprKind::Call(constructor, []) = local.init?.kind else { return None };
        let hir::ExprKind::Path(ref qpath) = constructor.kind else { return None };
        let constructor = typeck.qpath_res(qpath, constructor.hir_id).opt_def_id()?;
        if tcx.item_name(vector.did()).as_str() != "Vec"
            || tcx.item_name(constructor).as_str() != "new"
        {
            return None;
        }

        let mut argument = None;
        let mut has_buffers = false;
        let mut terminated = false;
        for path in path_uses(tcx, Res::Local(storage)) {
            let expr = parent_expr(tcx, path)?;
            let hir::ExprKind::MethodCall(method, receiver, args, _) = expr.kind else {
                return None;
            };
            if receiver.hir_id != path {
                return None;
            }
            match (method.ident.as_str(), args) {
                ("len", []) => {}
                ("push", [value]) if hir_is_null_like_ptr_arg(tcx, value) && !terminated => {
                    terminated = true;
                }
                ("push", [value]) if !terminated => {
                    let hir::ExprKind::MethodCall(method, string, [], _) = value.kind else {
                        return None;
                    };
                    let ty::Adt(adt, _) = typeck.expr_ty(string).kind() else { return None };
                    if method.ident.as_str() != "into_raw"
                        || tcx.item_name(adt.did()).as_str() != "CString"
                    {
                        return None;
                    }
                    has_buffers = true;
                }
                ("as_mut_ptr", []) if argument.is_none() => {
                    let mut call = parent_expr(tcx, expr.hir_id)?;
                    if let hir::ExprKind::Cast(..) = call.kind {
                        call = parent_expr(tcx, call.hir_id)?;
                    }
                    let hir::ExprKind::Call(_, [_, arg]) = call.kind else { return None };
                    if hir_unwrap_casts(arg).hir_id != expr.hir_id {
                        return None;
                    }
                    argument = Some((hir_called_local_fn(tcx, call)?, arg.hir_id));
                }
                _ => return None,
            }
        }
        let (callee, arg) = argument?;
        if !has_buffers {
            return None;
        }
        let mut pending = ByteSliceArrays::default();
        pending.record_parameter(self, callee)?;
        if !pending.executions.is_empty() {
            if !terminated {
                return None;
            }
            self.bytemuck.set(true);
        }
        for id in pending.borrowed_strings {
            self.ptr_kinds.insert(id, PtrKind::Slice(false));
        }
        let plan = &mut self.byte_slice_arrays;
        plan.storage.insert(storage);
        plan.parameters.extend(pending.parameters);
        plan.calls.insert(arg, storage);
        plan.reads.extend(pending.reads);
        plan.suffixes.extend(pending.suffixes);
        plan.saved_strings.extend(pending.saved_strings);
        plan.replacements.extend(pending.replacements);
        plan.executions.extend(pending.executions);
        plan.split_statements.extend(pending.split_statements);
        Some(())
    }
}
