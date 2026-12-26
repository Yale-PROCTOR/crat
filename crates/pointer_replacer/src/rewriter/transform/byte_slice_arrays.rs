//! Keep NUL-terminated argument buffers owned by the caller and borrow both
//! levels of the array when every access reads an individual C string.

use super::*;

#[derive(Default)]
pub(super) struct ByteSliceArrays {
    pub(super) storage: FxHashSet<HirId>,
    pub(super) parameters: FxHashSet<HirId>,
    pub(super) calls: FxHashMap<HirId, HirId>,
    pub(super) reads: FxHashSet<HirId>,
}

fn path_uses(tcx: TyCtxt<'_>, target: Res) -> Vec<HirId> {
    struct Uses(Res, Vec<HirId>);
    impl<'tcx> Visitor<'tcx> for Uses {
        fn visit_expr(&mut self, expr: &'tcx hir::Expr<'tcx>) {
            if let hir::ExprKind::Path(hir::QPath::Resolved(_, path)) = expr.kind
                && path.res == self.0
            {
                self.1.push(expr.hir_id);
            }
            intravisit::walk_expr(self, expr);
        }
    }
    let mut uses = Uses(target, vec![]);
    if let Res::Local(binding) = target {
        uses.visit_body(tcx.hir_body_owned_by(binding.owner.def_id));
    } else {
        for owner in tcx.hir_body_owners() {
            uses.visit_body(tcx.hir_body_owned_by(owner));
        }
    }
    uses.1
}

fn parent_expr(tcx: TyCtxt<'_>, id: HirId) -> Option<&hir::Expr<'_>> {
    let hir::Node::Expr(expr) = tcx.parent_hir_node(id) else { return None };
    Some(expr)
}

// Accept direct loads passed to a const byte pointer or a printf string
// argument. Replacing a slot, checking a null pointer or letting a pointer
// escape needs a different representation.
fn string_read(tcx: TyCtxt<'_>, path: HirId) -> Option<HirId> {
    let mut read = parent_expr(tcx, path)?;
    if let hir::ExprKind::MethodCall(method, base, [_], _) = read.kind
        && matches!(method.ident.as_str(), "offset" | "add")
        && base.hir_id == path
    {
        read = parent_expr(tcx, read.hir_id)?;
    }
    let hir::ExprKind::Unary(hir::UnOp::Deref, _) = read.kind else { return None };
    let call = parent_expr(tcx, read.hir_id)?;
    let hir::ExprKind::Call(_, args) = call.kind else { return None };
    if hir_called_local_fn(tcx, call).is_some() {
        return None;
    }
    let ty = tcx.typeck(path.owner).expr_ty_adjusted(read);
    let readonly =
        matches!(ty.kind(), ty::RawPtr(inner, Mutability::Not) if *inner == tcx.types.i8);
    if readonly {
        return Some(read.hir_id);
    }
    // A variadic argument has no const qualifier. Only accept literal
    // formats whose conversions all read narrow strings.
    if hir_call_matches_foreign_name(tcx, call, "printf")
        && let hir::ExprKind::Lit(lit) = hir_unwrap_casts(args.first()?).kind
        && let LitKind::ByteStr(bytes, _) = &lit.node
        && bytes
            .split(|b| *b == b'%')
            .skip(1)
            .all(|spec| spec.starts_with(b"s"))
    {
        return Some(read.hir_id);
    }
    None
}

impl<'tcx> TransformVisitor<'_, 'tcx> {
    pub(super) fn infer_byte_slice_arrays(&mut self, program: &RustProgram<'tcx>) {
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
                ("push", [value]) if hir_is_null_like_ptr_arg(tcx, value) => {}
                ("push", [value]) => {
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
        let param = callee_input_param_binding(tcx, callee, 1)?;
        let sig = self.sig_decs.data.get(&callee)?;
        let ty::RawPtr(inner, _) = tcx.typeck(callee).node_type(param).kind() else { return None };
        if !has_buffers
            || sig.signature_locked
            || sig.input_decs[1] != Some(PtrKind::Slice(false))
            || !matches!(inner.kind(), ty::RawPtr(byte, _) if *byte == tcx.types.i8)
        {
            return None;
        }
        let reads = path_uses(tcx, Res::Local(param))
            .into_iter()
            .map(|path| string_read(tcx, path))
            .collect::<Option<Vec<_>>>()?;
        // A second caller may have only a raw pointer array available.
        if reads.is_empty() || path_uses(tcx, Res::Def(DefKind::Fn, callee.to_def_id())).len() != 1
        {
            return None;
        }
        let plan = &mut self.byte_slice_arrays;
        plan.storage.insert(storage);
        plan.parameters.insert(param);
        plan.calls.insert(arg, storage);
        plan.reads.extend(reads);
        Some(())
    }
}
