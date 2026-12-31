use rustc_hash::{FxHashMap, FxHashSet};
use rustc_hir::{self as hir, HirId, def::DefKind};
use rustc_middle::{
    mir::{
        Const, ConstOperand, ConstValue, Operand, Place, RETURN_PLACE, Rvalue, Statement,
        StatementKind, Terminator, TerminatorKind,
        interpret::{GlobalAlloc, Scalar},
    },
    ty::{TyCtxt, TyKind},
};
use rustc_span::def_id::LocalDefId;

type StaticSources = Vec<FxHashSet<LocalDefId>>;

// Map resolved local calls once, then walk backwards from each static's
// users. A guard must not enclose a call that needs a conflicting guard.
#[derive(Default)]
pub(crate) struct Calls {
    callers: FxHashMap<LocalDefId, Vec<HirId>>,
    control: FxHashSet<HirId>,
}

impl Calls {
    pub(crate) fn record(&mut self, tcx: TyCtxt<'_>, expr: &hir::Expr<'_>) {
        let target = match expr.kind {
            hir::ExprKind::Ret(..)
            | hir::ExprKind::Break(..)
            | hir::ExprKind::Continue(..)
            | hir::ExprKind::Yield(..) => {
                self.control.extend(
                    tcx.hir_parent_id_iter(expr.hir_id)
                        .take_while(|p| p.owner == expr.hir_id.owner),
                );
                return;
            }
            hir::ExprKind::Call(callee, _) => {
                let TyKind::FnDef(def, _) = *tcx.typeck(expr.hir_id.owner).expr_ty(callee).kind()
                else {
                    return;
                };
                def
            }
            hir::ExprKind::MethodCall(..) => {
                let Some(def) = tcx
                    .typeck(expr.hir_id.owner)
                    .type_dependent_def_id(expr.hir_id)
                else {
                    return;
                };
                def
            }
            _ => return,
        };
        if let Some(def) = target.as_local() {
            self.callers.entry(def).or_default().push(expr.hir_id);
        }
    }

    fn containing_calls(&self, tcx: TyCtxt<'_>, mut pending: Vec<LocalDefId>) -> FxHashSet<HirId> {
        let mut seen = FxHashSet::default();
        let mut expressions = FxHashSet::default();
        while let Some(def) = pending.pop() {
            if seen.insert(def)
                && let Some(calls) = self.callers.get(&def)
            {
                for &id in calls {
                    pending.push(id.owner.def_id);
                    expressions.insert(id);
                    expressions.extend(
                        tcx.hir_parent_id_iter(id)
                            .take_while(|p| p.owner == id.owner),
                    );
                }
            }
        }
        expressions
    }

    pub(crate) fn scopes<'tcx>(
        &self,
        tcx: TyCtxt<'tcx>,
        uses: &[(&hir::Expr<'tcx>, bool)],
    ) -> Option<Scopes> {
        let mut scopes = Scopes::default();
        let writers = self.containing_calls(
            tcx,
            uses.iter()
                .filter(|(_, m)| *m)
                .map(|(e, _)| e.hir_id.owner.def_id)
                .collect(),
        );
        let users = self.containing_calls(
            tcx,
            uses.iter().map(|(e, _)| e.hir_id.owner.def_id).collect(),
        );

        for &(expr, mutable) in uses {
            let binding = match borrow_extent(expr, tcx) {
                Extent::Escapes => return None,
                Extent::Local(binding) => binding,
                Extent::Temporary => {
                    scopes.check_access(tcx, expr, if mutable { &users } else { &writers })?;
                    continue;
                }
            };
            // Keep the owner borrowed for all uses of its local view.
            // No access may replace the storage later in that scope.
            let owner = expr.hir_id.owner.def_id;
            let typeck = tcx.typeck(expr.hir_id.owner);
            let source = match expr.kind {
                hir::ExprKind::MethodCall(_, receiver, ..) if !mutable => receiver,
                hir::ExprKind::AddrOf(hir::BorrowKind::Ref, _, target) => target,
                _ => return None,
            };
            if !typeck.expr_ty(source).is_adt() || !matches!(tcx.def_kind(owner), DefKind::Fn) {
                return None;
            }
            let hir::ExprKind::Block(body, _) = tcx.hir_body_owned_by(owner).value.kind else {
                return None;
            };
            // A block-local copy can finish before the next operation on
            // the owner. Assigned parameters need a shorter-lived shadow
            // local so the view need not outlive the incoming argument.
            let mut scope = body.hir_id;
            if let hir::Node::Param(..) = tcx.parent_hir_node(binding)
                && let hir::Node::Pat(hir::Pat {
                    kind: hir::PatKind::Binding(_, _, ident, None),
                    ..
                }) = tcx.hir_node(binding)
            {
                scopes.shadows.entry(scope).or_default().insert(ident.name);
            } else if let Some(block) = tcx.hir_parent_iter(binding).find_map(|(_, node)| {
                if let hir::Node::Block(block) = node {
                    Some(block)
                } else {
                    None
                }
            }) && !self.control.contains(&block.hir_id)
            {
                scope = block.hir_id;
            }
            let result = if scope == body.hir_id {
                tcx.fn_sig(owner)
                    .instantiate_identity()
                    .skip_binder()
                    .output()
            } else {
                typeck.node_type(scope)
            };
            if super::transformation::ty_contains_ref_or_raw_ptr(result) {
                return None;
            }
            let mut exclusive = mutable;
            for (other, changed) in uses {
                if other.hir_id.owner.def_id == owner
                    && *changed
                    && other.hir_id != expr.hir_id
                    && tcx.hir_parent_id_iter(other.hir_id).any(|id| id == scope)
                {
                    if other.span.hi() > expr.span.lo() || mutable {
                        return None;
                    }
                    exclusive = true;
                }
            }
            let conflicts = if exclusive { &users } else { &writers };
            if conflicts.contains(&scope) {
                return None;
            }
            scopes.blocks.insert(scope);
        }
        Some(scopes)
    }
}

#[derive(Default)]
pub(crate) struct Scopes {
    pub blocks: FxHashSet<HirId>,
    pub shadows: FxHashMap<HirId, FxHashSet<rustc_span::Symbol>>,
    pub release: FxHashSet<HirId>,
    pub assignments: FxHashMap<HirId, String>,
}

impl Scopes {
    fn check_access<'tcx>(
        &mut self,
        tcx: TyCtxt<'tcx>,
        expr: &hir::Expr<'tcx>,
        conflicts: &FxHashSet<HirId>,
    ) -> Option<()> {
        use hir::ExprKind as E;
        let mut child = expr;
        // The AST visitor can keep an embedded if's condition and branch
        // results under the enclosing expression's guard. Follow those
        // edges too, so a reentrant branch releases any copied sibling.
        for candidate in std::iter::successors(Some(expr), |child| {
            match tcx.parent_hir_node(child.hir_id) {
                hir::Node::Expr(parent) => Some(parent),
                hir::Node::Block(block)
                    if block.expr.is_some_and(|tail| tail.hir_id == child.hir_id) =>
                {
                    let block_expr = utils::hir::parent_expr(tcx, block.hir_id)?;
                    let parent = utils::hir::parent_expr(tcx, block_expr.hir_id)?;
                    matches!(parent.kind, E::If(..)).then_some(parent)
                }
                _ => None,
            }
        }) {
            // An if-let pattern can bind a view used by the branch. It
            // cannot be moved into a closure returning only a boolean.
            if matches!(candidate.kind, E::Let(..)) {
                return None;
            }
            if matches!(candidate.kind, E::Ret(..) | E::Match(..)) {
                break;
            }
            if conflicts.contains(&candidate.hir_id) {
                if let E::Assign(lhs, rhs, _) | E::AssignOp(_, lhs, rhs) = candidate.kind
                    && !conflicts.contains(&lhs.hir_id)
                {
                    // Rust evaluates the RHS first for ordinary assignments
                    // and primitive compound assignments.
                    let typeck = tcx.typeck(candidate.hir_id.owner);
                    if matches!(candidate.kind, E::AssignOp(..))
                        && !typeck.expr_ty(lhs).is_primitive()
                    {
                        return None;
                    }
                    // Keep the original coercions, e.g. Box<[T; N]> to Box<[T]>.
                    let mut ty = String::new();
                    utils::ir::format_mir_ty(&mut ty, typeck.expr_ty_adjusted(rhs), tcx).ok()?;
                    self.assignments.insert(candidate.hir_id, ty);
                } else if child.hir_id != candidate.hir_id
                    && matches!(
                        candidate.kind,
                        E::Call(..) | E::MethodCall(..) | E::Binary(..) | E::Index(..) | E::If(..)
                    )
                    && !super::transformation::ty_contains_ref_or_raw_ptr(
                        tcx.typeck(child.hir_id.owner).expr_ty_adjusted(child),
                    )
                    && (!child.is_syntactic_place_expr()
                        || super::transformation::is_copy_expr(tcx, child))
                {
                    self.release
                        .insert(utils::hir::unwrap_drop_temps(child).hir_id);
                } else {
                    return None;
                }
                break;
            }
            if matches!(candidate.kind, E::Assign(..) | E::AssignOp(..)) {
                break;
            }
            child = candidate;
        }
        Some(())
    }
}

// A return or a store outside a local binding outlives a scoped
// thread-local borrow. Follow only the base of a projection.
enum Extent {
    Temporary,
    Local(HirId),
    Escapes,
}

fn borrow_extent<'tcx>(mut expr: &hir::Expr<'tcx>, tcx: TyCtxt<'tcx>) -> Extent {
    use hir::ExprKind as E;
    if !matches!(expr.kind, E::AddrOf(..) | E::MethodCall(..)) {
        return Extent::Temporary;
    }
    let typeck = tcx.typeck(expr.hir_id.owner);
    // Standard methods returning the entire owner (e.g. Option::take)
    // transfer its element lifetimes, not the implicit receiver borrow.
    if let E::MethodCall(_, receiver, ..) = expr.kind
        && typeck.expr_ty(receiver).is_adt()
        && typeck.expr_ty(receiver) == typeck.expr_ty(expr)
    {
        return Extent::Temporary;
    }
    let has_lifetime = |expr| {
        typeck
            .expr_ty(expr)
            .walk()
            .chain(typeck.expr_ty_adjusted(expr).walk())
            .any(|arg| arg.as_region().is_some())
    };
    for (id, node) in tcx.hir_parent_iter(expr.hir_id) {
        if let hir::Node::Block(block) = node
            && block.expr.is_some_and(|tail| tail.hir_id == expr.hir_id)
        {
            continue;
        }
        let hir::Node::Expr(parent) = node else {
            return match node {
                hir::Node::LetStmt(_) if has_lifetime(expr) => Extent::Local(id),
                hir::Node::Item(_) | hir::Node::ExprField(_) if has_lifetime(expr) => {
                    Extent::Escapes
                }
                _ => Extent::Temporary,
            };
        };
        match parent.kind {
            E::Ret(..) if has_lifetime(expr) => return Extent::Escapes,
            E::Assign(lhs, rhs, _) if rhs.hir_id == expr.hir_id && has_lifetime(expr) => {
                return utils::hir::local_id(lhs).map_or(Extent::Escapes, Extent::Local);
            }
            // A shared reference copied out of a record or table is
            // independent of the slot, unlike a borrow of that slot.
            E::Index(..) | E::Field(..)
                if matches!(
                    typeck.expr_ty(parent).kind(),
                    TyKind::Ref(_, _, hir::Mutability::Not)
                ) && !matches!(
                    utils::hir::parent_expr(tcx, parent.hir_id).map(|e| &e.kind),
                    Some(E::AddrOf(..))
                ) =>
            {
                return Extent::Temporary;
            }
            // A raw address can be reborrowed as a reference via `&*p` or `&mut *p`.
            E::Unary(hir::UnOp::Deref, _)
            | E::AddrOf(..)
            | E::DropTemps(..)
            | E::Block(..)
            | E::Field(..) => {}
            E::If(condition, ..) if condition.hir_id != expr.hir_id && has_lifetime(parent) => {}
            E::Index(base, ..) if base.hir_id == expr.hir_id => {}
            E::Call(..) | E::MethodCall(..) | E::Tup(..) if has_lifetime(parent) => {}
            _ => return Extent::Temporary,
        }
        expr = parent;
    }
    Extent::Temporary
}

pub(crate) fn statics_returned_by_non_raw_address(tcx: TyCtxt<'_>) -> FxHashSet<LocalDefId> {
    let mut result = FxHashSet::default();

    for def_id in tcx.hir_body_owners() {
        if !matches!(tcx.def_kind(def_id), DefKind::Fn) {
            continue;
        }

        let body = tcx.mir_drops_elaborated_and_const_checked(def_id).borrow();
        if body.local_decls[RETURN_PLACE].ty.is_raw_ptr() {
            continue;
        }

        let mut state = vec![FxHashSet::default(); body.local_decls.len()];
        loop {
            let mut changed = false;
            for block in body.basic_blocks.iter() {
                for stmt in &block.statements {
                    changed |= transfer_stmt(stmt, &mut state, tcx);
                }
                changed |= transfer_terminator(block.terminator(), &mut state, tcx);
            }
            if !changed {
                break;
            }
        }

        result.extend(state[RETURN_PLACE.index()].iter().copied());
    }

    result
}

fn transfer_stmt(stmt: &Statement<'_>, state: &mut StaticSources, tcx: TyCtxt<'_>) -> bool {
    let StatementKind::Assign(box (place, rvalue)) = &stmt.kind else {
        return false;
    };
    let Some(dst) = place.as_local() else {
        return false;
    };
    let src = rvalue_sources(rvalue, state, tcx);
    union_into(&mut state[dst.index()], src)
}

fn transfer_terminator(
    terminator: &Terminator<'_>,
    state: &mut StaticSources,
    tcx: TyCtxt<'_>,
) -> bool {
    let TerminatorKind::Call {
        func,
        args,
        destination,
        ..
    } = &terminator.kind
    else {
        return false;
    };
    if !is_transparent_call(func, tcx) {
        return false;
    }
    let Some(dst) = destination.as_local() else {
        return false;
    };
    let Some(arg) = args.first() else {
        return false;
    };
    let src = operand_sources(&arg.node, state, tcx);
    union_into(&mut state[dst.index()], src)
}

fn rvalue_sources(
    rvalue: &Rvalue<'_>,
    state: &StaticSources,
    tcx: TyCtxt<'_>,
) -> FxHashSet<LocalDefId> {
    match rvalue {
        Rvalue::Use(operand) | Rvalue::Cast(_, operand, _) => operand_sources(operand, state, tcx),
        Rvalue::CopyForDeref(place) => place_sources(*place, state),
        Rvalue::Ref(_, _, place) | Rvalue::RawPtr(_, place) => reborrow_sources(*place, state),
        Rvalue::ThreadLocalRef(def_id) => def_id.as_local().into_iter().collect(),
        Rvalue::Aggregate(_, operands) => {
            let mut sources = FxHashSet::default();
            for operand in operands {
                union_into(&mut sources, operand_sources(operand, state, tcx));
            }
            sources
        }
        _ => FxHashSet::default(),
    }
}

fn operand_sources(
    operand: &Operand<'_>,
    state: &StaticSources,
    tcx: TyCtxt<'_>,
) -> FxHashSet<LocalDefId> {
    match operand {
        Operand::Copy(place) | Operand::Move(place) => place_sources(*place, state),
        Operand::Constant(box constant) => constant_static(constant, tcx)
            .into_iter()
            .collect::<FxHashSet<_>>(),
    }
}

fn place_sources(place: Place<'_>, state: &StaticSources) -> FxHashSet<LocalDefId> {
    if place.is_indirect_first_projection() {
        FxHashSet::default()
    } else {
        state[place.local.index()].clone()
    }
}

fn reborrow_sources(place: Place<'_>, state: &StaticSources) -> FxHashSet<LocalDefId> {
    // Static addresses can lower to a constant pointer local followed by `&*p`.
    // Preserve that source without treating ordinary deref copies as transparent.
    state[place.local.index()].clone()
}

fn constant_static(constant: &ConstOperand<'_>, tcx: TyCtxt<'_>) -> Option<LocalDefId> {
    if let Const::Val(ConstValue::Scalar(Scalar::Ptr(ptr, _)), _) = constant.const_
        && let GlobalAlloc::Static(def_id) = tcx.global_alloc(ptr.provenance.alloc_id())
    {
        def_id.as_local()
    } else {
        None
    }
}

fn is_transparent_call(func: &Operand<'_>, tcx: TyCtxt<'_>) -> bool {
    let Operand::Constant(box constant) = func else {
        return false;
    };
    let Const::Val(ConstValue::ZeroSized, ty) = constant.const_ else {
        return false;
    };
    let TyKind::FnDef(def_id, _) = ty.kind() else {
        return false;
    };
    let name: Vec<_> = tcx
        .def_path(*def_id)
        .data
        .into_iter()
        .map(|data| data.to_string())
        .collect();
    let seg = |i: usize| name.get(i).map(|s| s.as_str()).unwrap_or_default();
    matches!(
        (seg(0), seg(1), seg(2), seg(3)),
        ("option" | "result", _, "unwrap" | "expect", _)
    )
}

fn union_into(dst: &mut FxHashSet<LocalDefId>, src: FxHashSet<LocalDefId>) -> bool {
    let mut changed = false;
    for def_id in src {
        changed |= dst.insert(def_id);
    }
    changed
}
