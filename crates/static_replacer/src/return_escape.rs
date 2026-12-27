use rustc_hash::FxHashSet;
use rustc_hir::{self as hir, def::DefKind};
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

// A slice or cursor stored by a statement cannot borrow from a with_borrow
// closure that ends at the statement. Follow only the base of a projection.
pub(crate) fn borrow_stored_outside_statement<'tcx>(
    mut expr: &hir::Expr<'tcx>,
    tcx: TyCtxt<'tcx>,
) -> bool {
    use hir::ExprKind;
    if !matches!(expr.kind, ExprKind::AddrOf(..) | ExprKind::MethodCall(..)) {
        return false;
    }
    let typeck = tcx.typeck(expr.hir_id.owner);
    let has_lifetime = |expr| {
        typeck
            .expr_ty_adjusted(expr)
            .walk()
            .any(|arg| arg.as_region().is_some())
    };
    for (_, node) in tcx.hir_parent_iter(expr.hir_id) {
        if let hir::Node::Block(block) = node
            && block.expr.is_some_and(|tail| tail.hir_id == expr.hir_id)
        {
            continue;
        }
        let hir::Node::Expr(parent) = node else {
            return matches!(node, hir::Node::LetStmt(_)) && has_lifetime(expr);
        };
        match parent.kind {
            ExprKind::Assign(_, rhs, _) if rhs.hir_id == expr.hir_id => return has_lifetime(expr),
            // A raw address can be reborrowed as a reference via `&*p` or `&mut *p`.
            ExprKind::Unary(hir::UnOp::Deref, _)
            | ExprKind::AddrOf(..)
            | ExprKind::DropTemps(..)
            | ExprKind::Block(..)
            | ExprKind::Field(..) => {}
            ExprKind::If(condition, ..)
                if condition.hir_id != expr.hir_id && has_lifetime(parent) => {}
            ExprKind::Index(base, ..) if base.hir_id == expr.hir_id => {}
            ExprKind::Call(..) | ExprKind::MethodCall(..) if has_lifetime(parent) => {}
            _ => return false,
        }
        expr = parent;
    }
    false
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
