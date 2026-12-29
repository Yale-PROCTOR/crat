use rustc_ast::LitKind;
use rustc_hash::{FxHashMap, FxHashSet};
use rustc_hir::{
    def::{DefKind, Res},
    *,
};
use rustc_middle::ty::{TyCtxt, TyKind};
use rustc_span::{
    Symbol,
    def_id::{DefId, LocalDefId},
};

pub fn unwrap_drop_temps<'a, 'tcx>(expr: &'a Expr<'tcx>) -> &'a Expr<'tcx> {
    if let ExprKind::DropTemps(e) = expr.kind {
        unwrap_drop_temps(e)
    } else {
        expr
    }
}

/// peels field/index projections off a place expression, returning its base.
pub fn lhs_base<'a, 'tcx>(expr: &'a Expr<'tcx>) -> &'a Expr<'tcx> {
    if let ExprKind::Field(l, _) | ExprKind::Index(l, _, _) = expr.kind {
        lhs_base(l)
    } else {
        expr
    }
}

/// whether `expr` is (part of) the left-hand side of an assignment.
pub fn is_lhs<'tcx>(mut expr: &Expr<'tcx>, tcx: TyCtxt<'tcx>) -> bool {
    for (_, parent) in tcx.hir_parent_iter(expr.hir_id) {
        let Node::Expr(parent) = parent else { return false };
        match parent.kind {
            ExprKind::Assign(l, _, _) | ExprKind::AssignOp(_, l, _) if l.hir_id == expr.hir_id => {
                return true;
            }
            ExprKind::Field(_, _) => {}
            ExprKind::Index(l, _, _) if l.hir_id == expr.hir_id => {}
            _ => return false,
        }
        expr = parent;
    }
    panic!()
}

pub fn local_id(expr: &Expr<'_>) -> Option<HirId> {
    if let ExprKind::Path(QPath::Resolved(_, path)) = expr.kind
        && let Res::Local(id) = path.res
    {
        return Some(id);
    }
    None
}

pub fn parent_expr(tcx: TyCtxt<'_>, id: HirId) -> Option<&Expr<'_>> {
    let Node::Expr(expr) = tcx.parent_hir_node(id) else { return None };
    Some(expr)
}

pub fn foreign_name(tcx: TyCtxt<'_>, call: &Expr<'_>) -> Option<rustc_span::Symbol> {
    let def = called_function(call)?;
    tcx.is_foreign_item(def).then(|| tcx.item_name(def))
}

pub fn foreign_c_symbol(tcx: TyCtxt<'_>, callee: DefId) -> Option<Symbol> {
    (tcx.is_foreign_item(callee)
        && matches!(
            tcx.fn_sig(callee)
                .instantiate_identity()
                .skip_binder()
                .abi
                .name(),
            "C" | "C-unwind" | "system" | "system-unwind"
        ))
    .then(|| {
        tcx.codegen_fn_attrs(callee)
            .link_name
            .unwrap_or_else(|| tcx.item_name(callee))
    })
}

fn constant_integer(tcx: TyCtxt<'_>, res: Res) -> Option<i128> {
    let Res::Def(DefKind::Const, def_id) = res else { return None };
    let int = tcx.const_eval_poly(def_id).ok()?.try_to_scalar_int()?;
    Some(int.to_int(int.size()))
}

pub fn eval_to_int(expr: &Expr<'_>, tcx: TyCtxt<'_>) -> Option<i32> {
    match &expr.kind {
        ExprKind::Lit(lit) => match &lit.node {
            rustc_ast::LitKind::Int(value, _) => Some(value.0 as i32),
            _ => None,
        },
        ExprKind::Path(QPath::Resolved(_, path)) => {
            constant_integer(tcx, path.res).map(|value| value as i32)
        }
        ExprKind::Cast(e, _) => eval_to_int(e, tcx),
        ExprKind::DropTemps(e) => eval_to_int(e, tcx),
        _ => None,
    }
}

// C2Rust can retain NULL as a named pointer constant. Compare all
// pointer bits before narrowing, even on targets with 32-bit C ints.
pub fn is_null_constant(tcx: TyCtxt<'_>, e: &Expr<'_>) -> bool {
    let ExprKind::Path(QPath::Resolved(_, path)) = e.kind else { return false };
    let Res::Def(DefKind::Const, def) = path.res else { return false };
    let ty = tcx.type_of(def).instantiate_identity();
    (ty.is_raw_ptr() || ty.is_integral()) && constant_integer(tcx, path.res) == Some(0)
}

pub fn is_null_pointer(tcx: TyCtxt<'_>, e: &Expr<'_>) -> bool {
    if is_null_constant(tcx, e) {
        return true;
    }
    if let ExprKind::Call(f, []) = e.kind
        && let TyKind::FnDef(def, _) = tcx.typeck(f.hir_id.owner).expr_ty(f).kind()
    {
        return tcx.crate_name(def.krate).as_str() == "core"
            && matches!(tcx.item_name(*def).as_str(), "null_mut" | "null");
    }
    matches!(e.kind, ExprKind::Lit(lit) if matches!(lit.node, LitKind::Int(v, _) if v.0 == 0))
}

fn return_parts<'a>(body: &'a Body<'a>) -> Option<(&'a [Stmt<'a>], &'a Expr<'a>)> {
    let ExprKind::Block(block, _) = body.value.kind else { return None };
    let (stmts, tail) = if let Some(tail) = block.expr {
        (block.stmts, tail)
    } else {
        let (last, stmts) = block.stmts.split_last()?;
        let StmtKind::Semi(tail) = last.kind else { return None };
        (stmts, tail)
    };
    let value = if let ExprKind::Ret(Some(v)) = tail.kind {
        v
    } else {
        tail
    };
    Some((stmts, value))
}

// Split off the check immediately preceding the returned pointer. Each caller
// verifies the initialization, the precise failure condition and its exit.
pub fn allocation_check<'a>(
    body: &'a Body<'a>,
) -> Option<(&'a [Stmt<'a>], HirId, &'a Expr<'a>, &'a Block<'a>)> {
    let (stmts, result) = return_parts(body)?;
    let (guard, init) = stmts.split_last()?;
    let StmtKind::Expr(guard) = guard.kind else { return None };
    let ExprKind::If(cond, failure, None) = guard.kind else { return None };
    let ExprKind::Block(failure, _) = failure.kind else { return None };
    Some((init, local_id(result)?, unwrap_drop_temps(cond), failure))
}

pub fn tests_null(e: &Expr<'_>, ptr: HirId) -> bool {
    matches!(unwrap_drop_temps(e).kind, ExprKind::MethodCall(m, value, [], _)
        if m.ident.as_str() == "is_null" && local_id(value) == Some(ptr))
}

fn pointer_cast_source<'a>(tcx: TyCtxt<'_>, mut e: &'a Expr<'a>) -> &'a Expr<'a> {
    while let ExprKind::Cast(value, _) = e.kind
        && tcx.typeck(e.hir_id.owner).expr_ty(e).is_raw_ptr()
    {
        e = value;
    }
    e
}

fn called_function(e: &Expr<'_>) -> Option<DefId> {
    let ExprKind::Call(f, _) = e.kind else { return None };
    let ExprKind::Path(QPath::Resolved(_, path)) = f.kind else { return None };
    let Res::Def(DefKind::Fn, did) = path.res else { return None };
    Some(did)
}

fn failure_exits(tcx: TyCtxt<'_>, failure: &Block<'_>) -> bool {
    let exit = match (failure.stmts, failure.expr) {
        (
            [
                Stmt {
                    kind: StmtKind::Semi(e),
                    ..
                },
            ],
            None,
        ) => *e,
        ([], Some(e)) => e,
        _ => return false,
    };
    let ExprKind::Call(_, []) = exit.kind else { return false };
    let Some(did) = called_function(exit) else { return false };
    if tcx.typeck(exit.hir_id.owner).expr_ty(exit).is_never() {
        return true;
    }
    // C helpers sometimes discard the never type of a terminating call.
    let Some(id) = did.as_local() else { return false };
    if tcx.hir_maybe_body_owned_by(id).is_none() {
        return false;
    }
    let mir = tcx.mir_drops_elaborated_and_const_checked(id);
    !mir.is_stolen()
        && !mir.borrow().basic_blocks.iter().any(|b| {
            matches!(
                b.terminator().kind,
                rustc_middle::mir::TerminatorKind::Return
            )
        })
}

// Points-to analysis only needs fresh storage. Replacing the allocation also
// needs its size and layout, so keep that stronger test in forwarding_allocator.
pub fn returns_fresh_allocation(tcx: TyCtxt<'_>, mut did: LocalDefId) -> bool {
    let mut seen = FxHashSet::default();
    while seen.insert(did) {
        if forwarding_allocator(tcx, did) {
            return true;
        }
        let Some(body) = tcx.hir_maybe_body_owned_by(did) else { return false };
        let Some((_, result)) = return_parts(body) else { return false };
        let sig = tcx.fn_sig(did).instantiate_identity().skip_binder();
        if !sig.inputs().iter().all(|ty| ty.is_integral())
            || !sig.output().is_raw_ptr()
            || tcx
                .hir_owner_nodes(result.hir_id.owner)
                .nodes
                .iter()
                .any(|node| {
                    matches!(node.node, Node::Expr(e) if matches!(e.kind,
                    ExprKind::Ret(Some(value)) if value.hir_id != result.hir_id))
                })
        {
            return false;
        }
        let call = if let Some(([stmt], ptr, test, failure)) = allocation_check(body) {
            let StmtKind::Let(local) = stmt.kind else { return false };
            if local.pat.hir_id != ptr || !tests_null(test, ptr) || !failure_exits(tcx, failure) {
                return false;
            }
            let Some(init) = local.init else { return false };
            init
        } else {
            result
        };
        let Some(callee) = called_function(pointer_cast_source(tcx, call)) else { return false };
        if let Some(symbol) = foreign_c_symbol(tcx, callee) {
            return matches!(symbol.as_str(), "malloc" | "calloc" | "aligned_alloc");
        }
        let Some(local) = callee.as_local() else { return false };
        did = local;
    }
    false
}

// Only calls that cannot reuse an existing allocation are fresh.
pub fn forwarding_allocator(tcx: TyCtxt<'_>, did: LocalDefId) -> bool {
    checked_forwarder(tcx, did, false)
}

pub fn forwarding_reallocator(tcx: TyCtxt<'_>, did: LocalDefId) -> bool {
    checked_forwarder(tcx, did, true)
}

// A wrapper can pass malloc's result through a null check, or call a
// checked reallocarray with a null base or the caller's original pointer.
fn checked_forwarder(tcx: TyCtxt<'_>, did: LocalDefId, resize: bool) -> bool {
    use ExprKind as E;
    let Some(body) = tcx.hir_maybe_body_owned_by(did) else { return false };
    let Some(([], call)) = return_parts(body) else { return false };
    let E::Call(_, args) = call.kind else { return false };
    let types = tcx.typeck(did);
    let (base_param, sizes) = match body.params {
        [base, _, _] if resize && types.node_type(base.pat.hir_id).is_raw_ptr() => {
            (Some(base.pat.hir_id), &body.params[1..])
        }
        params if !resize => (None, params),
        _ => return false,
    };
    if !types.expr_ty(call).is_raw_ptr()
        || !sizes
            .iter()
            .all(|p| types.node_type(p.pat.hir_id).is_usize())
    {
        return false;
    }
    let Some(check) =
        called_function(call).and_then(|f| tcx.hir_maybe_body_owned_by(f.as_local()?))
    else {
        return false;
    };
    let Some((init, ptr, mut cond, failure)) = allocation_check(check) else { return false };
    let foreign = |e| called_function(e).and_then(|f| foreign_c_symbol(tcx, f));
    match (sizes, args, check.params, init) {
        ([size], [alloc], [p], []) if p.pat.hir_id == ptr => {
            let alloc = pointer_cast_source(tcx, alloc);
            let E::Call(_, [bytes]) = alloc.kind else { return false };
            if foreign(alloc).is_none_or(|name| name.as_str() != "malloc")
                || local_id(bytes) != Some(size.pat.hir_id)
            {
                return false;
            }
        }
        ([n, size], [base, count, bytes], [p, a, b], [first]) => {
            let StmtKind::Let(local) = first.kind else { return false };
            let Some(alloc) = local.init else { return false };
            let alloc = pointer_cast_source(tcx, alloc);
            let E::Call(_, [old, x, y]) = alloc.kind else { return false };
            let valid_base = match base_param {
                Some(id) => local_id(base) == Some(id),
                None => is_null_pointer(tcx, pointer_cast_source(tcx, base)),
            };
            if !valid_base
                || local_id(count) != Some(n.pat.hir_id)
                || local_id(bytes) != Some(size.pat.hir_id)
                || local.pat.hir_id != ptr
                || foreign(alloc).is_none_or(|name| name.as_str() != "reallocarray")
                || local_id(pointer_cast_source(tcx, old)) != Some(p.pat.hir_id)
                || local_id(x) != Some(a.pat.hir_id)
                || local_id(y) != Some(b.pat.hir_id)
            {
                return false;
            }
            // A zero-sized resize of existing storage may return null.
            if let E::Binary(op, test, gate) = cond.kind
                && op.node == BinOpKind::And
            {
                let E::Binary(or, empty, nonempty) = gate.kind else { return false };
                let E::Binary(and, count, size) = nonempty.kind else { return false };
                let nonzero = |e: &Expr<'_>, id| {
                    matches!(e.kind, E::Binary(op, value, zero)
                        if op.node == BinOpKind::Ne && local_id(value) == Some(id)
                            && is_null_pointer(tcx, zero))
                };
                if or.node != BinOpKind::Or
                    || !tests_null(empty, p.pat.hir_id)
                    || and.node != BinOpKind::And
                    || !nonzero(count, a.pat.hir_id)
                    || !nonzero(size, b.pat.hir_id)
                {
                    return false;
                }
                cond = test;
            }
        }
        _ => return false,
    }
    tests_null(cond, ptr) && failure_exits(tcx, failure)
}

/// Recover the original option behind a nullable pointer reborrow.
/// Only absorb an identity conversion with a null fallback.
pub fn optional_reborrow<'a>(tcx: TyCtxt<'_>, e: &'a Expr<'a>) -> Option<&'a Expr<'a>> {
    fn strip<'a>(mut expr: &'a Expr<'a>) -> &'a Expr<'a> {
        while let ExprKind::Cast(inner, _) = expr.kind {
            expr = inner;
        }
        expr
    }
    let ExprKind::MethodCall(map, recv, [fallback, convert], _) = strip(e).kind else {
        return None;
    };
    if map.ident.as_str() != "map_or" || !is_null_pointer(tcx, strip(fallback)) {
        return None;
    }
    let ExprKind::Closure(closure) = convert.kind else { return None };
    let body = tcx.hir_body(closure.body);
    let [param] = body.params else { return None };
    if local_id(strip(body.value)) != Some(param.pat.hir_id) {
        return None;
    }
    let ExprKind::MethodCall(method, owner, [], _) = recv.kind else { return None };
    matches!(method.ident.as_str(), "as_deref_mut" | "as_deref").then_some(owner)
}

pub struct LocalValue<'tcx> {
    pub source: &'tcx Expr<'tcx>,
    pub reads: Vec<HirId>,
}

// Group uses in HIR evaluation order. Only direct assignments in the
// declaring block establish a new value. Callers check each read for escape.
pub fn local_values<'tcx>(
    tcx: TyCtxt<'tcx>,
    id: HirId,
    uses: &[HirId],
) -> Option<Vec<LocalValue<'tcx>>> {
    let Node::LetStmt(local) = tcx.parent_hir_node(id) else { return None };
    let Node::Stmt(decl) = tcx.parent_hir_node(local.hir_id) else { return None };
    if tcx
        .typeck(id.owner)
        .closure_min_captures
        .items()
        .any(|(_, vars)| vars.contains_key(&id))
    {
        return None;
    }
    let mut values = vec![];
    let mut source = local.init?;
    let mut reads = vec![];
    for &path in uses {
        if let Some(expr) = parent_expr(tcx, path)
            && let ExprKind::Assign(lhs, rhs, _) = expr.kind
            && lhs.hir_id == path
        {
            let Node::Stmt(stmt) = tcx.parent_hir_node(expr.hir_id) else { return None };
            if tcx.parent_hir_id(stmt.hir_id) != tcx.parent_hir_id(decl.hir_id) {
                return None;
            }
            values.push(LocalValue { source, reads });
            source = rhs;
            reads = vec![];
        } else {
            reads.push(path);
        }
    }
    values.push(LocalValue { source, reads });
    Some(values)
}

#[derive(Default)]
pub struct Uses<'tcx> {
    pub locals: FxHashMap<HirId, Vec<HirId>>,
    pub fields: Vec<&'tcx Expr<'tcx>>,
}

impl<'tcx> intravisit::Visitor<'tcx> for Uses<'tcx> {
    fn visit_expr(&mut self, e: &'tcx Expr<'tcx>) {
        if let Some(binding) = local_id(e) {
            self.locals.entry(binding).or_default().push(e.hir_id);
        } else if matches!(e.kind, ExprKind::Field(..)) {
            self.fields.push(e);
        }
        intravisit::walk_expr(self, e);
    }
}

impl<'tcx> Uses<'tcx> {
    pub fn collect(tcx: TyCtxt<'tcx>) -> Self {
        let mut uses = Self::default();
        for owner in tcx.hir_body_owners() {
            intravisit::Visitor::visit_body(&mut uses, tcx.hir_body_owned_by(owner));
        }
        uses
    }
}
