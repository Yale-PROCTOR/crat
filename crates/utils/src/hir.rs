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

pub fn return_parts<'a>(body: &'a Body<'a>) -> Option<(&'a [Stmt<'a>], &'a Expr<'a>)> {
    block_result(body.value)
}

pub fn block_result<'a>(expr: &'a Expr<'a>) -> Option<(&'a [Stmt<'a>], &'a Expr<'a>)> {
    let ExprKind::Block(block, _) = expr.kind else { return None };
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

pub fn called_function(e: &Expr<'_>) -> Option<DefId> {
    let ExprKind::Call(f, _) = e.kind else { return None };
    let ExprKind::Path(QPath::Resolved(_, path)) = f.kind else { return None };
    let Res::Def(DefKind::Fn, did) = path.res else { return None };
    Some(did)
}

fn failure_handler(tcx: TyCtxt<'_>, failure: &Block<'_>) -> Option<DefId> {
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
        _ => return None,
    };
    let ExprKind::Call(_, []) = exit.kind else { return None };
    let did = called_function(exit)?;
    if tcx.typeck(exit.hir_id.owner).expr_ty(exit).is_never() {
        return Some(did);
    }
    // C helpers sometimes discard the never type of a terminating call.
    let id = did.as_local()?;
    tcx.hir_maybe_body_owned_by(id)?;
    let mir = tcx.mir_drops_elaborated_and_const_checked(id);
    // A preceding analysis may already have consumed the unoptimized body.
    // Avoid requesting optimization ourselves while other passes still need it.
    let unoptimized;
    let body = if mir.is_stolen() {
        tcx.optimized_mir(id)
    } else {
        unoptimized = mir.borrow();
        &unoptimized
    };
    body.basic_blocks
        .iter()
        .all(|b| {
            !matches!(
                b.terminator().kind,
                rustc_middle::mir::TerminatorKind::Return
            )
        })
        .then_some(did)
}

// Points-to analysis only needs fresh storage. Replacing the allocation also
// needs its size and layout, so keep that stronger test in forwarding_allocator.
pub fn returns_fresh_allocation(tcx: TyCtxt<'_>, mut did: LocalDefId) -> bool {
    let mut seen = FxHashSet::default();
    while seen.insert(did) {
        if forwarding_allocator(tcx, did) {
            return true;
        }
        let Some((call, _)) = forwarded_allocation(tcx, did) else { return false };
        let Some(callee) = called_function(call) else { return false };
        if let Some(symbol) = foreign_c_symbol(tcx, callee) {
            return matches!(symbol.as_str(), "malloc" | "calloc" | "aligned_alloc");
        }
        let Some(local) = callee.as_local() else { return false };
        did = local;
    }
    false
}

// The returned call may be preceded by size adjustments, or followed by a
// null check on a local. Its target still determines the allocation layout.
pub fn forwarded_allocation(
    tcx: TyCtxt<'_>,
    did: LocalDefId,
) -> Option<(&Expr<'_>, Option<HirId>)> {
    let body = tcx.hir_maybe_body_owned_by(did)?;
    let (_, result) = return_parts(body)?;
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
        return None;
    }
    if let Some(([stmt], ptr, test, failure)) = allocation_check(body) {
        let StmtKind::Let(local) = stmt.kind else { return None };
        if local.pat.hir_id != ptr || !tests_null(test, ptr) {
            return None;
        }
        failure_handler(tcx, failure)?;
        Some((pointer_cast_source(tcx, local.init?), Some(ptr)))
    } else {
        Some((pointer_cast_source(tcx, result), None))
    }
}

// Only calls that cannot reuse an existing allocation are fresh.
pub fn forwarding_allocator(tcx: TyCtxt<'_>, did: LocalDefId) -> bool {
    allocator_failure(tcx, did).is_some()
}

fn is_one(expr: &Expr<'_>) -> bool {
    matches!(expr.kind, ExprKind::Lit(l) if matches!(l.node, LitKind::Int(v, _) if v.0 == 1))
}

pub fn allocator_failure(tcx: TyCtxt<'_>, did: LocalDefId) -> Option<DefId> {
    checked_forwarder(tcx, did, false).or_else(|| {
        // A typed wrapper may choose the byte allocator when sizeof(T) == 1.
        // Resolve only the branch proved live, retaining its failure handler.
        let body = tcx.hir_maybe_body_owned_by(did)?;
        let [n] = body.params else { return None };
        let ([], result) = return_parts(body)? else { return None };
        let ExprKind::If(cond, yes, _) = result.kind else { return None };
        let ExprKind::Binary(op, size, one) = unwrap_drop_temps(cond).kind else { return None };
        let ExprKind::Call(f, []) = size.kind else { return None };
        let TyKind::FnDef(func, args) = tcx.typeck(did).expr_ty(f).kind() else { return None };
        if op.node != BinOpKind::Eq
            || !is_one(one)
            || !tcx.is_diagnostic_item(rustc_span::sym::mem_size_of, *func)
            || ![tcx.types.i8, tcx.types.u8].contains(&args.type_at(0))
        {
            return None;
        }
        let ([], call) = block_result(yes)? else { return None };
        let ExprKind::Call(_, [bytes]) = call.kind else { return None };
        (local_id(bytes)? == n.pat.hir_id).then_some(())?;
        checked_forwarder(tcx, called_function(call)?.as_local()?, false)
    })
}

// Verify the same length reaches both the fresh allocation and the copy.
// A buffer with exactly strlen(src) + 1 bytes owns its terminating NUL.
pub fn string_duplicate_failure(tcx: TyCtxt<'_>, did: LocalDefId) -> Option<DefId> {
    use ExprKind as E;
    let body = tcx.hir_maybe_body_owned_by(did)?;
    let [string] = body.params else { return None };
    let ([], duplicate) = return_parts(body)? else { return None };
    let E::Call(_, [src, count]) = duplicate.kind else { return None };
    let E::MethodCall(method, len, [one], _) = count.kind else { return None };
    let E::Call(_, [arg]) = len.kind else { return None };
    if method.ident.as_str() != "wrapping_add"
        || !is_one(one)
        || foreign_name(tcx, len)?.as_str() != "strlen"
        || local_id(src)? != string.pat.hir_id
        || local_id(arg)? != string.pat.hir_id
    {
        return None;
    }
    let copy = tcx.hir_maybe_body_owned_by(called_function(duplicate)?.as_local()?)?;
    let [data, size] = copy.params else { return None };
    let ([], result) = return_parts(copy)? else { return None };
    let call = pointer_cast_source(tcx, result);
    let E::Call(_, [dst, from, width]) = call.kind else { return None };
    let alloc = pointer_cast_source(tcx, dst);
    let E::Call(_, [bytes]) = alloc.kind else { return None };
    if foreign_name(tcx, call)?.as_str() != "memcpy"
        || local_id(pointer_cast_source(tcx, from))? != data.pat.hir_id
        || local_id(width)? != size.pat.hir_id
        || local_id(bytes)? != size.pat.hir_id
    {
        return None;
    }
    allocator_failure(tcx, called_function(alloc)?.as_local()?)
}

pub fn reallocator_failure(tcx: TyCtxt<'_>, did: LocalDefId) -> Option<DefId> {
    let body = tcx.hir_maybe_body_owned_by(did)?;
    checked_resize(tcx, body).or_else(|| checked_forwarder(tcx, did, true))
}

// A wrapper can pass malloc's result through a null check, or call a
// checked reallocarray with a null base or the caller's original pointer.
fn checked_forwarder(tcx: TyCtxt<'_>, did: LocalDefId, resize: bool) -> Option<DefId> {
    use ExprKind as E;
    let body = tcx.hir_maybe_body_owned_by(did)?;
    let Some(([], call)) = return_parts(body) else { return None };
    let E::Call(_, args) = call.kind else { return None };
    let types = tcx.typeck(did);
    let (base_param, sizes) = match body.params {
        [base, _, ..]
            if resize
                && body.params.len() <= 3
                && types.node_type(base.pat.hir_id).is_raw_ptr() =>
        {
            (Some(base.pat.hir_id), &body.params[1..])
        }
        params if !resize => (None, params),
        _ => return None,
    };
    if !types.expr_ty(call).is_raw_ptr()
        || !sizes.iter().all(|p| {
            let ty = types.node_type(p.pat.hir_id);
            ty.is_usize() || ((resize || sizes.len() == 2) && ty == tcx.types.isize)
        })
    {
        return None;
    }
    let callee = |call| tcx.hir_maybe_body_owned_by(called_function(call)?.as_local()?);
    let check = callee(call)?;
    let checked_result = |body: &Body<'_>| {
        let [p] = body.params else { return None };
        let Some(([], ptr, test, fail)) = allocation_check(body) else { return None };
        (p.pat.hir_id == ptr && tests_null(test, ptr)).then_some(())?;
        failure_handler(tcx, fail)
    };
    if let [alloc] = args
        && (resize || sizes.len() == 2)
    {
        forwards_array(tcx, body.params, alloc, resize)?;
        return checked_result(check);
    }
    if let ([size], [alloc]) = (sizes, args) {
        let alloc = pointer_cast_source(tcx, alloc);
        let E::Call(_, [bytes]) = alloc.kind else { return None };
        if local_id(bytes) != Some(size.pat.hir_id)
            || foreign_c_symbol(tcx, called_function(alloc)?)?.as_str() != "malloc"
        {
            return None;
        }
        return checked_result(check);
    }
    let ([n, size], [base, count, bytes], [_, _, _]) = (sizes, args, check.params) else {
        return None;
    };
    let valid_base = match base_param {
        Some(id) => local_id(base) == Some(id),
        None => is_null_pointer(tcx, pointer_cast_source(tcx, base)),
    };
    if !valid_base
        || local_id(count) != Some(n.pat.hir_id)
        || local_id(bytes) != Some(size.pat.hir_id)
    {
        return None;
    }
    // The null check can be factored out, as for malloc above.
    if !resize && let Some(([], guard)) = return_parts(check) {
        let E::Call(_, [alloc]) = guard.kind else { return None };
        forwards_array(tcx, check.params, alloc, true)?;
        return checked_result(callee(guard)?);
    }
    checked_resize(tcx, check)
}

fn checked_resize<'tcx>(tcx: TyCtxt<'tcx>, check: &'tcx Body<'tcx>) -> Option<DefId> {
    use ExprKind as E;
    let [p, dimensions @ ..] = check.params else { return None };
    if !tcx
        .typeck(p.hir_id.owner)
        .node_type(p.pat.hir_id)
        .is_raw_ptr()
    {
        return None;
    }
    let Some(([first], ptr, mut cond, failure)) = allocation_check(check) else { return None };
    let StmtKind::Let(local) = first.kind else { return None };
    let alloc = local.init?;
    if local.pat.hir_id != ptr || forwards_array(tcx, check.params, alloc, true).is_none() {
        return None;
    }
    // A zero-sized resize of existing storage may return null.
    if let E::Binary(op, test, gate) = cond.kind
        && op.node == BinOpKind::And
    {
        let E::Binary(or, empty, nonempty) = gate.kind else { return None };
        let nonzero = |e: &Expr<'_>, id| {
            matches!(e.kind, E::Binary(op, value, zero)
                if op.node == BinOpKind::Ne && local_id(value) == Some(id)
                    && is_null_pointer(tcx, zero))
        };
        let positive = match dimensions {
            [s] => nonzero(nonempty, s.pat.hir_id),
            [n, s] => matches!(nonempty.kind, E::Binary(and, count, size)
                if and.node == BinOpKind::And && nonzero(count, n.pat.hir_id) && nonzero(size, s.pat.hir_id)),
            _ => false,
        };
        if or.node != BinOpKind::Or || !tests_null(empty, p.pat.hir_id) || !positive {
            return None;
        }
        cond = test;
    }
    tests_null(cond, ptr).then_some(())?;
    failure_handler(tcx, failure)
}

// Preserve count and width through an optional integer conversion helper.
// Only the empty case may substitute a one-byte allocation.
fn forwards_array<'tcx>(
    tcx: TyCtxt<'tcx>,
    mut params: &'tcx [Param<'tcx>],
    alloc: &'tcx Expr<'tcx>,
    resize: bool,
) -> Option<()> {
    use ExprKind as E;
    let mut call = pointer_cast_source(tcx, alloc);
    let mut conversions = &[][..];
    if let Some(helper) = called_function(call)?
        .as_local()
        .and_then(|id| tcx.hir_maybe_body_owned_by(id))
    {
        let E::Call(_, args) = call.kind else { return None };
        if !args
            .iter()
            .map(local_id)
            .eq(params.iter().map(|p| Some(p.pat.hir_id)))
        {
            return None;
        }
        params = helper.params;
        (conversions, call) = return_parts(helper)?;
        // A comparison against the maximum of the unsigned cast type
        // is always true. constant_integer sign-extends all-one bits.
        let fits = |e: &Expr<'_>, op_kind| {
            let E::Binary(op, a, b) = e.kind else { return false };
            let (value, max) = if op_kind == BinOpKind::Le {
                (a, b)
            } else {
                (b, a)
            };
            let E::Cast(src, _) = value.kind else { return false };
            let E::Path(QPath::Resolved(_, path)) = max.kind else { return false };
            let tc = tcx.typeck(e.hir_id.owner);
            op.node == op_kind
                && local_id(src).is_some()
                && tc.expr_ty(value) == tc.expr_ty(max)
                && matches!(tc.expr_ty(max).kind(), TyKind::Uint(_))
                && constant_integer(tcx, path.res) == Some(-1)
        };
        if conversions.is_empty()
            && let E::If(test, pass, _) = call.kind
        {
            let test = unwrap_drop_temps(test);
            if !fits(test, BinOpKind::Le)
                && !matches!(test.kind, E::Binary(and,a,b)
                if and.node == BinOpKind::And && fits(a,BinOpKind::Le) && fits(b,BinOpKind::Le))
            {
                return None;
            }
            (conversions, call) = block_result(pass)?;
        }
        // Signed count wrappers may instead check for conversion failure
        // before forwarding both operands to calloc.
        if !resize && conversions.iter().all(|stmt|
            matches!(stmt.kind, StmtKind::Expr(e) if matches!(e.kind, E::If(test, _, None) if fits(unwrap_drop_temps(test),BinOpKind::Lt)))) {
            conversions = &[];
        }
        if let Some(result) = local_id(call) {
            let (last, rest) = conversions.split_last()?;
            let StmtKind::Semi(assign) = last.kind else { return None };
            let E::Assign(dst, src, _) = assign.kind else { return None };
            if local_id(dst)? != result {
                return None;
            }
            conversions = rest;
            call = src;
        }
        call = pointer_cast_source(tcx, call);
    }
    let E::Call(_, args) = call.kind else { return None };
    let symbol = foreign_c_symbol(tcx, called_function(call)?)?;
    let types = tcx.typeck(call.hir_id.owner);
    let origin = |e: &Expr<'_>| match e.kind {
        E::Cast(value, _) if types.expr_ty(e).is_usize() => local_id(value),
        _ => local_id(e),
    };
    let (dimensions, sizes) = if resize {
        let [p, dimensions @ ..] = params else { return None };
        let [old, sizes @ ..] = args else { return None };
        if local_id(pointer_cast_source(tcx, old))? != p.pat.hir_id {
            return None;
        }
        if let ([size], [bytes]) = (dimensions, sizes) {
            if !conversions.is_empty() || symbol.as_str() != "realloc" {
                return None;
            }
            let id = size.pat.hir_id;
            let mut value = bytes;
            if let E::Cast(src, _) = bytes.kind
                && types.expr_ty(bytes).is_usize()
            {
                value = src;
            }
            // s | (s == 0) requests one byte in the empty case.
            if let E::Binary(or, left, right) = value.kind {
                let mut flag = right;
                while let E::Cast(src, _) = flag.kind {
                    flag = src;
                }
                let E::Binary(eq, a, b) = flag.kind else { return None };
                if or.node != BinOpKind::BitOr
                    || eq.node != BinOpKind::Eq
                    || local_id(a)? != id
                    || !is_null_pointer(tcx, b)
                {
                    return None;
                }
                value = left;
            }
            return (local_id(value)? == id).then_some(());
        }
        if symbol.as_str() != "reallocarray" {
            return None;
        }
        (dimensions, sizes)
    } else {
        if symbol.as_str() != "calloc" {
            return None;
        }
        (params, args)
    };
    let [n, size] = dimensions else { return None };
    let [count, bytes] = sizes else { return None };
    let mut dimensions = [origin(count)?, origin(bytes)?];
    for stmt in conversions.iter().rev() {
        if let StmtKind::Let(local) = stmt.kind {
            let i = dimensions.iter().position(|&id| id == local.pat.hir_id)?;
            dimensions[i] = origin(local.init?)?;
            continue;
        }
        let StmtKind::Expr(guard) = stmt.kind else { return None };
        let E::If(empty, one, None) = guard.kind else { return None };
        let E::Binary(or, a, b) = unwrap_drop_temps(empty).kind else { return None };
        let zero = |e: &Expr<'_>, id| {
            matches!(e.kind, E::Binary(op, v, z)
            if op.node == BinOpKind::Eq && local_id(v) == Some(id) && is_null_pointer(tcx, z))
        };
        if or.node != BinOpKind::Or || !zero(a, n.pat.hir_id) || !zero(b, size.pat.hir_id) {
            return None;
        }
        let E::Block(one, _) = one.kind else { return None };
        let mut ones = FxHashSet::default();
        for stmt in one.stmts {
            let StmtKind::Semi(set) = stmt.kind else { return None };
            let E::Assign(dst, src, _) = set.kind else { return None };
            let dst = local_id(dst)?;
            if !dimensions.contains(&dst)
                || !(matches!(src.kind, E::Lit(lit) if matches!(lit.node, LitKind::Int(v, _) if v.0 == 1))
                    || local_id(src).is_some_and(|id| ones.contains(&id)))
            {
                return None;
            }
            ones.insert(dst);
        }
        if one.expr.is_some() || ones.len() != 2 {
            return None;
        }
    }
    (dimensions == [n.pat.hir_id, size.pat.hir_id]).then_some(())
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
