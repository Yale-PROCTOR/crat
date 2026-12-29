use rustc_ast::LitKind;
use rustc_hash::FxHashMap;
use rustc_hir::{
    def::{DefKind, Res},
    *,
};
use rustc_middle::ty::{TyCtxt, TyKind};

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
    let ExprKind::Call(func, _) = call.kind else { return None };
    let ExprKind::Path(QPath::Resolved(_, path)) = func.kind else { return None };
    let Res::Def(DefKind::Fn, def) = path.res else { return None };
    tcx.is_foreign_item(def).then(|| tcx.item_name(def))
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
