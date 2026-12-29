use rustc_ast::LitKind;
use rustc_hash::FxHashMap;
use rustc_hir::{
    def::{DefKind, Res},
    *,
};
use rustc_middle::{
    mir,
    ty::{TyCtxt, TyKind},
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
    let ExprKind::Call(func, _) = call.kind else { return None };
    let ExprKind::Path(QPath::Resolved(_, path)) = func.kind else { return None };
    let Res::Def(DefKind::Fn, def) = path.res else { return None };
    tcx.is_foreign_item(def).then(|| tcx.item_name(def))
}

pub fn eval_to_int(expr: &Expr<'_>, tcx: TyCtxt<'_>) -> Option<i32> {
    match &expr.kind {
        ExprKind::Lit(lit) => match &lit.node {
            rustc_ast::LitKind::Int(value, _) => Some(value.0 as i32),
            _ => None,
        },
        ExprKind::Path(QPath::Resolved(_, path)) => {
            if let Res::Def(DefKind::Const, def_id) = path.res
                && let Ok(v) = tcx.const_eval_poly(def_id)
                && let mir::ConstValue::Scalar(scalar) = v
                && let mir::interpret::Scalar::Int(int) = scalar
            {
                Some(int.to_int(int.size()) as i32)
            } else {
                None
            }
        }
        ExprKind::Cast(e, _) => eval_to_int(e, tcx),
        ExprKind::DropTemps(e) => eval_to_int(e, tcx),
        _ => None,
    }
}

pub fn is_null_pointer(tcx: TyCtxt<'_>, e: &Expr<'_>) -> bool {
    if let ExprKind::Call(f, []) = e.kind
        && let TyKind::FnDef(def, _) = tcx.typeck(f.hir_id.owner).expr_ty(f).kind()
    {
        return tcx.crate_name(def.krate).as_str() == "core"
            && matches!(tcx.item_name(*def).as_str(), "null_mut" | "null");
    }
    matches!(e.kind, ExprKind::Lit(lit) if matches!(lit.node, LitKind::Int(v, _) if v.0 == 0))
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
