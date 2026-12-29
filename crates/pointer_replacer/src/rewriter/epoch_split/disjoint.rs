//! Partition a buffer for one direct call. Retain the helper's original
//! signature until alias analysis runs on the independently borrowed leaves.
use std::fmt::Write;

use rustc_ast::{Expr, ExprKind, LitKind, Ty};
use rustc_ast_pretty::pprust;
use rustc_hash::{FxHashMap, FxHashSet};
use rustc_hir::{
    self as hir, ExprKind as E, HirId, Mutability,
    def::{DefKind, Res},
    def_id::LocalDefId,
};
use rustc_middle::ty::{self, TyCtxt};
use rustc_span::sym;
use utils::{
    hir::is_lhs,
    ir::{mir_ty_to_string, path_uses},
};

use super::{Config, binding, callers, captured, existing_names, fresh_name, parent};

#[derive(Default)]
pub(super) struct Splits {
    pub(super) params: FxHashMap<HirId, Ty>,
    pub(super) exprs: FxHashMap<HirId, Expr>,
    pub(super) lets: FxHashMap<HirId, rustc_ast::Stmt>,
    pub(super) starts: FxHashMap<HirId, rustc_ast::Stmt>,
    pub(super) calls: FxHashMap<HirId, Partition>,
}

#[derive(Default)]
pub(super) struct Partition {
    scalars: Vec<(usize, rustc_span::Symbol)>,
    statements: String,
    args: Vec<(usize, Expr)>,
}

impl Partition {
    pub(super) fn apply(mut self, expr: &mut Expr) {
        let ExprKind::Call(_, args) = &mut expr.kind else { return };
        for (i, name) in self.scalars {
            let arg = &mut args[i];
            let value = pprust::expr_to_string(arg);
            write!(self.statements, "let {name} = {value};").unwrap();
            **arg = utils::expr!("{name}");
        }
        for (i, arg) in self.args {
            *args[i] = arg;
        }
        *expr = utils::expr!("{{ {} {} }}", self.statements, pprust::expr_to_string(expr));
    }
}

// Only unit-stride, non-escaping reads/writes and known constant projections.
fn extent(tcx: TyCtxt<'_>, id: HirId) -> Option<(usize, bool)> {
    if captured(tcx, id) {
        return None;
    }
    let mut width = 0;
    let mut write = false;
    for use_id in path_uses(tcx, Res::Local(id)) {
        let mut access = parent(tcx, use_id)?;
        let mut offset = 0;
        if let E::MethodCall(method, base, [n], _) = access.kind
            && base.hir_id == use_id
            && matches!(method.ident.as_str(), "add" | "offset")
        {
            let (None, k) = position(tcx, n)? else { return None };
            offset = usize::try_from(k).ok()?;
            access = parent(tcx, access.hir_id)?;
        }
        if !matches!(access.kind, E::Unary(hir::UnOp::Deref, _))
            || matches!(
                parent(tcx, access.hir_id).map(|e| e.kind),
                Some(E::AddrOf(..))
            )
        {
            return None;
        }
        width = width.max(offset.checked_add(1)?);
        write |= is_lhs(access, tcx);
    }
    (width > 0).then_some((width, write))
}

// Positions with the same symbolic term are ordered by their constant part.
fn position<'tcx>(tcx: TyCtxt<'tcx>, expr: &hir::Expr<'tcx>) -> Option<(Option<HirId>, isize)> {
    let typeck = tcx.typeck(expr.hir_id.owner);
    let ty = typeck.expr_ty(expr);
    if !ty.is_integral() {
        return None;
    }
    let (size, signed) = ty.int_size_and_signed(tcx);
    if size > tcx.data_layout.pointer_size {
        return None;
    }
    let word = size == tcx.data_layout.pointer_size;
    match expr.kind {
        E::Lit(lit) => {
            let LitKind::Int(n, _) = lit.node else { return None };
            Some((None, isize::try_from(n.get()).ok()?))
        }
        E::Cast(inner, _) if word || ty == typeck.expr_ty(inner) => position(tcx, inner),
        E::Binary(op, l, r) if signed || word => {
            let (term, k) = position(tcx, l)?;
            let (None, d) = position(tcx, r)? else { return None };
            let delta = match op.node {
                hir::BinOpKind::Add => k.checked_add(d)?,
                hir::BinOpKind::Sub => k.checked_sub(d)?,
                _ => return None,
            };
            Some((term, delta))
        }
        _ => Some((Some(binding(expr)?), 0)),
    }
}

fn mutable_buffer(tcx: TyCtxt<'_>, root: HirId) -> bool {
    let ty = tcx.typeck(root.owner).node_type(root);
    let buffer = match ty.kind() {
        ty::Ref(_, inner, Mutability::Mut) => *inner,
        _ if matches!(tcx.hir_node(root), hir::Node::Pat(pat)
            if matches!(pat.kind, hir::PatKind::Binding(hir::BindingMode(_, Mutability::Mut), ..))) =>
        {
            ty
        }
        _ => return false,
    };
    match buffer.kind() {
        ty::Slice(_) | ty::Array(..) => true,
        ty::Adt(adt, _) => tcx.is_diagnostic_item(sym::Vec, adt.did()),
        _ => false,
    }
}

fn projected<'tcx>(
    tcx: TyCtxt<'tcx>,
    mut expr: &'tcx hir::Expr<'tcx>,
) -> Option<(&'tcx hir::Expr<'tcx>, Option<HirId>, isize)> {
    let typeck = tcx.typeck(expr.hir_id.owner);
    let mut index = None;
    if let E::Cast(inner, _) = expr.kind
        && let (ty::RawPtr(a, Mutability::Not), ty::RawPtr(b, _)) =
            (typeck.expr_ty(expr).kind(), typeck.expr_ty(inner).kind())
        && a == b
    {
        expr = inner;
    }
    if let E::MethodCall(method, base, [n], _) = expr.kind
        && matches!(method.ident.as_str(), "offset" | "add")
    {
        index = Some(n);
        expr = base;
    }
    if let E::MethodCall(method, base, [], _) = expr.kind
        && matches!(method.ident.as_str(), "as_mut_ptr" | "as_ptr")
    {
        expr = base;
        if let E::Index(base, range, _) = expr.kind
            && index.is_none()
            && let E::Struct(_, [field], _) = range.kind
            && let ty::Adt(adt, _) = typeck.expr_ty(range).kind()
            && tcx.is_lang_item(adt.did(), hir::LangItem::RangeFrom)
        {
            index = Some(field.expr);
            expr = base;
        }
        if !mutable_buffer(tcx, binding(expr)?) {
            return None;
        }
    }
    let (term, k) = if let Some(n) = index {
        position(tcx, n)?
    } else {
        (None, 0)
    };
    Some((expr, term, k))
}

struct Region {
    arg: usize,
    offset: isize,
    width: usize,
    mutable: bool,
}

// A raw formal must have an actual slice at every caller. No additional
// uses can observe a different pointer representation.
fn promote_root(
    tcx: TyCtxt<'_>,
    root: HirId,
    uses: &FxHashSet<HirId>,
    config: &Config,
    plan: &mut Splits,
) -> Option<()> {
    let did = root.owner.def_id;
    let ty::RawPtr(elem, Mutability::Mut) = tcx.typeck(did).node_type(root).kind() else {
        return None;
    };
    let i = tcx
        .hir_body_owned_by(did)
        .params
        .iter()
        .position(|p| p.pat.hir_id == root)?;
    if captured(tcx, root)
        || path_uses(tcx, Res::Local(root))
            .iter()
            .any(|id| !uses.contains(id))
    {
        return None;
    }
    for call in callers(tcx, did, config)? {
        let E::Call(_, args) = call.kind else { return None };
        let arg = args.get(i)?;
        let E::MethodCall(method, base, [], _) = arg.kind else { return None };
        let owner = binding(base)?;
        let typeck = tcx.typeck(call.hir_id.owner);
        if method.ident.as_str() != "as_mut_ptr"
            || !mutable_buffer(tcx, owner)
            || !args.iter().enumerate().all(|(j, a)| {
                i == j
                    || (matches!(a.kind, E::Lit(_) | E::Path(_))
                        && matches!(
                            typeck.expr_ty(a).kind(),
                            ty::Int(_) | ty::Uint(_) | ty::Bool
                        ))
            })
        {
            return None;
        }
        plan.exprs
            .insert(arg.hir_id, utils::expr!("&mut {}[..]", tcx.hir_name(owner)));
    }
    plan.params
        .insert(root, utils::ty!("&mut [{}]", mir_ty_to_string(*elem, tcx)));
    Some(())
}

fn partition(
    tcx: TyCtxt<'_>,
    root: HirId,
    term: Option<HirId>,
    regions: &mut [Region],
    function: LocalDefId,
) -> Option<Partition> {
    regions.sort_unstable_by_key(|r| r.offset);
    let start = regions.first()?.offset;
    let first = if let Some(id) = term {
        format!(
            "(({} as isize) + ({start}isize)) as usize",
            tcx.hir_name(id)
        )
    } else {
        usize::try_from(start).ok()?.to_string()
    };
    let mut names = existing_names(tcx, tcx.hir_body_owned_by(root.owner.def_id));
    names.insert(tcx.item_name(function.to_def_id()).to_string());
    let mut out = Partition::default();
    let mut tail = if first == "0" {
        tcx.hir_name(root).to_string()
    } else {
        format!("{}[{first}..]", tcx.hir_name(root))
    };
    for (i, region) in regions.iter().enumerate() {
        let leaf = if let Some(next) = regions.get(i + 1) {
            let cut = usize::try_from(next.offset.checked_sub(region.offset)?).ok()?;
            if cut < region.width {
                return None;
            }
            let left = fresh_name("part", &mut names);
            let right = fresh_name("part", &mut names);
            write!(
                out.statements,
                "let ({left}, {right}) = {tail}.split_at_mut({cut}); "
            )
            .unwrap();
            tail = right.to_string();
            left.to_string()
        } else {
            tail.clone()
        };
        let method = if region.mutable {
            "as_mut_ptr"
        } else {
            "as_ptr"
        };
        out.args
            .push((region.arg, utils::expr!("{leaf}.{method}()")));
    }
    Some(out)
}

// Follow built-in projections and scalar operations with pure integer operands.
fn scalar_base<'tcx>(tcx: TyCtxt<'tcx>, mut value: &'tcx hir::Expr<'tcx>) -> &'tcx hir::Expr<'tcx> {
    let typeck = tcx.typeck(value.hir_id.owner);
    loop {
        value = match value.kind {
            E::Field(base, _) if typeck.expr_adjustments(base).is_empty() => base,
            E::Unary(hir::UnOp::Deref, ptr) if typeck.expr_ty(ptr).is_raw_ptr() => ptr,
            E::Binary(_, lhs, rhs)
                if typeck.expr_ty(lhs).is_integral() && typeck.expr_ty(rhs).is_integral() =>
            {
                if position(tcx, rhs).is_some() {
                    lhs
                } else if position(tcx, lhs).is_some() {
                    rhs
                } else {
                    return value;
                }
            }
            E::Index(base, index, _)
                if typeck.expr_ty(base).is_array() && position(tcx, index).is_some() =>
            {
                base
            }
            E::MethodCall(method, ptr, [index], _)
                if typeck.expr_ty(ptr).is_raw_ptr()
                    && matches!(method.ident.as_str(), "offset" | "add")
                    && position(tcx, index).is_some() =>
            {
                ptr
            }
            E::MethodCall(method, base, [rhs], _)
                if typeck.expr_ty(base).is_integral()
                    && matches!(
                        method.ident.as_str(),
                        "wrapping_add" | "wrapping_sub" | "wrapping_mul"
                    )
                    && position(tcx, scalar_base(tcx, rhs)).is_some() =>
            {
                base
            }
            _ => return value,
        };
    }
}

// Copy reads before the call takes a mutable borrow. A pointer field
// passed by value can be copied before taking the address of a sibling.
// Keep scalar arguments through the last read in evaluation order. Only
// simple leading arguments and a side-effect-free projection move past them.
fn scalar_reads(tcx: TyCtxt<'_>, did: LocalDefId, config: &Config) -> Option<Splits> {
    let sig = tcx.fn_sig(did).instantiate_identity().skip_binder();
    let params = sig.inputs();
    let candidates: Vec<_> = params
        .iter()
        .enumerate()
        .filter_map(|(i, param)| {
            let ty::RawPtr(elem, mode) = param.kind() else { return None };
            let rest = &params[i + 1..];
            let eligible = if mode.is_mut() {
                elem.is_adt() && rest.iter().all(|t| t.is_integral() || t.is_bool())
            } else {
                rest.iter()
                    .any(|t| matches!(t.kind(), ty::RawPtr(_, Mutability::Mut)))
            };
            (!rest.is_empty() && eligible).then_some((i, mode.is_mut()))
        })
        .collect();
    if candidates.is_empty() {
        return None;
    }
    let mut plan = Splits::default();
    for call in callers(tcx, did, config)? {
        let E::Call(_, args) = call.kind else { continue };
        for &(index, write) in &candidates {
            let Some((prefix, [ptr, values @ ..])) = args.split_at_checked(index) else { break };
            if !prefix
                .iter()
                .all(|a| matches!(a.kind, E::Lit(_) | E::Path(_)))
            {
                break;
            }
            let ptr = match ptr.kind {
                E::AddrOf(_, Mutability::Mut, place) if write => place,
                _ => ptr,
            };
            let types = tcx.typeck(call.hir_id.owner);
            let Some(owner) = binding(scalar_base(tcx, ptr)) else { continue };
            if !types.node_type(owner).is_raw_ptr() {
                continue;
            }
            let range = if !write {
                let E::Field(_, name) = ptr.kind else { continue };
                let sibling = values.iter().any(|arg| {
                    let E::AddrOf(_, Mutability::Mut, field) = arg.kind else { return false };
                    matches!(field.kind, E::Field(_, other) if other.name != name.name)
                        && binding(scalar_base(tcx, field)) == Some(owner)
                });
                if !types.expr_ty(ptr).is_raw_ptr() || !sibling {
                    continue;
                }
                index..index + 1
            } else {
                let mut end = index + 1;
                for (i, value) in values.iter().enumerate() {
                    let base = scalar_base(tcx, value);
                    if binding(base) == Some(owner) {
                        end = index + i + 2;
                    } else if binding(base).is_none() && position(tcx, base).is_none() {
                        break;
                    }
                }
                index + 1..end
            };
            if !range.is_empty() {
                let mut names =
                    existing_names(tcx, tcx.hir_body_owned_by(call.hir_id.owner.def_id));
                names.insert(tcx.item_name(did.to_def_id()).to_string());
                let scalars = range
                    .map(|i| (i, fresh_name("__crat_field", &mut names)))
                    .collect();
                plan.calls.insert(
                    call.hir_id,
                    Partition {
                        scalars,
                        ..Partition::default()
                    },
                );
                break;
            }
        }
    }
    Some(plan)
}

fn plan_helper(tcx: TyCtxt<'_>, did: LocalDefId, config: &Config) -> Option<Splits> {
    let mut pointers = Vec::new();
    let typeck = tcx.typeck(did);
    if let Some(plan) = scalar_reads(tcx, did, config)
        && !plan.calls.is_empty()
    {
        return Some(plan);
    }
    for (i, p) in tcx.hir_body_owned_by(did).params.iter().enumerate() {
        match typeck.node_type(p.pat.hir_id).kind() {
            ty::RawPtr(elem, m) if elem.is_numeric() => {
                pointers.push((i, p.pat.hir_id, m.is_mut()))
            }
            ty::Int(_) | ty::Uint(_) | ty::Bool => (),
            _ => return None,
        }
    }
    if pointers.len() < 2 {
        return None;
    }
    let extents = pointers
        .iter()
        .map(|&(_, id, _)| extent(tcx, id))
        .collect::<Option<Vec<_>>>()?;
    if !extents.iter().any(|&(_, write)| write) {
        return None;
    }
    let mut plan = Splits::default();
    let mut roots = FxHashMap::<_, FxHashSet<_>>::default();
    for call in callers(tcx, did, config)? {
        let E::Call(_, args) = call.kind else { return None };
        if args.iter().enumerate().any(|(i, arg)| {
            !pointers.iter().any(|p| p.0 == i) && !matches!(arg.kind, E::Lit(_) | E::Path(_))
        }) {
            return None;
        }
        let mut origin = None;
        let mut regions = Vec::new();
        for (&(arg, _, mutable), &(width, _)) in pointers.iter().zip(&extents) {
            let (base, term, offset) = projected(tcx, args.get(arg)?)?;
            let root = binding(base)?;
            if *origin.get_or_insert((root, term)) != (root, term) {
                return None;
            }
            roots.entry(root).or_default().insert(base.hir_id);
            regions.push(Region {
                arg,
                offset,
                width,
                mutable,
            });
        }
        let (root, term) = origin?;
        plan.calls
            .insert(call.hir_id, partition(tcx, root, term, &mut regions, did)?);
    }
    for (root, uses) in roots {
        if !mutable_buffer(tcx, root) {
            promote_root(tcx, root, &uses, config, &mut plan)?;
        }
    }
    Some(plan)
}

pub(super) fn plan(tcx: TyCtxt<'_>, config: &Config) -> Splits {
    let mut out = Splits::default();
    for did in tcx.hir_body_owners() {
        if tcx.def_kind(did) == DefKind::Fn
            && let Some(helper) = plan_helper(tcx, did, config)
        {
            out.calls.extend(helper.calls);
            out.params.extend(helper.params);
            out.exprs.extend(helper.exprs);
        }
    }
    out
}
