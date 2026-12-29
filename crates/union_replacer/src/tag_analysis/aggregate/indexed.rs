//! A constructor can set a tag and return the slot index, leaving its
//! caller to initialize the corresponding payload immediately afterwards.
use rustc_hir::{self as hir, ExprKind as E, PatKind, UnOp};
use utils::ir::{mir_ty_to_string, path_uses};

use super::*;

fn local(e: &Expr<'_>) -> Option<HirId> {
    let E::Path(QPath::Resolved(_, path)) = e.kind else { return None };
    let Res::Local(id) = path.res else { return None };
    Some(id)
}

// Identify the same indexed storage in the allocating helper and its caller.
#[derive(PartialEq)]
struct Slot {
    owner: HirId,
    array: Option<Symbol>,
    index: HirId,
}

fn slot(tcx: TyCtxt<'_>, obj: &Expr<'_>) -> Option<Slot> {
    let E::Unary(UnOp::Deref, mut ptr) = obj.kind else { return None };
    if let Some(id) = local(ptr) {
        let Node::LetStmt(stmt) = tcx.parent_hir_node(id) else { return None };
        ptr = stmt.init?;
        if let E::Cast(inner, _) = ptr.kind {
            ptr = inner;
        }
        if let E::AddrOf(_, _, inner) = ptr.kind {
            let E::Unary(UnOp::Deref, place) = inner.kind else { return None };
            ptr = place;
        }
    }
    let E::MethodCall(method, base, [arg], _) = ptr.kind else { return None };
    if !matches!(method.ident.as_str(), "offset" | "add")
        || !tcx.typeck(base.hir_id.owner).expr_ty(base).is_raw_ptr()
    {
        return None;
    }
    let (owner, array) = if let E::Field(record, name) = base.kind {
        let E::Unary(UnOp::Deref, p) = record.kind else { return None };
        (local(p)?, Some(name.name))
    } else {
        (local(base)?, None)
    };
    let index = if let E::Cast(index, _) = arg.kind {
        index
    } else {
        arg
    };
    Some(Slot {
        owner,
        array,
        index: local(index)?,
    })
}

// A whole-member store or a complete sequence of subfield stores. Evaluate
// the initializers in source order, including calls with side effects.
fn initialize<'tcx>(
    tcx: TyCtxt<'tcx>,
    stmts: &[hir::Stmt<'tcx>],
    expected: &Slot,
    union: LocalDefId,
    initialized: &mut FxHashSet<HirId>,
    edits: &mut AstSuggestions<'tcx>,
) -> Option<Symbol> {
    let text = |span| tcx.sess.source_map().span_to_snippet(span).ok();
    let mut fields = FxHashSet::default();
    let mut values = String::new();
    let mut member = None;
    for stmt in stmts {
        let StmtKind::Semi(store) = stmt.kind else { return None };
        let E::Assign(lhs, rhs, _) = store.kind else { return None };
        let E::Field(inner, field) = lhs.kind else { return None };
        let types = tcx.typeck(lhs.hir_id.owner);
        let (access, whole) = if types.expr_ty(inner).is_union() {
            (lhs, true)
        } else {
            (inner, false)
        };
        let E::Field(payload, variant) = access.kind else { return None };
        let E::Field(obj, _) = payload.kind else { return None };
        if !matches!(types.expr_ty(payload).kind(), TyKind::Adt(adt, _) if adt.did() == union.to_def_id())
            || slot(tcx, obj)? != *expected
            || member
                .replace(variant.name)
                .is_some_and(|m| m != variant.name)
        {
            return None;
        }
        initialized.insert(access.hir_id);
        let value = text(rhs.span)?;
        let arg = if whole {
            if !fields.is_empty() {
                return None;
            }
            value
        } else {
            let ty = types.expr_ty(access);
            let TyKind::Adt(adt, args) = ty.kind() else { return None };
            if !adt.is_struct()
                || !args.is_empty()
                || adt.non_enum_variant().ctor.is_some()
                || !fields.insert(field.name)
            {
                return None;
            }
            values.push_str(&format!("{field}: {value},"));
            if fields.len() < adt.non_enum_variant().fields.len() {
                edits.add(stmt.span, RemoveStmt);
                continue;
            }
            format!("{} {{ {values} }}", mir_ty_to_string(ty, tcx))
        };
        let dst = text(payload.span)?;
        let name = mir_ty_to_string(types.expr_ty(payload), tcx);
        edits.add(
            store.span,
            ReplaceExpr(expr!("{dst} = {name}::{variant}({arg})")),
        );
        return member;
    }
    None
}

pub(super) fn plan<'tcx>(
    uses: &Uses<'tcx>,
    parent: LocalDefId,
    union: LocalDefId,
    candidates: &FxHashSet<FieldIdx>,
    initialized: &mut FxHashSet<HirId>,
    edits: &mut AstSuggestions<'tcx>,
) -> Option<(Symbol, FxHashMap<u128, Symbol>)> {
    let tcx = uses.tcx;
    let mut setters = uses.fields.get(&parent)?.iter().filter_map(|field| {
        let E::Field(base, name) = field.kind else { return None };
        let owner = field.hir_id.owner.def_id;
        if tcx.def_kind(owner) != DefKind::Fn
            || !candidates.contains(&tcx.typeck(owner).field_index(field.hir_id))
        {
            return None;
        }
        let Node::Expr(assign) = tcx.parent_hir_node(field.hir_id) else { return None };
        let E::Assign(lhs, arg, _) = assign.kind else { return None };
        if lhs.hir_id != field.hir_id || path_uses(tcx, Res::Local(local(arg)?)) != [arg.hir_id] {
            return None;
        }
        let slot = slot(tcx, base)?;
        let body = tcx.hir_body_owned_by(owner);
        let param = |id| body.params.iter().position(|p| p.pat.hir_id == id);
        Some((
            name.name,
            field.hir_id,
            assign.hir_id,
            param(local(arg)?)?,
            param(slot.owner)?,
            slot,
        ))
    });
    let (tag, field, assign, tag_param, array_param, place) = setters.next()?;
    if setters.next().is_some() {
        return None;
    }
    let owner = assign.owner.def_id;
    let Node::Stmt(write) = tcx.parent_hir_node(assign) else { return None };
    let Node::Block(block) = tcx.parent_hir_node(write.hir_id) else { return None };
    let body = tcx.hir_body_owned_by(owner);
    let E::Block(outer, _) = body.value.kind else { return None };
    let StmtKind::Semi(ret) = block.stmts.last()?.kind else { return None };
    let E::Ret(Some(result)) = ret.kind else { return None };
    if block.hir_id != outer.hir_id || local(result) != Some(place.index) {
        return None;
    }
    let mut mapping = FxHashMap::default();
    for id in path_uses(tcx, Res::Def(DefKind::Fn, owner.to_def_id())) {
        let Node::Expr(call) = tcx.parent_hir_node(id) else { return None };
        let E::Call(callee, args) = call.kind else { return None };
        if callee.hir_id != id {
            return None;
        }
        let value = constant(tcx, args.get(tag_param)?)?;
        let Node::LetStmt(bind) = tcx.parent_hir_node(call.hir_id) else { return None };
        let PatKind::Binding(_, index, _, None) = bind.pat.kind else { return None };
        let Node::Stmt(stmt) = tcx.parent_hir_node(bind.hir_id) else { return None };
        let Node::Block(scope) = tcx.parent_hir_node(stmt.hir_id) else { return None };
        let pos = scope.stmts.iter().position(|s| s.hir_id == stmt.hir_id)?;
        let expected = Slot {
            owner: local(args.get(array_param)?)?,
            array: place.array,
            index,
        };
        let member = initialize(
            tcx,
            &scope.stmts[pos + 1..],
            &expected,
            union,
            initialized,
            edits,
        )?;
        if mapping.insert(value, member).is_some_and(|m| m != member) {
            return None;
        }
    }
    edits.add(write.span, RemoveStmt);
    initialized.insert(field);
    Some((tag, mapping))
}

// A recursive visit may need the same exclusive borrow as the containing
// record. Copy its active data once before entering the recursive calls.
pub(super) fn guarded_calls<'tcx>(
    tcx: TyCtxt<'tcx>,
    block: &'tcx hir::Block<'tcx>,
    base: &Expr<'_>,
    payload: Symbol,
    member: Symbol,
    guarded: &mut FxHashSet<HirId>,
    edits: &mut AstSuggestions<'tcx>,
) -> Option<String> {
    let E::Unary(UnOp::Deref, ptr) = base.kind else { return None };
    let id = local(ptr)?;
    let owner = block.hir_id.owner.def_id;
    let mut value = "__crat_payload".to_string();
    let source = tcx.sess.source_map().span_to_snippet(block.span).ok()?;
    while source.contains(&value) {
        value.push('_');
    }
    if block.expr.is_some() {
        return None;
    }
    for stmt in block.stmts {
        let StmtKind::Semi(call) = stmt.kind else { return None };
        let E::Call(callee, args) = call.kind else { return None };
        let E::Path(QPath::Resolved(_, path)) = callee.kind else { return None };
        if path.res != Res::Def(DefKind::Fn, owner.to_def_id()) {
            return None;
        }
        let mut found = false;
        for arg in args {
            if local(arg).is_some() {
                continue;
            }
            let E::Field(access, _) = arg.kind else { return None };
            let E::Field(inner, variant) = access.kind else { return None };
            let E::Field(obj, slot) = inner.kind else { return None };
            let E::Unary(UnOp::Deref, p) = obj.kind else { return None };
            let types = tcx.typeck(owner);
            if local(p) != Some(id)
                || slot.name != payload
                || variant.name != member
                || !types.expr_ty(arg).is_numeric()
                || !tcx.type_is_copy_modulo_regions(
                    rustc_middle::ty::TypingEnv::post_analysis(tcx, owner),
                    types.expr_ty(access),
                )
            {
                return None;
            }
            guarded.insert(access.hir_id);
            edits.add(access.span, ReplaceExpr(expr!("{value}")));
            found = true;
        }
        if !found {
            return None;
        }
    }
    Some(value)
}
