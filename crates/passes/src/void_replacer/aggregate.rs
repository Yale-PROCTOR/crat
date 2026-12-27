use rustc_hir::{
    Expr, ExprKind,
    def::Res,
    intravisit::{self, Visitor},
};
use rustc_middle::hir::nested_filter;

use super::*;

pub(super) fn collect(tcx: TyCtxt<'_>, names: &[String], plan: &mut Plan) {
    // A container type used by two fields may need different instantiations.
    // Keep the fields distinct, including when they belong to the same struct.
    let mut instances = FxHashMap::<_, Vec<_>>::default();
    for item in tcx.hir_free_items() {
        if let hir::ItemKind::Struct(_, _, data) = tcx.hir_item(item).kind {
            for field in data.fields() {
                if let Some(root) = structure(tcx.type_of(field.def_id).instantiate_identity()) {
                    instances.entry(root).or_default().push(field.def_id);
                }
            }
        }
    }
    let mut sites = None;
    for (root, fields) in instances {
        if fields.len() < 2 {
            continue;
        }
        let mut family = FxHashSet::default();
        let Some(slot) = payload(tcx, root, &mut family) else { continue };
        if !family.is_disjoint(&plan.generic) {
            continue;
        }
        let sites = sites.get_or_insert_with(|| Sites::new(tcx));
        if let Some(edits) = sites.infer(root, slot, family, fields, names, plan) {
            plan.generic.extend(edits.generic);
            plan.handled.extend(edits.handled);
            plan.types.extend(edits.types);
            plan.strip.extend(edits.strip);
            plan.replace.extend(edits.replace);
        }
    }
}

fn structure(mut t: ty::Ty<'_>) -> Option<LocalDefId> {
    while let ty::RawPtr(inner, _) | ty::Ref(_, inner, _) | ty::Array(inner, _) = t.kind() {
        t = *inner;
    }
    let ty::Adt(adt, args) = t.kind() else { return None };
    if !adt.is_struct() || !args.is_empty() {
        return None;
    }
    adt.did().as_local()
}

// Follow a single storage chain, e.g. Table -> [Bucket; N] -> *mut Entry.
fn payload<'tcx>(
    tcx: TyCtxt<'tcx>,
    id: LocalDefId,
    family: &mut FxHashSet<LocalDefId>,
) -> Option<&'tcx hir::FieldDef<'tcx>> {
    if !family.insert(id) {
        return None;
    }
    let hir::ItemKind::Struct(_, _, data) = tcx.hir_expect_item(id).kind else { return None };
    let field_ty = |f: &hir::FieldDef<'_>| tcx.type_of(f.def_id).instantiate_identity();
    let mut erased = data.fields().iter().filter(|f| void_ptr(tcx, field_ty(f)));
    if let Some(slot) = erased.next() {
        return erased.next().is_none().then_some(slot);
    }
    let mut nested = data
        .fields()
        .iter()
        .filter_map(|f| structure(field_ty(f)))
        .filter(|&child| child != id);
    let child = nested.next()?;
    if nested.next().is_some() {
        return None;
    }
    payload(tcx, child, family)
}

fn field(tcx: TyCtxt<'_>, expr: &Expr<'_>) -> Option<LocalDefId> {
    let ExprKind::Field(base, _) = expr.kind else { return None };
    let types = tcx.typeck(expr.hir_id.owner);
    let owner = types.expr_ty_adjusted(base).peel_refs().ty_adt_def()?;
    owner.non_enum_variant().fields[types.opt_field_index(expr.hir_id)?]
        .did
        .as_local()
}

fn is_null<'tcx>(tcx: TyCtxt<'tcx>, mut expr: &'tcx Expr<'tcx>) -> bool {
    if let ExprKind::Path(hir::QPath::Resolved(_, path)) = expr.kind
        && let Res::Def(DefKind::Const, id) = path.res
        && let Some(id) = id.as_local()
    {
        expr = tcx.hir_body_owned_by(id).value;
    }
    while let ExprKind::Cast(inner, _) = expr.kind {
        expr = inner;
    }
    matches!(expr.kind, ExprKind::Lit(lit) if matches!(lit.node, ast::LitKind::Int(n, _) if n.0 == 0))
}

fn syntax(ty: ty::Ty<'_>, parameter: &str) -> (String, &'static str) {
    if ty.is_mutable_ptr() {
        (format!("*mut {parameter}"), "::core::ptr::null_mut()")
    } else {
        (format!("*const {parameter}"), "::core::ptr::null()")
    }
}

struct Sites<'tcx> {
    tcx: TyCtxt<'tcx>,
    types: Vec<(HirId, LocalDefId)>,
    uses: FxHashMap<Res, Vec<HirId>>,
    returns: FxHashMap<LocalDefId, Vec<&'tcx Expr<'tcx>>>,
}

impl<'tcx> Visitor<'tcx> for Sites<'tcx> {
    type NestedFilter = nested_filter::OnlyBodies;

    fn maybe_tcx(&mut self) -> Self::MaybeTyCtxt {
        self.tcx
    }

    fn visit_ty(&mut self, t: &'tcx hir::Ty<'tcx, hir::AmbigArg>) {
        if let hir::TyKind::Path(hir::QPath::Resolved(_, path)) = t.kind
            && let Res::Def(DefKind::Struct | DefKind::TyAlias, id) = path.res
            && let Some(id) = id.as_local()
        {
            self.types.push((t.hir_id, id));
        }
        intravisit::walk_ty(self, t);
    }

    fn visit_expr(&mut self, e: &'tcx Expr<'tcx>) {
        if let ExprKind::Path(hir::QPath::Resolved(_, path)) = e.kind
            && matches!(path.res, Res::Def(DefKind::Fn, _) | Res::Local(_))
        {
            self.uses.entry(path.res).or_default().push(e.hir_id);
        }
        if let ExprKind::Struct(_, fields, _) = e.kind {
            let types = self.tcx.typeck(e.hir_id.owner);
            if let Some(adt) = types.expr_ty(e).ty_adt_def().filter(|d| d.is_struct()) {
                for field in fields {
                    let id = adt.non_enum_variant().fields[types.field_index(field.hir_id)].did;
                    self.uses
                        .entry(Res::Def(DefKind::Field, id))
                        .or_default()
                        .push(field.hir_id);
                }
            }
        }
        if let Some(id) = field(self.tcx, e) {
            self.uses
                .entry(Res::Def(DefKind::Field, id.to_def_id()))
                .or_default()
                .push(e.hir_id);
        }
        if let ExprKind::Ret(Some(value)) = e.kind {
            self.returns
                .entry(e.hir_id.owner.def_id)
                .or_default()
                .push(value);
        }
        intravisit::walk_expr(self, e);
    }
}

impl<'tcx> Sites<'tcx> {
    fn new(tcx: TyCtxt<'tcx>) -> Self {
        let mut sites = Self {
            tcx,
            types: Vec::new(),
            uses: FxHashMap::default(),
            returns: FxHashMap::default(),
        };
        tcx.hir_visit_all_item_likes_in_crate(&mut sites);
        sites
    }

    fn accessor(
        &self,
        id: LocalDefId,
        payload: LocalDefId,
        plan: &mut Plan,
        covered: &mut FxHashSet<HirId>,
    ) -> Option<(Option<usize>, bool)> {
        let tcx = self.tcx;
        let sig = tcx.fn_sig(id).instantiate_identity().skip_binder();
        let ty = tcx.type_of(payload).instantiate_identity();
        let (pointer, null) = syntax(ty, &plan.parameter);
        let hir::ItemKind::Fn { sig: decl, .. } = tcx.hir_expect_item(id).kind else {
            return None;
        };
        let decl = decl.decl;
        plan.generic.insert(id);
        plan.handled.insert(id);
        let body = tcx.hir_body_owned_by(id);
        let value = sig.inputs().iter().position(|&ty| void_ptr(tcx, ty));
        if let Some(i) = value {
            // An unrelated void pointer in a helper is not evidence about the payload.
            if sig.inputs()[i] != ty || sig.inputs()[i + 1..].iter().any(|&t| void_ptr(tcx, t)) {
                return None;
            }
            let hir::PatKind::Binding(_, binding, _, _) = body.params[i].pat.kind else {
                return None;
            };
            for &site in self.uses.get(&Res::Local(binding))? {
                let hir::Node::Expr(expr) = tcx.parent_hir_node(site) else { return None };
                let ExprKind::Assign(lhs, rhs, _) = expr.kind else { return None };
                covered.insert(lhs.hir_id);
                if rhs.hir_id != site || field(tcx, lhs)? != payload {
                    return None;
                }
            }
            plan.types.insert(decl.inputs[i].hir_id, pointer.clone());
        }
        let returns = void_ptr(tcx, sig.output());
        if returns {
            let hir::FnRetTy::Return(t) = decl.output else { return None };
            if sig.output() != ty {
                return None;
            }
            plan.types.insert(t.hir_id, pointer);
            let ExprKind::Block(block, _) = body.value.kind else { return None };
            for ret in self
                .returns
                .get(&id)
                .into_iter()
                .flatten()
                .copied()
                .chain(block.expr)
            {
                covered.insert(ret.hir_id);
                if is_null(tcx, ret) {
                    plan.replace.insert(ret.hir_id, null.into());
                } else if field(tcx, ret)? != payload {
                    return None;
                }
            }
        }

        Some((value, returns))
    }

    fn infer(
        &self,
        root: LocalDefId,
        slot: &hir::FieldDef<'_>,
        family: FxHashSet<LocalDefId>,
        fields: Vec<LocalDefId>,
        names: &[String],
        prior: &Plan,
    ) -> Option<Plan> {
        let tcx = self.tcx;
        let mut plan = Plan {
            parameter: prior.parameter.clone(),
            ..Plan::default()
        };
        let mut evidence = FxHashMap::default();
        let mut covered = FxHashSet::default();
        let ty = tcx.type_of(slot.def_id).instantiate_identity();
        let (pointer, null) = syntax(ty, &plan.parameter);
        plan.types.insert(slot.ty.hir_id, pointer);
        for id in functions(tcx) {
            let sig = tcx.fn_sig(id).instantiate_identity().skip_binder();
            let Some(receiver) = sig
                .inputs()
                .iter()
                .position(|&ty| structure(ty) == Some(root))
            else {
                continue;
            };
            if prior.handled.contains(&id)
                || exposed(tcx, id, names)
                || !sig.abi.is_rustic_abi()
                || tcx.generics_of(id).count() != 0
            {
                return None;
            }
            let (value, returns) = self.accessor(id, slot.def_id, &mut plan, &mut covered)?;
            let function = Res::Def(DefKind::Fn, id.to_def_id());
            for &site in self.uses.get(&function).into_iter().flatten() {
                let hir::Node::Expr(call) = tcx.parent_hir_node(site) else { return None };
                let ExprKind::Call(callee, args) = call.kind else { return None };
                if callee.hir_id != site {
                    return None;
                }
                let types = tcx.typeck(site.owner);
                let mut arg = &args[receiver];
                while let ExprKind::AddrOf(_, _, inner) | ExprKind::Cast(inner, _) = arg.kind {
                    arg = inner;
                }
                let field = field(tcx, arg)?;
                covered.insert(arg.hir_id);
                if !fields.contains(&field) {
                    return None;
                }
                let mut observe = |t: ty::Ty<'tcx>, cast: HirId| {
                    let ty::RawPtr(pointee, _) = *t.kind() else { return None };
                    let visible = match pointee.kind() {
                        ty::Adt(adt, args) => {
                            args.is_empty()
                                && adt.is_struct()
                                && adt.did().is_local()
                                && tcx
                                    .visibility(adt.did())
                                    .is_accessible_from(tcx.local_parent(field), tcx)
                        }
                        _ => pointee.is_primitive(),
                    };
                    if !visible
                        || t.is_mutable_ptr() != ty.is_mutable_ptr()
                        || evidence
                            .insert(field, pointee)
                            .is_some_and(|old| old != pointee)
                    {
                        return None;
                    }
                    plan.strip.insert(cast);
                    Some(())
                };
                if let Some(i) = value {
                    let arg = &args[i];
                    if is_null(tcx, arg) {
                        plan.replace.insert(arg.hir_id, null.into());
                    } else {
                        let ExprKind::Cast(inner, _) = arg.kind else { return None };
                        observe(types.expr_ty(inner), arg.hir_id)?;
                    }
                }
                if returns {
                    let hir::Node::Expr(cast) = tcx.parent_hir_node(call.hir_id) else {
                        return None;
                    };
                    if !matches!(cast.kind, ExprKind::Cast(..)) {
                        return None;
                    }
                    observe(types.expr_ty(cast), cast.hir_id)?;
                }
            }
        }
        // Retyping a shared definition also affects any accesses outside the
        // recognized getters, setters and calls. Do not partially rewrite it.
        for id in fields.iter().chain([&slot.def_id]) {
            let occurrences = self.uses.get(&Res::Def(DefKind::Field, id.to_def_id()))?;
            if occurrences.iter().any(|id| !covered.contains(id)) {
                return None;
            }
        }
        if fields.iter().any(|f| !evidence.contains_key(f))
            || evidence.values().collect::<FxHashSet<_>>().len() < 2
        {
            return None;
        }

        self.instantiate(family, &fields, &evidence, &mut plan)?;
        Some(plan)
    }

    fn instantiate(
        &self,
        mut family: FxHashSet<LocalDefId>,
        fields: &[LocalDefId],
        evidence: &FxHashMap<LocalDefId, ty::Ty<'tcx>>,
        plan: &mut Plan,
    ) -> Option<()> {
        let tcx = self.tcx;
        for item in tcx.hir_free_items() {
            let id = item.owner_id.def_id;
            if tcx.def_kind(id) == DefKind::TyAlias
                && structure(tcx.type_of(id).instantiate_identity())
                    .is_some_and(|id| family.contains(&id))
            {
                if tcx.generics_of(id).count() != 0 {
                    return None;
                }
                family.insert(id);
            }
        }
        plan.generic.extend(&family);

        // Expanded Clone implementations contain type annotations including
        // AssertParamIsClone. Those in the outer owner need a concrete instance.
        let mut derived = FxHashMap::default();
        for item in tcx.hir_free_items() {
            let id = item.owner_id.def_id;
            if let hir::ItemKind::Impl(imp) = tcx.hir_item(item).kind
                && tcx.is_automatically_derived(id.to_def_id())
                && let Some(adt) = structure(tcx.type_of(id).instantiate_identity())
            {
                let arg = if family.contains(&adt) {
                    plan.generic.insert(id);
                    plan.parameter.clone()
                } else if let Some(f) = fields.iter().find(|&&f| tcx.local_parent(f) == adt) {
                    utils::ir::mir_ty_to_string(evidence[f], tcx)
                } else {
                    continue;
                };
                derived.insert(id, arg.clone());
                for method in imp.items {
                    derived.insert(method.id.owner_id.def_id, arg.clone());
                }
            }
        }
        for &(ty, target) in &self.types {
            if !family.contains(&target) {
                continue;
            }
            let owner = ty.owner.def_id;
            let arg = if plan.generic.contains(&owner) {
                plan.parameter.clone()
            } else if let Some(arg) = derived.get(&owner) {
                arg.clone()
            } else {
                let f = tcx.hir_parent_iter(ty).find_map(|(_, node)| match node {
                    hir::Node::Field(f) => Some(f.def_id),
                    _ => None,
                })?;
                utils::ir::mir_ty_to_string(*evidence.get(&f)?, tcx)
            };
            plan.types
                .insert(ty, format!("crate::{}<{arg}>", tcx.def_path_str(target)));
        }
        Some(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    const EXAMPLE: &str = r#"
#![feature(derive_clone_copy)]
use core::ffi::c_void;
#[derive(Clone, Copy)]
struct Element { payload: *mut c_void }
#[derive(Clone, Copy)]
struct Bucket { entries: *mut Element }
#[derive(Clone, Copy)]
struct Map { buckets: [Bucket; 4] }
type Table = Map;
#[derive(Clone, Copy)]
struct State { a: Table, b: Table }
const EMPTY: *mut c_void = 0 as *mut c_void;
unsafe fn write(table: *mut Table, v: *mut c_void) {
    let e: *mut Element = (*table).buckets[0].entries;
    (*e).payload = v;
}
unsafe fn read(table: *mut Table) -> *mut c_void {
    if table.is_null() { return EMPTY; }
    (*(*table).buckets[0].entries).payload
}
fn bytes(_: *mut Table) -> usize { core::mem::size_of::<Element>() }
unsafe fn run(s: *mut State, i: *mut i32, f: *mut f64) -> *mut i32 {
    write(&mut (*s).a, i as *mut c_void);
    write(&mut (*s).b, 0 as *mut c_void);
    write(&mut (*s).b, f as *mut c_void);
    read(&mut (*s).a) as *mut i32
}
"#;

    #[test]
    fn propagates_field_instances_through_storage_and_accessors() {
        let result = check(EXAMPLE, &[]);
        for expected in [
            "struct Element<T>",
            "payload: *mut T",
            "struct Map<T>",
            "type Table<T>",
            "fn write<T>",
            "fn read<T>",
            "Table<i32>",
            "Table<f64>",
            "size_of::<crate::Element<T>>",
        ] {
            assert!(result.contains(expected), "missing {expected} in {result}");
        }
    }

    #[test]
    fn rejects_conflicting_evidence_and_exposed_accessors() {
        let conflict = EXAMPLE.replace(".b, f", ".a, f");
        assert!(!check(&conflict, &[]).contains("struct Map<T>"));
        let unrelated = EXAMPLE.replace("(*e).payload = v;", "let _ = v;");
        assert!(!check(&unrelated, &[]).contains("struct Map<T>"));
        let extra = format!("{EXAMPLE} unsafe fn extra(e:*mut Element) {{ (*e).payload=EMPTY; }}");
        assert!(!check(&extra, &[]).contains("struct Map<T>"));
        let literal = format!("{EXAMPLE} fn extra() -> Element {{ Element {{ payload: EMPTY }} }}");
        assert!(!check(&literal, &[]).contains("struct Map<T>"));
        assert!(!check(EXAMPLE, &["read".to_string()]).contains("struct Map<T>"));
    }
}
