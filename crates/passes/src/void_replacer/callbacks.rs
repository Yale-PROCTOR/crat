//! Specialize a callback and the erased argument forwarded alongside it
//! together. A shared signature can carry a null argument at some calls.
use rustc_hir::{
    ExprKind as E,
    def::Res,
    intravisit::{self, Visitor},
};
use rustc_middle::hir::nested_filter;
use utils::ir::{mir_ty_to_string, path_uses};

use super::*;

fn local(e: &hir::Expr<'_>) -> Option<HirId> {
    let E::Path(hir::QPath::Resolved(_, path)) = e.kind else { return None };
    let Res::Local(id) = path.res else { return None };
    Some(id)
}

fn parent(tcx: TyCtxt<'_>, id: HirId) -> Option<&hir::Expr<'_>> {
    let hir::Node::Expr(e) = tcx.parent_hir_node(id) else { return None };
    Some(e)
}

fn input(tcx: TyCtxt<'_>, id: LocalDefId, position: usize) -> Option<&hir::Ty<'_>> {
    let hir::ItemKind::Fn { sig, .. } = tcx.hir_expect_item(id).kind else { return None };
    sig.decl.inputs.get(position)
}

fn unique_void(tcx: TyCtxt<'_>, inputs: &[ty::Ty<'_>]) -> Option<usize> {
    let mut indices = inputs
        .iter()
        .enumerate()
        .filter(|(_, t)| void_ptr(tcx, **t));
    let (i, _) = indices.next()?;
    indices.next().is_none().then_some(i)
}

// An alias must not appear in a field, static, ABI or other signature
// whose users we cannot update with the group.
struct Aliases<'tcx> {
    tcx: TyCtxt<'tcx>,
    uses: FxHashMap<LocalDefId, FxHashSet<HirId>>,
}

impl<'tcx> Visitor<'tcx> for Aliases<'tcx> {
    type NestedFilter = nested_filter::OnlyBodies;

    fn maybe_tcx(&mut self) -> Self::MaybeTyCtxt {
        self.tcx
    }

    fn visit_path(&mut self, path: &hir::Path<'tcx>, id: HirId) {
        if let Res::Def(DefKind::TyAlias, def) = path.res
            && let Some(alias) = def.as_local()
        {
            self.uses.entry(alias).or_default().insert(id);
        }
        intravisit::walk_path(self, path);
    }
}

#[derive(Default)]
struct Group<'tcx> {
    // All context producers and consumers must agree on one pointer type.
    types: FxHashSet<ty::Ty<'tcx>>,
    annotations: FxHashSet<HirId>,
    strip: FxHashSet<HirId>,
    aliases: FxHashSet<LocalDefId>,
    known: FxHashSet<HirId>,
    targets: FxHashSet<LocalDefId>,
}

impl<'tcx> Group<'tcx> {
    fn callback_type<U>(
        &mut self,
        tcx: TyCtxt<'tcx>,
        ty: &hir::Ty<'tcx, U>,
        slot: usize,
    ) -> Option<()> {
        match ty.kind {
            hir::TyKind::BareFn(bare) => {
                self.annotations.insert(bare.decl.inputs.get(slot)?.hir_id);
            }
            hir::TyKind::Path(hir::QPath::Resolved(_, path)) => {
                if let Res::Def(DefKind::TyAlias, id) = path.res {
                    let alias = id.as_local()?;
                    if tcx.generics_of(alias).count() != 0 {
                        return None;
                    }
                    let hir::ItemKind::TyAlias(_, _, rhs) = tcx.hir_expect_item(alias).kind else {
                        return None;
                    };
                    self.known.insert(ty.hir_id);
                    self.aliases.insert(alias);
                    self.callback_type(tcx, rhs, slot)?;
                } else {
                    let Res::Def(_, id) = path.res else { return None };
                    if !tcx.is_lang_item(id, hir::LangItem::Option) {
                        return None;
                    }
                    let [hir::GenericArg::Type(inner)] = path.segments.last()?.args?.args else {
                        return None;
                    };
                    self.callback_type(tcx, inner, slot)?;
                }
            }
            _ => return None,
        }
        Some(())
    }

    fn source(
        &mut self,
        tcx: TyCtxt<'tcx>,
        mut f: &hir::Expr<'tcx>,
        arg: &hir::Expr<'tcx>,
        slot: usize,
    ) -> Option<()> {
        if let E::Call(ctor, [inner]) = f.kind {
            let E::Path(hir::QPath::Resolved(_, path)) = ctor.kind else { return None };
            let Res::Def(DefKind::Ctor(..), id) = path.res else { return None };
            if !tcx.is_lang_item(tcx.parent(id), hir::LangItem::OptionSome) {
                return None;
            }
            f = inner;
        }
        if let E::Cast(inner, ty) = f.kind {
            self.callback_type(tcx, ty, slot)?;
            f = inner;
        }
        let E::Path(hir::QPath::Resolved(_, path)) = f.kind else { return None };
        let Res::Def(DefKind::Fn, id) = path.res else { return None };
        let target = id.as_local()?;
        if tcx.is_foreign_item(id) || tcx.generics_of(target).count() != 0 {
            return None;
        }
        self.targets.insert(target);
        self.known.insert(f.hir_id);

        let E::Cast(inner, ty) = arg.kind else { return None };
        if let E::Lit(lit) = inner.kind
            && let ast::LitKind::Int(value, _) = lit.node
            && value.get() == 0
        {
            self.annotations.insert(ty.hir_id);
        } else {
            self.types
                .insert(tcx.typeck(inner.hir_id.owner).expr_ty(inner));
            self.strip.insert(arg.hir_id);
        }
        Some(())
    }
}

fn uses(tcx: TyCtxt<'_>, id: HirId) -> Option<Vec<HirId>> {
    let captured = tcx
        .typeck(id.owner)
        .closure_min_captures
        .items()
        .any(|(_, c)| c.contains_key(&id));
    (!captured).then(|| path_uses(tcx, Res::Local(id)))
}

// Dispatcher formals are either called directly or passed as a pair to
// another dispatcher. Check callers first to identify all such forwards.
fn solve<'tcx>(
    tcx: TyCtxt<'tcx>,
    names: &[String],
    sig: ty::Ty<'tcx>,
    wrappers: &FxHashMap<LocalDefId, (usize, usize)>,
    aliases: &Aliases<'tcx>,
    plan: &mut Plan,
) -> Option<()> {
    let inputs = sig.fn_sig(tcx).skip_binder().inputs();
    let slot = unique_void(tcx, inputs)?;
    let mut group = Group::default();
    for (&did, &(fi, ci)) in wrappers {
        if plan.handled.contains(&did)
            || exposed(tcx, did, names)
            || tcx.generics_of(did).count() != 0
        {
            return None;
        }
        group.annotations.insert(input(tcx, did, ci)?.hir_id);
        group.callback_type(tcx, input(tcx, did, fi)?, slot)?;
        let calls = path_uses(tcx, Res::Def(DefKind::Fn, did.to_def_id()));
        if calls.is_empty() {
            return None;
        }
        for id in calls {
            let E::Call(path, args) = parent(tcx, id)?.kind else { return None };
            if path.hir_id != id {
                return None;
            }
            let f = args.get(fi)?;
            let c = args.get(ci)?;
            if let Some(&(fpos, cpos)) = wrappers.get(&id.owner.def_id) {
                let params = tcx.hir_body_owned_by(id.owner.def_id).params;
                if local(f)? != params[fpos].pat.hir_id || local(c)? != params[cpos].pat.hir_id {
                    return None;
                }
                group.known.extend([f.hir_id, c.hir_id]);
            } else {
                group.source(tcx, f, c, slot)?;
            }
        }
    }
    for (&did, &(fi, ci)) in wrappers {
        let params = tcx.hir_body_owned_by(did).params;
        let context = params[ci].pat.hir_id;
        for id in uses(tcx, params[fi].pat.hir_id)? {
            if group.known.contains(&id) {
                continue;
            }
            let mut call = parent(tcx, id)?;
            let mut callee = id;
            if let E::MethodCall(method, recv, _, _) = call.kind
                && matches!(method.ident.as_str(), "unwrap" | "expect")
                && recv.hir_id == id
            {
                callee = call.hir_id;
                call = parent(tcx, callee)?;
            }
            let E::Call(f, args) = call.kind else { return None };
            if f.hir_id != callee || local(args.get(slot)?)? != context {
                return None;
            }
            group.known.insert(args[slot].hir_id);
        }
        if uses(tcx, context)?
            .iter()
            .any(|id| !group.known.contains(id))
        {
            return None;
        }
    }
    for &target in &group.targets {
        if plan.handled.contains(&target)
            || exposed(tcx, target, names)
            || path_uses(tcx, Res::Def(DefKind::Fn, target.to_def_id()))
                .iter()
                .any(|id| !group.known.contains(id))
        {
            return None;
        }
        let param = tcx.hir_body_owned_by(target).params.get(slot)?;
        group.annotations.insert(input(tcx, target, slot)?.hir_id);
        for id in uses(tcx, param.pat.hir_id)? {
            let expr = parent(tcx, id)?;
            match expr.kind {
                E::Cast(..) => {
                    group.types.insert(tcx.typeck(target).expr_ty(expr));
                    group.strip.insert(expr.hir_id);
                }
                E::MethodCall(m, recv, [], _)
                    if m.ident.as_str() == "is_null" && recv.hir_id == id => {}
                _ => return None,
            }
        }
    }
    for alias in group.aliases {
        if !aliases.uses.get(&alias)?.is_subset(&group.known) {
            return None;
        }
    }
    if group.types.len() != 1 {
        return None;
    }
    let ptr = *group.types.iter().next()?;
    let ty::RawPtr(inner, m) = ptr.kind() else { return None };
    if !matches!(inputs[slot].kind(), ty::RawPtr(_, n) if m == n) {
        return None;
    }
    if !inner.is_numeric() {
        let ty::Adt(def, args) = inner.kind() else { return None };
        if !def.did().is_local()
            || !args.is_empty()
            || tcx.def_kind(tcx.parent(def.did())) != DefKind::Mod
            || group.annotations.iter().any(|id| {
                !tcx.visibility(def.did())
                    .is_accessible_from(id.owner.def_id.to_def_id(), tcx)
            })
        {
            return None;
        }
    }
    let name = mir_ty_to_string(ptr, tcx);
    plan.types
        .extend(group.annotations.into_iter().map(|id| (id, name.clone())));
    plan.strip.extend(group.strip);
    plan.handled.extend(wrappers.keys().copied());
    plan.handled.extend(group.targets);
    Some(())
}

// A native qsort callback is tied to the element type of its array.
// Recover it only when the slice, stride and every cast agree.
fn sort(tcx: TyCtxt<'_>, callee: HirId, names: &[String], plan: &mut Plan) -> Option<()> {
    let call = parent(tcx, callee)?;
    let E::Call(f, [base, _, size, cmp]) = call.kind else { return None };
    let E::Cast(ptr, _) = base.kind else { return None };
    let E::MethodCall(m, receiver, [], _) = ptr.kind else { return None };
    let E::Call(size_of, []) = size.kind else { return None };
    let types = tcx.typeck(callee.owner);
    let ty::FnDef(def, args) = types.expr_ty(size_of).kind() else { return None };
    let elem = match types.expr_ty(receiver).peel_refs().kind() {
        ty::Array(t, _) | ty::Slice(t) => *t,
        ty::Adt(adt, args) if tcx.is_diagnostic_item(rustc_span::sym::Vec, adt.did()) => {
            args.type_at(0)
        }
        _ => return None,
    };
    // The pointer pass reborrows an owned array as (&mut owner[..]).
    // Keep arbitrary receivers out since the rewrite evaluates n first.
    let local_view = matches!(receiver.kind,
        E::AddrOf(hir::BorrowKind::Ref, hir::Mutability::Mut, view)
            if matches!(view.kind, E::Index(owner, index, _)
                if local(owner).is_some() && types.expr_ty(owner).is_box()
                    && matches!(types.expr_ty(index).kind(), ty::Adt(def, _)
                        if tcx.is_lang_item(def.did(), hir::LangItem::RangeFull))));
    if f.hir_id != callee
        || (local(receiver).is_none() && !local_view)
        || m.ident.as_str() != "as_mut_ptr"
        || !tcx.is_diagnostic_item(rustc_span::sym::mem_size_of, *def)
        || args.type_at(0) != elem
    {
        return None;
    }
    let E::Call(ctor, [arg]) = cmp.kind else { return None };
    let E::Path(hir::QPath::Resolved(_, path)) = ctor.kind else { return None };
    let Res::Def(DefKind::Ctor(..), ctor) = path.res else { return None };
    let target = if let E::Cast(inner, _) = arg.kind {
        inner
    } else {
        arg
    };
    let E::Path(hir::QPath::Resolved(_, path)) = target.kind else { return None };
    let Res::Def(DefKind::Fn, def) = path.res else { return None };
    let cmp = def.as_local()?;
    if !tcx.is_lang_item(tcx.parent(ctor), hir::LangItem::OptionSome)
        || tcx.is_foreign_item(def)
        || exposed(tcx, cmp, names)
        || path_uses(tcx, path.res) != [target.hir_id]
    {
        return None;
    }
    let mut strip = vec![];
    let body = tcx.hir_body_owned_by(cmp);
    if body.params.len() != 2 {
        return None;
    }
    for param in body.params {
        let hir::PatKind::Binding(_, id, _, None) = param.pat.kind else { return None };
        if !void_ptr(tcx, tcx.typeck(cmp).node_type(id)) {
            return None;
        }
        for read in uses(tcx, id)? {
            let cast = parent(tcx, read)?;
            if !matches!(cast.kind, E::Cast(..))
                || !matches!(tcx.typeck(cmp).expr_ty(cast).kind(),ty::RawPtr(t,hir::Mutability::Not) if *t==elem)
                || !matches!(
                    parent(tcx, cast.hir_id)?.kind,
                    E::Unary(hir::UnOp::Deref, _)
                )
            {
                return None;
            }
            strip.push(cast.hir_id);
        }
    }
    let inputs = [input(tcx, cmp, 0)?, input(tcx, cmp, 1)?];
    let name = mir_ty_to_string(elem, tcx);
    for ty in inputs {
        plan.types.insert(ty.hir_id, format!("&{name}"));
    }
    plan.strip.extend(strip);
    plan.handled.insert(cmp);
    plan.sorts.insert(call.hir_id);
    Some(())
}

pub(super) fn rewrite_sort(call: &mut ast::Expr) {
    use utils::ast::unwrap_cast_and_paren as peel;
    let ast::ExprKind::Call(_, args) = &call.kind else { unreachable!() };
    let ast::ExprKind::MethodCall(base) = &peel(&args[0]).kind else { unreachable!() };
    let ast::ExprKind::Call(_, some) = &peel(&args[3]).kind else { unreachable!() };
    let array = pprust::expr_to_string(&base.receiver);
    let cmp = pprust::expr_to_string(peel(&some[0]));
    let n = pprust::expr_to_string(&args[1]);
    *call = utils::expr!(
        "{{let ___n = {n}; {array}[..___n].sort_unstable_by(|___a, ___b| {cmp}(___a,___b).cmp(&0))}}"
    );
}

pub(super) fn collect_sorts(tcx: TyCtxt<'_>, names: &[String], plan: &mut Plan) {
    for item in tcx.hir_crate_items(()).foreign_items() {
        let id = item.owner_id.to_def_id();
        if tcx.def_kind(id) == DefKind::Fn && tcx.item_name(id).as_str() == "qsort" {
            for usage in path_uses(tcx, Res::Def(DefKind::Fn, id)) {
                sort(tcx, usage, names, plan);
            }
        }
    }
}

pub(super) fn collect(tcx: TyCtxt<'_>, names: &[String], plan: &mut Plan) {
    collect_sorts(tcx, names, plan);
    let mut groups = FxHashMap::default();
    for id in functions(tcx) {
        let sig = tcx.fn_sig(id).instantiate_identity().skip_binder();
        let Some(ci) = unique_void(tcx, sig.inputs()) else { continue };
        for (fi, &formal) in sig.inputs().iter().enumerate() {
            let ty = if let ty::Adt(adt, args) = formal.kind()
                && tcx.is_lang_item(adt.did(), hir::LangItem::Option)
            {
                args.type_at(0)
            } else {
                formal
            };
            if let ty::FnPtr(_, header) = ty.kind()
                && !header.c_variadic
                && let cb = ty.fn_sig(tcx).skip_binder()
                && let Some(slot) = unique_void(tcx, cb.inputs())
                && cb.inputs()[slot] == sig.inputs()[ci]
            {
                groups
                    .entry(ty)
                    .or_insert_with(FxHashMap::default)
                    .insert(id, (fi, ci));
            }
        }
    }
    if groups.is_empty() {
        return;
    }
    let mut aliases = Aliases {
        tcx,
        uses: FxHashMap::default(),
    };
    tcx.hir_visit_all_item_likes_in_crate(&mut aliases);
    for (sig, group) in groups {
        solve(tcx, names, sig, &group, &aliases, plan);
    }
}

#[cfg(test)]
mod tests {
    use super::super::check;

    #[test]
    fn sort_requires_a_private_comparator_and_matching_stride() {
        let src = r#"
        use std::ffi::c_void as V;
        type Cmp=unsafe extern "C" fn(*const V,*const V)->i32;
        extern "C" {fn qsort(p:*mut V,n:usize,width:usize,cb:Option<Cmp>);}
        unsafe extern "C" fn cmp(a:*const V,b:*const V)->i32 {
            (*(a as *const i32)).wrapping_sub(*(b as *const i32))
        }
        unsafe fn sort(v:&mut [i32]){
            qsort(v.as_mut_ptr() as *mut V,v.len(),core::mem::size_of::<i32>(),Some(cmp as Cmp));
        }
        "#;
        let code = check(src, &[]);
        assert!(code.contains(".sort_unstable_by("), "{code}");
        assert!(code.contains("fn cmp(a: &i32, b: &i32)"), "{code}");
        for other in [
            src.replace("size_of::<i32>", "size_of::<i16>"),
            src.replace("b as *const i32", "b as *const u32")
                .replace("*(b as *const u32)", "*(b as *const u32) as i32"),
            format!("{src} fn use_again()->Cmp{{cmp}}"),
        ] {
            assert!(!check(&other, &[]).contains("sort_unstable_by"));
        }
        assert!(!check(src, &["cmp".to_string()]).contains("sort_unstable_by"));
    }

    #[test]
    fn direct_context() {
        let src = r#"
use std::ffi::c_void;
struct Config { bias:i32 }
unsafe fn score(x:i32, c:*const c_void)->i32 { x+(*(c as *const Config)).bias }
unsafe fn apply(f:unsafe fn(i32,*const c_void)->i32, ctx:*const c_void)->i32 { f(3,ctx) }
unsafe fn run()->i32 {
    let c=Config{bias:5};
    apply(score,&c as *const Config as *const c_void)
}"#;
        let out = check(src, &[]);
        assert!(!out.contains("*const c_void"), "{out}");
        assert_eq!(out.matches("*const crate::Config").count(), 3, "{out}");
    }

    #[test]
    fn forwarded_option() {
        let src = r#"
use std::ffi::c_void;
type Callback=unsafe extern "C" fn(u32,*mut c_void)->u32;
unsafe extern "C" fn use_arg(x:u32,c:*mut c_void)->u32{x+*(c as *mut u32)}
unsafe extern "C" fn fixed(x:u32,_c:*mut c_void)->u32{x}
unsafe fn call(f:Option<Callback>,c:*mut c_void)->u32{f.expect("missing")(1,c)}
unsafe fn pass(c:*mut c_void,f:Option<Callback>)->u32{call(f,c)}
unsafe fn run()->u32{
    let mut x=3u32;
    pass(&mut x as *mut u32 as *mut c_void,Some(use_arg as unsafe extern "C" fn(u32,*mut c_void)->u32))
    +pass(0 as *mut c_void,Some(fixed as Callback))
}"#;
        let out = check(src, &[]);
        assert!(!out.contains("*mut c_void"), "{out}");
        assert!(out.contains("0 as *mut u32"), "{out}");

        for invalid in [
            src.replace("0 as *mut c_void", "&mut 4i32 as *mut i32 as *mut c_void"),
            src.replace("call(f,c)", "call(f,0 as *mut c_void)"),
            src.replace("let mut x=3u32;", "let mut x=3u32; let other=fixed;"),
            src.replace("let mut x=3u32;", "let mut x=3u32; let other=pass;"),
            src.replace("let mut x=3u32;", "let mut x=3u32; let other=|| fixed;"),
            src.replace("type Callback=unsafe extern \"C\" fn(u32,*mut c_void)->u32;", "type Callback=Generic<c_void>; type Generic<T>=unsafe extern \"C\" fn(u32,*mut T)->u32;"),
            format!("{src} struct Holder {{ saved: Callback }}"),
            format!("{src} extern \"C\" {{ fn save(cb:Callback); }}"),
        ] {
            let out = check(&invalid, &[]);
            assert!(out.contains("*mut c_void"), "{out}");
        }
        for exposed in ["use_arg", "pass", "fixed"] {
            let out = check(src, &[exposed.to_owned()]);
            assert!(out.contains("*mut c_void"), "{out}");
        }
    }
}
