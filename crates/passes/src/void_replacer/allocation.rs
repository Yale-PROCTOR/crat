//! Preserve one payload type throughout an allocation or forwarding chain.
//! A foreign allocator still takes and returns raw C pointers. Insert casts at
//! those boundaries and instantiate each external use of the chain separately.
use rustc_hir::{
    ExprKind as E,
    def::Res,
    intravisit::{self, Visitor},
};

use super::*;

const VOID: &str = "::core::ffi::c_void";

fn pointer(m: hir::Mutability, elem: &str) -> String {
    format!("*{} {elem}", if m.is_mut() { "mut" } else { "const" })
}

#[derive(Default)]
struct Wrapper<'tcx> {
    input: Option<usize>,
    calls: Vec<&'tcx hir::Expr<'tcx>>,
    deps: FxHashSet<LocalDefId>,
    edits: Plan,
    frees: bool,
}

struct Flow<'a, 'tcx> {
    parameter: &'a str,
    tcx: TyCtxt<'tcx>,
    wrapper: &'a mut Wrapper<'tcx>,
    valid: bool,
}

impl<'tcx> Flow<'_, 'tcx> {
    // A local call is type-preserving only if the callee also passes this
    // analysis. Discard its callers transitively when that fails.
    fn typed_call(&mut self, callee: &hir::Expr<'tcx>) -> Option<bool> {
        let E::Path(hir::QPath::Resolved(_, path)) = callee.kind else { return None };
        let Res::Def(DefKind::Fn, id) = path.res else { return None };
        if self.tcx.is_foreign_item(id) {
            match self.tcx.item_name(id).as_str() {
                "free" => self.wrapper.frees = true,
                "malloc" | "calloc" | "realloc" | "reallocarray" | "aligned_alloc" | "memcpy"
                | "memmove" => {}
                _ => return None,
            }
            Some(false)
        } else {
            self.wrapper.deps.insert(id.as_local()?);
            Some(true)
        }
    }

    fn observe(&mut self, expr: &hir::Expr<'tcx>, m: hir::Mutability) -> Option<()> {
        let typed = match expr.kind {
            E::Path(hir::QPath::Resolved(_, p)) => match p.res {
                Res::Local(_) => true,
                Res::Def(DefKind::Const, _) => false,
                _ => return None,
            },
            E::Block(..) | E::If(..) => true,
            E::Call(f, _) => self.typed_call(f)?,
            E::Cast(inner, _) if matches!(inner.kind, E::Lit(l) if matches!(l.node, ast::LitKind::Int(n, _) if n.0 == 0)) => {
                false
            }
            _ => return None,
        };
        let expected = match self.tcx.parent_hir_node(expr.hir_id) {
            hir::Node::Expr(parent) => match parent.kind {
                E::Call(f, _) => self.typed_call(f)?,
                E::MethodCall(seg, _, [], _) if seg.ident.name.as_str() == "is_null" => {
                    return Some(());
                }
                E::Ret(_) | E::Assign(..) | E::If(..) => true,
                E::Binary(op, ..) if matches!(op.node, hir::BinOpKind::Eq | hir::BinOpKind::Ne) => {
                    true
                }
                _ => return None,
            },
            hir::Node::LetStmt(_) | hir::Node::Block(_) | hir::Node::Item(_) => true,
            _ => return None,
        };
        if expected != typed {
            let ty = pointer(m, if expected { self.parameter } else { VOID });
            self.wrapper.edits.casts.insert(expr.hir_id, ty);
        }
        Some(())
    }
}

impl<'tcx> Visitor<'tcx> for Flow<'_, 'tcx> {
    fn visit_local(&mut self, stmt: &'tcx hir::LetStmt<'tcx>) {
        if let Some(t) = stmt.ty
            && let ty::RawPtr(elem, m) = self
                .tcx
                .typeck(stmt.hir_id.owner)
                .node_type(stmt.pat.hir_id)
                .kind()
            && elem.is_c_void(self.tcx)
        {
            self.wrapper
                .edits
                .types
                .insert(t.hir_id, pointer(*m, self.parameter));
        }
        intravisit::walk_local(self, stmt);
    }

    fn visit_expr(&mut self, expr: &'tcx hir::Expr<'tcx>) {
        // Nested bodies may capture a parameter and constrain its type.
        if matches!(expr.kind, E::Closure(..)) {
            self.valid = false;
            return;
        }
        if let ty::RawPtr(elem, m) = self.tcx.typeck(expr.hir_id.owner).expr_ty(expr).kind()
            && elem.is_c_void(self.tcx)
            && self.observe(expr, *m).is_none()
        {
            self.valid = false;
        }
        if self.valid {
            intravisit::walk_expr(self, expr);
        }
    }
}

fn analyze<'tcx>(
    tcx: TyCtxt<'tcx>,
    id: LocalDefId,
    names: &[String],
    parameter: &str,
) -> Option<Wrapper<'tcx>> {
    let hir::Node::Item(item) = tcx.hir_node_by_def_id(id) else { return None };
    let hir::ItemKind::Fn { sig, .. } = item.kind else { return None };
    let ty = tcx.fn_sig(id).instantiate_identity().skip_binder();
    if !(void_ptr(tcx, ty.output()) || ty.output().is_unit())
        || ty.c_variadic
        || tcx.generics_of(id).count() != 0
        || exposed(tcx, id, names)
    {
        return None;
    }
    let mut w = Wrapper::default();
    for (i, (t, arg)) in ty.inputs().iter().zip(sig.decl.inputs).enumerate() {
        if let ty::RawPtr(elem, m) = t.kind()
            && elem.is_c_void(tcx)
        {
            if w.input.replace(i).is_some() {
                return None;
            }
            w.edits.types.insert(arg.hir_id, pointer(*m, parameter));
        }
    }
    if let ty::RawPtr(_, m) = ty.output().kind()
        && let hir::FnRetTy::Return(out) = sig.decl.output
    {
        w.edits.types.insert(out.hir_id, pointer(*m, parameter));
    }
    if w.edits.types.is_empty() {
        return None;
    }
    let mut v = Flow {
        parameter,
        tcx,
        wrapper: &mut w,
        valid: true,
    };
    v.visit_body(tcx.hir_body_owned_by(id));
    if !v.valid || ty.output().is_unit() && !w.frees {
        return None;
    }
    for path in utils::ir::path_uses(tcx, Res::Def(DefKind::Fn, id.to_def_id())) {
        let hir::Node::Expr(call) = tcx.parent_hir_node(path) else { return None };
        if !matches!(call.kind, E::Call(f, _) if f.hir_id==path) {
            return None;
        }
        w.calls.push(call);
    }
    Some(w)
}

// Push one caller's concrete element through a nested call or conditional
// expression. Commit the edits together only if every branch is compatible.
fn specialize<'tcx>(
    tcx: TyCtxt<'tcx>,
    e: &'tcx hir::Expr<'tcx>,
    calls: &FxHashMap<HirId, Option<usize>>,
    elem: ty::Ty<'tcx>,
    name: &str,
    edits: &mut Plan,
) -> Option<()> {
    let typeck = tcx.typeck(e.hir_id.owner);
    // A null input to a resizing wrapper imposes no element constraint.
    // Type it from the result just like an allocation with no input.
    if let ty::RawPtr(_, m) = typeck.expr_ty(e).kind()
        && is_null(tcx, e)
    {
        edits
            .replace
            .insert(e.hir_id, format!("0 as {}", pointer(*m, name)));
        return Some(());
    }
    let mut recurse = |e| specialize(tcx, e, calls, elem, name, edits);
    match e.kind {
        E::Block(block, _) => recurse(block.expr?),
        E::If(_, yes, Some(no)) => {
            recurse(yes)?;
            recurse(no)
        }
        E::Call(f, args) => {
            if let Some(i) = *calls.get(&e.hir_id)? {
                recurse(&args[i])?;
            }
            edits.args.insert(f.hir_id, name.into());
            Some(())
        }
        E::Cast(source, t) => {
            let ty::RawPtr(src, m) = typeck.expr_ty(source).kind() else { return None };
            if *src != elem {
                return None;
            }
            if !m.is_mut()
                && matches!(
                    typeck.expr_ty(e).kind(),
                    ty::RawPtr(_, hir::Mutability::Mut)
                )
            {
                edits.types.insert(t.hir_id, format!("*mut {name}"));
            } else {
                edits.strip.insert(e.hir_id);
            }
            Some(())
        }
        _ => None,
    }
}

fn instantiate<'tcx>(
    tcx: TyCtxt<'tcx>,
    call: &'tcx hir::Expr<'tcx>,
    calls: &FxHashMap<HirId, Option<usize>>,
    plan: &mut Plan,
) -> Option<()> {
    let E::Call(_, args) = call.kind else { return None };
    let typeck = tcx.typeck(call.hir_id.owner);
    let (root, target) = if typeck.expr_ty(call).is_unit() {
        let E::Cast(source, _) = args[calls[&call.hir_id]?].kind else { return None };
        (call, source)
    } else {
        let (_, hir::Node::Expr(cast)) = tcx.hir_parent_iter(call.hir_id).find(|(_, p)| {
            !matches!(
                p,
                hir::Node::Block(_)
                    | hir::Node::Expr(hir::Expr {
                        kind: E::If(..) | E::Block(..),
                        ..
                    })
            )
        })?
        else {
            return None;
        };
        let E::Cast(root, _) = cast.kind else { return None };
        (root, cast)
    };
    let ty::RawPtr(elem, m) = typeck.expr_ty(target).kind() else { return None };
    // An aggregate rewritten in this pass has an extra type parameter.
    // Preserve its rewritten outer cast to supply that argument.
    if elem.is_c_void(tcx)
        || matches!(elem.kind(),ty::Adt(d,_) if d.did().as_local().is_some_and(|id|plan.generic.contains(&id)))
        || !elem.is_sized(
            tcx,
            ty::TypingEnv::post_analysis(tcx, call.hir_id.owner.def_id),
        )
    {
        return None;
    }
    let mut name = String::new();
    utils::ir::format_mir_ty(&mut name, *elem, tcx).ok()?;
    let mut edits = Plan::default();
    specialize(tcx, root, calls, *elem, &name, &mut edits)?;
    if matches!(typeck.expr_ty(root).kind(),ty::RawPtr(_,k) if k==m) {
        plan.strip.insert(target.hir_id);
    }
    plan.replace.extend(edits.replace);
    plan.args.extend(edits.args);
    plan.types.extend(edits.types);
    plan.strip.extend(edits.strip);
    Some(())
}

pub(super) fn collect(tcx: TyCtxt<'_>, names: &[String], plan: &mut Plan) {
    let mut wrappers: FxHashMap<_, _> = functions(tcx)
        .filter(|id| !plan.handled.contains(id))
        .filter_map(|id| analyze(tcx, id, names, &plan.parameter).map(|w| (id, w)))
        .collect();
    loop {
        let ids: FxHashSet<_> = wrappers.keys().copied().collect();
        wrappers.retain(|_, w| w.deps.is_subset(&ids));
        if wrappers.len() == ids.len() {
            break;
        }
    }
    let forwarding: FxHashSet<_> = wrappers.keys().copied().collect();
    plan.generic.extend(wrappers.keys());
    plan.handled.extend(wrappers.keys());
    let mut calls = FxHashMap::default();
    for (_, w) in wrappers {
        plan.types.extend(w.edits.types);
        plan.casts.extend(w.edits.casts);
        for call in w.calls {
            let E::Call(f, _) = call.kind else { unreachable!() };
            if forwarding.contains(&call.hir_id.owner.def_id) {
                plan.args.insert(f.hir_id, plan.parameter.clone());
            } else {
                // An unmodelled caller retains its erased instance.
                plan.args.insert(f.hir_id, VOID.into());
                calls.insert(call.hir_id, w.input);
            }
        }
    }
    for &id in calls.keys() {
        instantiate(tcx, tcx.hir_expect_expr(id), &calls, plan);
    }
}

#[cfg(test)]
mod tests {
    use super::super::check;

    #[test]
    fn specializes_each_forwarding_caller() {
        let s = check(
            r#"
            use std::ffi::c_void as V;
            fn id(p: *mut V) -> *mut V { p }
            fn wrap(p: *mut V) -> *mut V { if p.is_null() { return p; } id(p) }
            fn a(p: *mut i32) -> *mut i32 { wrap(p as *mut V) as *mut i32 }
            fn b(p: *mut u8) -> *mut u8 { wrap(p as *mut V) as *mut u8 }
            fn c(p: *mut u16, flag: bool) -> *mut u16 {
                (if flag { wrap(id(p as *mut V)) } else { id(p as *mut V) }) as *mut u16
            }
        "#,
            &[],
        );
        assert!(s.contains("fn id<T>(p: *mut T) -> *mut T"), "{s}");
        for call in [
            "id::<T>(p)",
            "wrap::<i32>(p)",
            "wrap::<u8>(p)",
            "wrap::<u16>(id::<u16>(p))",
        ] {
            assert!(s.contains(call), "{s}");
        }
    }

    #[test]
    fn bridges_the_allocator_abi() {
        let s = check(
            r#"
            use std::ffi::c_void as V;
            extern "C" {
                fn malloc(n: usize) -> *mut V;
                fn realloc(p: *mut V, n: usize) -> *mut V;
                fn free(p: *mut V);
            }
            unsafe fn reserve(p: *mut V, n: usize) -> *mut V {
                if p.is_null() { return malloc(n); }
                let r: *mut V = realloc(p,n);
                r
            }
            unsafe fn release(p: *mut V) { free(p) }
            unsafe fn resize(p: *mut *mut i8, n: usize) {
                let q = reserve(p as *mut V, n) as *mut *mut i8;
                release(q as *mut V);
            }
        "#,
            &[],
        );
        assert!(
            s.split_whitespace()
                .collect::<String>()
                .contains("fnrealloc(p:*mutV,n:usize)->*mutV"),
            "{s}"
        );
        for piece in [
            "let r: *mut T",
            "reserve::<*mut i8>(p, n)",
            "release::<*mut i8>(q)",
        ] {
            assert!(s.contains(piece), "{s}");
        }
    }

    #[test]
    fn null_base_is_specialized_from_the_allocation_result() {
        let s = check(
            r#"
            use std::ffi::c_void as V;
            extern "C" { fn realloc(p: *mut V, n: usize) -> *mut V; }
            unsafe fn resize(p: *mut V, n: usize) -> *mut V { realloc(p, n) }
            const EMPTY: *mut V = 0 as *mut V;
            const SENTINEL: *mut V = 1 as *mut V;
            unsafe fn table(n: usize) -> *mut *mut u8 {
                resize(EMPTY, n) as *mut *mut u8
            }
            unsafe fn choose(n: usize, p: *mut i32, init: bool) -> *mut i32 {
                resize(if init { 0 as *const V as *mut V } else { p as *mut V }, n) as *mut i32
            }
            unsafe fn words(n: usize) -> *mut u16 {
                resize(std::ptr::null_mut(), n) as *mut u16
            }
            unsafe fn other(n: usize) -> *mut u64 {
                resize(SENTINEL, n) as *mut u64
            }
        "#,
            &[],
        );
        for instance in [
            "resize::<*mut u8>(0 as *mut *mut u8, n)",
            "resize::<i32>(if init { 0 as *mut i32 } else { p }, n)",
            "resize::<u16>(0 as *mut u16, n)",
            "resize::<::core::ffi::c_void>(SENTINEL, n) as *mut u64",
        ] {
            assert!(s.contains(instance), "{s}");
        }
    }

    #[test]
    fn leaves_constrained_signatures_alone() {
        let code = r#"
            use std::ffi::c_void as V;
            fn exported(p: *mut V) -> *mut V { p }
            fn callback(p: *mut V) -> *mut V { p }
            fn outer(p: *mut V) -> *mut V { callback(p) }
            fn read(p: *mut V) -> *mut V { unsafe { *(p as *mut u8) = 1; } p }
            fn capture(p:*mut V)->*mut V { let _f=||p as *mut i32; p }
            static CALLBACK: fn(*mut V)->*mut V = callback;
        "#;
        let s = check(code, &["exported".into()]);
        assert!(!s.contains("<T>"), "{s}");
    }
}
