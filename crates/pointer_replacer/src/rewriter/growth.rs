//! Checked allocation wrappers can carry a growth policy. Keep their arithmetic,
//! out parameter and failure path, and replace only the storage operation.
use rustc_ast::{
    self as ast,
    mut_visit::{self, MutVisitor},
    ptr::P,
};
use rustc_ast_pretty::pprust::expr_to_string as print;
use rustc_hash::FxHashSet;
use rustc_hir::{
    self as hir, ExprKind as E,
    def::{DefKind, Namespace, Res},
    def_id::{DefId, LocalDefId},
};
use rustc_middle::ty::{self, TyCtxt};
use smallvec::{SmallVec, smallvec};
use utils::{
    hir::{allocator_failure, local_id, parent_expr, reallocator_failure, tests_null},
    ir::{AstToHir, path_uses},
};

#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) struct Resize {
    pub(crate) did: LocalDefId,
    failure: Failure,
    capacity: bool,
    bytes: bool,
    scaled: bool,
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) struct Allocation {
    pub(crate) did: LocalDefId,
    failure: Failure,
    bytes: bool,
    scaled: bool,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Failure {
    Handler(DefId),
    Inline(LocalDefId),
}

impl Failure {
    fn path(self, tcx: TyCtxt<'_>) -> String {
        match self {
            Self::Handler(did) => tcx.def_path_str(did),
            Self::Inline(did) => format!("{}_allocation_failed", tcx.def_path_str(did)),
        }
    }
}

// The later global ownership step may see a sibling emitted during local
// recovery. Only reuse it if it belongs to this rewrite. Any unrelated
// binding (including an import) keeps the original call.
fn helper(tcx: TyCtxt<'_>, did: LocalDefId, capacity: bool) -> Option<(String, bool)> {
    let module = tcx.parent_module_from_def_id(did).into();
    let suffix = if capacity {
        "boxed"
    } else {
        "allocation_failed"
    };
    let name = format!("{}_{suffix}", tcx.item_name(did.to_def_id()));
    let Some(existing) = tcx
        .module_children_local(module)
        .iter()
        .find(|c| c.ident.as_str() == name && c.res.ns() == Some(Namespace::ValueNS))
    else {
        return Some((name, false));
    };
    let Res::Def(DefKind::Fn, other) = existing.res else { return None };
    let body = tcx.hir_maybe_body_owned_by(other.as_local()?)?;
    let source = tcx.hir_maybe_body_owned_by(did)?;
    let generated = if capacity {
        body.params.len() == source.params.len() + 1
            && matches!(body.params[1].pat.kind, hir::PatKind::Binding(_,_,name,_) if name.as_str()=="__crat_init")
    } else {
        let (_, _, _, failure) = utils::hir::allocation_check(source)?;
        let snippet = |span| tcx.sess.source_map().span_to_snippet(span).ok();
        body.params.is_empty()
            && snippet(failure.span)?
                .split_whitespace()
                .eq(snippet(body.value.span)?.split_whitespace())
    };
    generated.then_some((name, true))
}

fn direct_failure(
    tcx: TyCtxt<'_>,
    did: LocalDefId,
    caller: LocalDefId,
    resize: bool,
) -> Option<Failure> {
    if let Some(failure) = if resize {
        reallocator_failure(tcx, did)
    } else {
        allocator_failure(tcx, did)
    } {
        return (failure.is_local()
            && tcx
                .visibility(failure)
                .is_accessible_from(caller.to_def_id(), tcx))
        .then_some(Failure::Handler(failure));
    }
    super::transform::fresh_buffers::checked_allocator(tcx, did, None, resize)?;
    helper(tcx, did, false)?;
    Some(Failure::Inline(did))
}

fn scaled_bytes<'tcx>(tcx: TyCtxt<'tcx>, bytes: &hir::Expr<'_>, elem: ty::Ty<'tcx>) -> bool {
    let width = match bytes.kind {
        E::MethodCall(m, _, [width], _) if m.ident.as_str() == "wrapping_mul" => width,
        E::Binary(op, _, width) if op.node == hir::BinOpKind::Mul => width,
        _ => return false,
    };
    element_width(tcx, width, elem)
}

fn element_count(expr: &ast::Expr, scaled: bool) -> String {
    if scaled {
        match &utils::ast::unwrap_paren(expr).kind {
            ast::ExprKind::MethodCall(m) => return print(&m.receiver),
            ast::ExprKind::Binary(_, left, _) => return print(left),
            _ => {}
        }
    }
    print(expr)
}

fn local_callee(tcx: TyCtxt<'_>, call: &hir::Expr<'_>) -> Option<LocalDefId> {
    let E::Call(f, _) = call.kind else { return None };
    let ty::FnDef(id, _) = tcx.typeck(f.hir_id.owner).expr_ty(f).kind() else { return None };
    id.as_local()
}

pub(super) fn element_width<'tcx>(
    tcx: TyCtxt<'tcx>,
    width: &hir::Expr<'_>,
    elem: ty::Ty<'tcx>,
) -> bool {
    let typeck = tcx.typeck(width.hir_id.owner);
    let width = match width.kind {
        E::Cast(src, _) if typeck.expr_ty(width) == tcx.types.isize => src,
        _ => width,
    };
    let E::Call(f, []) = width.kind else {
        return matches!(
            elem.kind(),
            ty::Int(ty::IntTy::I8) | ty::Uint(ty::UintTy::U8)
        ) && utils::hir::eval_to_int(width, tcx) == Some(1);
    };
    let ty::FnDef(did, args) = typeck.expr_ty(f).kind() else { return false };
    tcx.is_diagnostic_item(rustc_span::sym::mem_size_of, *did) && args.type_at(0) == elem
}

// The wrapper may use the input pointer to test for the first allocation,
// but cannot dereference it, retain it or pass it anywhere else.
fn capacity_failure(tcx: TyCtxt<'_>, did: LocalDefId) -> Option<DefId> {
    let body = tcx.hir_maybe_body_owned_by(did)?;
    let [base, cap, _, ..] = body.params else { return None };
    let ty = tcx.typeck(did);
    let id = base.pat.hir_id;
    if !ty.node_type(id).is_raw_ptr()
        || !ty
            .node_type(cap.pat.hir_id)
            .builtin_deref(true)?
            .is_integral()
        || !body.params[2..]
            .iter()
            .all(|p| ty.node_type(p.pat.hir_id).is_integral())
    {
        return None;
    }
    let E::Block(block, _) = body.value.kind else { return None };
    let [.., alloc, store, ret] = block.stmts else { return None };
    let hir::StmtKind::Semi(ret) = ret.kind else { return None };
    let E::Ret(Some(result)) = ret.kind else { return None };
    let hir::StmtKind::Semi(store) = store.kind else { return None };
    let E::Assign(dst, count, _) = store.kind else { return None };
    let E::Unary(hir::UnOp::Deref, pn) = dst.kind else { return None };
    let hir::StmtKind::Semi(alloc) = alloc.kind else { return None };
    let E::Assign(target, call, _) = alloc.kind else { return None };
    let E::Call(_, [source, dimensions @ ..]) = call.kind else { return None };
    let stride = body.params.last()?.pat.hir_id;
    match dimensions {
        [_, width] if local_id(width)? == stride => {}
        [_] if !path_uses(tcx, Res::Local(stride)).is_empty() => {}
        _ => return None,
    }
    if local_id(target)? != id
        || local_id(source)? != id
        || local_id(result)? != id
        || local_id(pn)? != cap.pat.hir_id
        || local_id(count).is_none()
        || block.expr.is_some()
    {
        return None;
    }
    for path in path_uses(tcx, Res::Local(id)) {
        if ![target.hir_id, source.hir_id, result.hir_id].contains(&path)
            && !tests_null(parent_expr(tcx, path)?, id)
        {
            return None;
        }
    }
    reallocator_failure(tcx, local_callee(tcx, call)?)
}

// Plans consume element counts even when the original expression had
// pointer casts. A cast must not change the units of either the existing
// allocation or its replacement. A null input has no existing layout.
fn owner_element<'tcx>(
    tcx: TyCtxt<'tcx>,
    call: &hir::Expr<'_>,
    source: Option<&hir::Expr<'_>>,
) -> Option<ty::Ty<'tcx>> {
    let tc = tcx.typeck(call.hir_id.owner);
    let pointee = |e: &hir::Expr<'_>| match *tc.expr_ty(e).kind() {
        ty::RawPtr(elem, _) => Some(elem),
        _ => None,
    };
    let result = pointee(call)?;
    let mut elem = result;
    let mut id = call.hir_id;
    while let Some(cast) = parent_expr(tcx, id)
        && matches!(cast.kind, E::Cast(..))
    {
        elem = pointee(cast)?;
        id = cast.hir_id;
    }
    let compatible = |other: ty::Ty<'tcx>| {
        elem == other
            || (elem.is_integral()
                && other.is_integral()
                && elem.int_size_and_signed(tcx).0 == other.int_size_and_signed(tcx).0)
    };
    let mut null_base = true;
    if let Some(mut ptr) = source {
        while let E::Cast(inner, _) = ptr.kind {
            ptr = inner;
        }
        null_base = utils::hir::is_null_pointer(tcx, ptr);
        if !null_base && !compatible(pointee(ptr)?) {
            return None;
        }
    }
    if compatible(result) {
        Some(result)
    } else {
        (null_base && result.is_c_void(tcx)).then_some(elem)
    }
}

pub(crate) fn checked_growth(tcx: TyCtxt<'_>, call: &hir::Expr<'_>) -> Option<Resize> {
    let E::Call(_, [ptr, rest @ ..]) = call.kind else { return None };
    let did = local_callee(tcx, call)?;
    let tc = tcx.typeck(call.hir_id.owner);
    let elem = owner_element(tcx, call, Some(ptr))?;
    let byte = matches!(
        elem.kind(),
        ty::Int(ty::IntTy::I8) | ty::Uint(ty::UintTy::U8)
    );
    let scaled = match rest {
        [length] if !byte && scaled_bytes(tcx, length, elem) => true,
        [_] if byte => false,
        [_, .., width] if element_width(tcx, width, elem) => false,
        _ => return None,
    };
    let capacity = tc.expr_ty_adjusted(&rest[0]).builtin_deref(true).is_some();
    let failure = if capacity {
        let failure = capacity_failure(tcx, did)?;
        helper(tcx, did, true)?;
        Failure::Handler(failure)
    } else {
        direct_failure(tcx, did, call.hir_id.owner.def_id, true)?
    };
    Some(Resize {
        did,
        failure,
        capacity,
        bytes: byte,
        scaled,
    })
}

pub(crate) fn checked_allocation(tcx: TyCtxt<'_>, call: &hir::Expr<'_>) -> Option<Allocation> {
    let did = local_callee(tcx, call)?;
    let elem = owner_element(tcx, call, None)?;
    let bytes = matches!(
        elem.kind(),
        ty::Int(ty::IntTy::I8) | ty::Uint(ty::UintTy::U8)
    );
    let scaled = match call.kind {
        E::Call(_, [size]) if !bytes && scaled_bytes(tcx, size, elem) => true,
        E::Call(_, [size]) if !bytes && element_width(tcx, size, elem) => false,
        E::Call(_, [_, width]) if element_width(tcx, width, elem) => false,
        _ if bytes => false,
        _ => return None,
    };
    let failure = direct_failure(tcx, did, call.hir_id.owner.def_id, false)?;
    Some(Allocation {
        did,
        failure,
        bytes,
        scaled,
    })
}

fn resize(value: &str, bytes: bool) -> String {
    if bytes {
        format!("resize(__crat_count, {value})")
    } else {
        format!("resize_with(__crat_count, || {value})")
    }
}

fn reserve(tcx: TyCtxt<'_>, failure: Failure, data: &str, count: &str, resize: &str) -> String {
    let fail = failure.path(tcx);
    format!(
        "{{let __crat_count={count}; let mut __crat_data = {data};
        if __crat_data.try_reserve_exact(usize::saturating_sub(__crat_count, __crat_data.len())).is_err(){{
            crate::{fail}(); unreachable!()
        }}
        __crat_data.{resize};
        __crat_data.into_boxed_slice()}}"
    )
}

impl Allocation {
    pub(crate) fn render(self, tcx: TyCtxt<'_>, expr: &ast::Expr, value: &str) -> ast::Expr {
        let ast::ExprKind::Call(_, args) = &expr.kind else { unreachable!() };
        let mut count = if !self.bytes && !self.scaled && args.len() == 1 {
            "1usize".to_owned()
        } else {
            element_count(&args[0], self.scaled)
        };
        if !tcx
            .fn_sig(self.did)
            .instantiate_identity()
            .skip_binder()
            .inputs()[0]
            .is_usize()
        {
            count = format!("({count}) as usize")
        }
        if let [_, size] = args.as_slice() {
            let fail = self.failure.path(tcx);
            let width = print(size);
            // Check the requested byte layout before scaling to T. Non-byte
            // arrays have a verified constant size_of width at the call.
            count = format!(
                "usize::checked_mul({count}, ({width}) as usize).filter(|&n| n <= isize::MAX as usize).unwrap_or_else(||{{crate::{fail}(); unreachable!()}})"
            );
            if !self.bytes {
                count = format!("({count}) / (({width}) as usize)");
            }
        }
        utils::ast::parse_expr(reserve(
            tcx,
            self.failure,
            "Vec::new()",
            &count,
            &resize(value, self.bytes),
        ))
    }
}

impl Resize {
    pub(crate) fn render(
        self,
        tcx: TyCtxt<'_>,
        expr: &ast::Expr,
        previous: &str,
        value: &str,
    ) -> ast::Expr {
        // The call visitor can hoist a capacity read ahead of a mutable borrow.
        if let ast::ExprKind::Block(mut block, label) = expr.kind.clone()
            && let Some(ast::Stmt {
                kind: ast::StmtKind::Expr(call),
                ..
            }) = block.stmts.last_mut()
        {
            **call = self.render(tcx, call, previous, value);
            let mut expr = expr.clone();
            expr.kind = ast::ExprKind::Block(block, label);
            return expr;
        }
        let ast::ExprKind::Call(_, args) = &expr.kind else { unreachable!() };
        if self.capacity {
            let helper = tcx.def_path_str(self.did);
            let args = args[1..]
                .iter()
                .map(|arg| print(arg))
                .collect::<Vec<_>>()
                .join(",");
            utils::expr!("crate::{helper}_boxed({previous}, || {value}, {args})")
        } else {
            let mut count = element_count(&args[1], self.scaled);
            if !tcx
                .fn_sig(self.did)
                .instantiate_identity()
                .skip_binder()
                .inputs()[1]
                .is_usize()
            {
                count = format!("({count}) as usize");
            }
            let data = format!("({previous}).unwrap_or_default().into_vec()");
            utils::ast::parse_expr(reserve(
                tcx,
                self.failure,
                &data,
                &count,
                &resize(value, self.bytes),
            ))
        }
    }
}

// Keep a raw helper when some of the callers cannot yet own their arrays.
// All converted element types can share one generic implementation.
pub(crate) fn emit_growth(
    tcx: TyCtxt<'_>,
    krate: &mut ast::Crate,
    map: &AstToHir,
    used: &FxHashSet<LocalDefId>,
) {
    if used.is_empty() {
        return;
    }
    struct Emit<'a, 'tcx> {
        tcx: TyCtxt<'tcx>,
        map: &'a AstToHir,
        used: &'a FxHashSet<LocalDefId>,
    }
    impl MutVisitor for Emit<'_, '_> {
        fn flat_map_item(&mut self, item: P<ast::Item>) -> SmallVec<[P<ast::Item>; 1]> {
            if let Some(&did) = self.map.global_map.get(&item.id)
                && self.used.contains(&did)
                && let ast::ItemKind::Fn(f) = &item.kind
            {
                let fail = capacity_failure(self.tcx, did);
                if fail.is_none()
                    && (allocator_failure(self.tcx, did).is_some()
                        || reallocator_failure(self.tcx, did).is_some())
                {
                    return smallvec![item];
                }
                let Some((name, false)) = helper(self.tcx, did, fail.is_some()) else {
                    return smallvec![item];
                };
                let helper = if let Some(fail) = fail {
                    owned_helper(self.tcx, f, &name, fail)
                } else {
                    let body = &f.body.as_ref().unwrap().stmts;
                    let ast::StmtKind::Expr(test) = &body[body.len() - 2].kind else {
                        unreachable!()
                    };
                    let ast::ExprKind::If(_, failure, _) = &test.kind else { unreachable!() };
                    let mut helper = utils::item!("pub(crate) unsafe fn {name}()->! {{}}");
                    let ast::ItemKind::Fn(f) = &mut helper.kind else { unreachable!() };
                    f.body = Some(failure.clone());
                    helper
                };
                return smallvec![item, P(helper)];
            }
            mut_visit::walk_flat_map_item(self, item)
        }
    }
    Emit { tcx, map, used }.visit_crate(krate);
}

fn owned_helper(tcx: TyCtxt<'_>, original: &ast::Fn, name: &str, fail: DefId) -> ast::Item {
    let input = &original.sig.decl.inputs;
    let ast::PatKind::Ident(_, base, _) = input[0].pat.kind else { unreachable!() };
    let mut item = utils::item!(
        "pub(crate) unsafe fn {name}<T>({base}: Option<Box<[T]>>, __crat_init: fn()->T)->Box<[T]>{{}}"
    );
    let ast::ItemKind::Fn(f) = &mut item.kind else { unreachable!() };
    f.sig.decl.inputs.extend_from_slice(&input[1..]);
    let body = f.body.as_mut().unwrap();
    let [prefix @ .., alloc, store, _] = original.body.as_ref().unwrap().stmts.as_slice() else {
        unreachable!()
    };
    body.stmts.extend_from_slice(prefix);
    struct Null(rustc_span::Symbol);
    impl MutVisitor for Null {
        fn visit_expr(&mut self, e: &mut ast::Expr) {
            if let ast::ExprKind::MethodCall(m) = &e.kind
                && m.seg.ident.as_str() == "is_null"
                && let ast::ExprKind::Path(_, p) = &utils::ast::unwrap_paren(&m.receiver).kind
                && p.segments.last().is_some_and(|s| s.ident.name == self.0)
            {
                *e = utils::expr!("{}.is_none()", self.0);
            } else {
                mut_visit::walk_expr(self, e);
            }
        }
    }
    Null(base.name).visit_block(body);
    // The allocator may take a byte count computed with checked arithmetic
    // or the element count and stride separately. Do not reinterpret the
    // original byte count using the size of the transformed element type.
    let ast::StmtKind::Semi(assign) = &alloc.kind else { unreachable!() };
    let ast::ExprKind::Assign(_, call, _) = &assign.kind else { unreachable!() };
    let ast::ExprKind::Call(_, args) = &call.kind else { unreachable!() };
    let count = match args.as_slice() {
        [_, n, _] => format!("({}) as usize", print(n)),
        [_, bytes] => {
            let ast::PatKind::Ident(_, stride, _) = input.last().unwrap().pat.kind else {
                unreachable!()
            };
            format!("({}) as usize / ({stride} as usize)", print(bytes))
        }
        _ => unreachable!(),
    };
    let result = reserve(
        tcx,
        Failure::Handler(fail),
        &format!("{base}.unwrap_or_default().into_vec()"),
        &count,
        "resize_with(__crat_count, __crat_init)",
    );
    body.stmts
        .push(utils::stmt!("let __crat_result = {result};"));
    body.stmts.push(store.clone());
    body.stmts.push(utils::stmt!("return __crat_result;"));
    item
}

#[cfg(test)]
mod tests {
    use super::*;

    const WRAPPERS: &str = r#"
use core::ffi::c_void;
extern "C" {
    fn reallocarray(p: *mut c_void, n: usize, width: usize) -> *mut c_void;
    fn strcpy(out: *mut i8, src: *const i8) -> *mut i8;
}
fn fail() { std::process::abort(); }
unsafe fn resize<T>(p: *mut T, n: usize, width: usize) -> *mut T {
    let out = reallocarray(p as *mut c_void, n, width) as *mut T;
    if out.is_null() && (p.is_null() || n != 0 && width != 0) { fail(); }
    return out;
}
unsafe fn reserve<T>(n: usize, width: usize) -> *mut T {
    return resize::<T>(0 as *mut T, n, width);
}
"#;

    #[test]
    fn checked_allocations_reject_global_width_changes() {
        let code = format!(
            r#"{WRAPPERS}
static mut BYTES: *mut u8 = std::ptr::null_mut();
unsafe fn write(n: usize) {{
    BYTES = reserve::<u32>(n, size_of::<u32>()) as *mut c_void as *mut u8;
    *BYTES.add(n * 4 - 1) = 0;
}}
"#
        );
        let rewrite = |code: &str| {
            utils::compilation::run_compiler_on_str(code, crate::rewrite_global_arrays).unwrap()
        };
        assert!(rewrite(&code).is_none());
        let valid = code
            .replace("::<u32>", "::<i8>")
            .replace("n * 4 - 1", "n - 1");
        let (translated, _) = rewrite(&valid).unwrap();
        assert!(translated.contains("Option<Box<[u8]>>"), "{translated}");
        utils::compilation::run_compiler_on_str(&translated, utils::type_check).unwrap();
    }

    #[test]
    fn checked_growth_verifies_existing_storage_and_copied_string_widths() {
        let code = format!(
            r#"{WRAPPERS}
unsafe fn check(p: *mut u8, n: usize, src: *const i8) {{
    resize::<u32>(p as *mut u32, n, size_of::<u32>());
    resize::<u32>(0 as *mut u32, n, size_of::<u32>()) as *mut u8;
    resize::<c_void>(0 as *mut c_void, n, size_of::<u32>()) as *mut u32;
    strcpy(reserve::<u32>(n, size_of::<u32>()) as *mut i8, src);
    strcpy(reserve::<u8>(n, size_of::<u8>()) as *mut i8, src);
    resize::<i8>(p as *mut i8, n, size_of::<i8>()) as *mut u8;
}}
"#
        );
        utils::compilation::run_compiler_on_str(&code, |tcx| {
            let id = tcx
                .hir_body_owners()
                .find(|&id| {
                    tcx.def_kind(id) == DefKind::Fn
                        && tcx.item_name(id.to_def_id()).as_str() == "check"
                })
                .unwrap();
            let E::Block(body, _) = tcx.hir_body_owned_by(id).value.kind else { unreachable!() };
            let call = |i: usize| {
                let hir::StmtKind::Semi(mut e) = body.stmts[i].kind else { unreachable!() };
                while let E::Cast(inner, _) = e.kind {
                    e = inner;
                }
                e
            };
            assert!(checked_growth(tcx, call(0)).is_none());
            assert!(checked_growth(tcx, call(1)).is_none());
            assert!(checked_growth(tcx, call(2)).is_some());
            assert!(crate::rewriter::global_arrays::copied_string(tcx, call(3)).is_none());
            assert!(crate::rewriter::global_arrays::copied_string(tcx, call(4)).is_some());
            assert!(checked_growth(tcx, call(5)).is_some());
        })
        .unwrap();
    }
}
