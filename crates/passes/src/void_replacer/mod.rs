//! Recover the types hidden behind C void pointers before deciding how
//! they are borrowed. The ABI of foreign functions remains unchanged.
use rustc_ast::{
    self as ast,
    mut_visit::{self, MutVisitor},
};
use rustc_ast_pretty::pprust;
use rustc_hash::{FxHashMap, FxHashSet};
use rustc_hir::{self as hir, HirId, def::DefKind};
use rustc_middle::ty::{self, TyCtxt};
use rustc_span::def_id::LocalDefId;
use utils::ir::AstToHir;

use crate::exposed;

mod aggregate;
mod allocation;
mod callbacks;
mod concrete;

#[derive(Default)]
struct Plan {
    parameter: String,
    // HIR type node and its entire replacement type.
    types: FxHashMap<HirId, String>,
    // Expression edits are applied after their children.
    strip: FxHashSet<HirId>,
    sorts: FxHashSet<HirId>,
    casts: FxHashMap<HirId, String>,
    replace: FxHashMap<HirId, String>,
    // One payload parameter per generic item and explicit instances
    // on callee paths when Rust cannot infer them.
    generic: FxHashSet<LocalDefId>,
    args: FxHashMap<HirId, String>,
    // Functions handled as a group, excluded from scalar inference.
    handled: FxHashSet<LocalDefId>,
}

fn void_ptr(tcx: TyCtxt<'_>, t: ty::Ty<'_>) -> bool {
    matches!(t.kind(), ty::RawPtr(elem, _) if elem.is_c_void(tcx))
}

fn is_null(tcx: TyCtxt<'_>, mut expr: &hir::Expr<'_>) -> bool {
    while let hir::ExprKind::Cast(inner, _) = expr.kind {
        expr = inner;
    }
    utils::hir::is_null_pointer(tcx, expr)
}

fn functions(tcx: TyCtxt<'_>) -> impl Iterator<Item = LocalDefId> {
    tcx.hir_body_owners()
        .filter(move |&id| tcx.def_kind(id) == DefKind::Fn)
}

// The libc pass can finish a sort whose backing slice was still a raw
// allocation during void recovery. Use the same checks on its typed AST.
pub(super) fn recover_sorts(
    tcx: TyCtxt<'_>,
    names: &[String],
    map: &AstToHir,
    krate: &mut ast::Crate,
) {
    let mut plan = Plan::default();
    callbacks::collect_sorts(tcx, names, &mut plan);
    if !plan.sorts.is_empty() {
        Apply { map, plan }.visit_crate(krate);
    }
}

pub fn recover(tcx: TyCtxt<'_>, names: &[String]) -> Option<String> {
    let mut krate = utils::ast::expanded_ast(tcx);
    let mut plan = Plan {
        parameter: fresh_parameter(&krate),
        ..Plan::default()
    };
    aggregate::collect(tcx, names, &mut plan);
    allocation::collect(tcx, names, &mut plan);
    callbacks::collect(tcx, names, &mut plan);
    concrete::collect(tcx, names, &mut plan);
    if plan.types.is_empty() && plan.generic.is_empty() && plan.replace.is_empty() {
        return None;
    }
    let map = utils::ast::make_ast_to_hir(&mut krate, tcx);
    utils::ast::remove_unnecessary_items_from_ast(&mut krate);
    Apply { map: &map, plan }.visit_crate(&mut krate);
    Some(pprust::crate_to_string_for_macros(&krate))
}

fn fresh_parameter(krate: &ast::Crate) -> String {
    use rustc_ast::visit::Visitor;
    use rustc_span::{Ident, Symbol};
    struct Names(FxHashSet<Symbol>);
    impl<'a> Visitor<'a> for Names {
        fn visit_ident(&mut self, ident: &'a Ident) {
            self.0.insert(ident.name);
        }
    }
    let mut names = Names(FxHashSet::default());
    names.visit_crate(krate);
    let mut name = "T".to_owned();
    while names.0.contains(&Symbol::intern(&name)) {
        name.push('_');
    }
    name
}

struct Apply<'a> {
    map: &'a AstToHir,
    plan: Plan,
}

impl MutVisitor for Apply<'_> {
    fn visit_item(&mut self, item: &mut ast::Item) {
        if let Some(id) = self.map.global_map.get(&item.id)
            && self.plan.generic.contains(id)
        {
            let generics = match &mut item.kind {
                ast::ItemKind::Fn(f) => &mut f.generics,
                ast::ItemKind::Struct(_, g, _) => g,
                ast::ItemKind::TyAlias(alias) => &mut alias.generics,
                ast::ItemKind::Impl(imp) => &mut imp.generics,
                _ => unreachable!(),
            };
            generics
                .params
                .push(utils::ty_param!("{}", self.plan.parameter));
        }
        mut_visit::walk_item(self, item);
    }

    fn visit_ty(&mut self, t: &mut ast::Ty) {
        if let Some(id) = self.map.local_map.get(&t.id)
            && let Some(new) = self.plan.types.get(id)
        {
            *t = utils::ty!("{new}");
        } else {
            mut_visit::walk_ty(self, t);
        }
    }

    fn visit_expr(&mut self, e: &mut ast::Expr) {
        let id = self.map.local_map.get(&e.id);
        mut_visit::walk_expr(self, e);
        let Some(id) = id else { return };
        if self.plan.sorts.contains(id) {
            callbacks::rewrite_sort(e);
            return;
        }
        if let Some(replacement) = self.plan.replace.get(id) {
            *e = utils::expr!("{replacement}");
            return;
        }
        if self.plan.strip.contains(id)
            && let ast::ExprKind::Cast(inner, _) = &e.kind
        {
            *e = (**inner).clone();
        }
        if let Some(t) = self.plan.args.get(id) {
            *e = utils::expr!("{}::<{t}>", pprust::expr_to_string(e));
        }
        if let Some(t) = self.plan.casts.get(id) {
            *e = utils::expr!("({}) as {t}", pprust::expr_to_string(e));
        }
    }
}

#[cfg(test)]
fn check(code: &str, names: &[String]) -> String {
    let result = utils::compilation::run_compiler_on_str(code, |tcx| recover(tcx, names))
        .unwrap()
        .unwrap_or_else(|| code.to_string());
    utils::compilation::run_compiler_on_str(&result, utils::type_check).expect(&result);
    result
}

#[cfg(test)]
mod tests {
    use super::check;

    #[test]
    fn fresh_parameter_keeps_existing_names_visible() {
        let code = check(
            r#"
            type T=usize;
            type T_=T;
            extern "C" {fn malloc(bytes:T_)->*mut core::ffi::c_void;}
            unsafe fn alloc(size:T)->*mut core::ffi::c_void {malloc(size)}
            unsafe fn run(size:T_)->*mut u8 { alloc(size) as *mut u8 }
        "#,
            &[],
        );
        assert!(
            code.contains("fn alloc<T__>(size: T) -> *mut T__"),
            "{code}"
        );
    }

    #[test]
    fn fresh_generic_storage_preserves_allocation_context() {
        let code = check(
            r#"
            use std::ffi::c_void as V;
            unsafe extern "C" { fn malloc(n:usize)->*mut V; }
            unsafe fn new(n:usize)->*mut V {malloc(n)}
            struct Entry{data:*mut V}
            struct Table{entries:*mut Entry}
            struct S{a:Table,b:Table}
            unsafe fn put(t:*mut Table,v:*mut V){
                (*t).entries=new(core::mem::size_of::<Entry>()) as *mut Entry;
                (*(*t).entries).data=v;
            }
            unsafe fn run(s:*mut S,i:*mut i32,j:*mut f32){
                put(&mut (*s).a,i as *mut V);
                put(&mut (*s).b,j as *mut V);
            }
        "#,
            &[],
        );
        assert!(code.contains("fn new<T>"), "{code}");
        assert!(code.contains("struct Entry<T>"), "{code}");
    }

    #[test]
    fn callback_body_is_also_a_caller_of_ordinary_functions() {
        let code = check(
            r#"
            use std::ffi::c_void as V;
            unsafe fn apply(f:unsafe fn(*mut V)->i32,ctx:*mut V)->i32 {f(ctx)}
            unsafe fn read(v:*mut V)->i32 {*(v as *mut i32)}
            unsafe fn score(p:*mut V)->i32 {let x=p as *mut i32; read(x as *mut V)}
            unsafe fn run(v:*mut i32)->i32 {apply(score,v as *mut V)}
        "#,
            &[],
        );
        assert!(code.contains("fn read(v: *mut i32)"), "{code}");
    }
}
