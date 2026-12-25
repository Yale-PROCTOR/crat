use etrace::some_or;
use rustc_ast::{mut_visit::MutVisitor as _, *};
use rustc_ast_pretty::pprust;
use rustc_hash::{FxHashMap, FxHashSet};
use rustc_hir::{
    self as hir, HirId,
    def::{DefKind, Res},
    def_id::LocalDefId,
    intravisit,
};
use rustc_middle::{
    hir::nested_filter,
    ty::{self, Ty, TyCtxt},
};
use rustc_span::{Symbol, sym};
use utils::{expr, item};

use crate::return_escape;

pub fn replace_static(tcx: TyCtxt<'_>) -> String {
    let mut krate = utils::ast::expanded_ast(tcx);
    let ast_to_hir = utils::ast::make_ast_to_hir(&mut krate, tcx);
    utils::ast::remove_unnecessary_items_from_ast(&mut krate);

    let mut statics = FxHashMap::default();
    for def_id in tcx.hir_body_owners() {
        if matches!(tcx.def_kind(def_id), DefKind::Static { .. }) {
            statics.insert(def_id, Vec::new());
        }
    }
    let returned_statics = return_escape::statics_returned_by_non_raw_address(tcx);

    let mut visitor = HirVisitor { tcx, statics };
    tcx.hir_visit_all_item_likes_in_crate(&mut visitor);

    let mut immutables = FxHashSet::default();
    let mut cells = FxHashSet::default();
    let mut refcells = FxHashSet::default();
    for (def_id, exprs) in visitor.statics {
        if exprs.is_empty() || returned_statics.contains(&def_id) {
            continue;
        }
        if exprs.iter().all(|(_, mutated)| !*mutated) {
            immutables.insert(def_id);
        } else if exprs.iter().all(|(e, _)| {
            !matches!(
                e.kind,
                hir::ExprKind::AddrOf(_, _, _) | hir::ExprKind::MethodCall(_, _, _, _)
            )
        }) {
            cells.insert(def_id);
        } else {
            refcells.insert(def_id);
        }
    }

    if !cells.is_empty() || !refcells.is_empty() {
        krate.attrs.extend([
            utils::ast::make_inner_attribute(sym::feature, sym::never_type, tcx),
            utils::ast::make_inner_attribute(
                sym::feature,
                Symbol::intern("thread_local_internals"),
                tcx,
            ),
            utils::ast::make_inner_attribute(
                sym::feature,
                Symbol::intern("as_array_of_cells"),
                tcx,
            ),
        ]);
    }

    let mut visitor = AstVisitor {
        tcx,
        ast_to_hir,
        immutables,
        cells,
        refcells,
        borrows: FxHashMap::default(),
    };
    visitor.visit_crate(&mut krate);

    pprust::crate_to_string_for_macros(&krate)
}

struct AstVisitor<'tcx> {
    tcx: TyCtxt<'tcx>,
    ast_to_hir: utils::ir::AstToHir,
    immutables: FxHashSet<LocalDefId>,
    cells: FxHashSet<LocalDefId>,
    refcells: FxHashSet<LocalDefId>,
    borrows: FxHashMap<Symbol, bool>,
}

impl<'tcx> AstVisitor<'tcx> {
    fn introduce_borrow(&mut self, expr: &mut Expr) {
        for (x, is_mut) in self.borrows.drain() {
            let method = if is_mut {
                "with_borrow_mut"
            } else {
                "with_borrow"
            };
            let e = pprust::expr_to_string(expr);
            *expr = expr!("{x}.{method}(|{x}_ref| {e})");
        }
    }

    fn has_only_new_shared_borrows(&self, had_previous_borrows: bool) -> bool {
        !had_previous_borrows
            && !self.borrows.is_empty()
            && self.borrows.values().all(|is_mut| !*is_mut)
    }

    fn hir_expr_type_contains_ref_or_raw_ptr(&self, expr: &hir::Expr<'_>) -> bool {
        let typeck = self.tcx.typeck(expr.hir_id.owner);
        ty_contains_ref_or_raw_ptr(typeck.expr_ty(expr))
    }

    fn get_hir_parent(&self, hir_id: HirId) -> hir::Node<'tcx> {
        for (_, node) in self.tcx.hir_parent_iter(hir_id) {
            if let hir::Node::Expr(e) = node
                && matches!(e.kind, hir::ExprKind::DropTemps(_))
            {
                continue;
            }
            return node;
        }
        panic!()
    }
}

impl mut_visit::MutVisitor for AstVisitor<'_> {
    fn visit_item(&mut self, item: &mut Item) {
        mut_visit::walk_item(self, item);

        if let ItemKind::Static(box static_item) = &mut item.kind
            && let Some(def_id) = self.ast_to_hir.global_map.get(&item.id)
        {
            if self.immutables.contains(def_id) {
                static_item.mutability = Mutability::Not;
            } else if self.cells.contains(def_id) {
                let name = static_item.ident.name;
                let ty = pprust::ty_to_string(&static_item.ty);
                let init = pprust::expr_to_string(static_item.expr.as_ref().unwrap());
                *item = item!(
                    "thread_local! {{
                        static {name}: std::cell::Cell<{ty}> =
                            const {{ std::cell::Cell::new({init}) }};
                    }}"
                );
            } else if self.refcells.contains(def_id) {
                let name = static_item.ident.name;
                let ty = pprust::ty_to_string(&static_item.ty);
                let init = pprust::expr_to_string(static_item.expr.as_ref().unwrap());
                *item = item!(
                    "thread_local! {{
                        static {name}: std::cell::RefCell<{ty}> =
                            const {{ std::cell::RefCell::new({init}) }};
                    }}"
                );
            }
        }
    }

    fn visit_expr(&mut self, expr: &mut Expr) {
        let had_previous_borrows = !self.borrows.is_empty();
        mut_visit::walk_expr(self, expr);

        let hir_expr = some_or!(self.ast_to_hir.get_expr(expr.id, self.tcx), return);
        match &mut expr.kind {
            ExprKind::Path(_, _) => {
                if let Some(def_id) = get_static_from_hir_expr(hir_expr)
                    && let Some((ctx, is_mut)) = find_context(hir_expr, self.tcx)
                {
                    let x = self.tcx.item_name(def_id.to_def_id());
                    if self.cells.contains(&def_id) && !is_mut {
                        *expr = expr!("{x}.get()");
                    } else if self.refcells.contains(&def_id)
                        && matches!(ctx.kind, hir::ExprKind::Path(..))
                    {
                        *self.borrows.entry(x).or_default() |= is_mut;
                        *expr = expr!("*{x}_ref");
                    }
                }
            }
            ExprKind::Index(base, idx, _) => {
                let hir::ExprKind::Index(hir_base, _, _) = &hir_expr.kind else {
                    panic!("{hir_expr:?}");
                };
                if let Some(def_id) = get_static_from_hir_expr(hir_base)
                    && let Some((_, is_mut)) = find_context(hir_expr, self.tcx)
                {
                    let x = self.tcx.item_name(def_id.to_def_id());
                    if self.cells.contains(&def_id) && !is_mut {
                        let idx = pprust::expr_to_string(idx);
                        *expr = expr!("{x}.with(|__v| __v.as_array_of_cells()[{idx}].get())");
                    } else if self.refcells.contains(&def_id) {
                        *self.borrows.entry(x).or_default() |= is_mut;
                        **base = expr!("{x}_ref");
                    }
                }
            }
            ExprKind::Field(e, _) => {
                let hir::ExprKind::Field(hir_base, _) = &hir_expr.kind else {
                    panic!("{hir_expr:?}");
                };
                if let Some(def_id) = get_static_from_hir_expr(hir_base)
                    && self.refcells.contains(&def_id)
                    && let Some((_, is_mut)) = find_context(hir_expr, self.tcx)
                {
                    let x = self.tcx.item_name(def_id.to_def_id());
                    *self.borrows.entry(x).or_default() |= is_mut;
                    **e = expr!("{x}_ref");
                }
            }
            ExprKind::Assign(lhs, rhs, _) => {
                let hir::ExprKind::Assign(hir_lhs, _, _) = &hir_expr.kind else {
                    panic!("{hir_expr:?}");
                };
                if let Some(def_id) = get_static_from_hir_expr(hir_lhs) {
                    let x = self.tcx.item_name(def_id.to_def_id());
                    if self.cells.contains(&def_id) {
                        let rhs = pprust::expr_to_string(rhs);
                        *expr = expr!("{x}.set({rhs})");
                    } else if self.refcells.contains(&def_id) {
                        *self.borrows.entry(x).or_default() |= true;
                        **lhs = expr!("*{x}_ref");
                    }
                } else if let hir::ExprKind::Index(hir_base, _, _) = hir_lhs.kind
                    && let Some(def_id) = get_static_from_hir_expr(hir_base)
                    && self.cells.contains(&def_id)
                {
                    let x = self.tcx.item_name(def_id.to_def_id());
                    let rhs = pprust::expr_to_string(rhs);
                    let ExprKind::Index(_, idx, _) = &lhs.kind else { panic!("{lhs:?}") };
                    let idx = pprust::expr_to_string(idx);
                    *expr = expr!("{x}.with(|__v| __v.as_array_of_cells()[{idx}].set({rhs}))");
                }
            }
            ExprKind::AssignOp(op, lhs, rhs) => {
                let hir::ExprKind::AssignOp(_, hir_lhs, _) = &hir_expr.kind else {
                    panic!("{hir_expr:?}");
                };
                let op = match op.node {
                    AssignOpKind::AddAssign => "+",
                    AssignOpKind::SubAssign => "-",
                    AssignOpKind::MulAssign => "*",
                    AssignOpKind::DivAssign => "/",
                    AssignOpKind::RemAssign => "%",
                    AssignOpKind::BitXorAssign => "^",
                    AssignOpKind::BitAndAssign => "&",
                    AssignOpKind::BitOrAssign => "|",
                    AssignOpKind::ShlAssign => "<<",
                    AssignOpKind::ShrAssign => ">>",
                };
                if let Some(def_id) = get_static_from_hir_expr(hir_lhs) {
                    let x = self.tcx.item_name(def_id.to_def_id());
                    if self.cells.contains(&def_id) {
                        let rhs = pprust::expr_to_string(rhs);
                        *expr = expr!("{x}.set({x}.get() {op} ({rhs}))");
                    } else if self.refcells.contains(&def_id) {
                        *self.borrows.entry(x).or_default() |= true;
                        **lhs = expr!("*{x}_ref");
                    }
                } else if let hir::ExprKind::Index(hir_base, _, _) = hir_lhs.kind
                    && let Some(def_id) = get_static_from_hir_expr(hir_base)
                    && self.cells.contains(&def_id)
                {
                    let x = self.tcx.item_name(def_id.to_def_id());
                    let rhs = pprust::expr_to_string(rhs);
                    let ExprKind::Index(_, idx, _) = &lhs.kind else { panic!("{lhs:?}") };
                    let idx = pprust::expr_to_string(idx);
                    *expr = expr!(
                        "{x}.with(|__v| {{
                            let __v = &__v.as_array_of_cells()[{idx}];
                            __v.set(__v.get() {op} ({rhs}));
                        }})"
                    );
                }
            }
            ExprKind::AddrOf(kind, mutability, _) => {
                let hir::ExprKind::AddrOf(_, _, hir_e) = &hir_expr.kind else {
                    panic!("{hir_expr:?}");
                };
                if let Some(def_id) = get_static_from_hir_expr(hir_e)
                    && self.refcells.contains(&def_id)
                {
                    let x = self.tcx.item_name(def_id.to_def_id());
                    *self.borrows.entry(x).or_default() |= mutability.is_mut();
                    *expr = match (kind, mutability) {
                        (BorrowKind::Ref, _) => expr!("{x}_ref"),
                        (BorrowKind::Raw, Mutability::Not) => expr!("({x}_ref as *const _)"),
                        (BorrowKind::Raw, Mutability::Mut) => expr!("({x}_ref as *mut _)"),
                    };
                }
            }
            ExprKind::MethodCall(call) => {
                let hir::ExprKind::MethodCall(_, hir_receiver, _, _) = &hir_expr.kind else {
                    panic!("{hir_expr:?}");
                };
                if let Some(def_id) = get_static_from_hir_expr(hir_receiver)
                    && self.refcells.contains(&def_id)
                    && let name = call.seg.ident.name.as_str()
                    && (name == "as_mut_ptr"
                        || name == "as_ptr"
                        || name == "as_mut"
                        || name == "take"
                        || name == "copy_from_slice"
                        || name == "fill")
                {
                    let x = self.tcx.item_name(def_id.to_def_id());
                    *self.borrows.entry(x).or_default() |= true;
                    *expr = expr!("{x}_ref.{name}()");
                }
            }
            ExprKind::Call(box callee, args) => {
                if let Some(box arg) = args.first()
                    && pprust::expr_to_string(arg).ends_with("_ref")
                {
                    let callee_name = pprust::expr_to_string(callee);

                    if callee_name.ends_with("SliceCursor::new") {
                        assert!(args.len() == 1);
                        let arg = pprust::expr_to_string(&args[0]);
                        *expr = expr!(
                            "crate::slice_cursor::SliceCursor::new(unsafe {{ std::slice::from_raw_parts(({arg}).as_ptr(), ({arg}).len()) }})"
                        );
                    } else if callee_name.ends_with("SliceCursorMut::new") {
                        assert!(args.len() == 1);
                        let arg = pprust::expr_to_string(&args[0]);
                        *expr = expr!(
                            "crate::slice_cursor::SliceCursorMut::new(unsafe {{ std::slice::from_raw_parts_mut(({arg}).as_mut_ptr(), ({arg}).len()) }})"
                        );
                    } else if callee_name.ends_with("SliceCursor::with_pos") {
                        assert!(args.len() == 2);
                        let arg = pprust::expr_to_string(&args[0]);
                        let pos = pprust::expr_to_string(&args[1]);
                        *expr = expr!(
                            "crate::slice_cursor::SliceCursor::with_pos(unsafe {{ std::slice::from_raw_parts(({arg}).as_ptr(), ({arg}).len()) }}, {pos})"
                        );
                    } else if callee_name.ends_with("SliceCursorMut::with_pos") {
                        assert!(args.len() == 2);
                        let arg = pprust::expr_to_string(&args[0]);
                        let pos = pprust::expr_to_string(&args[1]);
                        *expr = expr!(
                            "crate::slice_cursor::SliceCursorMut::with_pos(unsafe {{ std::slice::from_raw_parts_mut(({arg}).as_mut_ptr(), ({arg}).len()) }}, {pos})"
                        );
                    }
                }
            }
            _ => {}
        }

        match self.get_hir_parent(hir_expr.hir_id) {
            hir::Node::Expr(e) => {
                if self.has_only_new_shared_borrows(had_previous_borrows)
                    && match e.kind {
                        hir::ExprKind::Call(_, args) => {
                            args.iter().any(|arg| arg.hir_id == hir_expr.hir_id)
                        }
                        _ => false,
                    }
                    && !self.hir_expr_type_contains_ref_or_raw_ptr(hir_expr)
                {
                    self.introduce_borrow(expr);
                }

                if let hir::ExprKind::If(p, _, _) | hir::ExprKind::Ret(Some(p)) = e.kind
                    && std::iter::once(hir_expr.hir_id)
                        .chain(self.tcx.hir_parent_id_iter(hir_expr.hir_id))
                        .any(|id| id == p.hir_id)
                {
                    // Don't introduce borrows at If condition boundary when
                    // the If is embedded in a larger expression — the Stmt
                    // boundary will wrap the whole statement instead.
                    // But do NOT skip for else-if: the inner If is in the
                    // else branch and its condition is a separate scope.
                    let parent_of_if = self.get_hir_parent(e.hir_id);
                    let is_else_if = if let hir::Node::Expr(pe) = parent_of_if
                        && let hir::ExprKind::If(cond, _, _) = &pe.kind
                    {
                        e.hir_id != cond.hir_id
                            && !self
                                .tcx
                                .hir_parent_id_iter(e.hir_id)
                                .any(|id| id == cond.hir_id)
                    } else {
                        false
                    };
                    let skip = matches!(e.kind, hir::ExprKind::If(..))
                        && !is_else_if
                        && !matches!(
                            parent_of_if,
                            hir::Node::Stmt(_) | hir::Node::LetStmt(_) | hir::Node::Block(_)
                        );
                    if !skip {
                        self.introduce_borrow(expr);
                    }
                }
            }
            hir::Node::Stmt(_) | hir::Node::LetStmt(_) => {
                self.introduce_borrow(expr);
            }
            hir::Node::Block(block) => {
                let mut parent = self.get_hir_parent(block.hir_id);
                if let hir::Node::Expr(e) = parent
                    && matches!(e.kind, hir::ExprKind::Block(..))
                {
                    parent = self.get_hir_parent(e.hir_id);
                }
                if !matches!(parent, hir::Node::Expr(e) if matches!(e.kind, hir::ExprKind::If(..)))
                {
                    self.introduce_borrow(expr);
                }
            }
            _ => {}
        }
    }
}

fn ty_contains_ref_or_raw_ptr(ty: Ty<'_>) -> bool {
    match ty.kind() {
        ty::Ref(..) | ty::RawPtr(..) => true,
        ty::Array(ty, _) | ty::Slice(ty) => ty_contains_ref_or_raw_ptr(*ty),
        ty::Tuple(tys) => tys.iter().any(ty_contains_ref_or_raw_ptr),
        ty::Adt(_, args) => args.types().any(ty_contains_ref_or_raw_ptr),
        _ => false,
    }
}

fn get_static_from_hir_expr(expr: &hir::Expr<'_>) -> Option<LocalDefId> {
    if let hir::ExprKind::Path(hir::QPath::Resolved(_, path)) = &expr.kind
        && let Res::Def(DefKind::Static { .. }, def_id) = path.res
        && let Some(def_id) = def_id.as_local()
    {
        Some(def_id)
    } else {
        None
    }
}

fn find_context<'a, 'tcx>(
    mut expr: &'a hir::Expr<'tcx>,
    tcx: TyCtxt<'tcx>,
) -> Option<(&'a hir::Expr<'tcx>, bool)> {
    let mut mutated = false;
    for (_, node) in tcx.hir_parent_iter(expr.hir_id) {
        match node {
            hir::Node::Expr(parent) => match parent.kind {
                hir::ExprKind::MethodCall(method, receiver, _, _) => {
                    if receiver.hir_id == expr.hir_id {
                        let method = method.ident.name.as_str();
                        match method {
                            "as_ref" | "as_mut" | "as_mut_ptr" | "copy_from_slice" | "fill"
                            | "take" => {
                                expr = parent;
                                mutated = true;
                            }
                            "as_ptr" | "offset" => {
                                expr = parent;
                            }
                            "is_null" | "is_none" | "is_some" | "unwrap" | "expect" => {}
                            _ if method.starts_with("wrapping_") => {}
                            _ => {
                                // A method taking a copy by value only reads the static.
                                let owner = receiver.hir_id.owner;
                                let typeck = tcx.typeck(owner);
                                if !typeck.expr_adjustments(receiver).is_empty()
                                    || !tcx.type_is_copy_modulo_regions(
                                        ty::TypingEnv::post_analysis(tcx, owner),
                                        typeck.expr_ty(receiver),
                                    )
                                {
                                    return None;
                                }
                            }
                        }
                    }
                    break;
                }
                hir::ExprKind::DropTemps(..) => {}
                hir::ExprKind::Field(..) | hir::ExprKind::Index(..) => {
                    expr = parent;
                }
                hir::ExprKind::AddrOf(_, mutability, _) => {
                    mutated |= mutability.is_mut();
                    expr = parent;
                    break;
                }
                hir::ExprKind::Assign(lhs, _, _) | hir::ExprKind::AssignOp(_, lhs, _) => {
                    if lhs.hir_id == expr.hir_id {
                        expr = parent;
                        mutated = true;
                    }
                    break;
                }
                _ => break,
            },
            hir::Node::Item(..)
            | hir::Node::ExprField(..)
            | hir::Node::Stmt(..)
            | hir::Node::Block(..)
            | hir::Node::LetStmt(..) => break,
            _ => panic!("{node:?}"),
        }
    }
    Some((expr, mutated))
}

struct HirVisitor<'tcx> {
    tcx: TyCtxt<'tcx>,
    statics: FxHashMap<LocalDefId, Vec<(&'tcx hir::Expr<'tcx>, bool)>>,
}

impl<'tcx> intravisit::Visitor<'tcx> for HirVisitor<'tcx> {
    type NestedFilter = nested_filter::OnlyBodies;

    fn maybe_tcx(&mut self) -> Self::MaybeTyCtxt {
        self.tcx
    }

    fn visit_expr(&mut self, expr: &'tcx hir::Expr<'tcx>) {
        if let Some(def_id) = get_static_from_hir_expr(expr)
            && let Some(uses) = self.statics.get_mut(&def_id)
        {
            if let Some(context) = find_context(expr, self.tcx) {
                uses.push(context);
            } else {
                self.statics.remove(&def_id);
            }
        }

        intravisit::walk_expr(self, expr);
    }
}

#[cfg(test)]
mod tests {
    fn run_test(code: &str, includes: &[&str], excludes: &[&str]) {
        let s = utils::compilation::run_compiler_on_str(code, super::replace_static).unwrap();
        utils::compilation::run_compiler_on_str(&s, utils::type_check).expect(&s);
        for include in includes {
            assert!(s.contains(include), "Expected to find `{include}` in:\n{s}");
        }
        for exclude in excludes {
            assert!(
                !s.contains(exclude),
                "Expected not to find `{exclude}` in:\n{s}"
            );
        }
    }

    #[test]
    fn test_immutable() {
        let code = r#"
static mut X: u32 = 0;
unsafe fn f() -> u32 { X }
"#;
        run_test(code, &["static X"], &["static mut"]);
    }

    #[test]
    fn test_cell_assign() {
        let code = r#"
static mut X: u32 = 0;
unsafe fn f(x: u32) { X = X + x; }
"#;
        run_test(
            code,
            &["thread_local", "std::cell::Cell", ".get()", ".set"],
            &["static mut"],
        );
    }

    #[test]
    fn test_cell_assign_op() {
        let code = r#"
static mut X: u32 = 0;
unsafe fn f(x: u32) { X += x; }
"#;
        run_test(
            code,
            &["thread_local", "std::cell::Cell", ".get()", ".set"],
            &["static mut"],
        );
    }

    #[test]
    fn test_overflowing_arithmetic_reads_static() {
        let code = r#"
static mut N: i64 = 0;
unsafe fn f(digit: i64) {
    let (product, _) = N.overflowing_mul(10);
    *Some(&mut N).unwrap() = product;
    let (sum, _) = N.overflowing_add(digit);
    N = sum;
}
"#;
        run_test(
            code,
            &[
                "N.with_borrow(",
                ".overflowing_mul(10)",
                ".overflowing_add(digit)",
            ],
            &["static mut"],
        );
    }

    #[test]
    fn test_offset_from_reads_pointer_value() {
        let code = r#"
static mut P: *mut u8 = std::ptr::null_mut();
unsafe fn f(p: *mut u8, base: *mut u8) -> isize {
    P = p;
    P.offset_from(base)
}
"#;
        run_test(code, &["P.get().offset_from(base)"], &["static mut"]);
    }

    #[test]
    fn test_map_reads_optional_pointer_value() {
        let code = r#"
static mut OUT: Option<*mut dyn std::io::Write> = None;
unsafe fn f(p: *mut dyn std::io::Write) -> Option<&'static mut dyn std::io::Write> {
    OUT = Some(p);
    OUT.map(|x| &mut *x)
}
"#;
        run_test(code, &["OUT.get().map("], &["static mut OUT"]);
    }

    #[test]
    fn test_unknown_borrowing_method_keeps_only_its_static() {
        let code = r#"
struct Counter(u32);
impl Copy for Counter {}
impl Clone for Counter { fn clone(&self) -> Self { *self } }
impl Counter {
    fn map(&mut self) { self.0 += 1; }
}
static mut X: Counter = Counter(0);
static mut Y: u32 = 0;
unsafe fn f() {
    Y = X.0;
    X.map();
}
"#;
        run_test(
            code,
            &["static mut X", "X.map()", "Y.set("],
            &["static mut Y"],
        );
    }

    #[test]
    fn test_cell_array_assign() {
        let code = r#"
static mut X: [u32; 1] = [0; 1];
unsafe fn f(i: usize, x: u32) { X[i] = X[i] + x; }
"#;
        run_test(
            code,
            &["thread_local", "std::cell::Cell", ".get()", ".set"],
            &["static mut"],
        );
    }

    #[test]
    fn test_cell_array_assign_op() {
        let code = r#"
static mut X: [u32; 1] = [0; 1];
unsafe fn f(i: usize, x: u32) { X[i] += x; }
"#;
        run_test(
            code,
            &["thread_local", "std::cell::Cell", ".get()", ".set"],
            &["static mut"],
        );
    }

    #[test]
    fn test_refcell_ref() {
        let code = r#"
static mut X: i32 = 0;
unsafe fn f() { g(&mut X); h(&X); }
unsafe fn g(x: &mut i32) { *x = 1; }
unsafe fn h(x: &i32) -> i32 { *x }
"#;
        run_test(
            code,
            &[
                "thread_local",
                "std::cell::RefCell",
                ".with_borrow_mut(",
                ".with_borrow(",
            ],
            &["static mut"],
        );
    }

    #[test]
    fn test_refcell_raw_ptr() {
        let code = r#"
static mut X: i32 = 0;
unsafe fn f() { g(&raw mut X); h(&raw const X); }
unsafe fn g(x: *mut i32) { *x = 1; }
unsafe fn h(x: *const i32) -> i32 { *x }
"#;
        run_test(
            code,
            &[
                "thread_local",
                "std::cell::RefCell",
                ".with_borrow_mut(",
                ".with_borrow(",
            ],
            &["static mut"],
        );
    }

    #[test]
    fn test_refcell_path() {
        let code = r#"
static mut X: i32 = 0;
unsafe fn f() { g(&mut X); if X == 1 { h(X); } }
unsafe fn g(x: &mut i32) { *x = 1; }
unsafe fn h(x: i32) -> i32 { x }
"#;
        run_test(
            code,
            &[
                "thread_local",
                "std::cell::RefCell",
                ".with_borrow_mut(",
                ".with_borrow(",
            ],
            &["static mut"],
        );
    }

    #[test]
    fn test_refcell_assign() {
        let code = r#"
static mut X: i32 = 0;
unsafe fn f() { g(&mut X); X = 1; }
unsafe fn g(x: &mut i32) { *x = 1; }
"#;
        run_test(
            code,
            &["thread_local", "std::cell::RefCell", ".with_borrow_mut("],
            &["static mut"],
        );
    }

    #[test]
    fn test_refcell_assign_op() {
        let code = r#"
static mut X: i32 = 0;
unsafe fn f() { g(&mut X); X += 1; }
unsafe fn g(x: &mut i32) { *x = 1; }
"#;
        run_test(
            code,
            &["thread_local", "std::cell::RefCell", ".with_borrow_mut("],
            &["static mut"],
        );
    }

    #[test]
    fn test_refcell_array() {
        let code = r#"
static mut X: [i32; 1] = [0; 1];
unsafe fn f(i: usize) { g(X.as_mut_ptr()); let _ = X[i]; }
unsafe fn g(x: *mut i32) { *x = 1; }
"#;
        run_test(
            code,
            &[
                "thread_local",
                "std::cell::RefCell",
                ".with_borrow_mut(",
                ".with_borrow(",
            ],
            &["static mut"],
        );
    }

    #[test]
    fn test_refcell_array_assign() {
        let code = r#"
static mut X: [i32; 1] = [0; 1];
unsafe fn f(i: usize) { g(X.as_mut_ptr()); X[i] = 1; }
unsafe fn g(x: *mut i32) { *x = 1; }
"#;
        run_test(
            code,
            &["thread_local", "std::cell::RefCell", ".with_borrow_mut("],
            &["static mut"],
        );
    }

    #[test]
    fn test_refcell_array_assign_op() {
        let code = r#"
static mut X: [i32; 1] = [0; 1];
unsafe fn f(i: usize) { g(X.as_mut_ptr()); X[i] += 1; }
unsafe fn g(x: *mut i32) { *x = 1; }
"#;
        run_test(
            code,
            &["thread_local", "std::cell::RefCell", ".with_borrow_mut("],
            &["static mut"],
        );
    }

    #[test]
    fn test_refcell_struct() {
        let code = r#"
struct S { x: i32, y: i32 }
static mut X: S = S { x: 0, y: 0 };
unsafe fn f() { g(&mut X); h(X.x, X.y); }
unsafe fn g(x: &mut S) { x.x = 1; x.y = 2; }
unsafe fn h(x: i32, y: i32) -> i32 { x + y }
"#;
        run_test(
            code,
            &[
                "thread_local",
                "std::cell::RefCell",
                ".with_borrow_mut(",
                ".with_borrow(",
            ],
            &["static mut"],
        );
    }

    #[test]
    fn test_refcell_struct_assign() {
        let code = r#"
struct S { x: i32, y: i32 }
static mut X: S = S { x: 0, y: 0 };
unsafe fn f() { g(&mut X); X.x = 1; X.y = 2; }
unsafe fn g(x: &mut S) { x.x = 1; x.y = 2; }
"#;
        run_test(
            code,
            &["thread_local", "std::cell::RefCell", ".with_borrow_mut("],
            &["static mut"],
        );
    }

    #[test]
    fn test_refcell_return() {
        let code = r#"
static mut X: i32 = 0;
unsafe fn f() -> *mut i32 { X = 1; return &raw mut X; }
"#;
        run_test(
            code,
            &["thread_local", "std::cell::RefCell", ".with_borrow_mut("],
            &["static mut"],
        );
    }

    #[test]
    fn test_reference_return_keeps_static_mut() {
        let code = r#"
unsafe fn f<'a>(outer: &'a mut i32) -> &'a mut i32 {
    static mut X: i32 = 1;
    if *outer >= X {
        X += *outer;
        return (Some(&mut X)).unwrap();
    } else {
        *outer += X;
        return outer;
    }
}
"#;
        run_test(
            code,
            &["static mut X"],
            &["thread_local", "std::cell::RefCell", ".with_borrow_mut("],
        );
    }

    #[test]
    fn test_refcell_multiple() {
        let code = r#"
static mut X: i32 = 0;
static mut Y: i32 = 0;
unsafe fn f() { g(&mut X, &mut Y); }
unsafe fn g(x: &mut i32, y: &mut i32) { *x = 1; *y = 2; }
"#;
        run_test(
            code,
            &["thread_local", "std::cell::RefCell", ".with_borrow_mut("],
            &["static mut"],
        );
    }

    #[test]
    fn test_refcell_if_assign() {
        let code = r#"
static mut X: [i32; 10] = [0; 10];
unsafe fn f() { g(X.as_mut_ptr()); X[0] = if X[1] != 0 { 1 } else { 0 }; }
unsafe fn g(x: *mut i32) { *x = 1; }
"#;
        run_test(
            code,
            &["thread_local", "std::cell::RefCell", ".with_borrow_mut("],
            &["static mut"],
        );
    }

    #[test]
    fn test_refcell_if_call() {
        let code = r#"
static mut S: [i32; 10] = [0; 10];
unsafe fn f() {
    h(S.as_mut_ptr());
    g(S[0], if S[1] != 0 { 1 } else { 0 });
}
unsafe fn g(x: i32, y: i32) {}
unsafe fn h(x: *mut i32) { *x = 1; }
"#;
        run_test(
            code,
            &["thread_local", "std::cell::RefCell", ".with_borrow_mut("],
            &["static mut"],
        );
    }

    #[test]
    fn test_refcell_option_methods() {
        let code = r#"
static mut S: Option<i32> = None;
unsafe fn f() {
    S = Some(1);
    if S.as_mut().is_some() {}
    let _x = S.take();
}
"#;
        run_test(
            code,
            &["thread_local", "std::cell::RefCell", ".with_borrow_mut("],
            &["static mut"],
        );
    }

    #[test]
    fn test_refcell_field_offset() {
        let code = r#"
struct S { p: *const u8, i: usize }
static mut S: S = S { p: 0 as *const u8, i: 0 };
unsafe fn f() -> *const u8 {
    S.i = 1;
    S.p.offset(S.i as isize)
}
"#;
        run_test(
            code,
            &["thread_local", "std::cell::RefCell", ".with_borrow("],
            &["static mut"],
        );
    }

    #[test]
    fn test_refcell_else_if() {
        let code = r#"
static mut S: [i32; 10] = [0; 10];
unsafe fn f(y: i32) -> i32 {
    if y != 0 {
        return 0
    } else if S[0] != 0 {
        return 1
    }
    return g(&mut S);
}
unsafe fn g(x: &mut [i32; 10]) -> i32 { x[0] }
"#;
        run_test(
            code,
            &["thread_local", "std::cell::RefCell", ".with_borrow("],
            &["static mut"],
        );
    }

    #[test]
    fn test_refcell_call_arg_read() {
        let code = r#"
struct Node { id: i32, active: i32 }
impl Copy for Node {}
impl Clone for Node { fn clone(&self) -> Self { *self } }
static mut S: [Node; 10] = [Node { id: 0, active: 0 }; 10];
unsafe fn f() -> *mut Node { S.as_mut_ptr() }
unsafe fn g() -> i32 {
    let mut sum = 0;
    let mut i = 0;
    while i < 10 {
        if S[i].active != 0 {
            sum += h(S[i].id);
        }
        i += 1;
    }
    sum
}
unsafe fn h(x: i32) -> i32 { x }
"#;
        run_test(
            code,
            &["thread_local", "std::cell::RefCell", "h(S.with_borrow("],
            &["static mut", "S.with_borrow(|S_ref| sum += h"],
        );
    }

    #[test]
    fn test_refcell_option_ref_call_arg() {
        let code = r#"
struct Hooks { allocate: Option<unsafe fn(usize) -> *mut u8> }
static mut global_hooks: Hooks = Hooks { allocate: None };
unsafe fn f() -> usize {
    global_hooks.allocate = None;
    new_item(Some(&global_hooks))
}
unsafe fn new_item(hooks: Option<&Hooks>) -> usize {
    if hooks.is_some() { 1 } else { 0 }
}
"#;
        run_test(
            code,
            &[
                "thread_local",
                "std::cell::RefCell",
                "global_hooks.with_borrow(|global_hooks_ref|",
                "new_item(Some(global_hooks_ref))",
            ],
            &[
                "static mut",
                "new_item(global_hooks.with_borrow(|global_hooks_ref| Some(global_hooks_ref)))",
            ],
        );
    }

    #[test]
    fn test_refcell_function_pointer_field_call() {
        let code = r#"
struct Hooks { deallocate: Option<unsafe fn(*mut u8)> }
static mut global_hooks: Hooks = Hooks { deallocate: None };
unsafe fn f(ptr: *mut u8) {
    touch(&mut global_hooks);
    global_hooks.deallocate = None;
    if global_hooks.deallocate.is_some() {
        (global_hooks.deallocate).unwrap()(ptr);
    }
}
unsafe fn touch(hooks: &mut Hooks) {}
"#;
        run_test(
            code,
            &[
                "thread_local",
                "std::cell::RefCell",
                "global_hooks.with_borrow(|global_hooks_ref|",
                "(global_hooks_ref.deallocate).unwrap()(ptr)",
            ],
            &[
                "static mut",
                "(global_hooks_ref.deallocate).unwrap()(global_hooks.with_borrow(",
            ],
        );
    }

    #[test]
    fn test_refcell_reference_arg_keeps_later_args_in_scope() {
        let code = r#"
static mut S: [i32; 2] = [0; 2];
unsafe fn f() {
    g(S.as_mut_ptr());
    h(std::slice::from_ref(&S[0]), S[1]);
}
unsafe fn g(x: *mut i32) { *x = 1; }
unsafe fn h(x: &[i32], y: i32) -> i32 { x[0] + y }
"#;
        run_test(
            code,
            &[
                "thread_local",
                "std::cell::RefCell",
                "S.with_borrow(|S_ref| h(std::slice::from_ref(&S_ref[0]), S_ref[1]))",
            ],
            &[
                "static mut",
                "h(std::slice::from_ref(&S.with_borrow(",
                "S.with_borrow(|S_ref| S_ref[1])",
            ],
        );
    }
}
