//! Give read-only getenv results an owner for the duration of their use.
//! A private forwarder can return that owner if all callers borrow locally.
use rustc_hir::ExprKind as E;
use utils::hir::{called_function, foreign_c_symbol, is_null_pointer, return_parts, tests_null};

use super::*;

/// Empty means absent. A present empty C string contains one trailing NUL.
pub(super) fn value_bytes(key: &str) -> String {
    format!(
        "::std::env::var_os({key})
         .map(|s| ::std::os::unix::ffi::OsStringExt::into_vec(s).into_iter()
             .map(|b| b as i8).chain([0]).collect::<Vec<i8>>()).unwrap_or_default()"
    )
}

fn value_type() -> Ty {
    utils::ty!("Vec<i8>")
}

pub(super) struct Sites<'a, 'ast>(
    pub(super) &'a utils::ir::AstToHir,
    pub(super) FxHashMap<HirId, &'ast Expr>,
);

impl<'ast> Visitor<'ast> for Sites<'_, 'ast> {
    fn visit_expr(&mut self, e: &'ast Expr) {
        if matches!(e.kind, ExprKind::Call(..) | ExprKind::If(..))
            && let Some(&id) = self.0.local_map.get(&e.id)
        {
            self.1.insert(id, e);
        }
        visit::walk_expr(self, e);
    }
}

#[derive(Default)]
struct Plan {
    edits: FxHashMap<HirId, Expr>,
    owners: FxHashMap<HirId, Stmt>,
    values: FxHashSet<HirId>,
}

// Accept only the placeholder-length checked view consumed by a local call.
// A returned reference could outlive the newly owned string.
fn borrowed_view(tcx: TyCtxt<'_>, call: &hir::Expr<'_>, slot: HirId) -> Option<HirId> {
    let (_, ASSUMED_RAW_SLICE_LEN, false) = spawn::slice_view(tcx, call)? else { return None };
    let hir::Node::Block(block) = tcx.parent_hir_node(call.hir_id) else { return None };
    let view = parent_expr(tcx, tcx.parent_hir_id(block.hir_id))?;
    let (ptr, ASSUMED_RAW_SLICE_LEN) = spawn::null_checked_slice(tcx, view)? else { return None };
    let consumer = parent_expr(tcx, view.hir_id)?;
    let callee = spawn::local_callee(tcx, consumer)?;
    let E::Call(_, args) = consumer.kind else { return None };
    let index = args.iter().position(|arg| arg.hir_id == view.hir_id)?;
    let sig = tcx.fn_sig(callee).instantiate_identity().skip_binder();
    let TyKind::Ref(region, t, Mutability::Not) = sig.inputs().get(index)?.kind() else {
        return None;
    };
    if region.is_static() || !t.is_slice() {
        return None;
    }
    (ptr == slot && !paths::borrows_data(tcx, consumer)).then_some(view.hir_id)
}

fn copied(tcx: TyCtxt<'_>, src: HirId) -> bool {
    let Some(call) = parent_expr(tcx, src) else { return false };
    matches!(call.kind, E::Call(_, [_, arg, _]) if arg.hir_id == src)
        && called_function(call)
            .and_then(|d| foreign_c_symbol(tcx, d))
            .is_some_and(|name| name.as_str() == "strncpy")
}

// A raw source can be supplied separately, but never let a second lookup
// compete with the first owner for the same slot.
fn fallback(tcx: TyCtxt<'_>, mut rhs: &hir::Expr<'_>) -> bool {
    while let E::Cast(inner, _) = rhs.kind {
        rhs = inner;
    }
    if local_id(rhs).is_some() {
        return true;
    }
    let Some(f) = spawn::local_callee(tcx, rhs) else { return false };
    !matches!(return_parts(tcx.hir_body_owned_by(f)), Some(([], e))
        if called_function(e).and_then(|d| foreign_c_symbol(tcx, d))
            .is_some_and(|name| name.as_str() == "getenv"))
}

// The storage introduced before an assignment must outlive every consumer.
// Do not let the pointer survive a previous iteration or a conditional block.
fn owner_scope(tcx: TyCtxt<'_>, assign: HirId, uses: &[HirId]) -> Option<()> {
    let hir::Node::Stmt(stmt) = tcx.parent_hir_node(assign) else { return None };
    let block = tcx.parent_hir_id(stmt.hir_id);
    let repeated = tcx.hir_parent_iter(assign).any(|(_, node)| {
        matches!(
            node,
            hir::Node::Expr(hir::Expr {
                kind: E::Loop(..) | E::Closure(..),
                ..
            })
        )
    });
    (!repeated
        && parent_expr(tcx, *uses.first()?)?.hir_id == assign
        && uses
            .iter()
            .all(|&id| tcx.hir_parent_iter(id).any(|(p, _)| p == block)))
    .then_some(())
}

impl Plan {
    fn local(
        &mut self,
        visitor: &TransformVisitor<'_>,
        nodes: &FxHashMap<HirId, &Expr>,
        source: HirId,
        value: String,
    ) -> Option<()> {
        let tcx = visitor.tcx;
        let (source, slot, assign) = paths::destination(tcx, source)?;
        let hir::Node::LetStmt(decl) = tcx.parent_hir_node(slot) else { return None };
        let hir::PatKind::Binding(_, _, name, None) = decl.pat.kind else { return None };
        let slice = match tcx.typeck(slot.owner).node_type(slot).kind() {
            TyKind::RawPtr(t, _) if *t == tcx.types.i8 => false,
            TyKind::Ref(_, t, Mutability::Not) if matches!(t.kind(), TyKind::Slice(b) if *b == tcx.types.i8) => {
                true
            }
            _ => return None,
        };
        let mut views = vec![];
        let mut null_checks = vec![];
        let mut raw = false;
        let uses = visitor.uses.locals.get(&slot)?;
        for &id in uses {
            if id.owner != slot.owner {
                return None;
            }
            let op = parent_expr(tcx, id)?;
            match op.kind {
                E::Assign(dst, _, _) if dst.hir_id == id && Some(op.hir_id) == assign => {}
                E::Assign(dst, rhs, _) if dst.hir_id == id && !slice && fallback(tcx, rhs) => {
                    raw = true
                }
                E::MethodCall(_, _, [], _) if tests_null(op, slot) => null_checks.push(op.hir_id),
                E::MethodCall(m, _, [], _)
                    if slice
                        && (m.ident.as_str() == "is_empty"
                            || (m.ident.as_str() == "as_ptr" && copied(tcx, op.hir_id))) => {}
                E::Call(..) if copied(tcx, id) => raw = true,
                E::Call(..) => views.push(borrowed_view(tcx, op, slot)?),
                _ => return None,
            }
        }

        if raw {
            // A separate fallback may still supply a native pointer. Keep its
            // path intact and borrow the known length on the environment path.
            let assign = assign?;
            owner_scope(tcx, assign, uses)?;
            let owner = format!("___env_{name}");
            self.owners
                .insert(assign, utils::stmt!("let {owner} = {value};"));
            self.edits.insert(
                source,
                expr!(
                    "if {owner}.is_empty() {{ ::std::ptr::null_mut() }}
                     else {{ {owner}.as_ptr().cast_mut() }}"
                ),
            );
            for view in views {
                let old = pprust::expr_to_string(nodes.get(&view)?);
                self.edits.insert(
                    view,
                    expr!(
                        "if ::std::ptr::eq({name}, {owner}.as_ptr()) {{
                            {owner}.as_slice()
                        }} else {{ {old} }}"
                    ),
                );
            }
            return Some(());
        }
        if assign.is_some()
            && let Some(init) = decl.init
        {
            if !is_null_pointer(tcx, init)
                && !matches!(init.kind, E::AddrOf(_, _, e) if matches!(e.kind, E::Array([])))
            {
                return None;
            }
            self.edits.insert(init.hir_id, expr!("Vec::new()"));
        }
        self.values.insert(slot);
        self.edits.insert(source, expr!("{value}"));
        for check in null_checks {
            self.edits.insert(check, expr!("{name}.is_empty()"));
        }
        for view in views {
            self.edits.insert(view, expr!("{name}.as_slice()"));
        }
        Some(())
    }
}

impl TransformVisitor<'_> {
    pub(super) fn recover_environment_values(
        &mut self,
        nodes: &FxHashMap<HirId, &Expr>,
        exports: &[String],
    ) {
        let tcx = self.tcx;
        for (&id, &site) in nodes {
            let ExprKind::Call(_, args) = &site.kind else { continue };
            let [key] = args.as_slice() else { continue };
            let hir::Node::Expr(call) = tcx.hir_node(id) else { continue };
            if called_function(call)
                .and_then(|d| foreign_c_symbol(tcx, d))
                .is_none_or(|name| name.as_str() != "getenv")
            {
                continue;
            }
            let result = match paths::checked_slice(tcx, id) {
                Some((_, true)) => continue,
                Some((block, false)) => block,
                None => id,
            };
            if self.replacements.contains_key(&result) {
                continue;
            }
            let f = id.owner.def_id;
            let forwarder = tcx.def_kind(f) == DefKind::Fn
                && !tcx.visibility(f).is_public()
                && !crate::exposed(tcx, f, exports)
                && matches!(return_parts(tcx.hir_body_owned_by(f)), Some(([], e)) if e.hir_id == id);
            let saved = self.bytemuck;
            let mut plan = Plan::default();
            let success = self.environment_key(key).and_then(|key| {
                let bytes = value_bytes(&key);
                if !forwarder {
                    return plan.local(self, nodes, result, bytes);
                }
                for caller in variadic::direct_calls(tcx, f)? {
                    plan.local(
                        self,
                        nodes,
                        caller,
                        pprust::expr_to_string(nodes.get(&caller)?),
                    )?;
                }
                plan.edits.insert(id, expr!("{bytes}"));
                self.return_types.insert(f, value_type());
                Some(())
            });
            if success.is_none() {
                self.bytemuck = saved;
                continue;
            }
            self.binding_types
                .extend(plan.values.into_iter().map(|id| (id, value_type())));
            self.replacements.extend(plan.edits);
            self.before_statements.extend(plan.owners);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::super::tests::run_test;

    const FORWARD: &str = r#"
extern "C" {
    fn getenv(key: *const i8) -> *mut i8;
    fn strncpy(dst: *mut i8, src: *const i8, len: usize) -> *mut i8;
}
pub(crate) unsafe fn lookup(key: &[i8]) -> *const i8 { return getenv(key.as_ptr()); }
fn first(s: &[i8]) -> Option<Box<[i8]>> { s.first().map(|&b| Vec::from([b]).into_boxed_slice()) }
"#;

    #[test]
    fn private_forwarder_returns_bytes_to_let_and_assignment_consumers() {
        let code = format!(
            "{FORWARD}{}",
            r#"
unsafe fn get(key: &[i8]) -> Option<Box<[i8]>> {
    let mut p: *mut i8 = std::ptr::null_mut();
    if key.is_empty() {
        let home: *const i8 = lookup(&[65,0]);
        if !home.is_null() {
            return first(if home.is_null() { &[] } else { std::slice::from_raw_parts(home, 2_000_000) });
        }
    } else {
        p = lookup(key) as *mut i8;
        if p.is_null() { return None; }
        return first(if p.is_null() { &[] } else { std::slice::from_raw_parts(p, 2_000_000) });
    }
    None
}
"#
        );
        run_test(
            &code,
            &[
                "-> Vec<i8>",
                "var_os(",
                "into_vec(",
                "chain([0])",
                "home.is_empty()",
                "p.as_slice()",
            ],
            &[
                "getenv(key.",
                "from_raw_parts(",
                ".is_null()",
                "lookup(key) as",
            ],
        );
    }

    #[test]
    fn checked_assignment_distinguishes_absent_and_empty_before_copying() {
        let code = format!(
            "{FORWARD}{}",
            r#"
unsafe fn copy(dst: &mut [i8]) {
    let mut h: &[i8] = &[];
    h = { let x = getenv(b"NAME\0" as *const u8 as *const i8);
        if x.is_null() { &[] } else { std::slice::from_raw_parts(x, 2_000_000) }
    };
    if !h.is_empty() { strncpy(dst.as_mut_ptr(), h.as_ptr(), dst.len()); }
}
"#
        );
        run_test(
            &code,
            &["var_os(\"NAME\")", "chain([0])", "h.is_empty()"],
            &["getenv(b", "from_raw_parts("],
        );
    }

    #[test]
    fn raw_fallback_keeps_its_own_pointer_and_borrows_lookup_locally() {
        let code = format!(
            "{FORWARD}{}",
            r#"
unsafe fn get(key: &[i8], fallback: *const i8, dst: *mut i8) -> Option<Box<[i8]>> {
    let mut h: *const i8 = std::ptr::null();
    h = getenv(b"USER\0" as *const u8 as *const i8);
    if h.is_null() { h = fallback; }
    strncpy(dst, h, 16);
    let mut p: *mut i8 = std::ptr::null_mut();
    if !key.is_empty() {
        p = lookup(key) as *mut i8;
        if p.is_null() { p = fallback as *mut i8; }
        return first(if p.is_null() { &[] } else { std::slice::from_raw_parts(p, 2_000_000) });
    }
    None
}
"#
        );
        run_test(
            &code,
            &[
                "var_os(\"USER\")",
                "h = fallback",
                "p = fallback",
                "lookup(key)",
                "from_raw_parts(p,",
                "ptr::eq(",
            ],
            &["getenv(b", "getenv(key."],
        );
    }

    #[test]
    fn interop_requires_one_dominating_assignment_and_a_private_helper() {
        let code = format!(
            "{FORWARD}{}",
            r#"
pub unsafe fn api(key: &[i8]) -> *mut i8 { getenv(key.as_ptr()) }
unsafe fn untouched(key: &[i8], dst: *mut i8, repeat: bool) {
    let p = api(key);
    if p.is_null() { return; }
    let mut a = std::ptr::null_mut();
    a = getenv(key.as_ptr());
    if a.is_null() { a = getenv(key.as_ptr()); }
    strncpy(dst, a, 10);
    let mut b: *mut i8 = std::ptr::null_mut();
    let _ = b.is_null();
    b = getenv(key.as_ptr());
    strncpy(dst, b, 10);
    let mut c: *mut i8 = std::ptr::null_mut();
    while repeat {
        c = getenv(key.as_ptr());
        strncpy(dst, c, 10);
    }
    let mut d: *mut i8 = std::ptr::null_mut();
    if repeat { d = getenv(key.as_ptr()); }
    strncpy(dst, d, 10);
}
"#
        );
        run_test(
            &code,
            &[
                "api(key)",
                "a = getenv(",
                "b = getenv(",
                "c = getenv(",
                "d = getenv(",
            ],
            &["var_os("],
        );
    }

    #[test]
    fn escaping_invalid_or_mutable_views_keep_the_original_forwarder() {
        for use_site in [
            "let _ = first(if p.is_null() { &[] } else { std::slice::from_raw_parts(p, 1) });",
            "*p = 3;",
            "let _ = first(if p.is_null() { &[] } else { std::slice::from_raw_parts_mut(p, 2_000_000) });",
            "let _ = borrow(if p.is_null() { &[] } else { std::slice::from_raw_parts(p, 2_000_000) });",
            "fixed(if p.is_null() { &[] } else { std::slice::from_raw_parts(p, 2_000_000) });",
            "return p;",
        ] {
            let code = format!(
                "{FORWARD}
            fn borrow(input:&[i8]) -> &[i8] {{ input }}
            fn fixed(input:&'static [i8]) {{}}
            unsafe fn keep(key:&[i8]) -> *mut i8 {{
                let p = lookup(key) as *mut i8;
                {use_site}
                std::ptr::null_mut()
            }}
            unsafe fn other(key:&[i8]) -> bool {{
                let p = lookup(key); p.is_null()
            }}"
            );
            run_test(
                &code,
                &["getenv(key.", "lookup(key) as", "p.is_null()"],
                &["var_os("],
            );
        }
    }
}
