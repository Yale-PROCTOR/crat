//! A C numeric locale is independent of the process's character settings.
//! Drop a handle only when its sole purpose is selecting strtod's C parser.
use utils::hir::{block_result, called_function, return_parts, unwrap_drop_temps};

use super::*;

// A lazy getter may only read the private cache, fill it and return it.
fn getter<'tcx>(
    v: &TransformVisitor<'tcx>,
    sites: &Sites<'_>,
    def: LocalDefId,
) -> Option<&'tcx hir::Expr<'tcx>> {
    let tcx = v.tcx;
    let (stmts, result) = return_parts(tcx.hir_maybe_body_owned_by(def)?)?;
    if stmts.is_empty() {
        return Some(result);
    }
    let [guard] = stmts else { return None };
    let E::Path(hir::QPath::Resolved(_, cache)) = result.kind else { return None };
    let Res::Def(DefKind::Static { .. }, id) = cache.res else { return None };
    let start = tcx.hir_maybe_body_owned_by(id.as_local()?)?.value;
    if !v.ast_to_hir.is_null(sites.nodes.get(&start.hir_id)?, tcx) {
        return None;
    }
    let hir::StmtKind::Expr(check) = guard.kind else { return None };
    let E::If(cond, set, None) = check.kind else { return None };
    let E::MethodCall(method, read, [], _) = unwrap_drop_temps(cond).kind else { return None };
    let ([], store) = block_result(set)? else { return None };
    let (dst, value) = match store.kind {
        E::Assign(dst, value, _) => (dst, value),
        E::Call(_, [addr, value]) => {
            let id = called_function(store)?;
            if tcx.crate_name(id.krate).as_str() != "core"
                || tcx.item_name(id).as_str() != "write_volatile"
            {
                return None;
            }
            let E::AddrOf(_, _, dst) = addr.kind else { return None };
            (dst, value)
        }
        _ => return None,
    };
    (method.ident.as_str() == "is_null"
        && utils::ir::path_uses(tcx, cache.res) == [read.hir_id, dst.hir_id, result.hir_id])
    .then_some(value)
}

fn c_locale<'tcx>(
    v: &TransformVisitor<'tcx>,
    sites: &Sites<'_>,
    init: &'tcx hir::Expr<'tcx>,
) -> Option<HirId> {
    let tcx = v.tcx;
    let allocation = if matches!(init.kind, E::Call(_, [])) {
        getter(v, sites, called_function(init)?.as_local()?)?
    } else {
        init
    };
    let [mask, name, base] = sites.args(allocation)? else { return None };
    // glibc accepts any subset of LC_ALL_MASK for the built-in C locale.
    (foreign_c_symbol(tcx, called_function(allocation)?)?.as_str() == "newlocale"
        && v.ast_to_hir.constant_int(mask, tcx)? & !0x1fbf == 0
        && matches!(v.constant_c_string(name)?.as_slice(), b"C" | b"POSIX")
        && v.ast_to_hir.is_null(base, tcx))
    .then_some(allocation.hir_id)
}

fn lower<'tcx>(
    v: &mut TransformVisitor<'tcx>,
    sites: &Sites<'_>,
    call: &'tcx hir::Expr<'tcx>,
) -> Option<HirId> {
    let tcx = v.tcx;
    let E::Call(_, [_, _, locale]) = call.kind else { return None };
    let [input, end, _] = sites.args(call)? else { return None };
    let allocation = if let Some(id) = local_id(locale) {
        let hir::Node::LetStmt(stmt) = tcx.parent_hir_node(id) else { return None };
        let init = stmt.init?;
        let alloc = c_locale(v, sites, init)?;
        let mut checks = Vec::new();
        for &use_id in v.uses.locals.get(&id)? {
            let parent = parent_expr(tcx, use_id)?;
            if utils::hir::tests_null(parent, id) {
                // Drop the failure body as well if this was its only guard.
                let test = tcx.hir_parent_iter(parent.hir_id).find(
                    |(_, n)| !matches!(n, hir::Node::Expr(e) if matches!(e.kind, E::DropTemps(_))),
                );
                if let Some((id, hir::Node::Expr(e))) = test
                    && matches!(e.kind, E::If(c, _, None) if unwrap_drop_temps(c).hir_id == parent.hir_id)
                {
                    checks.push((id, expr!("{{}}")));
                } else {
                    checks.push((parent.hir_id, expr!("false")));
                }
            } else if !matches!(parent.kind, E::Call(_, [_, _, arg])
                if arg.hir_id == use_id && foreign_c_symbol(tcx, called_function(parent)?)?.as_str() == "strtod_l")
            {
                return None;
            }
        }
        // The built-in C locale needs no allocation in the translated code.
        v.binding_types.insert(id, utils::ty!("()"));
        v.replacements.insert(init.hir_id, expr!("()"));
        v.replacements.extend(checks);
        alloc
    } else {
        c_locale(v, sites, locale)?
    };
    let expr = v.transform_strto("strtod", input, end, None, None);
    v.replacements.insert(call.hir_id, expr);
    v.proctor_libc = true;
    Some(allocation)
}

pub(super) fn rewrite(v: &mut TransformVisitor<'_>, sites: &Sites<'_>) -> bool {
    let mut allocations = FxHashSet::default();
    let mut handled = FxHashSet::default();
    let mut complete = true;
    for &def in sites.paths.keys() {
        let Some(name) = foreign_c_symbol(v.tcx, def) else { continue };
        if !matches!(name.as_str(), "strtod" | "strtod_l" | "newlocale") {
            continue;
        }
        let Some(calls) = sites.calls(v.tcx, def) else {
            complete = false;
            continue;
        };
        for call in calls {
            match name.as_str() {
                "newlocale" => {
                    allocations.insert(call.hir_id);
                }
                "strtod_l" => {
                    if let Some(id) = lower(v, sites, call) {
                        handled.insert(id);
                    } else {
                        complete = false;
                    }
                }
                // The ordinary strtod rewrite already assumes a decimal point.
                _ => complete &= matches!(sites.args(call), Some([_, _])),
            }
        }
    }
    complete && allocations == handled
}

#[cfg(test)]
mod tests {
    use crate::libc_replacer::tests::run_test;

    const API: &str = r#"
        type Locale = *mut core::ffi::c_void;
        extern "C" {
            fn newlocale(mask: i32, language: *const i8, base: Locale) -> Locale;
            fn strtod_l(s: *const i8, end: *mut *mut i8, locale: Locale) -> f64;
            fn setlocale(category: i32, locale: *const i8) -> *mut i8;
        }
    "#;

    #[test]
    fn cached_c_locale_and_optional_remainder() {
        let code = r#"
            static mut CACHE: Locale = 0 as *mut _;
            unsafe fn decimal() -> Locale {
                if CACHE.is_null() {
                    core::ptr::write_volatile(&raw mut CACHE,
                        newlocale(2, b"C\0".as_ptr() as *const i8, core::ptr::null_mut()));
                }
                return CACHE;
            }
            unsafe fn parse(s: &[i8], mut out: Option<&mut *mut i8>) -> f64 {
                let lc = decimal();
                if lc.is_null() { return 0.0; }
                strtod_l(s.as_ptr(), out.as_deref_mut().map_or(std::ptr::null_mut::<*mut i8>(), |p| p), lc)
            }
        "#;
        run_test(
            &format!("{API}{code}"),
            &[
                "::proctor_libc::strtod(",
                "if let Some(slot)",
                "out.as_deref_mut()",
            ],
            &["= decimal()", "strtod_l(s.as_ptr", "*___end", "return 0.0"],
        );
    }

    #[test]
    fn explicit_posix_locale_and_ignored_remainder() {
        let code = r#"
            unsafe fn parse(s: &[i8]) -> f64 {
                strtod_l(s.as_ptr(), std::ptr::null_mut(),
                    newlocale(2, b"POSIX\0" as *const u8 as *const i8, 0 as *mut _))
            }
        "#;
        run_test(
            &format!("{API}{code}"),
            &["::proctor_libc::strtod("],
            &["newlocale(2", "___end"],
        );
    }

    #[test]
    fn keep_native_dynamic_or_escaping_locale() {
        let code = r#"
            unsafe fn parse(s: &[i8], name: *const i8, saved: &mut Locale) -> f64 {
                let lc = newlocale(2, b"C\0".as_ptr() as *const i8, 0 as *mut _);
                *saved = lc;
                strtod_l(s.as_ptr(), std::ptr::null_mut(), lc) +
                    strtod_l(s.as_ptr(), std::ptr::null_mut(), newlocale(2, name, 0 as *mut _))
            }
        "#;
        run_test(
            &format!("{API}{code}"),
            &["strtod_l(s.as_ptr", "newlocale(2, name"],
            &["::proctor_libc::strtod("],
        );
    }
}
