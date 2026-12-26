use rustc_ast::Expr;
use rustc_ast_pretty::pprust;
use rustc_hir::{self as hir, HirId};

use super::{foreign_name, parent_expr};

impl super::TransformVisitor<'_> {
    // When the only observation of an end pointer is a comparison of
    // *end, retain that byte of the unconsumed suffix at each conversion.
    pub(super) fn collect_end_byte(&mut self, stmt: &hir::LetStmt<'_>, uses: &[HirId]) -> bool {
        let tcx = self.tcx;
        if let Some(init) = stmt.init {
            let hir::ExprKind::Call(f, []) = init.kind else { return false };
            let ty = tcx.typeck(init.hir_id.owner).expr_ty(f);
            let rustc_middle::ty::FnDef(def, _) = ty.kind() else { return false };
            if def.is_local() || tcx.item_name(*def).as_str() != "null_mut" {
                return false;
            }
        }
        let mut writes = Vec::new();
        let mut reads = Vec::new();
        for &id in uses {
            let Some(parent) = parent_expr(tcx, id) else { return false };
            let Some(outer) = parent_expr(tcx, parent.hir_id) else { return false };
            match parent.kind {
                hir::ExprKind::AddrOf(_, hir::Mutability::Mut, _)
                    if matches!(outer.kind, hir::ExprKind::Call(_, [_, end, ..])
                    if end.hir_id == parent.hir_id)
                        && foreign_name(tcx, outer).is_some_and(|name| {
                            matches!(name.as_str(), "strtol" | "strtoul" | "strtod")
                        }) =>
                {
                    writes.push(parent.hir_id);
                }
                hir::ExprKind::Unary(hir::UnOp::Deref, _)
                    if matches!(
                        outer.kind,
                        hir::ExprKind::Cast(..) | hir::ExprKind::Binary(..)
                    ) =>
                {
                    reads.push(parent.hir_id);
                }
                _ => return false,
            }
        }
        if writes.is_empty() {
            return false;
        }
        self.end_bytes.extend(writes);
        for read in reads {
            self.replacements
                .insert(read, utils::expr!("{}", tcx.hir_name(stmt.pat.hir_id)));
        }
        true
    }

    pub(super) fn c_number_input(&mut self, input: &Expr) -> String {
        self.c_char_slice(input).unwrap_or_else(|| {
            self.bytemuck = true;
            let input = pprust::expr_to_string(input);
            format!(
                "bytemuck::cast_slice(std::ffi::CStr::from_ptr(({input}) as _).to_bytes_with_nul())"
            )
        })
    }

    pub(super) fn transform_strto(
        &mut self,
        name: &str,
        input: &Expr,
        end: &Expr,
        base: Option<&Expr>,
        source: Option<usize>,
    ) -> Expr {
        let input = self.c_number_input(input);
        let (setup, store) = if self
            .ast_to_hir
            .local_map
            .get(&end.id)
            .is_some_and(|id| self.end_bytes.contains(id))
            && let rustc_ast::ExprKind::AddrOf(_, _, dst) = &end.kind
        {
            let name = pprust::expr_to_string(dst);
            (
                String::new(),
                format!("{name} = ___rest.first().copied().unwrap_or(0);"),
            )
        } else if let rustc_ast::ExprKind::AddrOf(_, rustc_ast::Mutability::Mut, dst) = &end.kind
            && let Some(place) = self.ast_to_hir.get_expr(dst.id, self.tcx)
            && super::local_id(place).is_some()
        {
            let name = pprust::expr_to_string(dst);
            (
                String::new(),
                format!("{name} = ___rest.as_ptr().cast_mut();"),
            )
        } else {
            let end = pprust::expr_to_string(end);
            (
                format!("let ___end: *mut *mut i8 = {end};"),
                "if !___end.is_null() { *___end = ___rest.as_ptr().cast_mut(); }".to_owned(),
            )
        };
        let base = base.map_or_else(String::new, |arg| {
            format!(", ({}) as i32", pprust::expr_to_string(arg))
        });
        let update = source.map_or_else(String::new, |num| {
            // Use the same Linux errno values as the pass's errno analysis.
            let errors = if name == "strtod" {
                "Err(::proctor_libc::stdlib::StrtoFloatError::OutOfRange) => 34"
            } else {
                "Err(::proctor_libc::stdlib::StrtoIntError::OutOfRange) => 34,
                 Err(::proctor_libc::stdlib::StrtoIntError::InvalidBase) => 22"
            };
            format!("error{num} = match ___status {{ Ok(()) => 0, {errors} }};")
        });
        utils::expr!(
            "{{
                {setup}
                let ((___value, ___rest), ___status) = ::proctor_libc::{name}({input}{base});
                {store}
                {update}
                ___value
            }}"
        )
    }
}
