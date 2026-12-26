use rustc_ast::Expr;
use rustc_ast_pretty::pprust;
use rustc_hir::{self as hir, HirId};

use super::{foreign_name, local_id, parent_expr};

#[derive(Clone, Copy)]
pub(super) enum EndView {
    Byte,
    Suffix,
}

fn advances_one(expr: &hir::Expr<'_>, binding: HirId) -> bool {
    let hir::ExprKind::Assign(lhs, rhs, _) = expr.kind else { return false };
    let hir::ExprKind::MethodCall(method, receiver, [step], _) = rhs.kind else { return false };
    local_id(lhs) == Some(binding)
        && matches!(method.ident.as_str(), "offset" | "add")
        && local_id(receiver) == Some(binding)
        && matches!(step.kind, hir::ExprKind::Lit(lit) if matches!(lit.node, rustc_ast::LitKind::Int(n, _) if n.0 == 1))
}

impl super::TransformVisitor<'_> {
    // Keep a byte for simple end checks. A parser comparing positions or
    // consuming unit suffixes can instead walk strto's borrowed remainder.
    pub(super) fn collect_end_view(
        &mut self,
        stmt: &hir::LetStmt<'_>,
        uses: &[HirId],
    ) -> Option<EndView> {
        let tcx = self.tcx;
        if let Some(init) = stmt.init {
            let hir::ExprKind::Call(f, []) = init.kind else { return None };
            let ty = tcx.typeck(init.hir_id.owner).expr_ty(f);
            let rustc_middle::ty::FnDef(def, _) = ty.kind() else { return None };
            if def.is_local() || tcx.item_name(*def).as_str() != "null_mut" {
                return None;
            }
        }
        let binding = stmt.pat.hir_id;
        let mut writes = Vec::new();
        let mut reads = Vec::new();
        let mut positions = Vec::new();
        let mut advances = Vec::new();
        for &id in uses {
            let parent = parent_expr(tcx, id)?;
            match parent.kind {
                hir::ExprKind::AddrOf(_, hir::Mutability::Mut, _) => {
                    let call = parent_expr(tcx, parent.hir_id)?;
                    let hir::ExprKind::Call(_, [input, end, ..]) = call.kind else { return None };
                    if end.hir_id != parent.hir_id
                        || !matches!(
                            foreign_name(tcx, call)?.as_str(),
                            "strtol" | "strtoul" | "strtod"
                        )
                    {
                        return None;
                    }
                    writes.push((parent.hir_id, input));
                }
                hir::ExprKind::Unary(hir::UnOp::Deref, _)
                    if matches!(
                        parent_expr(tcx, parent.hir_id)?.kind,
                        hir::ExprKind::Cast(..) | hir::ExprKind::Binary(..)
                    ) =>
                {
                    reads.push(parent.hir_id)
                }
                hir::ExprKind::Binary(op, ..)
                    if matches!(op.node, hir::BinOpKind::Eq | hir::BinOpKind::Ne) =>
                {
                    positions.push(id)
                }
                hir::ExprKind::Assign(..) if advances_one(parent, binding) => {}
                hir::ExprKind::MethodCall(..)
                    if advances_one(parent_expr(tcx, parent.hir_id)?, binding) =>
                {
                    advances.push(parent.hir_id)
                }
                _ => return None,
            }
        }
        let name = tcx.hir_name(binding);
        let (view, read) = if positions.is_empty() && advances.is_empty() {
            if writes.is_empty() {
                return None;
            }
            (EndView::Byte, utils::expr!("{name}"))
        } else {
            let [(_, input)] = writes.as_slice() else { return None };
            let hir::ExprKind::MethodCall(method, receiver, [], _) = input.kind else {
                return None;
            };
            let ty = tcx.typeck(binding.owner).expr_ty(receiver);
            if method.ident.as_str() != "as_ptr"
                || local_id(receiver).is_none()
                || !ty.peel_refs().is_slice()
            {
                return None;
            }
            for position in positions {
                self.replacements
                    .insert(position, utils::expr!("{name}.as_ptr().cast_mut()"));
            }
            for advance in advances {
                self.replacements
                    .insert(advance, utils::expr!("&{name}[1..]"));
            }
            (
                EndView::Suffix,
                utils::expr!("{name}.first().copied().unwrap_or(0)"),
            )
        };
        self.end_views
            .extend(writes.into_iter().map(|(id, _)| (id, view)));
        for id in reads {
            self.replacements.insert(id, read.clone());
        }
        Some(view)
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
        let (setup, store) = if let Some(view) = self
            .ast_to_hir
            .local_map
            .get(&end.id)
            .and_then(|id| self.end_views.get(id))
            && let rustc_ast::ExprKind::AddrOf(_, _, dst) = &end.kind
        {
            let name = pprust::expr_to_string(dst);
            let value = match view {
                EndView::Byte => "___rest.first().copied().unwrap_or(0)",
                EndView::Suffix => "___rest",
            };
            (String::new(), format!("{name} = {value};"))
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
