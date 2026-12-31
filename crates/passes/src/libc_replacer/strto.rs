use rustc_ast::Expr;
use rustc_ast_pretty::pprust;
use rustc_hir::{self as hir, HirId};
use rustc_middle::ty::{TyCtxt, TyKind};

use super::{foreign_name, local_id, parent_expr};

mod position_reads;

#[derive(Clone, Copy)]
pub(super) enum EndView {
    Byte,
    Suffix,
}

// On the Linux LP64 target intmax_t and long have the same range.
pub(super) fn conversion(name: &str) -> Option<&str> {
    match name {
        "strtoimax" => Some("strtol"),
        "strtoumax" => Some("strtoul"),
        "strtod" | "strtol" | "strtoul" => Some(name),
        _ => None,
    }
}

fn step(expr: &hir::Expr<'_>, binding: HirId, tcx: rustc_middle::ty::TyCtxt<'_>) -> Option<String> {
    let hir::ExprKind::MethodCall(method, receiver, [n], _) = expr.kind else { return None };
    if !matches!(method.ident.as_str(), "offset" | "add") || local_id(receiver) != Some(binding) {
        return None;
    }
    let n = if let hir::ExprKind::Cast(inner, _) = n.kind {
        inner
    } else {
        n
    };
    if let hir::ExprKind::Lit(lit) = n.kind
        && let rustc_ast::LitKind::Int(value, _) = lit.node
    {
        let value = value.0;
        return Some(value.to_string());
    }
    Some(format!("{} as usize", tcx.hir_name(local_id(n)?)))
}

// C can reuse the end pointer to walk an unrelated allocation. Require a
// final transfer from an owned byte buffer and start a new mutable binding.
fn owned_buffer(tcx: TyCtxt<'_>, rhs: &hir::Expr<'_>) -> Option<HirId> {
    use hir::ExprKind as E;
    let E::MethodCall(ptr, slice, [], _) = rhs.kind else { return None };
    let E::MethodCall(unwrap, option, [fallback], _) = slice.kind else { return None };
    let E::MethodCall(borrow, buffer, [], _) = option.kind else { return None };
    let E::AddrOf(_, _, empty) = fallback.kind else { return None };
    let owner = local_id(buffer)?;
    let ty = tcx.typeck(owner.owner).node_type(owner);
    let TyKind::Adt(adt, args) = ty.kind() else { return None };
    if ptr.ident.as_str() != "as_mut_ptr"
        || unwrap.ident.as_str() != "unwrap_or"
        || borrow.ident.as_str() != "as_deref_mut"
        || !matches!(empty.kind, E::Array([]))
        || !utils::ir::is_option(adt.did(), tcx)
        || !matches!(args.type_at(0).kind(), TyKind::Adt(box_def, contents)
            if box_def.is_box() && contents.type_at(0).is_slice())
        || utils::ir::path_uses(tcx, hir::def::Res::Local(owner)).last() != Some(&buffer.hir_id)
    {
        return None;
    }
    let assignment = tcx.parent_hir_id(rhs.hir_id);
    let hir::Node::Stmt(stmt) = tcx.parent_hir_node(assignment) else { return None };
    let E::Block(body, _) = tcx.hir_body_owned_by(owner.owner.def_id).value.kind else {
        return None;
    };
    (tcx.parent_hir_id(stmt.hir_id) == body.hir_id).then_some(owner)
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
        let view = self.promote_end_view(stmt.pat.hir_id, uses);
        if view.is_none() {
            self.collect_position_reads(stmt, uses);
        }
        view
    }

    fn promote_end_view(&mut self, binding: HirId, uses: &[HirId]) -> Option<EndView> {
        let tcx = self.tcx;
        let mut writes = Vec::new();
        let mut reads = Vec::new();
        let mut positions = Vec::new();
        let mut distances = Vec::new();
        let mut advances = Vec::new();
        let mut indexed_reads = Vec::new();
        let mut buffer = None;
        let mut stores = Vec::new();
        let name = tcx.hir_name(binding);
        for &id in uses {
            let parent = parent_expr(tcx, id)?;
            if buffer.is_some() {
                match parent.kind {
                    hir::ExprKind::Unary(hir::UnOp::Deref, _)
                        if matches!(parent_expr(tcx, parent.hir_id)?.kind,
                            hir::ExprKind::Assign(lhs, _, _) if lhs.hir_id == parent.hir_id) =>
                    {
                        stores.push((parent.hir_id, utils::expr!("{name}[0]")));
                    }
                    hir::ExprKind::Assign(lhs, rhs, _)
                        if lhs.hir_id == id && step(rhs, binding, tcx).is_some() => {}
                    hir::ExprKind::MethodCall(..)
                        if matches!(parent_expr(tcx, parent.hir_id)?.kind,
                            hir::ExprKind::Assign(lhs, _, _) if local_id(lhs) == Some(binding)) =>
                    {
                        let offset = step(parent, binding, tcx)?;
                        stores.push((
                            parent.hir_id,
                            utils::expr!("{name}.get_mut({offset}..).unwrap_or_default()"),
                        ));
                    }
                    _ => return None,
                }
                continue;
            }
            match parent.kind {
                hir::ExprKind::AddrOf(_, hir::Mutability::Mut, _) => {
                    let call = parent_expr(tcx, parent.hir_id)?;
                    let hir::ExprKind::Call(_, [input, end, ..]) = call.kind else { return None };
                    if end.hir_id != parent.hir_id
                        || conversion(foreign_name(tcx, call)?.as_str()).is_none()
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
                hir::ExprKind::Assign(lhs, rhs, _)
                    if lhs.hir_id == id && step(rhs, binding, tcx).is_some() => {}
                hir::ExprKind::Assign(lhs, rhs, _) if lhs.hir_id == id && !writes.is_empty() => {
                    buffer = Some((parent.hir_id, owned_buffer(tcx, rhs)?));
                }
                hir::ExprKind::MethodCall(method, receiver, [base], _)
                    if method.ident.as_str() == "offset_from" && receiver.hir_id == id =>
                {
                    let base = match base.kind {
                        hir::ExprKind::MethodCall(cast, ptr, [], _)
                            if cast.ident.as_str() == "cast_mut" =>
                        {
                            ptr
                        }
                        _ => base,
                    };
                    let hir::ExprKind::MethodCall(ptr, slice, [], _) = base.kind else {
                        return None;
                    };
                    if ptr.ident.as_str() != "as_ptr" {
                        return None;
                    }
                    distances.push((parent.hir_id, local_id(slice)?));
                }
                hir::ExprKind::MethodCall(..) => {
                    let offset = step(parent, binding, tcx)?;
                    let outer = parent_expr(tcx, parent.hir_id)?;
                    match outer.kind {
                        hir::ExprKind::Assign(lhs, rhs, _)
                            if local_id(lhs) == Some(binding) && rhs.hir_id == parent.hir_id =>
                        {
                            advances.push((parent.hir_id, offset));
                        }
                        hir::ExprKind::Unary(hir::UnOp::Deref, _)
                            if matches!(
                                parent_expr(tcx, outer.hir_id)?.kind,
                                hir::ExprKind::Cast(..) | hir::ExprKind::Binary(..)
                            ) =>
                        {
                            indexed_reads.push((outer.hir_id, offset))
                        }
                        _ => return None,
                    }
                }
                _ => return None,
            }
        }
        let (view, read) = if positions.is_empty()
            && distances.is_empty()
            && advances.is_empty()
            && indexed_reads.is_empty()
        {
            if writes.is_empty() {
                return None;
            }
            (EndView::Byte, utils::expr!("{name}"))
        } else {
            let [(_, input)] = writes.as_slice() else { return None };
            let bytes = if let Some(view) = self.option_views.get(&input.hir_id)
                && distances.is_empty()
            {
                view.clone()
            } else {
                let hir::ExprKind::MethodCall(method, receiver, [], _) = input.kind else {
                    return None;
                };
                let ty = tcx.typeck(binding.owner).expr_ty(receiver);
                let base = local_id(receiver)?;
                if method.ident.as_str() != "as_ptr"
                    || distances.iter().any(|&(_, other)| other != base)
                {
                    return None;
                }
                let input = tcx.hir_name(base);
                if ty.peel_refs().is_slice() {
                    input.to_string()
                } else {
                    let method = utils::ir::c_string_bytes_method(tcx, ty)?;
                    format!("{input}.{method}()")
                }
            };
            for (id, _) in distances {
                self.replacements.insert(
                    id,
                    utils::expr!("(({bytes}.len() - {name}.len()) as isize)"),
                );
            }
            for position in positions {
                self.replacements
                    .insert(position, utils::expr!("{name}.as_ptr().cast_mut()"));
            }
            for (advance, offset) in advances {
                self.replacements
                    .insert(advance, utils::expr!("&{name}[{offset}..]"));
            }
            for (read, offset) in indexed_reads {
                self.replacements.insert(
                    read,
                    utils::expr!("{name}.get({offset}).copied().unwrap_or(0)"),
                );
            }
            (
                EndView::Suffix,
                utils::expr!("{name}.first().copied().unwrap_or(0)"),
            )
        };
        self.end_views
            .extend(writes.into_iter().map(|(id, _)| (id, view)));
        if let Some((assignment, owner)) = buffer {
            let owner = tcx.hir_name(owner);
            // The C allocation remains resident after the last store. Keep its
            // address opaque so an optimized build still touches the pages.
            self.statement_replacements.insert(assignment, utils::stmt!(
                "let mut {name} = ::std::hint::black_box(Box::leak({owner}.unwrap_or_default()));"
            ));
            self.replacements.extend(stores);
        }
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
        } else if self.ast_to_hir.is_null(end, self.tcx) {
            (String::new(), String::new())
        } else if let Some(arg) = self.ast_to_hir.get_expr(end.id, self.tcx)
            && let Some(owner) = utils::hir::optional_reborrow(self.tcx, arg)
            && let Some(local) = local_id(owner)
            && let TyKind::Adt(adt, params) = self.tcx.typeck(local.owner).node_type(local).kind()
            && utils::ir::is_option(adt.did(), self.tcx)
            && matches!(params.type_at(0).kind(), TyKind::Ref(_, slot, rustc_ast::Mutability::Mut)
                if matches!(slot.kind(), TyKind::RawPtr(t, _) if *t == self.tcx.types.i8))
        {
            let name = self.tcx.hir_name(local);
            (
                format!("let ___end = {name}.as_deref_mut();"),
                "if let Some(slot) = ___end { *slot = ___rest.as_ptr().cast_mut(); }".to_owned(),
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
        // A caller can read errno after a parser returns. Keep a conversion
        // failure visible to those reads and leave errno alone on success.
        let ambient = !self.errno_calls.reads.is_empty();
        let update = if source.is_some() || ambient {
            // Use the same Linux errno values as the pass's errno analysis.
            let errors = if name == "strtod" {
                "Err(::proctor_libc::stdlib::StrtoFloatError::OutOfRange) => 34"
            } else {
                "Err(::proctor_libc::stdlib::StrtoIntError::OutOfRange) => 34,
                 Err(::proctor_libc::stdlib::StrtoIntError::InvalidBase) => 22"
            };
            let target =
                source.map_or_else(|| "let ___code".to_owned(), |num| format!("error{num}"));
            let mut update = format!("{target} = match ___status {{ Ok(()) => 0, {errors} }};");
            if ambient {
                self.nix = true;
                let code = source.map_or_else(|| "___code".to_owned(), |num| format!("error{num}"));
                update.push_str(&format!(
                    "if {code} != 0 {{ ::nix::errno::Errno::set_raw({code}); }}"
                ));
            }
            update
        } else {
            String::new()
        };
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
