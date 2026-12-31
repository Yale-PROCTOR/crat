//! Find stat fields observed at a metadata output, including reads in helpers.
use std::collections::BTreeSet;

use rustc_ast::{Expr, Mutability};
use rustc_ast_pretty::pprust;
use rustc_hash::FxHashSet;
use rustc_hir::{
    self as hir, HirId,
    def::{DefKind, Res},
};
use rustc_middle::ty::{TyCtxt, TyKind};

use crate::{
    ast::unwrap_cast_and_paren,
    expr,
    hir::{Uses, foreign_c_symbol, local_id, parent_expr},
    ir::AstToHir,
};

pub struct StatOutput {
    pub name: String,
    pub fields: BTreeSet<(&'static str, &'static str)>,
    site: HirId,
}

pub struct Metadata<'a, 'tcx> {
    pub tcx: TyCtxt<'tcx>,
    pub ast_to_hir: &'a AstToHir,
    pub uses: &'a Uses<'tcx>,
}
impl Metadata<'_, '_> {
    // Check all reads of the destination, including borrowed records passed
    // through local helpers. Keep the original path for qualified statics.
    pub fn fields(&self, dst: &Expr) -> Option<StatOutput> {
        let tcx = self.tcx;
        let dst = unwrap_cast_and_paren(dst);
        let rustc_ast::ExprKind::AddrOf(_, _, path) = &dst.kind else { return None };
        let dst = self.ast_to_hir.get_expr(dst.id, tcx)?;
        let hir::ExprKind::AddrOf(_, Mutability::Mut, record) = dst.kind else { return None };
        let mut uses = if let Some(binding) = local_id(record) {
            let hir::Node::LetStmt(_) = tcx.parent_hir_node(binding) else { return None };
            self.uses.locals.get(&binding)?.clone()
        } else {
            let hir::ExprKind::Path(hir::QPath::Resolved(_, p)) = record.kind else { return None };
            let Res::Def(DefKind::Static { .. }, def) = p.res else { return None };
            def.as_local()?;
            if !tcx.is_mutable_static(def)
                || tcx.visibility(def).is_public()
                || tcx.codegen_fn_attrs(def).contains_extern_indicator()
            {
                return None;
            }
            crate::ir::path_uses(tcx, p.res)
        };
        let mut fields = BTreeSet::new();
        let mut copied = false;
        let mut borrows = Vec::new();
        let mut visited = FxHashSet::default();
        while let Some(id) = uses.pop() {
            if !visited.insert(id) {
                continue;
            }
            let parent = match tcx.parent_hir_node(id) {
                hir::Node::ExprField(_) => {
                    copied = true;
                    continue;
                }
                hir::Node::Expr(e) => e,
                _ => return None,
            };
            match parent.kind {
                hir::ExprKind::AddrOf(_, Mutability::Mut, _)
                    if check_metadata_output(tcx, parent).is_some() => {}
                hir::ExprKind::Assign(lhs, rhs, _) if rhs.hir_id == id => {
                    for binding in output_targets(tcx, lhs)? {
                        uses.extend(self.uses.locals.get(&binding)?);
                    }
                }
                hir::ExprKind::AddrOf(hir::BorrowKind::Ref, _, _) => {
                    borrows.push(parent.hir_id);
                }
                _ => {
                    fields.insert(metadata_field(parent)?);
                }
            }
        }
        while let Some(id) = borrows.pop() {
            let use_site = parent_expr(tcx, id)?;
            match use_site.kind {
                hir::ExprKind::Field(..) => {
                    fields.insert(metadata_field(use_site)?);
                }
                hir::ExprKind::Unary(hir::UnOp::Deref, _) => borrows.push(use_site.hir_id),
                hir::ExprKind::Assign(lhs, _, _) if lhs.hir_id == id => {}
                hir::ExprKind::MethodCall(method, recv, [], _)
                    if matches!(
                        method.ident.as_str(),
                        "unwrap" | "as_deref" | "as_deref_mut"
                    ) =>
                {
                    let ty = tcx.typeck(id.owner).expr_ty(recv);
                    if !matches!(ty.kind(), TyKind::Adt(def, _) if tcx.is_lang_item(def.did(), hir::LangItem::Option))
                    {
                        return None;
                    }
                    borrows.push(use_site.hir_id);
                }
                hir::ExprKind::Call(func, args) => {
                    let TyKind::FnDef(def, _) = tcx.typeck(id.owner).expr_ty(func).kind() else {
                        return None;
                    };
                    if matches!(tcx.def_kind(*def), DefKind::Ctor(..))
                        && tcx.is_lang_item(tcx.parent(*def), hir::LangItem::OptionSome)
                    {
                        borrows.push(use_site.hir_id);
                        continue;
                    }
                    if tcx.def_kind(*def) != DefKind::Fn || tcx.is_foreign_item(*def) {
                        return None;
                    }
                    let index = args.iter().position(|arg| arg.hir_id == id)?;
                    let param = tcx.hir_body_owned_by(def.as_local()?).params.get(index)?;
                    let hir::PatKind::Binding(_, param_id, _, None) = param.pat.kind else {
                        return None;
                    };
                    if visited.insert(param_id) {
                        borrows.extend(self.uses.locals.get(&param_id)?);
                    }
                }
                _ => return None,
            }
        }
        if copied {
            // Once copied into a larger struct, the local's uses no longer
            // identify every read. Check projections of the entire record type.
            let ty = tcx.typeck(record.hir_id.owner).expr_ty(record);
            let TyKind::Adt(adt, _) = ty.kind() else { return None };
            if !adt.is_struct() || !adt.did().is_local() {
                return None;
            }
            for &field in &self.uses.fields {
                if let hir::ExprKind::Field(base, _) = field.kind
                    && self
                        .tcx
                        .typeck(base.hir_id.owner)
                        .expr_ty_adjusted(base)
                        .peel_refs()
                        == ty
                {
                    fields.insert(metadata_field(field)?);
                }
            }
            if fields.is_empty() {
                return None;
            }
        }
        Some(StatOutput {
            name: pprust::expr_to_string(crate::ast::unwrap_paren(path)),
            fields,
            site: dst.hir_id,
        })
    }

    pub fn output(
        &self,
        dst: &Expr,
        source: &str,
        checked: impl FnOnce(HirId) -> bool,
    ) -> Option<Expr> {
        let StatOutput { name, fields, site } = self.fields(dst)?;
        let stores = fields.into_iter().map(|(field, method)| match field {
            "st_mtim" => format!(
                "{name}.st_mtim.tv_sec = ::std::os::unix::fs::MetadataExt::mtime(&___metadata) as _;
                 {name}.st_mtim.tv_nsec = ::std::os::unix::fs::MetadataExt::mtime_nsec(&___metadata) as _;"
            ),
            _ => format!("{name}.{field} = ::std::os::unix::fs::MetadataExt::{method}(&___metadata) as _;"),
        }).collect::<String>();
        // std can probe more than one system call. Use the returned error
        // even if a later probe changed errno.
        if checked(site) {
            Some(expr!(
                "{source}.map_or_else(|___err| {{
                    if let Some(code) = ___err.raw_os_error() {{ ::nix::errno::Errno::set_raw(code); }}
                    -1
                }}, |___metadata| {{ {stores} 0 }})"
            ))
        } else {
            Some(expr!("{source}.map_or(-1, |___metadata| {{ {stores} 0 }})"))
        }
    }
}

// A helper may overwrite a caller's record. Recover the destination at
// every call, so a projection or escape there is checked like a direct use.
fn output_targets(tcx: TyCtxt<'_>, lhs: &hir::Expr<'_>) -> Option<Vec<HirId>> {
    let hir::ExprKind::Unary(hir::UnOp::Deref, mut output) = lhs.kind else { return None };
    if !tcx.typeck(lhs.hir_id.owner).expr_ty(output).is_ref() {
        return None;
    }
    while let hir::ExprKind::MethodCall(method, recv, [], _) = output.kind {
        let ty = tcx.typeck(lhs.hir_id.owner).expr_ty(recv);
        if !matches!(method.ident.as_str(), "as_deref_mut" | "unwrap")
            || !matches!(ty.kind(), TyKind::Adt(def, _) if tcx.is_lang_item(def.did(), hir::LangItem::Option))
        {
            return None;
        }
        output = recv;
    }
    let param = local_id(output)?;
    let owner = param.owner.def_id;
    if tcx.def_kind(owner) != DefKind::Fn
        || tcx.visibility(owner).is_public()
        || tcx.codegen_fn_attrs(owner).contains_extern_indicator()
    {
        return None;
    }
    let index = tcx
        .hir_body_owned_by(owner)
        .params
        .iter()
        .position(|p| p.pat.hir_id == param)?;
    let paths = crate::ir::path_uses(tcx, Res::Def(DefKind::Fn, owner.to_def_id()));
    if paths.is_empty() {
        return None;
    }
    paths
        .into_iter()
        .map(|id| {
            let hir::ExprKind::Call(callee, args) = parent_expr(tcx, id)?.kind else { return None };
            if callee.hir_id != id {
                return None;
            }
            let mut arg = args.get(index)?;
            if let hir::ExprKind::MethodCall(method, recv, [], _) = arg.kind
                && method.ident.as_str() == "unwrap"
            {
                arg = recv;
            }
            if let hir::ExprKind::Call(ctor, [value]) = arg.kind
                && let TyKind::FnDef(def, _) = tcx.typeck(id.owner).expr_ty(ctor).kind()
                && matches!(tcx.def_kind(*def), DefKind::Ctor(..))
                && tcx.is_lang_item(tcx.parent(*def), hir::LangItem::OptionSome)
            {
                arg = value;
            }
            let hir::ExprKind::AddrOf(hir::BorrowKind::Ref, Mutability::Mut, place) = arg.kind
            else {
                return None;
            };
            let binding = local_id(place)?;
            matches!(tcx.parent_hir_node(binding), hir::Node::LetStmt(_)).then_some(binding)
        })
        .collect()
}

fn check_metadata_output<'tcx>(tcx: TyCtxt<'tcx>, mut arg: &'tcx hir::Expr<'tcx>) -> Option<()> {
    let typeck = tcx.typeck(arg.hir_id.owner);
    let record = typeck.expr_ty(arg).builtin_deref(true)?;
    let mut call = parent_expr(tcx, arg.hir_id)?;
    while matches!(call.kind, hir::ExprKind::Cast(..)) && typeck.expr_ty(call).is_raw_ptr() {
        arg = call;
        call = parent_expr(tcx, arg.hir_id)?;
    }
    let hir::ExprKind::Call(func, [_, dst]) = call.kind else { return None };
    let hir::ExprKind::Path(hir::QPath::Resolved(_, path)) = func.kind else { return None };
    let Res::Def(DefKind::Fn, def) = path.res else { return None };
    let TyKind::RawPtr(ty, Mutability::Mut) = typeck.expr_ty_adjusted(dst).kind() else {
        return None;
    };
    (arg.hir_id == dst.hir_id
        && *ty == record
        && matches!(
            foreign_c_symbol(tcx, def)?.as_str(),
            "stat" | "lstat" | "fstat"
        ))
    .then_some(())
}

fn metadata_field(e: &hir::Expr<'_>) -> Option<(&'static str, &'static str)> {
    let hir::ExprKind::Field(_, field) = e.kind else { return None };
    match field.as_str() {
        "st_dev" => Some(("st_dev", "dev")),
        "st_ino" => Some(("st_ino", "ino")),
        "st_mode" => Some(("st_mode", "mode")),
        "st_mtim" => Some(("st_mtim", "mtime")),
        "st_nlink" => Some(("st_nlink", "nlink")),
        "st_size" => Some(("st_size", "size")),
        "st_blksize" => Some(("st_blksize", "blksize")),
        _ => None,
    }
}
