//! Find stat fields observed at a metadata output, including reads in helpers.
use rustc_ast::{Expr, Mutability};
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

pub struct Metadata<'a, 'tcx> {
    pub tcx: TyCtxt<'tcx>,
    pub ast_to_hir: &'a AstToHir,
    pub uses: &'a Uses<'tcx>,
}
impl Metadata<'_, '_> {
    // Copy only fields read from this local record, including reads through
    // a direct helper that borrows the record without letting it escape.
    pub fn fields(
        &self,
        dst: &Expr,
    ) -> Option<(
        HirId,
        std::collections::BTreeSet<(&'static str, &'static str)>,
    )> {
        let dst = self
            .ast_to_hir
            .get_expr(unwrap_cast_and_paren(dst).id, self.tcx)?;
        let hir::ExprKind::AddrOf(_, Mutability::Mut, record) = dst.kind else { return None };
        let binding = local_id(record)?;
        let hir::Node::LetStmt(_) = self.tcx.parent_hir_node(binding) else { return None };
        let mut fields = std::collections::BTreeSet::new();
        let mut copied = false;
        for &id in self.uses.locals.get(&binding)? {
            let parent = match self.tcx.parent_hir_node(id) {
                hir::Node::ExprField(_) => {
                    copied = true;
                    continue;
                }
                hir::Node::Expr(e) => e,
                _ => return None,
            };
            if let hir::ExprKind::AddrOf(_, Mutability::Mut, _) = parent.kind {
                check_metadata_output(self.tcx, parent)?;
                continue;
            }
            if let hir::ExprKind::AddrOf(hir::BorrowKind::Ref, Mutability::Not, _) = parent.kind {
                let mut arg = parent;
                let mut call = parent_expr(self.tcx, arg.hir_id)?;
                // The pointer pass can emit Some(&record).unwrap().
                if let hir::ExprKind::Call(ctor, [_]) = call.kind
                    && let hir::ExprKind::Path(hir::QPath::Resolved(_, path)) = ctor.kind
                    && let Res::Def(DefKind::Ctor(..), def) = path.res
                    && self
                        .tcx
                        .is_lang_item(self.tcx.parent(def), hir::LangItem::OptionSome)
                {
                    arg = parent_expr(self.tcx, call.hir_id)?;
                    let hir::ExprKind::MethodCall(method, _, [], _) = arg.kind else { return None };
                    if method.ident.as_str() != "unwrap" {
                        return None;
                    }
                    call = parent_expr(self.tcx, arg.hir_id)?;
                }
                let hir::ExprKind::Call(func, args) = call.kind else { return None };
                let TyKind::FnDef(def, _) = self.tcx.typeck(id.owner).expr_ty(func).kind() else {
                    return None;
                };
                if self.tcx.def_kind(*def) != DefKind::Fn || self.tcx.is_foreign_item(*def) {
                    return None;
                }
                let index = args.iter().position(|a| a.hir_id == arg.hir_id)?;
                let param = self
                    .tcx
                    .hir_body_owned_by(def.as_local()?)
                    .params
                    .get(index)?;
                let hir::PatKind::Binding(_, param_id, _, None) = param.pat.kind else {
                    return None;
                };
                for &read in self.uses.locals.get(&param_id)? {
                    fields.insert(metadata_field(parent_expr(self.tcx, read)?)?);
                }
            } else {
                fields.insert(metadata_field(parent)?);
            }
        }
        if copied {
            // Once copied into a larger struct, the local's uses no longer
            // identify every read. Check projections of the entire record type.
            let ty = self.tcx.typeck(binding.owner).expr_ty(record);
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
            return (!fields.is_empty()).then_some((binding, fields));
        }
        Some((binding, fields))
    }

    pub fn output(
        &self,
        dst: &Expr,
        source: &str,
        checked: impl FnOnce(HirId) -> bool,
    ) -> Option<Expr> {
        let (binding, fields) = self.fields(dst)?;
        let name = self.tcx.hir_name(binding);
        let stores = fields.into_iter().map(|(field, method)| match field {
            "st_mtim" => format!(
                "{name}.st_mtim.tv_sec = ::std::os::unix::fs::MetadataExt::mtime(&___metadata) as _;
                 {name}.st_mtim.tv_nsec = ::std::os::unix::fs::MetadataExt::mtime_nsec(&___metadata) as _;"
            ),
            _ => format!("{name}.{field} = ::std::os::unix::fs::MetadataExt::{method}(&___metadata) as _;"),
        }).collect::<String>();
        // std can probe more than one system call. Use the returned error
        // even if a later probe changed errno.
        if checked(binding) {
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
