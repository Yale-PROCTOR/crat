use rustc_ast::{
    mut_visit::{self, MutVisitor},
    ptr::P,
    visit::{self, Visitor},
    *,
};
use rustc_ast_pretty::pprust;
use rustc_hash::{FxHashMap, FxHashSet};
use rustc_hir::{
    self as hir, HirId,
    def::{DefKind, Res},
    def_id::LocalDefId,
};
use rustc_middle::ty::{TyCtxt, TyKind};
use utils::{
    ast::unwrap_paren,
    bytemuck::{BytemuckDerivePlan, BytemuckDeriveVisitor, BytemuckTypeClassifier},
    expr,
    hir::{foreign_name, local_id, parent_expr},
};

use crate::transformation::transform::Dependencies;

mod resolver;
mod socket;
#[cfg(test)]
mod tests;
mod unix;

pub(crate) fn rewrite(
    tcx: TyCtxt<'_>,
    ast_to_hir: utils::ir::AstToHir,
    krate: &mut Crate,
    dependencies: &mut Dependencies,
) {
    let mut visitor = TransformVisitor {
        tcx,
        ast_to_hir,
        uses: utils::hir::Uses::collect(tcx),
        sockets: FxHashSet::default(),
        socket_constructors: FxHashSet::default(),
        address_lists: FxHashSet::default(),
        address_cursors: FxHashSet::default(),
        socket_addresses: FxHashMap::default(),
        files: FxHashSet::default(),
        file_params: FxHashSet::default(),
        socket_returns: FxHashSet::default(),
        stream_params: FxHashMap::default(),
        unused_socket_stores: FxHashSet::default(),
        replacements: FxHashMap::default(),

        nix: false,
        nix_fs: false,
        rustix_features: Default::default(),
        bytemuck: false,
        bytemuck_derives: BytemuckDerivePlan::default(),
        bytemuck_classifier: BytemuckTypeClassifier::new(tcx),
    };
    visitor.collect_descriptors(krate);
    visitor.visit_crate(krate);
    if !visitor.bytemuck_derives.is_empty() {
        dependencies.bytemuck_derive = true;
        let mut derive_visitor =
            BytemuckDeriveVisitor::new(tcx, &visitor.ast_to_hir, visitor.bytemuck_derives.clone());
        derive_visitor.visit_crate(krate);
    }
    if visitor.bytemuck {
        dependencies.bytemuck.set(true);
    }
    if !visitor.address_lists.is_empty() {
        dependencies.dns_lookup.set(true);
    }
    dependencies.socket2 = !visitor.sockets.is_empty() || !visitor.socket_addresses.is_empty();
    dependencies.nix = visitor.nix;
    dependencies.nix_fs = visitor.nix_fs;
    dependencies.rustix_features = visitor.rustix_features.into_iter().collect();
}

struct TransformVisitor<'tcx> {
    tcx: TyCtxt<'tcx>,
    ast_to_hir: utils::ir::AstToHir,
    uses: utils::hir::Uses<'tcx>,
    sockets: FxHashSet<HirId>,
    socket_constructors: FxHashSet<HirId>,
    address_lists: FxHashSet<HirId>,
    address_cursors: FxHashSet<HirId>,
    socket_addresses: FxHashMap<HirId, String>,
    files: FxHashSet<HirId>,
    file_params: FxHashSet<LocalDefId>,
    socket_returns: FxHashSet<LocalDefId>,
    stream_params: FxHashMap<LocalDefId, bool>,
    unused_socket_stores: FxHashSet<HirId>,
    replacements: FxHashMap<HirId, Expr>,

    nix: bool,
    nix_fs: bool,
    rustix_features: std::collections::BTreeSet<&'static str>,
    bytemuck: bool,
    bytemuck_derives: BytemuckDerivePlan,
    bytemuck_classifier: BytemuckTypeClassifier<'tcx>,
}

impl MutVisitor for TransformVisitor<'_> {
    fn visit_local(&mut self, local: &mut Local) {
        if let Some(stmt) = self.ast_to_hir.get_let_stmt(local.id, self.tcx)
            && let hir::PatKind::Binding(_, binding, _, _) = stmt.pat.kind
        {
            if self.sockets.contains(&binding) {
                local.ty = Some(P(utils::ty!("Option<::socket2::Socket>")));
            } else if self.address_lists.contains(&binding) {
                local.ty = Some(P(utils::ty!(
                    "Option<::std::iter::Flatten<::dns_lookup::AddrInfoIter>>"
                )));
            } else if self.address_cursors.contains(&binding) {
                local.ty = Some(P(utils::ty!("Option<::dns_lookup::AddrInfo>")));
            } else if self.files.contains(&binding) {
                local.ty = Some(P(utils::ty!("Option<::std::fs::File>")));
            }
        }
        mut_visit::walk_local(self, local);
    }

    fn flat_map_stmt(&mut self, stmt: Stmt) -> smallvec::SmallVec<[Stmt; 1]> {
        let mut stmts = mut_visit::walk_flat_map_stmt(self, stmt);
        stmts.retain(|stmt| {
            if let StmtKind::Semi(expr) = &stmt.kind
                && let Some(hir_id) = self.ast_to_hir.local_map.get(&expr.id)
            {
                !self.unused_socket_stores.contains(hir_id)
            } else {
                true
            }
        });
        stmts
    }

    fn visit_item(&mut self, item: &mut Item) {
        if let ItemKind::Mod(_, ident, ..) = &item.kind
            && ident.name.as_str() == "c_lib"
        {
            return;
        }
        if let ItemKind::Fn(f) = &mut item.kind
            && let Some(did) = self.ast_to_hir.global_map.get(&item.id)
        {
            if self.socket_returns.contains(did) {
                f.sig.decl.output = FnRetTy::Ty(P(utils::ty!("Option<::socket2::Socket>")));
            }
            if self.file_params.contains(did) {
                f.sig.decl.inputs[0].ty = P(utils::ty!("&::std::fs::File"));
            } else if let Some(&owned) = self.stream_params.get(did) {
                f.sig.decl.inputs[0].ty = P(if owned {
                    utils::ty!("::std::net::TcpStream")
                } else {
                    utils::ty!("&::std::net::TcpStream")
                });
            }
        }
        mut_visit::walk_item(self, item);
    }

    fn visit_expr(&mut self, expr: &mut Expr) {
        if let Some(id) = self.ast_to_hir.local_map.get(&expr.id)
            && let Some(replacement) = self.replacements.remove(id)
        {
            *expr = replacement;
            return;
        }
        if matches!(expr.kind, ExprKind::Ret(None))
            && let Some(replacement) = self.early_stream_return(expr)
        {
            *expr = replacement;
            return;
        }
        mut_visit::walk_expr(self, expr);
        if self.rewrite_socket_call(expr) {
            return;
        }

        if let ExprKind::Call(_, args) = &expr.kind
            && let Some(call) = self.ast_to_hir.get_expr(expr.id, self.tcx)
            && let Some(name) = foreign_name(self.tcx, call)
        {
            let bytemuck = self.bytemuck;
            if let Some(new) = self.transform_call(call, name.as_str(), args) {
                *expr = new;
            } else {
                self.bytemuck = bytemuck;
            }
        }
    }
}

impl<'tcx> TransformVisitor<'tcx> {
    fn transform_call(
        &mut self,
        call: &hir::Expr<'_>,
        name: &str,
        args: &[P<Expr>],
    ) -> Option<Expr> {
        match name {
            "isatty" | "read" | "write" | "ioctl" | "lseek" | "ftruncate" | "fstat" | "fstatfs"
            | "fcntl" | "posix_fadvise" | "copy_file_range" => {
                let ty = self.tcx.typeck(call.hir_id.owner).expr_ty(call);
                self.descriptor_call(name, args, ty)
            }
            "send" | "recv" => {
                let stream = self.descriptor_borrow(args.first()?, "std::net::TcpStream")?;

                self.stream_io(call.hir_id, &stream, name, args)
            }

            _ => None,
        }
    }

    fn c_byte_slice(&mut self, s: &Expr) -> Option<String> {
        utils::ir::bytes::byte_slice(
            s,
            false,
            false,
            &self.ast_to_hir,
            self.tcx,
            &mut self.bytemuck,
        )
    }

    fn c_byte_slice_mut(&mut self, s: &Expr) -> Option<String> {
        utils::ir::bytes::byte_slice(
            s,
            false,
            true,
            &self.ast_to_hir,
            self.tcx,
            &mut self.bytemuck,
        )
    }

    fn metadata(&self) -> utils::file::metadata::Metadata<'_, 'tcx> {
        utils::file::metadata::Metadata {
            tcx: self.tcx,
            ast_to_hir: &self.ast_to_hir,
            uses: &self.uses,
        }
    }
}
