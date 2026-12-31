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

mod control;
mod directory;
mod event;
mod fields;
mod files;
#[cfg(test)]
mod metadata_tests;
mod numbered;
mod open;
pub(crate) use open::{safer, safer_file};
mod poll;
pub(crate) mod redirect;
mod resolver;
mod socket;
mod standard;
mod termios;
#[cfg(test)]
mod tests;
mod unix;
mod watch;

fn operation(tcx: TyCtxt<'_>, call: &hir::Expr<'_>) -> Option<rustc_span::Symbol> {
    foreign_name(tcx, call)
        .or_else(|| control::fcntl(tcx, call).then(|| rustc_span::Symbol::intern("fcntl")))
}

pub(crate) fn rewrite(
    tcx: TyCtxt<'_>,
    ast_to_hir: utils::ir::AstToHir,
    krate: &mut Crate,
    dependencies: &mut Dependencies,
    registered_writers: bool,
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
        file_types: FxHashMap::default(),
        numbers: FxHashSet::default(),
        polls_registered: false,
        flush_after: registered_writers
            .then(|| crate::transformation::exit_callback(tcx))
            .flatten(),
        file_records: FxHashSet::default(),
        transfers: FxHashMap::default(),
        socket_returns: FxHashSet::default(),
        global_streams: FxHashSet::default(),
        global_accesses: FxHashMap::default(),
        stream_params: FxHashMap::default(),
        unused_stores: FxHashSet::default(),
        replacements: FxHashMap::default(),

        nix: false,
        nix_fs: false,
        rustix_features: dependencies.rustix_features.drain(..).collect(),
        bytemuck: false,
        bytemuck_derives: BytemuckDerivePlan::default(),
        bytemuck_classifier: BytemuckTypeClassifier::new(tcx),
    };
    let mut calls = CallVisitor {
        map: &visitor.ast_to_hir,
        calls: Calls::default(),
        tcx,
    };
    calls.visit_crate(krate);
    let calls = calls.calls;
    visitor.collect_sockets(&calls.args);
    visitor.collect_files(&calls);
    visitor.collect_reopen(&calls);
    visitor.collect_numbers(&calls);
    visitor.collect_directories(&calls);
    visitor.collect_watch_prefixes(&calls);
    visitor.collect_events(&calls);
    visitor.collect_termios(&calls);

    visitor.visit_crate(krate);
    if registered_writers || !visitor.numbers.is_empty() {
        krate.items.push(P(numbered::owners(
            registered_writers,
            visitor.polls_registered,
        )));
        visitor.nix = true;
    }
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
    dependencies.nix |= visitor.nix;
    dependencies.nix_fs |= visitor.nix_fs;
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
    file_types: FxHashMap<HirId, Ty>,
    numbers: FxHashSet<HirId>,
    polls_registered: bool,
    flush_after: Option<HirId>,
    file_records: FxHashSet<LocalDefId>,
    transfers: FxHashMap<HirId, files::Transfer>,
    socket_returns: FxHashSet<LocalDefId>,
    global_streams: FxHashSet<LocalDefId>,
    global_accesses: FxHashMap<HirId, socket::GlobalAccess>,
    stream_params: FxHashMap<LocalDefId, bool>,
    unused_stores: FxHashSet<HirId>,
    replacements: FxHashMap<HirId, Expr>,

    nix: bool,
    nix_fs: bool,
    rustix_features: std::collections::BTreeSet<&'static str>,
    bytemuck: bool,
    bytemuck_derives: BytemuckDerivePlan,
    bytemuck_classifier: BytemuckTypeClassifier<'tcx>,
}

impl MutVisitor for TransformVisitor<'_> {
    fn flat_map_item(&mut self, item: P<Item>) -> smallvec::SmallVec<[P<Item>; 1]> {
        if let Some(id) =
            crate::transformation::derived_copy_or_clone(&item, &self.ast_to_hir, self.tcx)
            && self.file_records.contains(&id)
        {
            return smallvec::smallvec![];
        }
        mut_visit::walk_flat_map_item(self, item)
    }

    fn visit_field_def(&mut self, field: &mut FieldDef) {
        if let Some(id) = self.ast_to_hir.local_map.get(&field.id)
            && let Some(ty) = self.file_types.remove(id)
        {
            field.ty = P(ty);
        }
        mut_visit::walk_field_def(self, field);
    }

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
            } else if let Some(ty) = self.file_types.remove(&binding) {
                local.ty = Some(P(ty));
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
                !self.unused_stores.contains(hir_id)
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
        if let ItemKind::Static(s) = &mut item.kind
            && let Some(&did) = self.ast_to_hir.global_map.get(&item.id)
            && let Some(ty) = self
                .file_types
                .remove(&self.tcx.local_def_id_to_hir_id(did))
        {
            s.ty = P(ty);
        }
        if let ItemKind::Static(s) = &item.kind
            && let Some(did) = self.ast_to_hir.global_map.get(&item.id)
            && self.global_streams.contains(did)
        {
            let name = s.ident;
            let vis = pprust::vis_to_string(&item.vis);
            *item = utils::item!(
                "::std::thread_local! {{
                {vis} static {name}: ::std::cell::RefCell<Option<::std::net::TcpStream>> =
                    const {{ ::std::cell::RefCell::new(None) }};
            }}"
            );
            return;
        }
        if let ItemKind::Fn(f) = &mut item.kind
            && f.body.is_some()
            && let Some(did) = self.ast_to_hir.global_map.get(&item.id)
        {
            if self.socket_returns.contains(did) {
                f.sig.decl.output = FnRetTy::Ty(P(utils::ty!("Option<::socket2::Socket>")));
            } else if let Some(ty) = self
                .file_types
                .remove(&self.tcx.local_def_id_to_hir_id(*did))
            {
                f.sig.decl.output = FnRetTy::Ty(P(ty));
            }
            if let Some(&owned) = self.stream_params.get(did) {
                f.sig.decl.inputs[0].ty = P(if owned {
                    utils::ty!("::std::net::TcpStream")
                } else {
                    utils::ty!("&::std::net::TcpStream")
                });
            }
            for (arg, formal) in f
                .sig
                .decl
                .inputs
                .iter_mut()
                .zip(self.tcx.hir_body_owned_by(*did).params)
            {
                if let Some(ty) = self.file_types.remove(&formal.pat.hir_id) {
                    arg.ty = P(ty);
                }
            }
        }
        mut_visit::walk_item(self, item);
    }

    fn visit_expr(&mut self, expr: &mut Expr) {
        if let Some(id) = self.ast_to_hir.local_map.get(&expr.id)
            && let Some(transfer) = self.transfers.remove(id)
        {
            files::replace_transfer(expr, &transfer);
            return;
        }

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
        if let Some(callback) = self.flush_after
            && self.ast_to_hir.local_map.get(&expr.id) == Some(&callback)
        {
            *expr = expr!(
                "{{ {}; crate::__crat_files::flush_all(); }}",
                pprust::expr_to_string(expr)
            );
            return;
        }
        if let Some(id) = self.ast_to_hir.local_map.get(&expr.id)
            && let Some(access) = self.global_accesses.remove(id)
        {
            access.rewrite(expr);
            return;
        }
        if self.rewrite_socket_call(expr) {
            return;
        }

        if let ExprKind::Call(_, args) = &expr.kind
            && let Some(call) = self.ast_to_hir.get_expr(expr.id, self.tcx)
        {
            let bytemuck = self.bytemuck;
            let replacement = if let Some(name) = operation(self.tcx, call) {
                self.numbered_call(call, name.as_str(), args)
                    .or_else(|| self.transform_call(call, name.as_str(), args))
            } else {
                self.safer_fd(call, args)
            };
            if let Some(new) = replacement {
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
            "poll" => self.poll(call, args),
            "inotify_add_watch" | "inotify_rm_watch" => self.watch(call, args),
            "isatty" | "read" | "write" | "ioctl" | "lseek" | "ftruncate" | "fstat" | "fstatfs"
            | "fcntl" | "posix_fadvise" | "copy_file_range" | "dup2" | "fchdir" => {
                let ty = self.tcx.typeck(call.hir_id.owner).expr_ty(call);
                self.descriptor_call(name, args, ty)
            }
            // C can explicitly close a standard descriptor without first
            // owning a file. Keep the checked close at the same point.
            "close" => {
                let [fd] = args else { return None };
                let n @ 0..=2 = self.ast_to_hir.constant_int(fd, self.tcx)? else { return None };
                self.nix = true;
                Some(expr!("::nix::unistd::close({n}i32).map_or(-1, |_| 0)"))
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
            utils::ir::bytes::ByteAccess::Read,
            &self.ast_to_hir,
            self.tcx,
            &mut self.bytemuck,
        )
    }

    fn c_byte_slice_mut(&mut self, s: &Expr) -> Option<String> {
        utils::ir::bytes::byte_slice(
            s,
            false,
            utils::ir::bytes::ByteAccess::Write,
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

#[derive(Default)]
struct Calls<'ast> {
    args: FxHashMap<HirId, &'ast [P<Expr>]>,
    transfers: FxHashSet<HirId>,
    places: FxHashMap<HirId, &'ast Expr>,
    views: FxHashMap<HirId, &'ast Expr>,
}

struct CallVisitor<'a, 'ast, 'tcx> {
    map: &'a utils::ir::AstToHir,
    tcx: TyCtxt<'tcx>,
    calls: Calls<'ast>,
}

impl<'ast> Visitor<'ast> for CallVisitor<'_, 'ast, '_> {
    fn visit_expr(&mut self, expr: &'ast Expr) {
        if (matches!(expr.kind, ExprKind::Field(..))
            || utils::ir::bytes::expr_is_static_path(expr, self.map, self.tcx))
            && let Some(&id) = self.map.local_map.get(&expr.id)
        {
            self.calls.places.insert(id, expr);
        }
        if let ExprKind::Call(_, args) = &expr.kind
            && let Some(&id) = self.map.local_map.get(&expr.id)
        {
            self.calls.args.insert(id, args);
        }
        if let Some(e) = self.map.get_expr(expr.id, self.tcx)
            && let Some(name) = foreign_name(self.tcx, e)
        {
            match name.as_str() {
                "fdopen" if files::has_transfer(expr) => {
                    self.calls.transfers.insert(e.hir_id);
                }
                "fileno" => {
                    self.calls.views.insert(e.hir_id, expr);
                }
                _ => {}
            }
        }
        visit::walk_expr(self, expr);
    }
}

fn negative_one(e: &hir::Expr<'_>) -> bool {
    matches!(e.kind, hir::ExprKind::Unary(hir::UnOp::Neg, operand)
        if matches!(operand.kind, hir::ExprKind::Lit(lit) if matches!(lit.node, LitKind::Int(n, _) if n.0 == 1)))
}

fn error_test_zero(e: &hir::Expr<'_>, value: HirId) -> bool {
    matches!(e.kind, hir::ExprKind::Binary(op, lhs, rhs)
        if lhs.hir_id == value && matches!(op.node, hir::BinOpKind::Eq | hir::BinOpKind::Ne)
        && matches!(rhs.kind, hir::ExprKind::Lit(lit) if matches!(lit.node, LitKind::Int(n, _) if n.0 == 0)))
}

fn error_test(e: &hir::Expr<'_>, value: HirId) -> Option<bool> {
    let hir::ExprKind::Binary(op, lhs, rhs) = e.kind else { return None };
    if rhs.hir_id == value
        && matches!(op.node, hir::BinOpKind::Le)
        && matches!(lhs.kind, hir::ExprKind::Lit(lit) if matches!(lit.node, LitKind::Int(n, _) if n.0 == 0))
    {
        return Some(false);
    }
    if lhs.hir_id != value {
        return None;
    }
    if matches!(op.node, hir::BinOpKind::Lt | hir::BinOpKind::Ge)
        && matches!(rhs.kind, hir::ExprKind::Lit(lit) if matches!(lit.node, LitKind::Int(n, _) if n.0 == 0))
    {
        return Some(op.node == hir::BinOpKind::Lt);
    }
    if !negative_one(rhs) {
        return None;
    }
    match op.node {
        hir::BinOpKind::Eq => Some(true),
        hir::BinOpKind::Ne => Some(false),
        _ => None,
    }
}

// Follow a changed signature only across direct calls. A second return
// path or a function-pointer use must keep the descriptor ABI intact.
fn direct_calls(tcx: TyCtxt<'_>, did: LocalDefId, ret: Option<HirId>) -> Option<Vec<HirId>> {
    if let Some(ret) = ret
        && let hir::ExprKind::Block(block, _) = tcx.hir_body_owned_by(did).value.kind
        && let Some(tail) = block.expr
        && tail.hir_id != ret
    {
        return None;
    }
    struct Find {
        did: LocalDefId,
        ret: Option<HirId>,
        paths: Vec<HirId>,
        other_return: bool,
    }
    impl<'tcx> hir::intravisit::Visitor<'tcx> for Find {
        fn visit_expr(&mut self, expr: &'tcx hir::Expr<'tcx>) {
            if let hir::ExprKind::Path(hir::QPath::Resolved(_, path)) = expr.kind
                && path.res == Res::Def(DefKind::Fn, self.did.to_def_id())
            {
                self.paths.push(expr.hir_id);
            }
            if self.ret.is_some()
                && self.did == expr.hir_id.owner.def_id
                && Some(expr.hir_id) != self.ret
                && matches!(expr.kind, hir::ExprKind::Ret(_))
            {
                self.other_return = true;
            }
            hir::intravisit::walk_expr(self, expr);
        }
    }
    let mut find = Find {
        did,
        ret,
        paths: vec![],
        other_return: false,
    };
    for owner in tcx.hir_body_owners() {
        hir::intravisit::Visitor::visit_body(&mut find, tcx.hir_body_owned_by(owner));
    }
    if find.other_return || find.paths.is_empty() {
        return None;
    }
    find.paths
        .into_iter()
        .map(|id| {
            let call = parent_expr(tcx, id)?;
            let hir::ExprKind::Call(func, _) = call.kind else { return None };
            (func.hir_id == id).then_some(call.hir_id)
        })
        .collect()
}
