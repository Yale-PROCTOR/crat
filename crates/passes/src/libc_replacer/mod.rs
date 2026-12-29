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
use thin_vec::ThinVec;
use utils::{
    ast::unwrap_paren,
    bytemuck::{BytemuckDerivePlan, BytemuckDeriveVisitor, BytemuckTypeClassifier},
    expr,
};

use crate::libc_replacer::errno::ErrorCode;

mod errno;
mod getopt;
mod mem_utils;
mod resolver;
mod socket;
mod stdio_string;
mod str_utils;
mod strto;
#[cfg(test)]
mod tests;
mod unix;
mod variadic;

#[derive(Debug)]
pub struct TransformationResult {
    pub code: String,
    pub bytemuck: bool,
    pub bytemuck_derive: bool,
    pub proctor_libc: bool,
    pub xj_scanf: bool,
    pub nix: bool,
    pub nix_fs: bool,
    pub nix_signal: bool,
    pub rustix_features: Vec<&'static str>,
    pub fastrand: bool,
    pub socket2: bool,
    pub dns_lookup: bool,
}

pub fn replace_libc(tcx: TyCtxt<'_>) -> TransformationResult {
    replace_libc_with_exports(tcx, &[])
}

pub fn replace_libc_with_exports(tcx: TyCtxt<'_>, exports: &[String]) -> TransformationResult {
    let mut krate = utils::ast::expanded_ast(tcx);
    let ast_to_hir = utils::ast::make_ast_to_hir(&mut krate, tcx);
    utils::ast::remove_unnecessary_items_from_ast(&mut krate);

    let errno_calls = errno::find_errno_calls(tcx);
    let mut source_nums = FxHashMap::default();
    for &source in errno_calls.strto_reads.values() {
        let num = source_nums.len();
        source_nums.entry(source).or_insert(num);
    }

    #[derive(Default)]
    struct Uses<'tcx> {
        locals: FxHashMap<HirId, Vec<HirId>>,
        fields: Vec<&'tcx hir::Expr<'tcx>>,
    }
    impl<'tcx> hir::intravisit::Visitor<'tcx> for Uses<'tcx> {
        fn visit_expr(&mut self, e: &'tcx hir::Expr<'tcx>) {
            if let Some(binding) = local_id(e) {
                self.locals.entry(binding).or_default().push(e.hir_id);
            } else if matches!(e.kind, hir::ExprKind::Field(..)) {
                self.fields.push(e);
            }
            hir::intravisit::walk_expr(self, e);
        }
    }
    let mut uses = Uses::default();
    for owner in tcx.hir_body_owners() {
        hir::intravisit::Visitor::visit_body(&mut uses, tcx.hir_body_owned_by(owner));
    }
    let mut visitor = TransformVisitor {
        tcx,
        ast_to_hir,
        uses: uses.locals,
        field_accesses: uses.fields,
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
        option_views: FxHashMap::default(),
        end_views: FxHashMap::default(),
        command_envs: FxHashMap::default(),
        env_captures: FxHashMap::default(),
        nix: false,
        nix_fs: false,
        nix_signal: false,
        rustix_features: Default::default(),
        fastrand: false,
        errno_calls,
        source_nums,
        bytemuck: false,
        bytemuck_derives: BytemuckDerivePlan::default(),
        bytemuck_classifier: BytemuckTypeClassifier::new(tcx),
        proctor_libc: false,
        xj_scanf: false,
        current_fn_has_raw_deref: false,
        forwarding: Default::default(),
    };
    visitor.collect_descriptors(&krate);
    visitor.collect_forwarders(&krate, exports);
    visitor.recover_getopt(&mut krate, exports);
    crate::void_replacer::recover_sorts(tcx, exports, &visitor.ast_to_hir, &mut krate);
    visitor.visit_crate(&mut krate);
    let bytemuck_derive = !visitor.bytemuck_derives.is_empty();
    if bytemuck_derive {
        let mut derive_visitor =
            BytemuckDeriveVisitor::new(tcx, &visitor.ast_to_hir, visitor.bytemuck_derives.clone());
        derive_visitor.visit_crate(&mut krate);
    }

    let code = pprust::crate_to_string_for_macros(&krate);
    TransformationResult {
        code,
        bytemuck: visitor.bytemuck,
        bytemuck_derive,
        proctor_libc: visitor.proctor_libc,
        xj_scanf: visitor.xj_scanf,
        nix: visitor.nix,
        nix_fs: visitor.nix_fs,
        nix_signal: visitor.nix_signal,
        rustix_features: visitor.rustix_features.into_iter().collect(),
        fastrand: visitor.fastrand,
        socket2: !visitor.sockets.is_empty() || !visitor.socket_addresses.is_empty(),
        dns_lookup: !visitor.address_lists.is_empty(),
    }
}

struct TransformVisitor<'tcx> {
    tcx: TyCtxt<'tcx>,
    ast_to_hir: utils::ir::AstToHir,
    uses: FxHashMap<HirId, Vec<HirId>>,
    field_accesses: Vec<&'tcx hir::Expr<'tcx>>,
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
    option_views: FxHashMap<HirId, String>,
    end_views: FxHashMap<HirId, strto::EndView>,
    command_envs: FxHashMap<HirId, String>,
    env_captures: FxHashMap<HirId, Stmt>,
    nix: bool,
    nix_fs: bool,
    nix_signal: bool,
    rustix_features: std::collections::BTreeSet<&'static str>,
    fastrand: bool,
    errno_calls: errno::ErrnoCalls,
    source_nums: FxHashMap<HirId, usize>,
    bytemuck: bool,
    bytemuck_derives: BytemuckDerivePlan,
    bytemuck_classifier: BytemuckTypeClassifier<'tcx>,
    proctor_libc: bool,
    xj_scanf: bool,
    current_fn_has_raw_deref: bool,
    forwarding: variadic::Forwarding,
}

impl MutVisitor for TransformVisitor<'_> {
    fn visit_local(&mut self, local: &mut Local) {
        if let Some(stmt) = self.ast_to_hir.get_let_stmt(local.id, self.tcx)
            && let hir::PatKind::Binding(_, binding, _, _) = stmt.pat.kind
        {
            let ty = self.tcx.typeck(binding.owner).node_type(binding);
            if self.forwarding.copies.contains(&binding) {
                local.ty = Some(P(utils::ty!("&[::proctor_libc::Argument<'_>]")));
            } else if self.sockets.contains(&binding) {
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
            if let TyKind::RawPtr(inner, _) = ty.kind()
                && *inner == self.tcx.types.i8
                && let Some(uses) = self.uses.remove(&binding)
                && let Some(view) = self.collect_end_view(stmt, &uses)
            {
                let (ty, init) = match view {
                    strto::EndView::Byte => (utils::ty!("i8"), expr!("0")),
                    strto::EndView::Suffix => (utils::ty!("&[i8]"), expr!("&[]")),
                };
                local.ty = Some(P(ty));
                local.kind = LocalKind::Init(P(init));
                return;
            }
            if let TyKind::Adt(adt, _) = ty.kind()
                && utils::ir::is_option(adt.did(), self.tcx)
                && let Some(uses) = self.uses.remove(&binding)
                && let Some(name) = self.account_type(stmt, &uses)
            {
                local.ty = Some(P(utils::ty!("Option<::nix::unistd::{name}>")));
                self.nix = true;
            }
        }
        mut_visit::walk_local(self, local);
    }

    fn flat_map_stmt(&mut self, stmt: Stmt) -> smallvec::SmallVec<[Stmt; 1]> {
        if let StmtKind::Semi(call) = &stmt.kind
            && let Some(id) = self.ast_to_hir.local_map.get(&call.id)
            && let Some(capture) = self.env_captures.remove(id)
        {
            return smallvec::smallvec![capture];
        }
        let mut stmts = mut_visit::walk_flat_map_stmt(self, stmt);
        for stmt in &mut stmts {
            replace_assert_stmt(stmt);
        }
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
        let old_current_fn_has_raw_deref = self.current_fn_has_raw_deref;
        if let ItemKind::Fn(f) = &mut item.kind
            && let Some(body) = &f.body
        {
            self.current_fn_has_raw_deref = fn_body_has_raw_deref(body, &self.ast_to_hir, self.tcx);
            if let Some(did) = self.ast_to_hir.global_map.get(&item.id) {
                if self.forwarding.functions.contains(did) {
                    let [.., format, args] = f.sig.decl.inputs.as_mut_slice() else {
                        unreachable!()
                    };
                    f.sig.header.ext = Extern::None;
                    format.ty = P(utils::ty!("&[i8]"));
                    args.ty = P(utils::ty!("&[::proctor_libc::Argument<'_>]"));
                }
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
        }

        mut_visit::walk_item(self, item);

        if let ItemKind::Fn(f) = &mut item.kind
            && let Some(body) = &mut f.body
            && let Some(local_def_id) = self.ast_to_hir.global_map.get(&item.id)
            && let nums = self
                .source_nums
                .iter()
                .filter(|(hir_id, _)| hir_id.owner.def_id == *local_def_id)
                .collect::<Vec<_>>()
            && !nums.is_empty()
        {
            let mut stmts: ThinVec<_> = nums
                .into_iter()
                .map(|(_, num)| utils::stmt!("let mut error{num} = 0i32;"))
                .collect();
            stmts.append(&mut body.stmts);
            body.stmts = stmts;
        }

        self.current_fn_has_raw_deref = old_current_fn_has_raw_deref;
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
        if let Some(presence) = self.environment_presence(expr) {
            *expr = presence;
            return;
        }
        mut_visit::walk_expr(self, expr);
        if self.rewrite_socket_call(expr) {
            return;
        }
        if let Some(action) = self
            .ast_to_hir
            .local_map
            .get(&expr.id)
            .and_then(|id| self.forwarding.calls.remove(id))
        {
            self.rewrite_forwarding_call(expr, action);
            return;
        }

        if let Some(id) = self.ast_to_hir.local_map.get(&expr.id)
            && let Some(key) = self.command_envs.remove(id)
            && let ExprKind::Call(_, args) = &mut expr.kind
        {
            let cmd = pprust::expr_to_string(&args[0]);
            args[0] = P(expr!("({cmd}).env({key:?}, ___exec_env_value)"));
            return;
        }

        if let ExprKind::Call(_, args) = &expr.kind
            && let Some(call) = self.ast_to_hir.get_expr(expr.id, self.tcx)
            && is_cstr_from_ptr(self.tcx, call)
            && let [arg] = args.as_slice()
            && let Some(bytes) = self.c_byte_slice(arg)
        {
            *expr = expr!("::std::ffi::CStr::from_bytes_until_nul({bytes}).unwrap()");
            return;
        }

        if let ExprKind::MethodCall(call) = &expr.kind
            && call.seg.ident.as_str() == "copy_from_nonoverlapping"
            && let Some(copy) = self.transform_pointer_copy(call)
        {
            *expr = copy;
            return;
        }

        // Preserve explicit errno resets and reads where a conversion does
        // not already provide a local error value.
        if let Some(id) = self.ast_to_hir.local_map.get(&expr.id) {
            if let ExprKind::Assign(_, value, _) = &expr.kind
                && self.errno_calls.assigns.contains(id)
            {
                self.nix = true;
                *expr = expr!(
                    "::nix::errno::Errno::set_raw({})",
                    pprust::expr_to_string(value)
                );
                return;
            }
            if self.errno_calls.reads.contains(id) {
                self.nix = true;
                *expr = expr!("::nix::errno::Errno::last_raw()");
                return;
            }
        }

        if let ExprKind::Unary(UnOp::Deref, _) = &expr.kind
            && let Some(hir_id) = self.ast_to_hir.local_map.get(&expr.id)
            && let Some(source) = self.errno_calls.strto_reads.get(hir_id)
        {
            let num = self.source_nums[source];
            *expr = expr!("error{num}");
        } else if let ExprKind::Binary(_, _, _) = &expr.kind
            && let Some(hir_id) = self.ast_to_hir.local_map.get(&expr.id)
            && let Some(check) = self.errno_calls.checks.get(hir_id)
            && let Some(res) = check.source.destination
        {
            let res = self.tcx.hir_name(res);
            match (check.code, check.equals) {
                (ErrorCode::None, true) => {
                    *expr = expr!("(!{res}.is_nan() && !{res}.is_infinite())");
                }
                (ErrorCode::None, false) => {
                    *expr = expr!("({res}.is_nan() || {res}.is_infinite())");
                }
                (ErrorCode::Edom, true) => {
                    *expr = expr!("{res}.is_nan()");
                }
                (ErrorCode::Edom, false) => {
                    *expr = expr!("!{res}.is_nan()");
                }
                (ErrorCode::Erange, true) => {
                    *expr = expr!("{res}.is_infinite()");
                }
                (ErrorCode::Erange, false) => {
                    *expr = expr!("!{res}.is_infinite()");
                }
            }
        } else if let ExprKind::Call(func, args) = &expr.kind
            && let ExprKind::Path(None, path) = &func.kind
            && let [seg] = path.segments.as_slice()
        {
            match seg.ident.as_str() {
                "tolower" => {
                    let [arg] = args.as_slice() else { panic!() };
                    let arg = expr_to_parenthesized_string(arg);
                    *expr = expr!("(({arg} as u8 as char).to_ascii_lowercase() as i32)");
                }
                "toupper" => {
                    let [arg] = args.as_slice() else { panic!() };
                    let arg = expr_to_parenthesized_string(arg);
                    *expr = expr!("(({arg} as u8 as char).to_ascii_uppercase() as i32)");
                }
                "exp" | "expf" | "expl" => {
                    let [arg] = args.as_slice() else { panic!() };
                    let arg = expr_to_parenthesized_string(arg);
                    *expr = expr!("{arg}.exp()");
                }
                "sin" | "sinf" | "sinl" => {
                    let [arg] = args.as_slice() else { panic!() };
                    let arg = expr_to_parenthesized_string(arg);
                    *expr = expr!("{arg}.sin()");
                }
                "cos" | "cosf" | "cosl" => {
                    let [arg] = args.as_slice() else { panic!() };
                    let arg = expr_to_parenthesized_string(arg);
                    *expr = expr!("{arg}.cos()");
                }
                "fabs" | "fabsf" | "fabsl" => {
                    let [arg] = args.as_slice() else { panic!() };
                    let arg = expr_to_parenthesized_string(arg);
                    *expr = expr!("{arg}.abs()");
                }
                "abs" | "labs" | "llabs" => {
                    let [arg] = args.as_slice() else { panic!() };
                    let arg = expr_to_parenthesized_string(arg);
                    *expr = expr!("{arg}.abs()");
                }
                "floor" | "floorf" | "floorl" => {
                    let [arg] = args.as_slice() else { panic!() };
                    let arg = expr_to_parenthesized_string(arg);
                    *expr = expr!("{arg}.floor()");
                }
                "fmod" | "fmodf" | "fmodl" => {
                    let [arg1, arg2] = args.as_slice() else { panic!() };
                    let arg1 = expr_to_parenthesized_string(arg1);
                    let arg2 = expr_to_parenthesized_string(arg2);
                    *expr = expr!("({arg1} % {arg2})");
                }
                "pow" | "powf" | "powl" => {
                    let [arg1, arg2] = args.as_slice() else { panic!() };
                    let arg1 = expr_to_parenthesized_string(arg1);
                    let arg2 = pprust::expr_to_string(arg2);
                    *expr = expr!("{arg1}.powf({arg2})");
                }
                "atan2" | "atan2f" | "atan2l" => {
                    let [arg1, arg2] = args.as_slice() else { panic!() };
                    let arg1 = expr_to_parenthesized_string(arg1);
                    let arg2 = pprust::expr_to_string(arg2);
                    *expr = expr!("{arg1}.atan2({arg2})");
                }
                "sqrt" | "sqrtf" | "sqrtl" => {
                    let [arg] = args.as_slice() else { panic!() };
                    let arg = expr_to_parenthesized_string(arg);
                    *expr = expr!("{arg}.sqrt()");
                }
                "difftime" => {
                    let [arg1, arg2] = args.as_slice() else { panic!() };
                    let arg1 = expr_to_parenthesized_string(arg1);
                    let arg2 = expr_to_parenthesized_string(arg2);
                    *expr = expr!("({arg1} as f64 - {arg2} as f64)");
                }
                "div" => {
                    let [arg1, arg2] = args.as_slice() else { panic!() };
                    let arg1 = pprust::expr_to_string(arg1);
                    let arg2 = pprust::expr_to_string(arg2);
                    *expr = expr!(
                        "{{
                            let lhs = {arg1};
                            let rhs = {arg2};
                            div_t {{ quot: lhs / rhs, rem: lhs % rhs }}
                        }}"
                    );
                }
                "abort" => {
                    *expr = expr!("std::process::abort()");
                }
                "time" => {
                    let [arg] = args.as_slice() else { panic!() };
                    if let Some(e) = self.transform_time(expr.id, arg) {
                        *expr = e;
                    }
                }
                "strlen" => {
                    let [arg] = args.as_slice() else { panic!() };
                    *expr = self.transform_strlen(arg);
                }
                "strncpy" => {
                    if let Some(hir_expr) = self.ast_to_hir.get_expr(expr.id, self.tcx)
                        && let rustc_hir::Node::Stmt(stmt) =
                            self.tcx.parent_hir_node(hir_expr.hir_id)
                        && matches!(stmt.kind, rustc_hir::StmtKind::Semi(_))
                        && let [arg1, arg2, arg3] = args.as_slice()
                        && let Some(e) = self.transform_strncpy(arg1, arg2, arg3)
                    {
                        *expr = e;
                    }
                }
                "strcspn" => {
                    let [arg1, arg2] = args.as_slice() else { panic!() };
                    if let Some(e) = self.transform_strcspn(arg1, arg2) {
                        *expr = e;
                    }
                }
                "memcpy" => {
                    let [arg1, arg2, arg3] = args.as_slice() else { panic!() };
                    if let Some(e) = self.transform_memcpy(arg1, arg2, arg3) {
                        *expr = e;
                    } else if let ExprKind::MethodCall(ptr) =
                        &utils::ast::unwrap_cast_and_paren(arg1).kind
                        && ptr.seg.ident.as_str() == "as_mut_ptr"
                        && matches!(
                            unwrap_paren(arg3).kind,
                            ExprKind::Path(..) | ExprKind::Lit(..)
                        )
                        && let Some(call) = self.ast_to_hir.get_expr(expr.id, self.tcx)
                        && foreign_name(self.tcx, call).is_some()
                        && let hir::Node::Stmt(stmt) = self.tcx.parent_hir_node(call.hir_id)
                        && matches!(stmt.kind, hir::StmtKind::Semi(_))
                        && let Some(src) = self.conditional_bytes(arg2, false)
                        && let Some(dst) = self.c_byte_slice_mut(arg1)
                        && let Some(input) = self.ast_to_hir.get_expr(arg2.id, self.tcx)
                        && !self.overlaps_mutable_input(input, &args[..1])
                    {
                        let n = pprust::expr_to_string(arg3);
                        *expr = expr!(
                            "{{
                            let (___out, ___in, ___n) = ({dst}, {src}, ({n}) as usize);
                            ___out[..___n].copy_from_slice(&___in[..___n]);
                        }}"
                        );
                    }
                }
                "memmove" => {
                    // A slice copy doesn't return the destination pointer.
                    if let Some(call) = self.ast_to_hir.get_expr(expr.id, self.tcx)
                        && foreign_name(self.tcx, call).is_some()
                        && let hir::Node::Stmt(stmt) = self.tcx.parent_hir_node(call.hir_id)
                        && matches!(stmt.kind, hir::StmtKind::Semi(_))
                        && let [arg1, arg2, arg3] = args.as_slice()
                        && let Some(e) = self.transform_memmove(arg1, arg2, arg3)
                    {
                        *expr = e;
                    }
                }
                "memset" => {
                    // Slice fill returns (), while memset returns its destination.
                    if let Some(call) = self.ast_to_hir.get_expr(expr.id, self.tcx)
                        && let hir::Node::Stmt(stmt) = self.tcx.parent_hir_node(call.hir_id)
                        && matches!(stmt.kind, hir::StmtKind::Semi(_))
                        && let [arg1, arg2, arg3] = args.as_slice()
                        && let Some(e) = self.transform_memset(arg1, arg2, arg3)
                    {
                        *expr = e;
                    }
                }
                _ => {
                    let bytemuck = self.bytemuck;
                    if let Some(new) = self.transform_library_call(expr.id, func, args) {
                        *expr = new;
                    } else {
                        self.bytemuck = bytemuck;
                    }
                }
            }
        } else if let ExprKind::Binary(op, table, rhs) = &expr.kind
            && op.node == BinOpKind::BitAnd
            && let ExprKind::Unary(UnOp::Deref, box lhs) =
                &utils::ast::unwrap_cast_and_paren(table).kind
            && let ExprKind::MethodCall(box MethodCall {
                seg,
                receiver,
                args,
                ..
            }) = &lhs.kind
            && seg.ident.as_str() == "offset"
            && let ExprKind::Paren(receiver) = &receiver.kind
            && let ExprKind::Unary(UnOp::Deref, box receiver) = &receiver.kind
            && let ExprKind::Call(func, _) = &receiver.kind
            && let ExprKind::Path(None, path) = &func.kind
            && let [seg] = path.segments.as_slice()
            && seg.ident.as_str() == "__ctype_b_loc"
            && let Some(loc) = self.ast_to_hir.get_expr(receiver.id, self.tcx)
            && foreign_name(self.tcx, loc).is_some()
            && let [arg] = args.as_slice()
            && let ExprKind::Path(None, path) = &unwrap_cast(rhs).kind
            && let [flag] = path.segments.as_slice()
        {
            let arg = expr_to_parenthesized_string(unwrap_cast(arg));
            let direct_mask = (!matches!(unwrap_paren(table).kind, ExprKind::Cast(..)))
                .then(|| pprust::expr_to_string(rhs));
            match flag.ident.as_str() {
                "_ISalnum" => {
                    *expr = expr!("(({arg} as u8 as char).is_ascii_alphanumeric() as i32)");
                }
                "_ISalpha" => {
                    *expr = expr!("(({arg} as u8 as char).is_ascii_alphabetic() as i32)");
                }
                "_ISlower" => {
                    *expr = expr!("(({arg} as u8 as char).is_ascii_lowercase() as i32)");
                }
                "_ISupper" => {
                    *expr = expr!("(({arg} as u8 as char).is_ascii_uppercase() as i32)");
                }
                "_ISdigit" => {
                    *expr = expr!("(({arg} as u8 as char).is_ascii_digit() as i32)");
                }
                "_ISxdigit" => {
                    *expr = expr!("(({arg} as u8 as char).is_ascii_hexdigit() as i32)");
                }
                "_IScntrl" => {
                    *expr = expr!("(({arg} as u8 as char).is_ascii_control() as i32)");
                }
                "_ISgraph" => {
                    *expr = expr!("(({arg} as u8 as char).is_ascii_graphic() as i32)");
                }
                "_ISspace" => {
                    *expr = expr!(
                        "(matches!({arg} as u8, b' ' | b'\\t' | b'\\n' | b'\\r' | 0x0b | 0x0c) as i32)"
                    );
                }
                "_ISblank" => {
                    *expr = expr!("matches!({arg} as u8 as char, ' ' | '\\t') as i32");
                }
                "_ISprint" => {
                    *expr = expr!(
                        "((({arg} as u8 as char).is_ascii() && !({arg} as u8 as char).is_ascii_control()) as i32)"
                    );
                }
                "_ISpunct" => {
                    *expr = expr!("((({arg} as u8 as char).is_ascii_punctuation()) as i32)");
                }
                _ => return,
            }
            // Without integer promotion the caller may consume the u16
            // mask itself, including bits other than the low bit.
            if let Some(mask) = direct_mask {
                *expr = expr!(
                    "(if {} != 0 {{ {mask} }} else {{ 0 }})",
                    pprust::expr_to_string(expr)
                );
            }
        }
    }
}

fn local_id(expr: &hir::Expr<'_>) -> Option<HirId> {
    if let hir::ExprKind::Path(hir::QPath::Resolved(_, path)) = expr.kind
        && let Res::Local(id) = path.res
    {
        return Some(id);
    }
    None
}

fn parent_expr(tcx: TyCtxt<'_>, id: HirId) -> Option<&hir::Expr<'_>> {
    let hir::Node::Expr(expr) = tcx.parent_hir_node(id) else { return None };
    Some(expr)
}

fn foreign_name(tcx: TyCtxt<'_>, call: &hir::Expr<'_>) -> Option<rustc_span::Symbol> {
    let hir::ExprKind::Call(func, _) = call.kind else { return None };
    let hir::ExprKind::Path(hir::QPath::Resolved(_, path)) = func.kind else { return None };
    let Res::Def(DefKind::Fn, def) = path.res else { return None };
    tcx.is_foreign_item(def).then(|| tcx.item_name(def))
}

fn is_cstr_from_ptr(tcx: TyCtxt<'_>, call: &hir::Expr<'_>) -> bool {
    let hir::ExprKind::Call(func, [_]) = call.kind else { return false };
    let ty = tcx.typeck(call.hir_id.owner);
    matches!(ty.expr_ty(func).kind(), TyKind::FnDef(def, _)
        if !def.is_local() && tcx.item_name(*def).as_str() == "from_ptr"
        && matches!(ty.expr_ty(call).peel_refs().kind(), TyKind::Adt(adt, _)
            if tcx.is_lang_item(adt.did(), hir::LangItem::CStr)))
}

fn fn_body_has_raw_deref(body: &Block, ast_to_hir: &utils::ir::AstToHir, tcx: TyCtxt<'_>) -> bool {
    struct Finder<'a, 'tcx> {
        ast_to_hir: &'a utils::ir::AstToHir,
        tcx: TyCtxt<'tcx>,
        found: bool,
    }

    impl<'ast> Visitor<'ast> for Finder<'_, '_> {
        fn visit_expr(&mut self, expr: &'ast Expr) {
            if self.found {
                return;
            }
            if let ExprKind::Unary(UnOp::Deref, inner) = &expr.kind
                && let Some(hir_expr) = self.ast_to_hir.get_expr(inner.id, self.tcx)
            {
                let typeck = self.tcx.typeck(hir_expr.hir_id.owner);
                if matches!(typeck.expr_ty(hir_expr).kind(), TyKind::RawPtr(..)) {
                    self.found = true;
                    return;
                }
            }
            visit::walk_expr(self, expr);
        }
    }

    let mut finder = Finder {
        ast_to_hir,
        tcx,
        found: false,
    };
    finder.visit_block(body);
    finder.found
}

fn replace_assert_stmt(stmt: &mut Stmt) {
    let Some(condition) = assert_condition(stmt).map(pprust::expr_to_string) else {
        return;
    };
    *stmt = utils::stmt!("assert!({condition});");
}

fn assert_condition(stmt: &Stmt) -> Option<&Expr> {
    let (StmtKind::Expr(expr) | StmtKind::Semi(expr)) = &stmt.kind else {
        return None;
    };
    let ExprKind::If(condition, then_block, else_expr) = &expr.kind else {
        return None;
    };
    if !then_block.stmts.is_empty() {
        return None;
    }
    let ExprKind::Block(else_block, None) = &else_expr.as_ref()?.kind else {
        return None;
    };
    let [else_stmt] = else_block.stmts.as_slice() else {
        return None;
    };
    let StmtKind::Semi(else_expr) = &else_stmt.kind else {
        return None;
    };
    let ExprKind::Call(callee, _) = &unwrap_paren(else_expr).kind else {
        return None;
    };
    let ExprKind::Path(_, path) = &unwrap_paren(callee).kind else {
        return None;
    };
    let [segment] = path.segments.as_slice() else {
        return None;
    };
    if segment.ident.as_str() != "__assert_fail" {
        return None;
    }
    Some(condition)
}

impl TransformVisitor<'_> {
    fn transform_library_call(
        &mut self,
        id: NodeId,
        func: &Expr,
        args: &[P<Expr>],
    ) -> Option<Expr> {
        let callee = self.ast_to_hir.get_expr(func.id, self.tcx)?;
        let hir::ExprKind::Path(hir::QPath::Resolved(_, path)) = callee.kind else { return None };
        let Res::Def(DefKind::Fn, def) = path.res else { return None };
        if !self.tcx.is_foreign_item(def) {
            return None;
        }
        let name = self.tcx.item_name(def);
        let name = name.as_str();
        if let Some(replacement) = self.credential_call(name, args) {
            self.nix = true;
            return Some(replacement);
        }
        let rewritten = match name {
            "log" | "logf" => {
                let [arg] = args else { return None };
                let float = if name == "logf" { "f32" } else { "f64" };
                let arg = pprust::expr_to_string(arg);
                return Some(expr!("{float}::ln({arg})"));
            }
            "exit" => {
                let [arg] = args else { return None };
                let arg = pprust::expr_to_string(arg);
                return Some(expr!("std::process::exit(({arg}) as i32)"));
            }
            // A standalone C assert(false) has no enclosing condition to recover.
            "__assert_fail" => {
                let [condition, file, line, function] = args else { return None };
                return (matches!(
                    self.constant_c_string(condition)?.as_slice(),
                    b"0" | b"false"
                ) && self.constant_c_string(file).is_some()
                    && !utils::ast::has_side_effects(line)
                    && self.constant_c_string(function).is_some())
                .then(|| expr!("unreachable!()"));
            }
            "getpid" if args.is_empty() => return Some(expr!("::std::process::id() as i32")),
            "getppid" if args.is_empty() => {
                self.rustix_features.insert("process");
                return Some(expr!(
                    "::rustix::process::Pid::as_raw(::rustix::process::getppid())"
                ));
            }
            "getpagesize" if args.is_empty() => {
                self.rustix_features.insert("param");
                return Some(expr!("::rustix::param::page_size() as i32"));
            }
            "kill" | "raise" | "pause" => return self.signal_call(name, args),
            "clock_gettime" | "gettimeofday" | "nanosleep" => return self.clock_call(name, args),
            "clock" if args.is_empty() => {
                self.rustix_features.insert("time");
                // POSIX clock_t counts microseconds of process CPU time.
                return Some(expr!("{{ let t = ::rustix::time::clock_gettime(::rustix::time::ClockId::ProcessCPUTime);
                    t.tv_sec * 1_000_000 + t.tv_nsec as i64 / 1_000 }}"));
            }
            "rand" if args.is_empty() => {
                self.fastrand = true;
                return Some(expr!("::fastrand::i32(0..=i32::MAX)"));
            }
            "srand" if args.len() == 1 => {
                self.fastrand = true;
                return Some(expr!(
                    "::fastrand::seed(({}) as u64)",
                    pprust::expr_to_string(&args[0])
                ));
            }
            "uname" => return self.system_name(args),
            "isatty" | "read" | "write" | "ioctl" | "lseek" | "ftruncate" | "fstat" | "fstatfs"
            | "fcntl" | "posix_fadvise" | "copy_file_range" => {
                let call = self.ast_to_hir.get_expr(id, self.tcx)?;
                let ty = self.tcx.typeck(call.hir_id.owner).expr_ty(call);
                return self.descriptor_call(name, args, ty);
            }
            "send" | "recv" => {
                let stream = self.descriptor_borrow(args.first()?, "std::net::TcpStream")?;
                let call = self.ast_to_hir.get_expr(id, self.tcx)?;
                return self.stream_io(call.hir_id, &stream, name, args);
            }
            "sleep" => {
                let [seconds] = args else { return None };
                let call = self.ast_to_hir.get_expr(id, self.tcx)?;
                let hir::Node::Stmt(stmt) = self.tcx.parent_hir_node(call.hir_id) else {
                    return None;
                };
                if !matches!(stmt.kind, hir::StmtKind::Semi(_)) {
                    return None;
                }
                return Some(expr!(
                    "::std::thread::sleep(::std::time::Duration::from_secs(({}) as u64))",
                    pprust::expr_to_string(seconds)
                ));
            }
            name if strto::conversion(name).is_some() => {
                let num = self
                    .ast_to_hir
                    .local_map
                    .get(&id)
                    .and_then(|hir_id| self.source_nums.get(hir_id))
                    .copied();
                let [input, end, base @ ..] = args else { return None };
                self.transform_strto(
                    strto::conversion(name)?,
                    input,
                    end,
                    base.first().map(|e| &**e),
                    num,
                )
            }
            "atof" | "atoi" | "atol" | "atoll" => {
                let input = self.c_number_input(args.first()?);
                let name = if name == "atoll" { "atol" } else { name };
                expr!("::proctor_libc::{name}({input})")
            }
            "strcmp" | "strncmp" | "strcasecmp" | "strncasecmp" | "strcpy" | "strcat"
            | "strncat" | "strchr" | "strrchr" | "strstr" => self.transform_string(name, args)?,
            "memchr" | "rawmemchr" => self.transform_memchr(name, args)?,
            "memrchr" => return self.transform_memchr(name, args),
            "memcmp" => self.transform_memcmp(&args[0], &args[1], &args[2])?,
            "sprintf" | "snprintf" => self.transform_string_print(name, args)?,
            "perror" => return self.transform_perror(args.first()?),
            "stat" | "lstat" => return self.stat_metadata(name, args),
            "eaccess" => return self.effective_access(args),
            "getcwd" => return self.current_directory(args),
            // Point lookups do not need a persistent password database cursor.
            "endpwent"
                if args.is_empty()
                    && !self.tcx.hir_crate_items(()).foreign_items().any(|id| {
                        matches!(
                            self.tcx.item_name(id.owner_id.to_def_id()).as_str(),
                            "setpwent" | "getpwent" | "getpwent_r"
                        )
                    }) =>
            {
                return Some(expr!("()"));
            }
            "htons" | "ntohs" | "htonl" | "ntohl" => {
                let [arg] = args else { return None };
                let ty = if name.ends_with('s') { "u16" } else { "u32" };
                let value = pprust::expr_to_string(arg);
                // Host-to-network and network-to-host are the same byte swap.
                return Some(expr!("{ty}::to_be({value})"));
            }
            "err" | "errx" => return self.transform_err(id, args, name == "err"),
            "error" => self.transform_gnu_error(args)?,
            "sscanf" => {
                let call = self.transform_sscanf(id, args)?;
                self.xj_scanf = true;
                return Some(call);
            }
            _ => return None,
        };
        self.proctor_libc = true;
        Some(rewritten)
    }

    fn transform_time(&self, call_id: NodeId, timer: &Expr) -> Option<Expr> {
        let hir_expr = self.ast_to_hir.get_expr(call_id, self.tcx)?;
        let typeck = self.tcx.typeck(hir_expr.hir_id.owner);
        let ty = utils::ir::mir_ty_to_string(typeck.expr_ty(hir_expr), self.tcx);
        let current_time = format!(
            "std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).unwrap().as_secs() as {ty}"
        );

        match &utils::ast::unwrap_cast_and_paren(timer).kind {
            ExprKind::Call(func, args) if args.is_empty() => {
                if let ExprKind::Path(_, path) = &func.kind
                    && path
                        .segments
                        .last()
                        .is_some_and(|seg| seg.ident.as_str() == "null_mut")
                {
                    Some(expr!("{current_time}"))
                } else {
                    None
                }
            }
            ExprKind::AddrOf(BorrowKind::Raw | BorrowKind::Ref, Mutability::Mut, place) => {
                let place = pprust::expr_to_string(place);
                Some(expr!(
                    "{{ let ___time = {current_time}; {place} = ___time; ___time }}"
                ))
            }
            _ => None,
        }
    }
}

fn expr_to_parenthesized_string(expr: &Expr) -> String {
    let s = pprust::expr_to_string(expr);
    if need_paren(expr) {
        format!("({s})")
    } else {
        s
    }
}

#[inline]
fn need_paren(expr: &Expr) -> bool {
    !matches!(
        expr.kind,
        ExprKind::Array(..)
            | ExprKind::Call(..)
            | ExprKind::MethodCall(..)
            | ExprKind::Tup(..)
            | ExprKind::Lit(..)
            | ExprKind::Field(..)
            | ExprKind::Index(..)
            | ExprKind::Path(..)
            | ExprKind::Struct(..)
            | ExprKind::Repeat(..)
            | ExprKind::Paren(..)
            | ExprKind::FormatArgs(..)
    )
}

fn unwrap_cast(expr: &Expr) -> &Expr {
    if let ExprKind::Cast(inner, _) = &expr.kind {
        unwrap_cast(inner)
    } else {
        expr
    }
}
