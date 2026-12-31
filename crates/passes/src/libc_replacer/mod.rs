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

mod env_values;
mod environment;
mod errno;
mod getopt;
mod locale;
mod mem_utils;
mod owned_strings;
mod paths;
mod resource;
mod signal;
mod spawn;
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
    pub nix_signal: bool,
    pub nix_resource: bool,
    pub nix_process: bool,
    pub regex: bool,
    pub rustix_features: Vec<&'static str>,
    pub fastrand: bool,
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

    let uses = utils::hir::Uses::collect(tcx);
    let forwarded_formats =
        utils::file::fprintf::forwarded_formats(tcx, &uses, |id| crate::exposed(tcx, id, exports));
    let mut visitor = TransformVisitor {
        tcx,
        ast_to_hir,
        uses,
        forwarded_formats,
        replacements: FxHashMap::default(),
        option_views: FxHashMap::default(),
        error_names: FxHashMap::default(),
        stream_errors: stdio_string::StreamErrors::collect(tcx),
        end_views: FxHashMap::default(),
        command_envs: FxHashMap::default(),
        statement_replacements: FxHashMap::default(),
        before_statements: FxHashMap::default(),
        nix: false,
        nix_signal: false,
        nix_resource: false,
        nix_process: false,
        binding_types: FxHashMap::default(),
        return_types: FxHashMap::default(),
        remove_casts: FxHashSet::default(),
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
    visitor.collect_forwarders(&krate, exports);
    visitor.collect_sleep_forwarders(&krate, exports);
    visitor.signal_dispositions(&mut krate);
    let spawns = spawn::Plan::collect(&visitor, &krate, exports);
    visitor.recover_getopt(&mut krate, exports, spawns.as_ref());
    let regex = visitor.recover_owned_strings(&mut krate, exports, spawns.as_ref());
    visitor.recover_paths(&krate, exports);
    crate::void_replacer::recover_sorts(tcx, exports, &visitor.ast_to_hir, &mut krate);
    if let Some(plan) = spawns {
        visitor.recover_spawn(&mut krate, exports, plan);
    }
    locale::rewrite(&mut visitor, &mut krate, exports);
    visitor.collect_formatted_buffers(&krate, exports);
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
        nix_signal: visitor.nix_signal,
        nix_resource: visitor.nix_resource,
        nix_process: visitor.nix_process,
        regex,
        rustix_features: visitor.rustix_features.into_iter().collect(),
        fastrand: visitor.fastrand,
    }
}

struct TransformVisitor<'tcx> {
    tcx: TyCtxt<'tcx>,
    ast_to_hir: utils::ir::AstToHir,
    uses: utils::hir::Uses<'tcx>,
    forwarded_formats: FxHashMap<HirId, utils::file::fprintf::ForwardedFormat<'tcx>>,
    replacements: FxHashMap<HirId, Expr>,
    option_views: FxHashMap<HirId, String>,
    error_names: FxHashMap<LocalDefId, String>,
    stream_errors: stdio_string::StreamErrors,
    end_views: FxHashMap<HirId, strto::EndView>,
    command_envs: FxHashMap<HirId, String>,
    statement_replacements: FxHashMap<HirId, Stmt>,
    before_statements: FxHashMap<HirId, Stmt>,
    nix: bool,
    nix_signal: bool,
    nix_resource: bool,
    nix_process: bool,
    binding_types: FxHashMap<HirId, Ty>,
    return_types: FxHashMap<LocalDefId, Ty>,
    remove_casts: FxHashSet<HirId>,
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

// Pointer can hoist borrows into a block whose final expression is the call.
// A slice operation returns () instead of the original destination pointer.
fn discards_call_result(tcx: TyCtxt<'_>, id: HirId) -> bool {
    for (_, parent) in tcx.hir_parent_iter(id) {
        match parent {
            hir::Node::Block(_) => continue,
            hir::Node::Expr(e) if matches!(e.kind, hir::ExprKind::Block(_, None)) => continue,
            hir::Node::Stmt(stmt) => return matches!(stmt.kind, hir::StmtKind::Semi(_)),
            _ => return false,
        }
    }
    false
}

impl MutVisitor for TransformVisitor<'_> {
    fn visit_block(&mut self, block: &mut Block) {
        let mut end = block.stmts.len();
        while end > 1 {
            end -= 1;
            let (before, current) = block.stmts.split_at_mut(end);
            if let StmtKind::Semi(call) | StmtKind::Expr(call) = &mut current[0].kind
                && let Some(count) = self.inline_diagnostic_strings(before, call)
            {
                block.stmts.drain(end - count..end);
                end -= count;
            }
        }
        mut_visit::walk_block(self, block);
    }

    fn visit_local(&mut self, local: &mut Local) {
        if let Some(stmt) = self.ast_to_hir.get_let_stmt(local.id, self.tcx)
            && let hir::PatKind::Binding(_, binding, _, _) = stmt.pat.kind
        {
            let ty = self.tcx.typeck(binding.owner).node_type(binding);
            if let Some(ty) = self.binding_types.remove(&binding) {
                local.ty = Some(P(ty));
                mut_visit::walk_local(self, local);
                return;
            }
            if self.forwarding.copies.contains(&binding) {
                local.ty = Some(P(utils::ty!("&[::proctor_libc::Argument<'_>]")));
            }
            if let TyKind::RawPtr(inner, _) = ty.kind()
                && *inner == self.tcx.types.i8
                && let Some(uses) = self.uses.locals.remove(&binding)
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
            if (matches!(ty.kind(), TyKind::Adt(adt, _) if utils::ir::is_option(adt.did(), self.tcx))
                || matches!(ty.kind(), TyKind::RawPtr(inner, _) if inner.is_adt()))
                && let Some(uses) = self.uses.locals.remove(&binding)
                && let Some(name) = self.account_type(stmt, &uses)
            {
                local.ty = Some(P(utils::ty!("Option<::nix::unistd::{name}>")));
                self.nix = true;
            }
        }
        mut_visit::walk_local(self, local);
    }

    fn flat_map_stmt(&mut self, stmt: Stmt) -> smallvec::SmallVec<[Stmt; 1]> {
        let mut before = None;
        if let StmtKind::Semi(e) | StmtKind::Expr(e) = &stmt.kind
            && let Some(id) = self.ast_to_hir.local_map.get(&e.id)
        {
            if matches!(stmt.kind, StmtKind::Semi(_))
                && let Some(replacement) = self.statement_replacements.remove(id)
            {
                return smallvec::smallvec![replacement];
            }
            before = self.before_statements.remove(id);
        }
        let mut stmts = mut_visit::walk_flat_map_stmt(self, stmt);
        for stmt in &mut stmts {
            replace_assert_stmt(stmt);
        }
        if let Some(before) = before {
            stmts.insert(0, before);
        }
        stmts
    }

    fn visit_item(&mut self, item: &mut Item) {
        if let ItemKind::Union(name, generics, data) = &mut item.kind
            && let Some(id) = self.ast_to_hir.global_map.get(&item.id)
            && resource::counter(self.tcx, self.tcx.type_of(*id).instantiate_identity()).is_some()
            && let VariantData::Struct { fields, .. } = data
        {
            fields.truncate(1);
            item.kind = ItemKind::Struct(*name, generics.clone(), data.clone());
        }
        if let ItemKind::Mod(_, ident, ..) = &item.kind
            && ident.name.as_str() == "c_lib"
        {
            return;
        }
        let old_current_fn_has_raw_deref = self.current_fn_has_raw_deref;
        if let ItemKind::Fn(f) = &mut item.kind
            && let Some(body) = &f.body
        {
            self.current_fn_has_raw_deref =
                fn_body_has_raw_deref(body, &self.ast_to_hir, self.tcx, &self.errno_calls);
            if let Some(id) = self.ast_to_hir.global_map.get(&item.id)
                && let Some(ty) = self.return_types.remove(id)
            {
                f.sig.decl.output = FnRetTy::Ty(P(ty));
            }
            if !self.binding_types.is_empty()
                && let Some(did) = self.ast_to_hir.global_map.get(&item.id)
            {
                let params = self.tcx.hir_body_owned_by(*did).params;
                for (input, param) in f.sig.decl.inputs.iter_mut().zip(params) {
                    if let Some(ty) = self.binding_types.remove(&param.pat.hir_id) {
                        input.ty = P(ty);
                    }
                }
            }
            if let Some(did) = self.ast_to_hir.global_map.get(&item.id)
                && self.forwarding.functions.contains(did)
            {
                let [.., format, args] = f.sig.decl.inputs.as_mut_slice() else { unreachable!() };
                f.sig.header.ext = Extern::None;
                format.ty = P(utils::ty!("&[i8]"));
                args.ty = P(utils::ty!("&[::proctor_libc::Argument<'_>]"));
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
            && self.remove_casts.remove(id)
        {
            *expr = utils::ast::unwrap_cast_and_paren(expr).clone();
        }
        self.counter_word(expr);
        if let Some(id) = self.ast_to_hir.local_map.get(&expr.id)
            && let Some(mut replacement) = self.replacements.remove(id)
        {
            if self.option_views.contains_key(id) {
                replacement.id = expr.id;
            }
            *expr = replacement;
            return;
        }
        if let Some(search) = self
            .memchr_suffix(expr)
            .or_else(|| self.byte_distance(expr))
        {
            *expr = search;
            return;
        }
        if let Some(suffix) = self.advanced_search_suffix(expr) {
            *expr = suffix;
            return;
        }
        if let Some(presence) = self.environment_presence(expr) {
            *expr = presence;
            return;
        }
        mut_visit::walk_expr(self, expr);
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

        if let Some(index) = self.literal_byte(expr) {
            *expr = index;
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
                        && foreign_name(self.tcx, hir_expr).is_some()
                        && discards_call_result(self.tcx, hir_expr.hir_id)
                        && let [arg1, arg2, arg3] = args.as_slice()
                        && let Some(e) = self.transform_strncpy(arg1, arg2, arg3)
                    {
                        *expr = e;
                    }
                }
                name @ ("memcpy" | "memmove") => {
                    let Some(call) = self.ast_to_hir.get_expr(expr.id, self.tcx) else { return };
                    if foreign_name(self.tcx, call).is_none()
                        || !discards_call_result(self.tcx, call.hir_id)
                    {
                        return;
                    }
                    let [arg1, arg2, arg3] = args.as_slice() else { return };
                    if name == "memmove" {
                        if let Some(e) = self.transform_memmove(arg1, arg2, arg3) {
                            *expr = e;
                        }
                    } else if let Some(e) = self.transform_memcpy(arg1, arg2, arg3) {
                        *expr = e;
                    } else if let ExprKind::MethodCall(ptr) =
                        &utils::ast::unwrap_cast_and_paren(arg1).kind
                        && ptr.seg.ident.as_str() == "as_mut_ptr"
                        && matches!(
                            unwrap_paren(arg3).kind,
                            ExprKind::Path(..) | ExprKind::Lit(..)
                        )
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
                "memset" => {
                    if let Some(call) = self.ast_to_hir.get_expr(expr.id, self.tcx)
                        && discards_call_result(self.tcx, call.hir_id)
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

use utils::hir::{foreign_name, local_id, parent_expr};

const ASSUMED_RAW_SLICE_LEN: i32 = 2_000_000;

fn is_cstr_from_ptr(tcx: TyCtxt<'_>, call: &hir::Expr<'_>) -> bool {
    let hir::ExprKind::Call(func, [_]) = call.kind else { return false };
    let ty = tcx.typeck(call.hir_id.owner);
    matches!(ty.expr_ty(func).kind(), TyKind::FnDef(def, _)
        if !def.is_local() && tcx.item_name(*def).as_str() == "from_ptr"
        && matches!(ty.expr_ty(call).peel_refs().kind(), TyKind::Adt(adt, _)
            if tcx.is_lang_item(adt.did(), hir::LangItem::CStr)))
}

fn fn_body_has_raw_deref(
    body: &Block,
    ast_to_hir: &utils::ir::AstToHir,
    tcx: TyCtxt<'_>,
    errno: &errno::ErrnoCalls,
) -> bool {
    struct Finder<'a, 'tcx> {
        ast_to_hir: &'a utils::ir::AstToHir,
        errno: &'a errno::ErrnoCalls,
        tcx: TyCtxt<'tcx>,
        found: bool,
    }

    impl<'ast> Visitor<'ast> for Finder<'_, '_> {
        fn visit_expr(&mut self, expr: &'ast Expr) {
            if self.found {
                return;
            }
            // Reading errno becomes a value, independent of any buffer.
            if self
                .ast_to_hir
                .local_map
                .get(&expr.id)
                .is_some_and(|id| self.errno.reads.contains(id))
            {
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
        errno,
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
    // C2Rust represents &table[i] as &*p.offset(i). Only index a byte
    // literal when the pointer step actually counts single bytes.
    fn literal_byte(&mut self, value: &Expr) -> Option<Expr> {
        let ExprKind::Unary(UnOp::Deref, ptr) = &value.kind else { return None };
        let ExprKind::MethodCall(step) = &unwrap_paren(ptr).kind else { return None };
        let [index] = step.args.as_slice() else { return None };
        if !matches!(step.seg.ident.as_str(), "offset" | "add")
            || utils::ir::bytes::byte_literal(&step.receiver).is_none()
        {
            return None;
        }
        let source = self.ast_to_hir.get_expr(step.receiver.id, self.tcx)?;
        let ty = self.tcx.typeck(source.hir_id.owner).expr_ty(source);
        let TyKind::RawPtr(elem, Mutability::Not) = *ty.kind() else { return None };
        if (elem != self.tcx.types.i8 && elem != self.tcx.types.u8)
            || self.tcx.hir_is_inside_const_context(source.hir_id)
        {
            return None;
        }
        let table = self.byte_slice(
            &step.receiver,
            elem == self.tcx.types.i8,
            utils::ir::bytes::ByteAccess::Read,
        )?;
        let i = pprust::expr_to_string(index);
        Some(expr!("({table})[({i}) as usize]"))
    }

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
            "kill" | "raise" | "pause" | "__libc_current_sigrtmin" | "__libc_current_sigrtmax"
                if unix::c_int_function(self.tcx, def, name) =>
            {
                return self.signal_call(name, args);
            }
            "waitpid" => return self.wait_for_child(args),
            "wait3" => return self.wait_with_usage(args),
            "getrusage" => {
                let [who, out] = args else { return None };
                if self.ast_to_hir.constant_int(who, self.tcx)? != -1 {
                    return None;
                }
                let usage = self.child_usage(out, "0i32")?;
                return Some(expr!("{usage}"));
            }
            "clock_gettime" | "gettimeofday" | "nanosleep"
                if unix::c_int_function(self.tcx, def, name) =>
            {
                return self.clock_call(name, args);
            }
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
            "strspn" | "strcspn" => {
                let sig = self.tcx.fn_sig(def).instantiate_identity().skip_binder();
                if utils::hir::foreign_c_symbol(self.tcx, def)?.as_str() != name || sig.c_variadic {
                    return None;
                }
                let count = self.transform_string(name, args)?;
                // C2Rust can spell size_t as the platform's unsigned long.
                match sig.output() {
                    ty if ty == self.tcx.types.usize => count,
                    ty if ty == self.tcx.types.u64 => {
                        expr!("({} as u64)", pprust::expr_to_string(&count))
                    }
                    _ => return None,
                }
            }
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
            "error" => self.transform_gnu_error(callee.hir_id.owner.def_id, args)?,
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
