use std::{cell::RefCell, fmt::Write as _, ops::DerefMut};

use etrace::some_or;
use rustc_abi::FieldIdx;
use rustc_ast::{
    ast::*,
    mut_visit::{self, MutVisitor},
    ptr::P,
};
use rustc_ast_pretty::pprust;
use rustc_hash::{FxHashMap, FxHashSet};
use rustc_hir::{
    def::Res,
    {self as hir},
};
use rustc_middle::{ty, ty::TyCtxt};
use rustc_span::{Span, Symbol, def_id::LocalDefId, sym, symbol::Ident};
use smallvec::smallvec;
use utils::{
    bit_set::{BitSet8, BitSet16},
    expr,
    file::api_list::{self, Origin, Permission},
    ir::AstToHir,
    param, stmt, ty, ty_param,
};

use super::{
    error_analysis::{ErrorPropagation, ExprLoc, Indicator},
    file_analysis::{self, LocId, UnsupportedReason},
    fprintf,
    hir_ctx::{HirCtx, HirLoc},
    mir_loc::MirLoc,
    stream_ty::*,
    transform::{Dependencies, LibItem},
};

pub(super) struct TransformVisitor<'tcx, 'a, 'b> {
    pub(super) tcx: TyCtxt<'tcx>,
    pub(super) ast_to_hir: AstToHir,
    pub(super) type_arena: &'a TypeArena<'a>,
    pub(super) analysis_res: &'a file_analysis::AnalysisResult<'a>,
    pub(super) hir: &'a HirCtx,
    pub(super) cleanup: Option<super::cleanup::Cleanup>,
    pub(super) redirects: crate::descriptor::redirect::Redirects,
    pub(super) temporary: super::temporary::Plan,

    pub(super) error_returning_fns: &'a FxHashMap<LocalDefId, Vec<(&'a ExprLoc, Indicator)>>,
    pub(super) error_taking_fns: &'a FxHashMap<LocalDefId, Vec<(&'a ExprLoc, Indicator)>>,
    pub(super) tracked_loc_to_index: &'a FxHashMap<&'a ExprLoc, usize>,

    pub(super) hir_loc_to_loc_id: &'a FxHashMap<HirLoc, LocId>,

    /// function parameter to HIR location
    pub(super) param_to_loc: &'a FxHashMap<Parameter, HirLoc>,
    /// HIR location to permissions and origins
    pub(super) loc_to_pot: &'a FxHashMap<HirLoc, Pot<'a>>,
    /// user-defined API functions' signatures' spans
    pub(super) api_ident_spans: &'a FxHashSet<Span>,
    /// uncopiable struct to field indices
    pub(super) uncopiable: &'a FxHashMap<LocalDefId, Vec<FieldIdx>>,
    /// spans of projections of manually dropped fields
    pub(super) manually_drop_projections: &'a FxHashSet<Span>,

    /// unsupported expr span to location
    pub(super) unsupported: &'b mut FxHashMap<Span, MirLoc>,
    /// unsupported return fn ids
    pub(super) unsupported_returns: &'a FxHashSet<LocalDefId>,
    /// is stdin unsupported
    pub(super) is_stdin_unsupported: bool,
    /// is stdout unsupported
    pub(super) is_stdout_unsupported: bool,
    /// is stderr unsupported
    pub(super) is_stderr_unsupported: bool,

    pub(super) dependencies: Dependencies,
    pub(super) current_fns: Vec<LocalDefId>,
    pub(super) bounds: FxHashSet<TraitBound>,
    pub(super) bound_num: usize,
    pub(super) lib_items: RefCell<FxHashSet<LibItem>>,
    pub(super) guards: FxHashSet<Symbol>,
    pub(super) unsupported_reasons: Vec<BitSet16<UnsupportedReason>>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub(super) struct Parameter {
    pub(super) func: LocalDefId,
    pub(super) index: usize,
}

impl Parameter {
    #[inline]
    pub(super) fn new(func: LocalDefId, index: usize) -> Self {
        Self { func, index }
    }
}

fn remove_cast(expr: &Expr) -> &Expr {
    let ExprKind::Cast(expr, _) = &expr.kind else { return expr };
    remove_cast(expr)
}

fn is_null_stream(expr: &Expr) -> bool {
    match &utils::ast::unwrap_cast_and_paren(expr).kind {
        ExprKind::Lit(lit) => lit.symbol.as_str() == "0",
        ExprKind::Call(callee, args) if args.is_empty() => {
            matches!(&callee.kind, ExprKind::Path(_, path)
                if matches!(path.segments.last().unwrap().ident.as_str(), "null" | "null_mut"))
        }
        _ => false,
    }
}

fn upgrade_deref_mut(expr: &mut Expr) {
    match &mut expr.kind {
        ExprKind::MethodCall(box call) => {
            if call.seg.ident.name.as_str() == "as_deref" {
                call.seg.ident.name = Symbol::intern("as_deref_mut");
            }
            upgrade_deref_mut(&mut call.receiver);
        }
        ExprKind::Field(e, _)
        | ExprKind::Unary(_, e)
        | ExprKind::Paren(e)
        | ExprKind::Cast(e, _)
        | ExprKind::AddrOf(_, _, e)
        | ExprKind::Index(e, _, _) => {
            upgrade_deref_mut(e);
        }
        _ => {}
    }
}

impl<'tcx, 'a> TransformVisitor<'tcx, 'a, '_> {
    fn loc_if_unsupported(&self, expr: &Expr) -> Option<MirLoc> {
        self.unsupported
            .get(&expr.span)
            .or_else(|| self.unsupported.get(&remove_cast(expr).span))
            .or_else(|| {
                let ExprKind::Unary(UnOp::Deref, rhs) = &expr.kind else { return None };
                let ExprKind::MethodCall(box call) = &rhs.kind else { return None };
                self.unsupported.get(&call.receiver.span)
            })
            .copied()
    }

    #[inline]
    fn is_unsupported(&self, expr: &Expr) -> bool {
        self.loc_if_unsupported(expr).is_some()
    }

    #[inline]
    fn param_pot(&self, param: Parameter) -> Option<Pot<'a>> {
        let loc = self.param_to_loc.get(&param)?;
        self.loc_to_pot.get(loc).copied()
    }

    #[inline]
    fn bound_pot(&self, span: Span) -> Option<Pot<'a>> {
        let loc = self.hir.bound_span_to_loc.get(&span)?;
        self.loc_to_pot.get(loc).copied()
    }

    fn bound_expr_pot(&self, expr: &Expr) -> Option<Pot<'a>> {
        match &expr.kind {
            ExprKind::AddrOf(kind, Mutability::Mut, e) => {
                let mut pot = self.bound_expr_pot(e)?;
                pot.ty = match kind {
                    BorrowKind::Ref => self.type_arena.ref_(pot.ty),
                    BorrowKind::Raw => self.type_arena.ptr(pot.ty),
                };
                Some(pot)
            }
            ExprKind::Unary(UnOp::Deref, e) => {
                let mut pot = self.bound_expr_pot(e)?;
                let (StreamType::Ref(ty) | StreamType::Ptr(ty)) = pot.ty else { panic!() };
                pot.ty = ty;
                Some(pot)
            }
            ExprKind::Paren(e) | ExprKind::Index(e, _, _) => {
                self.bound_pot(expr.span).or_else(|| self.bound_expr_pot(e))
            }
            _ => self.bound_pot(expr.span),
        }
    }

    #[inline]
    fn bound_origins(&self, span: Span) -> Option<BitSet8<Origin>> {
        let hir_loc = self.hir.bound_span_to_loc.get(&span)?;
        let loc_id = self.hir_loc_to_loc_id.get(hir_loc)?;
        Some(self.analysis_res.origins[*loc_id])
    }

    fn bound_expr_origins(&self, expr: &Expr) -> Option<BitSet8<Origin>> {
        match &expr.kind {
            ExprKind::Index(e, _, _)
            | ExprKind::AddrOf(_, Mutability::Mut, e)
            | ExprKind::Unary(UnOp::Deref, e) => self.bound_expr_origins(e),
            ExprKind::Paren(e) => self
                .bound_origins(expr.span)
                .or_else(|| self.bound_expr_origins(e)),
            _ => self.bound_origins(expr.span),
        }
    }

    #[inline]
    fn binding_pot(&self, span: Span) -> Option<Pot<'a>> {
        let loc = self.hir.binding_span_to_loc.get(&span)?;
        self.loc_to_pot.get(loc).copied()
    }

    #[inline]
    fn return_pot(&self, func: LocalDefId) -> Option<Pot<'a>> {
        if self.unsupported_returns.contains(&func) {
            return None;
        }
        self.loc_to_pot.get(&HirLoc::Return(func)).copied()
    }

    #[inline]
    fn current_fn(&self) -> LocalDefId {
        *self.current_fns.last().unwrap()
    }

    fn indicator_check(&self, expr: &Expr) -> IndicatorCheck<'a> {
        if let Some(expr_loc) = self.analysis_res.span_to_expr_loc.get(&expr.span) {
            let name = Some(*expr_loc);
            let func = self.current_fn();
            let mut eof = false;
            let mut error = false;
            if let Some(vars) = self.analysis_res.tracking_fns.get(&func) {
                for (loc, indicator) in vars {
                    if loc == expr_loc {
                        match indicator {
                            Indicator::Eof => eof = true,
                            Indicator::Error => error = true,
                        }
                    }
                }
            }
            IndicatorCheck {
                name,
                eof,
                error,
                check_stdin: false,
            }
        } else {
            IndicatorCheck::default()
        }
    }

    fn read_indicators(&mut self, stream: &Expr) -> IndicatorCheck<'a> {
        let mut check = self.indicator_check(stream);
        if check.error
            && self
                .bound_expr_origins(stream)
                .is_some_and(|origins| origins.count() == 1 && origins.contains(Origin::Stdin))
        {
            check.check_stdin = true;
            self.dependencies.nix_fs = true;
        }
        check
    }

    #[inline]
    fn indicator_check_std<'s>(&self, _name: &'s str) -> IndicatorCheck<'s> {
        IndicatorCheck::default()
    }

    #[inline]
    fn replace_expr(&mut self, old: &mut Expr, new: Expr) {
        // The enclosing printf can still need the original type of a rewritten argument.
        let (id, span) = (old.id, old.span);
        *old = new;
        old.id = id;
        old.span = span;
    }

    #[inline]
    fn replace_ty_with_pot(&mut self, old: &mut Ty, pot: Pot<'_>) {
        if let Some(bound) = pot.ty.get_dyn_bound() {
            self.bound_num += 1;
            self.bounds.insert(bound);
        }
        self.replace_ty(old, ty!("{}", pot.ty));
    }

    #[inline]
    fn replace_ty(&mut self, old: &mut Ty, new: Ty) {
        let span = old.span;
        *old = new;
        old.span = span;
    }

    #[inline]
    fn replace_ident(&mut self, old: &mut Ident, new: Ident) {
        let span = old.span;
        *old = new;
        old.span = span;
    }

    #[inline]
    fn is_non_local(&self, span: Span) -> bool {
        matches!(
            self.hir.bound_span_to_loc.get(&span),
            Some(HirLoc::Global(_) | HirLoc::Field(_, _))
        )
    }

    fn convert_rhs(&mut self, rhs: &mut Expr, lhs_pot: Pot<'_>) {
        let mut consume = lhs_pot.permissions.contains(Permission::Close)
            || matches!(rhs.kind, ExprKind::Call(_, _) | ExprKind::MethodCall(_));
        let rhs_span = rhs.span;
        let is_non_local = self.is_non_local(rhs_span);
        if let Some(rhs_pot) = self.bound_expr_pot(rhs) {
            let rhs_str = pprust::expr_to_string(rhs);
            consume |= rhs_pot.ty.must_std();
            let new_rhs = convert_expr(*lhs_pot.ty, *rhs_pot.ty, &rhs_str, consume, is_non_local);
            let new_rhs = expr!("{}", new_rhs);
            self.replace_expr(rhs, new_rhs);
        } else if let Some(def_id) = self.hir.call_span_to_callee_id.get(&rhs_span) {
            let name = utils::ir::def_id_to_symbol(*def_id, self.tcx).unwrap();
            let name = api_list::normalize_api_name(name.as_str());
            let rhs_str = pprust::expr_to_string(rhs);
            let rhs_ty = match name {
                "fopen" | "fdopen" | "tmpfile" => StreamType::Option(&FILE_TY),
                "popen" => StreamType::Option(&CHILD_TY),
                _ => *self.return_pot(*def_id).unwrap().ty,
            };
            consume |= rhs_ty.must_std();
            let new_rhs = convert_expr(*lhs_pot.ty, rhs_ty, &rhs_str, consume, is_non_local);
            let new_rhs = expr!("{}", new_rhs);
            self.replace_expr(rhs, new_rhs);
        } else {
            match &mut rhs.kind {
                ExprKind::If(_, t, Some(f)) => {
                    let StmtKind::Expr(t) = &mut t.stmts.last_mut().unwrap().kind else { panic!() };
                    self.convert_rhs(t, lhs_pot);

                    let ExprKind::Block(f, _) = &mut f.kind else { panic!() };
                    let StmtKind::Expr(f) = &mut f.stmts.last_mut().unwrap().kind else { panic!() };
                    self.convert_rhs(f, lhs_pot);
                }
                ExprKind::Cast(_, _) => {
                    assert!(matches!(remove_cast(rhs).kind, ExprKind::Lit(_)));
                    match lhs_pot.ty {
                        StreamType::Option(_) => {
                            self.replace_expr(rhs, expr!("None"));
                        }
                        StreamType::Ptr(_) => {
                            self.replace_expr(rhs, expr!("std::ptr::null_mut()"));
                        }
                        _ => panic!(),
                    }
                }
                ExprKind::Call(callee, _) => {
                    if let ExprKind::Path(_, path) = &callee.kind {
                        let name = path.segments.last().unwrap().ident;
                        let name = name.as_str();
                        if name == "Some" {
                            return;
                        } else if name == "null" || name == "null_mut" {
                            if matches!(lhs_pot.ty, StreamType::Option(_)) {
                                self.replace_expr(rhs, expr!("None"));
                            }
                            return;
                        }
                    }
                    panic!("{:?}", rhs.span);
                }
                ExprKind::Path(_, path) => {
                    let name = path.segments.last().unwrap().ident;
                    if name.as_str() == "None" {
                        return;
                    }
                    panic!("{:?}", rhs.span);
                }
                ExprKind::Repeat(rhs, _) => {
                    self.convert_rhs(rhs, lhs_pot);
                    let rhs_str = pprust::expr_to_string(rhs);
                    **rhs = expr!("const {{ {rhs_str} }}");
                }
                _ => panic!("{:?}", rhs.span),
            }
        }
    }

    fn replace_fn_ptr_param_type(&mut self, ty: &mut Ty, pot: Pot<'_>, index: usize) {
        let TyKind::Path(_, path) = &mut ty.kind else { panic!() };
        let seg = path.segments.last_mut().unwrap();
        assert_eq!(seg.ident.as_str(), "Option");
        let args = seg.args.as_mut().unwrap();
        let AngleBracketed(args) = args.deref_mut() else { panic!() };
        let [arg] = &mut args.args[..] else { panic!() };
        let AngleBracketedArg::Arg(arg) = arg else { panic!() };
        let GenericArg::Type(ty) = arg else { panic!() };
        let TyKind::BareFn(fn_ty) = &mut ty.kind else { panic!() };
        let param = &mut fn_ty.decl.inputs[index];
        self.replace_ty_with_pot(&mut param.ty, pot);
    }

    fn replace_array_type(&mut self, ty: &mut Ty, pot: Pot<'_>) -> bool {
        let TyKind::Array(ty, _) = &mut ty.kind else { return false };
        self.replace_ty_with_pot(ty, pot);
        true
    }

    fn can_propagate(
        &self,
        caller: LocalDefId,
        caller_loc: &'a ExprLoc,
        callee: LocalDefId,
        callee_loc: &'a ExprLoc,
    ) -> bool {
        self.analysis_res
            .propagations
            .contains(&ErrorPropagation::new(
                caller, caller_loc, callee, callee_loc,
            ))
    }

    fn stdin_unsuppoted_reasons(&self) -> BitSet16<UnsupportedReason> {
        let loc_id = self.analysis_res.loc_ind_map[&MirLoc::Stdin];
        self.analysis_res.unsupported.get_reasons(loc_id)
    }

    fn stdout_unsuppoted_reasons(&self) -> BitSet16<UnsupportedReason> {
        let loc_id = self.analysis_res.loc_ind_map[&MirLoc::Stdout];
        self.analysis_res.unsupported.get_reasons(loc_id)
    }

    fn get_unsupported_reasons(&self, loc: MirLoc) -> BitSet16<UnsupportedReason> {
        let loc_id = self.analysis_res.loc_ind_map[&loc];
        self.analysis_res.unsupported.get_reasons(loc_id)
    }

    fn should_prevent_drop(&self, lhs: &Expr) -> bool {
        if self.manually_drop_projections.contains(&lhs.span) {
            return true;
        }
        let (ExprKind::Paren(e) | ExprKind::Field(e, _)) = &lhs.kind else { return false };
        self.should_prevent_drop(e)
    }

    fn is_raw_pointer_field(&self, lhs: &Expr) -> bool {
        let ExprKind::Field(base, _) = &utils::ast::unwrap_paren(lhs).kind else { return false };
        let ExprKind::Unary(UnOp::Deref, ptr) = &utils::ast::unwrap_paren(base).kind else {
            return false;
        };
        self.ast_to_hir
            .get_expr(utils::ast::unwrap_paren(ptr).id, self.tcx)
            .is_some_and(|e| self.tcx.typeck(e.hir_id.owner).expr_ty(e).is_raw_ptr())
    }

    pub(super) fn array_of_as_ptr<'e>(&self, e: &'e Expr) -> Option<(&'e Expr, ty::Ty<'tcx>)> {
        utils::ir::array_of_as_ptr(e, &self.ast_to_hir, self.tcx)
    }

    pub(super) fn cstr_from_as_ptr(&self, e: &Expr) -> Option<String> {
        if let ExprKind::MethodCall(call) = &utils::ast::unwrap_cast_and_paren(e).kind
            && call.seg.ident.name == sym::as_ptr
            && let Some(receiver) = self.ast_to_hir.get_expr(call.receiver.id, self.tcx)
            && let ty = self.tcx.typeck(receiver.hir_id.owner).expr_ty(receiver)
            && utils::ir::c_string_bytes_method(self.tcx, ty).is_some()
        {
            return Some(format!("({})", pprust::expr_to_string(&call.receiver)));
        }
        let (slice, elem_ty) = self.byte_slice_from_as_ptr(e)?;
        let bytes = if elem_ty == self.tcx.types.u8 {
            slice
        } else if elem_ty.is_numeric() {
            self.dependencies.bytemuck.set(true);
            format!("bytemuck::cast_slice({slice})")
        } else {
            return None;
        };
        Some(format!(
            "std::ffi::CStr::from_bytes_until_nul({bytes}).unwrap()"
        ))
    }

    pub(super) fn c_string_bytes(&self, e: &Expr) -> String {
        self.signed_byte_slice(e).unwrap_or_else(|| {
            self.dependencies.bytemuck.set(true);
            format!(
                "bytemuck::cast_slice({}.to_bytes_with_nul())",
                self.cstr_expr(e)
            )
        })
    }

    pub(super) fn signed_byte_slice(&self, e: &Expr) -> Option<String> {
        let base = utils::ast::unwrap_cast_and_paren(e);
        if let ExprKind::If(cond, then, Some(otherwise)) = &base.kind {
            let branch = |block: &Block| {
                let [stmt] = &block.stmts[..] else { return None };
                let StmtKind::Expr(value) = &stmt.kind else { return None };
                self.signed_byte_slice(value)
            };
            let yes = branch(then)?;
            let no = match &otherwise.kind {
                ExprKind::Block(block, None) if block.rules == BlockCheckMode::Default => {
                    branch(block)?
                }
                ExprKind::If(..) => self.signed_byte_slice(otherwise)?,
                _ => return None,
            };
            let cond = pprust::expr_to_string(cond);
            return Some(format!("if {cond} {{ {yes} }} else {{ {no} }}"));
        }
        let bytes = if matches!(&base.kind, ExprKind::Lit(lit) if lit.kind == rustc_ast::token::LitKind::ByteStr)
        {
            pprust::expr_to_string(base)
        } else if let ExprKind::Call(callee, args) = &base.kind
            && let [code] = args.as_slice()
            && let Some(HirLoc::Global(id)) = self.hir.bound_span_to_loc.get(&callee.span)
            && self.tcx.is_foreign_item(id.to_def_id())
            && matches!(
                self.tcx.item_name(id.to_def_id()).as_str(),
                "strerror" | "gai_strerror"
            )
        {
            let code = pprust::expr_to_string(code);
            let message = if self.tcx.item_name(id.to_def_id()).as_str() == "gai_strerror" {
                self.dependencies.dns_lookup.set(true);
                // Unix dns-lookup adds context to the native resolver message.
                format!(
                    r#"::dns_lookup::LookupError::new({code}).to_string()
                    .trim_start_matches("failed to lookup address information: ")"#
                )
            } else {
                format!(
                    r#"::std::io::Error::from_raw_os_error({code}).to_string()
                    .split(" (os error ").next().unwrap()"#
                )
            };
            format!("::std::ffi::CString::new({message}).unwrap().as_bytes_with_nul()")
        } else {
            let (slice, ty) = self.byte_slice_from_as_ptr(e)?;
            if ty == self.tcx.types.i8 {
                return Some(slice);
            }
            if !ty.is_numeric() {
                return None;
            }
            slice
        };
        self.dependencies.bytemuck.set(true);
        Some(format!("bytemuck::cast_slice({bytes})"))
    }

    pub(super) fn cstr_expr(&self, e: &Expr) -> String {
        let e_str = pprust::expr_to_string(e);
        self.cstr_from_as_ptr(e)
            .unwrap_or_else(|| self.cstr_expr_fallback(e, &e_str))
    }

    fn cstr_expr_fallback(&self, e: &Expr, e_str: &str) -> String {
        match &utils::ast::unwrap_cast_and_paren(e).kind {
            ExprKind::AddrOf(_, _, pointee) => {
                if let ExprKind::Index(base, idx, _) =
                    &utils::ast::unwrap_cast_and_paren(pointee).kind
                {
                    let hir_base = self.ast_to_hir.get_expr(base.id, self.tcx).unwrap();
                    let typeck = self.tcx.typeck(hir_base.hir_id.owner);
                    let ty = typeck.expr_ty(hir_base);
                    let (ty::TyKind::Array(ety, _) | ty::TyKind::Slice(ety)) =
                        ty.peel_refs().kind()
                    else {
                        panic!("{e_str} {ty}");
                    };
                    let base_str = pprust::expr_to_string(base);
                    let idx_str = pprust::expr_to_string(idx);
                    if *ety == self.tcx.types.u8 {
                        format!(
                            "
    std::ffi::CStr::from_bytes_until_nul(&({base_str})[{idx_str}..]).unwrap()"
                        )
                    } else if ety.is_numeric() {
                        self.dependencies.bytemuck.set(true);
                        format!(
                            "
    std::ffi::CStr::from_bytes_until_nul(bytemuck::cast_slice(&({base_str})[{idx_str}..])).unwrap()"
                        )
                    } else {
                        panic!("{e_str} {ty}");
                    }
                } else {
                    format!("std::ffi::CStr::from_ptr(({e_str}) as _)")
                }
            }
            _ => self
                .cstr_from_struct_first_field(e, e_str)
                .unwrap_or_else(|| format!("std::ffi::CStr::from_ptr(({e_str}) as _)")),
        }
    }

    fn cstr_from_struct_first_field(&self, arg: &Expr, arg_str: &str) -> Option<String> {
        let hir_arg = self.ast_to_hir.get_expr(arg.id, self.tcx)?;
        let typeck = self.tcx.typeck(hir_arg.hir_id.owner);
        let ty = typeck.expr_ty(hir_arg).peel_refs();
        let ty::TyKind::Adt(adt_def, generic_args) = ty.kind() else {
            return None;
        };
        if !adt_def.is_struct() {
            return None;
        }
        let field = adt_def.all_fields().next()?;
        let field_ty = field.ty(self.tcx, generic_args);
        let ty::TyKind::RawPtr(pointee, _) = field_ty.kind() else {
            return None;
        };
        if *pointee != self.tcx.types.i8 && *pointee != self.tcx.types.u8 {
            return None;
        }
        let field_name = field.ident(self.tcx).name;
        Some(format!(
            "std::ffi::CStr::from_ptr(({arg_str}).{field_name} as _)"
        ))
    }

    fn byte_slice_from_as_ptr(&self, e: &Expr) -> Option<(String, ty::Ty<'tcx>)> {
        if let Some((array, elem_ty)) = self.array_of_as_ptr(e) {
            // A byte literal already borrows an array. A second borrow
            // would prevent the array-to-slice coercion.
            if let Some(e) = self.ast_to_hir.get_expr(array.id, self.tcx)
                && let ty::Ref(_, inner, _) = self.tcx.typeck(e.hir_id.owner).expr_ty(e).kind()
                && matches!(inner.kind(), ty::Array(..))
            {
                return Some((pprust::expr_to_string(array), elem_ty));
            }
            return Some((format!("&({})", pprust::expr_to_string(array)), elem_ty));
        }

        let mut base = utils::ast::unwrap_cast_and_paren(e);
        // C2Rust can wrap an offset into a string literal in an address-of-deref pair.
        if let ExprKind::AddrOf(_, _, inner) = &base.kind
            && let ExprKind::Unary(UnOp::Deref, ptr) = &utils::ast::unwrap_paren(inner).kind
        {
            base = utils::ast::unwrap_cast_and_paren(ptr);
        }
        let ExprKind::MethodCall(call) = &base.kind else {
            return None;
        };
        if matches!(call.seg.ident.as_str(), "offset" | "add")
            && let [index] = &call.args[..]
            && let bytes = utils::ast::unwrap_cast_and_paren(&call.receiver)
            && matches!(&bytes.kind, ExprKind::Lit(lit) if lit.kind == rustc_ast::token::LitKind::ByteStr)
        {
            let hir = self.ast_to_hir.get_expr(base.id, self.tcx)?;
            let ty = self.tcx.typeck(hir.hir_id.owner).expr_ty(hir);
            if matches!(ty.kind(), ty::RawPtr(t, _) if *t == self.tcx.types.i8 || *t == self.tcx.types.u8)
            {
                let bytes = pprust::expr_to_string(bytes);
                let index = pprust::expr_to_string(index);
                return Some((format!("&{bytes}[({index}) as usize..]"), self.tcx.types.u8));
            }
        }
        if call.seg.ident.name != sym::as_ptr {
            return None;
        }
        let (elem_ty, is_mut_cursor) = self.slice_cursor_elem_ty(&call.receiver)?;
        let receiver = pprust::expr_to_string(&call.receiver);
        let slice = if is_mut_cursor && is_offset_by_call(&call.receiver) {
            format!("({receiver}).as_deref().as_slice()")
        } else {
            format!("({receiver}).as_slice()")
        };
        Some((slice, elem_ty))
    }

    fn slice_cursor_elem_ty(&self, e: &Expr) -> Option<(ty::Ty<'tcx>, bool)> {
        let hir_e = self.ast_to_hir.get_expr(e.id, self.tcx)?;
        let typeck = self.tcx.typeck(hir_e.hir_id.owner);
        let ty = typeck.expr_ty(hir_e).peel_refs();
        let ty::TyKind::Adt(adt_def, generic_args) = ty.kind() else {
            return None;
        };
        let item_name = self.tcx.item_name(adt_def.did());
        let is_mut_cursor = item_name == Symbol::intern("SliceCursorMut");
        if item_name != Symbol::intern("SliceCursor") && !is_mut_cursor {
            return None;
        }
        generic_args.iter().find_map(|arg| {
            if let ty::GenericArgKind::Type(ty) = arg.kind() {
                Some((ty, is_mut_cursor))
            } else {
                None
            }
        })
    }
}

fn is_offset_by_call(e: &Expr) -> bool {
    matches!(
        &utils::ast::unwrap_cast_and_paren(e).kind,
        ExprKind::MethodCall(call) if call.seg.ident.name.as_str() == "offset_by"
    )
}

pub(crate) fn derived_copy_or_clone(
    item: &Item,
    map: &utils::ir::AstToHir,
    tcx: TyCtxt<'_>,
) -> Option<LocalDefId> {
    if let Some(hir_item) = map.get_item(item.id, tcx)
        && let hir::ItemKind::Impl(imp) = hir_item.kind
        && utils::ast::is_automatically_derived(&item.attrs)
        && let hir::TyKind::Path(hir::QPath::Resolved(_, self_ty)) = imp.self_ty.kind
        && let Res::Def(_, def_id) = self_ty.res
        && let Some(def_id) = def_id.as_local()
        && let Some(of_trait) = imp.of_trait
        && let of_trait = of_trait.path.segments.last().unwrap().ident.name
        && (of_trait == sym::Copy || of_trait == sym::Clone)
    {
        Some(def_id)
    } else {
        None
    }
}

impl MutVisitor for TransformVisitor<'_, '_, '_> {
    fn flat_map_item(&mut self, item: P<Item>) -> smallvec::SmallVec<[P<Item>; 1]> {
        if let Some(def_id) = derived_copy_or_clone(&item, &self.ast_to_hir, self.tcx)
            && self.uncopiable.contains_key(&def_id)
        {
            return smallvec![];
        }
        mut_visit::walk_flat_map_item(self, item)
    }

    fn visit_fn(&mut self, kind: mut_visit::FnKind<'_>, _: Span, id: NodeId) {
        // Both free and associated functions can contain explicit returns.
        if matches!(kind, mut_visit::FnKind::Fn(..))
            && let Some(&def_id) = self.ast_to_hir.global_map.get(&id)
        {
            self.current_fns.push(def_id);
            mut_visit::walk_fn(self, kind);
            self.current_fns.pop();
        } else {
            mut_visit::walk_fn(self, kind);
        }
    }

    fn visit_item(&mut self, item: &mut Item) {
        if self.temporary_helper(item) {
            return;
        }
        if let ItemKind::Fn(box Fn { ident, .. }) = item.kind
            && self.api_ident_spans.contains(&ident.span)
        {
            return;
        }

        // A Rust tail expression must return the same indicators as an
        // explicit return. Keep the original expression's identity so the
        // ordinary call and return visitors can transform both together.
        if let ItemKind::Fn(f) = &mut item.kind
            && matches!(f.sig.decl.output, FnRetTy::Ty(_))
            && let Some(id) = self.ast_to_hir.global_map.get(&item.id)
            && self.error_returning_fns.contains_key(id)
            && let Some(last) = f.body.as_mut().and_then(|body| body.stmts.last_mut())
            && let StmtKind::Expr(value) = &mut last.kind
            && !matches!(value.kind, ExprKind::Ret(_))
        {
            let original = std::mem::replace(value, P(expr!("return")));
            value.kind = ExprKind::Ret(Some(original));
        }

        mut_visit::walk_item(self, item);

        match &mut item.kind {
            ItemKind::Static(box item) => {
                let ident_span = item.ident.span;
                let body = some_or!(&mut item.expr, return);
                if self.unsupported.contains_key(&body.span) {
                    return;
                }
                let loc = self.hir.binding_span_to_loc[&ident_span];
                let pot = some_or!(self.loc_to_pot.get(&loc), return);
                if let Some(index) = pot.file_param_index {
                    // When the variable type is Option<fn(..) -> ..>
                    self.replace_fn_ptr_param_type(&mut item.ty, *pot, index);
                } else if !self.replace_array_type(&mut item.ty, *pot) {
                    self.replace_ty_with_pot(&mut item.ty, *pot);
                    self.convert_rhs(body, *pot);
                }
            }
            ItemKind::Fn(box item) => {
                let ident_span = item.ident.span;
                let HirLoc::Global(def_id) = self.hir.binding_span_to_loc[&ident_span] else {
                    panic!()
                };
                let mut tparams = vec![];
                for (i, param) in item.sig.decl.inputs.iter_mut().enumerate() {
                    if self.unsupported.contains_key(&param.pat.span) {
                        continue;
                    }
                    let p = Parameter::new(def_id, i);
                    let pot = some_or!(self.param_pot(p), continue);
                    if let Some(index) = pot.file_param_index {
                        // When the parameter type is Option<fn(..) -> ..>
                        self.replace_fn_ptr_param_type(&mut param.ty, pot, index);
                    } else if let StreamType::Option(StreamType::Impl(bound)) = pot.ty {
                        self.replace_ty(&mut param.ty, ty!("Option<TT{}>", i));
                        tparams.push((i, *bound));
                    } else if let StreamType::Option(StreamType::Ptr(StreamType::Impl(bound))) =
                        pot.ty
                    {
                        self.replace_ty(&mut param.ty, ty!("Option<*mut TT{}>", i));
                        tparams.push((i, *bound));
                    } else if !self.replace_array_type(&mut param.ty, pot) {
                        self.replace_ty_with_pot(&mut param.ty, pot);
                    }
                    if let PatKind::Ident(BindingMode(_, m), _, _) = &mut param.pat.kind {
                        *m = Mutability::Mut;
                    }
                }
                for (i, bound) in tparams {
                    let tparam = if bound.is_empty() {
                        ty_param!("TT{}", i)
                    } else {
                        ty_param!("TT{}: {}", i, bound)
                    };
                    item.generics.params.push(tparam);
                }
                if let Some(returns) = self.error_returning_fns.get(&def_id) {
                    match &mut item.sig.decl.output {
                        FnRetTy::Ty(ty) => {
                            let mut new_ty = pprust::ty_to_string(ty);
                            for _ in returns {
                                new_ty.push_str(", i32");
                            }
                            let new_ty = ty!("({})", new_ty);
                            self.replace_ty(ty, new_ty);
                        }
                        FnRetTy::Default(_) => {
                            if returns.len() == 1 {
                                let ty = ty!("i32");
                                item.sig.decl.output = FnRetTy::Ty(P(ty));
                            } else {
                                let mut ty = "i32".to_string();
                                for _ in 1..returns.len() {
                                    ty.push_str(", i32");
                                }
                                let ty = ty!("({})", ty);
                                item.sig.decl.output = FnRetTy::Ty(P(ty));
                            }
                            let mut rv = String::new();
                            for (i, (loc, indicator)) in returns.iter().enumerate() {
                                if i != 0 {
                                    rv.push_str(", ");
                                }
                                let ind = self.tracked_loc_to_index[loc];
                                write!(rv, "___v_{ind}_{indicator}").unwrap();
                            }
                            if returns.len() != 1 {
                                rv = format!("({rv})");
                            }
                            let stmt = stmt!("return {};", rv);
                            let stmts = &mut item.body.as_mut().unwrap().stmts;
                            stmts.push(stmt);
                        }
                    }
                }
                if let Some(params) = self.error_taking_fns.get(&def_id) {
                    for (loc, indicator) in params {
                        let ind = self.tracked_loc_to_index[loc];
                        let param = param!("mut ___v_{}_{}: i32", ind, indicator);
                        item.sig.decl.inputs.push(param);
                    }
                }
                if let Some(pot) = self.return_pot(def_id) {
                    let FnRetTy::Ty(ty) = &mut item.sig.decl.output else { panic!() };
                    self.replace_ty_with_pot(ty, pot);
                }
                if let Some(vars) = self.analysis_res.tracking_fns.get(&def_id) {
                    let stmts = &mut item.body.as_mut().unwrap().stmts;
                    for var in vars {
                        if self
                            .error_taking_fns
                            .get(&def_id)
                            .is_some_and(|params| params.contains(var))
                        {
                            continue;
                        }
                        let (loc, indicator) = var;
                        let ind = self.tracked_loc_to_index[loc];
                        let stmt = stmt!("let mut ___v_{}_{} = 0;", ind, indicator);
                        stmts.insert(0, stmt);
                    }
                }
                for name in self.guards.drain() {
                    let stmts = &mut item.body.as_mut().unwrap().stmts;
                    let stmt = stmt!("let mut {}_guard;", name);
                    stmts.insert(0, stmt);
                }
            }
            ItemKind::Union(_, _, vd) => {
                let def_id = self.ast_to_hir.global_map[&item.id];
                if let Some(field_indices) = self.uncopiable.get(&def_id) {
                    let VariantData::Struct { fields, .. } = vd else { panic!() };
                    for i in field_indices {
                        let field = &mut fields[i.as_usize()];
                        if self.binding_pot(field.span).is_some() {
                            continue;
                        }
                        let ty = pprust::ty_to_string(&field.ty);
                        let new_ty = ty!("std::mem::ManuallyDrop<{}>", ty);
                        self.replace_ty(&mut field.ty, new_ty);
                    }
                }
            }
            _ => {}
        }
    }

    fn visit_variant_data(&mut self, vd: &mut VariantData) {
        mut_visit::walk_variant_data(self, vd);

        let VariantData::Struct { fields, .. } = vd else { return };
        for f in fields {
            if self.unsupported.contains_key(&f.span) {
                continue;
            }
            let pot = some_or!(self.binding_pot(f.span), continue);
            if let Some(index) = pot.file_param_index {
                // When the file type is Option<fn(..) -> ..>
                self.replace_fn_ptr_param_type(&mut f.ty, pot, index);
            } else if !self.replace_array_type(&mut f.ty, pot) {
                self.replace_ty_with_pot(&mut f.ty, pot);
            }
        }
    }

    fn flat_map_stmt(&mut self, stmt: Stmt) -> smallvec::SmallVec<[Stmt; 1]> {
        if let Some(plan) = &self.cleanup
            && let StmtKind::Semi(call) = &stmt.kind
            && plan
                .discards
                .iter()
                .any(|(_, purge)| *purge == Some(call.span))
        {
            return smallvec![];
        }
        if let Some(plan) = &self.cleanup
            && let StmtKind::Let(local) = &stmt.kind
            && let LocalKind::Init(flush) = &local.kind
            && flush.span == plan.discarded_flush
        {
            return smallvec![];
        }
        if let StmtKind::Semi(call) = &stmt.kind
            && self.hir.unbuffered_outputs.contains(&call.span)
        {
            return smallvec![];
        }
        if let StmtKind::Let(local) = &stmt.kind
            && let Some(ty) = &local.ty
            && let TyKind::Path(_, path) = &ty.kind
            && path.segments.last().unwrap().ident.name == sym::AssertParamIsClone
        {
            return smallvec![];
        }
        mut_visit::walk_flat_map_stmt(self, stmt)
    }

    fn visit_local(&mut self, local: &mut Local) {
        mut_visit::walk_local(self, local);

        if self.unsupported.contains_key(&local.pat.span) {
            return;
        }
        if let LocalKind::Init(rhs) = &local.kind
            && let Some(loc) = self.loc_if_unsupported(rhs)
        {
            // Optimized MIR can fold a simple stream alias into its source.
            // The AST still uses the alias for subsequent reads and indicators.
            if let Some(binding) = self.hir.binding_span_to_loc.get(&local.pat.span)
                && let Some(uses) = self.hir.loc_to_bound_spans.get(binding)
            {
                self.unsupported
                    .extend(uses.iter().map(|&span| (span, loc)));
            }
            return;
        }

        let mut pot = some_or!(self.binding_pot(local.pat.span), return);
        if let PatKind::Ident(BindingMode(ByRef::Yes(_), _), _, _) = local.pat.kind {
            let StreamType::Ptr(ty) = pot.ty else { panic!() };
            pot.ty = ty;
        } else if matches!(pot.ty, StreamType::Option(_))
            && pot.file_param_index.is_none()
            && let PatKind::Ident(BindingMode(_, m), _, _) = &mut local.pat.kind
        {
            // Access to the converted stream goes through Option::as_mut.
            *m = Mutability::Mut;
        }

        if let Some(ty) = local.ty.as_mut() {
            if let Some(index) = pot.file_param_index {
                // When the file type is Option<fn(..) -> ..>
                self.replace_fn_ptr_param_type(ty, pot, index);
            } else if !self.replace_array_type(ty, pot) {
                self.replace_ty_with_pot(ty, pot);
            }
        } else {
            if let Some(bound) = pot.ty.get_dyn_bound() {
                self.bound_num += 1;
                self.bounds.insert(bound);
            }
            local.ty = Some(P(ty!("{}", pot.ty)));
        }

        let LocalKind::Init(rhs) = &mut local.kind else { return };
        self.convert_rhs(rhs, pot);
    }

    fn visit_expr(&mut self, expr: &mut Expr) {
        if let Some(new) = self.redirects.replace(expr.span, &mut self.dependencies) {
            self.replace_expr(expr, new);
            return;
        }
        if let Some(new) = self.temporary_stream(expr) {
            self.replace_expr(expr, new);
            return;
        }
        if let Some(new) = self.checked_output(expr.span) {
            self.replace_expr(expr, new);
            return;
        }
        if let Some(plan) = &self.cleanup
            && plan.exits.contains(&expr.span)
            && let ExprKind::Call(f, _) = &mut expr.kind
        {
            // This is a terminal failure inside the disarmed exit hook.
            **f = expr!("::std::process::exit");
            mut_visit::walk_expr(self, expr);
            return;
        }
        if let ExprKind::If(_, t, Some(f)) = &expr.kind
            && let Some(loc) = self.loc_if_unsupported(expr)
        {
            let t = t.stmts.last().unwrap();
            let StmtKind::Expr(t) = &t.kind else { panic!() };
            self.unsupported.insert(t.span, loc);
            self.unsupported.insert(f.span, loc);
        }

        // The pointer pass can already have requested a nullable reference.
        // Keep the borrow returned by fgets in that case.
        let mut fgets_as_mut = false;
        if let ExprKind::MethodCall(method) = &expr.kind
            && method.seg.ident.as_str() == "as_mut"
            && method.args.is_empty()
            && let receiver = utils::ast::unwrap_paren(&method.receiver)
            && let ExprKind::Call(callee, args) = &receiver.kind
            && let [_, _, stream] = args.as_slice()
            && let Some(HirLoc::Global(id)) = self.hir.bound_span_to_loc.get(&callee.span)
            && self.tcx.is_foreign_item(id.to_def_id())
            && self.tcx.item_name(id.to_def_id()).as_str() == "fgets"
            && !self.is_unsupported(stream)
        {
            *expr = receiver.clone();
            fgets_as_mut = true;
        }
        mut_visit::walk_expr(self, expr);

        if let Some(loc) = self.loc_if_unsupported(expr) {
            if let ExprKind::Call(callee, _) = &expr.kind
                && let Some(HirLoc::Global(def_id)) = self.hir.bound_span_to_loc.get(&callee.span)
            {
                let name = utils::ir::def_id_to_symbol(*def_id, self.tcx).unwrap();
                let name = name.as_str();
                let name = api_list::normalize_api_name(name);
                if name == "fopen"
                    || name == "fdopen"
                    || name == "tmpfile"
                    || name == "popen"
                    || name == "fmemopen"
                    || name == "open_memstream"
                    || name == "freopen"
                {
                    let reasons = self.get_unsupported_reasons(loc);
                    self.unsupported_reasons.push(reasons);
                }
            }
            return;
        }

        let expr_span = expr.span;
        match &mut expr.kind {
            ExprKind::Call(callee, args) => {
                if let Some(HirLoc::Global(def_id)) = self.hir.bound_span_to_loc.get(&callee.span) {
                    let orig_name = utils::ir::def_id_to_symbol(*def_id, self.tcx).unwrap();
                    let orig_name = orig_name.as_str();
                    let name = api_list::normalize_api_name(orig_name);
                    if self.hir.native_variadic.contains(&expr_span) {
                        return;
                    }
                    // Rust stderr is unbuffered. For a program requesting
                    // unbuffered stdout, flush even a prompt with no newline.
                    let flush_stdout = self.hir.flush_stdout
                        && match name {
                            "printf" | "putchar" | "puts" => true,
                            "fprintf" | "fputc" | "putc" | "fputs" | "fwrite" => self
                                .hir
                                .callee_span_to_stream_name
                                .get(&callee.span)
                                .is_some_and(|stream| stream.as_str() == "stdout"),
                            _ => false,
                        };
                    match name {
                        "fopen" => {
                            let new_expr = self.transform_fopen(&args[0], &args[1]);
                            self.replace_expr(expr, new_expr);
                        }
                        "fdopen" => {
                            let new_expr = self.transform_fdopen(&args[0]);
                            self.replace_expr(expr, new_expr);
                        }
                        "tmpfile" => {
                            let new_expr = self.transform_tmpfile();
                            self.replace_expr(expr, new_expr);
                            self.dependencies.tempfile.set(true);
                        }
                        "popen" => {
                            let new_expr = self.transform_popen(&args[0], &args[1]);
                            self.replace_expr(expr, new_expr);
                        }
                        "fclose" => {
                            if let Some(loc) = self.loc_if_unsupported(&args[0]) {
                                let reasons = self.get_unsupported_reasons(loc);
                                self.unsupported_reasons.push(reasons);
                                return;
                            }
                            upgrade_deref_mut(&mut args[0]);
                            let ty = self.bound_expr_pot(&args[0]).unwrap().ty;
                            let is_non_local = self.is_non_local(args[0].span);
                            let checked=self.ast_to_hir.local_map.get(&expr.id).is_some_and(|&id| {
                                !matches!(self.tcx.parent_hir_node(id),hir::Node::Stmt(stmt) if matches!(stmt.kind,hir::StmtKind::Semi(_)))
                            });
                            let new_expr =
                                self.transform_fclose(&args[0], *ty, is_non_local, checked);
                            self.replace_expr(expr, new_expr);
                        }
                        "pclose" => {
                            if let Some(loc) = self.loc_if_unsupported(&args[0]) {
                                let reasons = self.get_unsupported_reasons(loc);
                                self.unsupported_reasons.push(reasons);
                                return;
                            }
                            upgrade_deref_mut(&mut args[0]);
                            let ty = self.bound_expr_pot(&args[0]).unwrap().ty;
                            let is_non_local = self.is_non_local(args[0].span);
                            let new_expr = self.transform_pclose(&args[0], *ty, is_non_local);
                            self.replace_expr(expr, new_expr);
                        }
                        "scanf" | "fscanf" | "sscanf" => {
                            let Some(scan) = self.hir.scans.get(&expr_span) else { return };
                            let input = match name {
                                "scanf" => {
                                    if self.is_stdin_unsupported {
                                        self.unsupported_reasons
                                            .push(self.stdin_unsuppoted_reasons());
                                        return;
                                    }
                                    StdExpr::stdin().borrow_for(StreamTrait::BufRead)
                                }
                                "fscanf" => {
                                    if let Some(loc) = self.loc_if_unsupported(&args[0]) {
                                        self.unsupported_reasons
                                            .push(self.get_unsupported_reasons(loc));
                                        return;
                                    }
                                    upgrade_deref_mut(&mut args[0]);
                                    let ty = self.bound_expr_pot(&args[0]).unwrap().ty;
                                    TypedExpr::new(&args[0], ty).borrow_for(StreamTrait::BufRead)
                                }
                                _ => self.cstr_expr(&args[0]),
                            };
                            let first = if name == "scanf" { 1 } else { 2 };
                            let (new_expr, bytemuck) = scan.call(name, input, &args[first..]);
                            self.dependencies.xj_scanf.set(true);
                            if bytemuck {
                                self.dependencies.bytemuck.set(true);
                            }
                            self.replace_expr(expr, new_expr);
                        }
                        "fgetc" | "getc" => {
                            if let Some(loc) = self.loc_if_unsupported(&args[0]) {
                                let reasons = self.get_unsupported_reasons(loc);
                                self.unsupported_reasons.push(reasons);
                                return;
                            }
                            upgrade_deref_mut(&mut args[0]);
                            let ty = self.bound_expr_pot(&args[0]).unwrap().ty;
                            let stream = TypedExpr::new(&args[0], ty);
                            let ic = self.read_indicators(&args[0]);
                            let new_expr = self.transform_fgetc(&stream, ic);
                            self.replace_expr(expr, new_expr);
                        }
                        "getchar" => {
                            if self.is_stdin_unsupported {
                                let reasons = self.stdin_unsuppoted_reasons();
                                self.unsupported_reasons.push(reasons);
                                return;
                            }
                            let stream = StdExpr::stdin();
                            let ic = self.indicator_check_std("stdin");
                            let new_expr = self.transform_fgetc(&stream, ic);
                            self.replace_expr(expr, new_expr);
                        }
                        "fgets" => {
                            if let Some(loc) = self.loc_if_unsupported(&args[2]) {
                                let reasons = self.get_unsupported_reasons(loc);
                                self.unsupported_reasons.push(reasons);
                                return;
                            }
                            upgrade_deref_mut(&mut args[2]);
                            let ty = self.bound_expr_pot(&args[2]).unwrap().ty;
                            let stream = TypedExpr::new(&args[2], ty);
                            let ic = self.read_indicators(&args[2]);
                            let new_expr =
                                self.transform_fgets(&stream, &args[0], &args[1], ic, fgets_as_mut);
                            self.replace_expr(expr, new_expr);
                        }
                        "fread" => {
                            if let Some(loc) = self.loc_if_unsupported(&args[3]) {
                                let reasons = self.get_unsupported_reasons(loc);
                                self.unsupported_reasons.push(reasons);
                                return;
                            }
                            upgrade_deref_mut(&mut args[3]);
                            let ty = self.bound_expr_pot(&args[3]).unwrap().ty;
                            let stream = TypedExpr::new(&args[3], ty);
                            let ic = self.read_indicators(&args[3]);
                            let new_expr =
                                self.transform_binary_io(&stream, name, args, *def_id, ic);
                            self.replace_expr(expr, new_expr);
                        }
                        "getdelim" => {
                            if let Some(loc) = self.loc_if_unsupported(&args[3]) {
                                let reasons = self.get_unsupported_reasons(loc);
                                self.unsupported_reasons.push(reasons);
                                return;
                            }
                            upgrade_deref_mut(&mut args[3]);
                            let ty = self.bound_expr_pot(&args[3]).unwrap().ty;
                            let stream = TypedExpr::new(&args[3], ty);
                            let ic = self.indicator_check(&args[3]);
                            let new_expr =
                                self.transform_getdelim(&stream, &args[0], &args[1], &args[2], ic);
                            self.replace_expr(expr, new_expr);
                        }
                        "getline" => {
                            if let Some(loc) = self.loc_if_unsupported(&args[2]) {
                                let reasons = self.get_unsupported_reasons(loc);
                                self.unsupported_reasons.push(reasons);
                                return;
                            }
                            upgrade_deref_mut(&mut args[2]);
                            let ty = self.bound_expr_pot(&args[2]).unwrap().ty;
                            let stream = TypedExpr::new(&args[2], ty);
                            let ic = self.indicator_check(&args[2]);
                            let new_expr = self.transform_getline(&stream, &args[0], &args[1], ic);
                            self.replace_expr(expr, new_expr);
                        }
                        "feof" => {
                            if let Some(loc) = self.loc_if_unsupported(&args[0]) {
                                let reasons = self.get_unsupported_reasons(loc);
                                self.unsupported_reasons.push(reasons);
                                return;
                            }
                            upgrade_deref_mut(&mut args[0]);
                            let name = self.analysis_res.span_to_expr_loc[&args[0].span];
                            let ind = self.tracked_loc_to_index[&name];
                            let new_expr = expr!("___v_{}_eof", ind);
                            self.replace_expr(expr, new_expr);
                        }
                        "ferror" => {
                            if let Some(loc) = self.loc_if_unsupported(&args[0]) {
                                let origins = self.bound_expr_origins(&args[0]);
                                let (new_expr, rem) =
                                    self.transform_unsupported_ferror(orig_name, &args[0], origins);
                                if rem {
                                    let reasons = self.get_unsupported_reasons(loc);
                                    self.unsupported_reasons.push(reasons);
                                }
                                if let Some(new_expr) = new_expr {
                                    self.replace_expr(expr, new_expr);
                                }
                                return;
                            }
                            upgrade_deref_mut(&mut args[0]);
                            let name = self.analysis_res.span_to_expr_loc[&args[0].span];
                            let ind = self.tracked_loc_to_index[&name];
                            let new_expr = expr!("___v_{}_error", ind);
                            self.replace_expr(expr, new_expr);
                        }
                        "clearerr" => {
                            if let Some(loc) = self.loc_if_unsupported(&args[0]) {
                                let reasons = self.get_unsupported_reasons(loc);
                                self.unsupported_reasons.push(reasons);
                                if let Some(new_expr) =
                                    self.transform_unsupported(callee, args, 0, |s| {
                                        expr!("{{ {} }}", self.standard_error_update(s, 0))
                                    })
                                {
                                    self.replace_expr(expr, new_expr);
                                }
                                return;
                            }
                            upgrade_deref_mut(&mut args[0]);
                            let ic = self.indicator_check(&args[0]);
                            let ty = self.bound_expr_pot(&args[0]).unwrap().ty;
                            let stream = TypedExpr::new(&args[0], ty);
                            let clear = self.clear(ic);
                            let standard = self.standard_error_update(&stream, 0);
                            self.replace_expr(expr, expr!("{{ {standard} {clear} }}"));
                        }
                        "fprintf" => {
                            if let Some(loc) = self.loc_if_unsupported(&args[0]) {
                                let reasons = self.get_unsupported_reasons(loc);
                                self.unsupported_reasons.push(reasons);
                                if let Some(new_expr) =
                                    self.transform_unsupported(callee, args, 0, |s| {
                                        self.transform_fprintf(
                                            s,
                                            &args[1],
                                            &args[2..],
                                            fprintf::FprintfCtx {
                                                retval_used: true,
                                                ic: IndicatorCheck::default(),
                                            },
                                        )
                                    })
                                {
                                    self.replace_expr(expr, new_expr);
                                }
                                return;
                            }
                            upgrade_deref_mut(&mut args[0]);
                            let ty = self.bound_expr_pot(&args[0]).unwrap().ty;
                            let stream = TypedExpr::new(&args[0], ty);
                            let retval_used = self.hir.retval_used_spans.contains(&expr_span);
                            let ic = self.indicator_check(&args[0]);
                            let ctx = fprintf::FprintfCtx { retval_used, ic };
                            let new_expr =
                                self.transform_fprintf(&stream, &args[1], &args[2..], ctx);
                            self.replace_expr(expr, new_expr);
                        }
                        "printf" | "wprintf" => {
                            if self.is_stdout_unsupported {
                                let reasons = self.stdout_unsuppoted_reasons();
                                self.unsupported_reasons.push(reasons);
                                return;
                            }
                            let stream = StdExpr::stdout();
                            let retval_used = self.hir.retval_used_spans.contains(&expr_span);
                            let ic = self.indicator_check_std("stdout");
                            let ctx = fprintf::FprintfCtx { retval_used, ic };
                            let new_expr =
                                self.transform_fprintf(&stream, &args[0], &args[1..], ctx);
                            self.replace_expr(expr, new_expr);
                        }
                        "vfprintf" | "vprintf" | "perror" => {}
                        "fputc" | "putc" => {
                            if let Some(loc) = self.loc_if_unsupported(&args[1]) {
                                let reasons = self.get_unsupported_reasons(loc);
                                self.unsupported_reasons.push(reasons);
                                if let Some(new_expr) =
                                    self.transform_unsupported(callee, args, 1, |s| {
                                        self.transform_fputc(s, &args[0], IndicatorCheck::default())
                                    })
                                {
                                    self.replace_expr(expr, new_expr);
                                }
                                return;
                            }
                            upgrade_deref_mut(&mut args[1]);
                            let ty = self.bound_expr_pot(&args[1]).unwrap().ty;
                            let stream = TypedExpr::new(&args[1], ty);
                            let ic = self.indicator_check(&args[1]);
                            let new_expr = self.transform_fputc(&stream, &args[0], ic);
                            self.replace_expr(expr, new_expr);
                        }
                        "putchar" => {
                            if self.is_stdout_unsupported {
                                let reasons = self.stdout_unsuppoted_reasons();
                                self.unsupported_reasons.push(reasons);
                                return;
                            }
                            let stream = StdExpr::stdout();
                            let ic = self.indicator_check_std("stdout");
                            let new_expr = self.transform_fputc(&stream, &args[0], ic);
                            self.replace_expr(expr, new_expr);
                        }
                        "fputwc" | "putwc" => {
                            if let Some(loc) = self.loc_if_unsupported(&args[1]) {
                                let reasons = self.get_unsupported_reasons(loc);
                                self.unsupported_reasons.push(reasons);
                                if let Some(new_expr) =
                                    self.transform_unsupported(callee, args, 1, |s| {
                                        self.transform_fputwc(
                                            s,
                                            &args[0],
                                            IndicatorCheck::default(),
                                        )
                                    })
                                {
                                    self.replace_expr(expr, new_expr);
                                }
                                return;
                            }
                            upgrade_deref_mut(&mut args[1]);
                            let ty = self.bound_expr_pot(&args[1]).unwrap().ty;
                            let stream = TypedExpr::new(&args[1], ty);
                            let ic = self.indicator_check(&args[1]);
                            let new_expr = self.transform_fputwc(&stream, &args[0], ic);
                            self.replace_expr(expr, new_expr);
                        }
                        "fputs" => {
                            if let Some(loc) = self.loc_if_unsupported(&args[1]) {
                                let reasons = self.get_unsupported_reasons(loc);
                                self.unsupported_reasons.push(reasons);
                                if let Some(new_expr) =
                                    self.transform_unsupported(callee, args, 1, |s| {
                                        self.transform_fputs(s, &args[0], IndicatorCheck::default())
                                    })
                                {
                                    self.replace_expr(expr, new_expr);
                                }
                                return;
                            }
                            upgrade_deref_mut(&mut args[1]);
                            let ty = self.bound_expr_pot(&args[1]).unwrap().ty;
                            let stream = TypedExpr::new(&args[1], ty);
                            let ic = self.indicator_check(&args[1]);
                            let new_expr = self.transform_fputs(&stream, &args[0], ic);
                            self.replace_expr(expr, new_expr);
                        }
                        "puts" => {
                            if self.is_stdout_unsupported {
                                let reasons = self.stdout_unsuppoted_reasons();
                                self.unsupported_reasons.push(reasons);
                                return;
                            }
                            let ic = self.indicator_check_std("stdout");
                            let new_expr = self.transform_puts(&args[0], ic);
                            self.replace_expr(expr, new_expr);
                        }
                        "fwrite" => {
                            if let Some(loc) = self.loc_if_unsupported(&args[3]) {
                                let reasons = self.get_unsupported_reasons(loc);
                                self.unsupported_reasons.push(reasons);
                                if let Some(new_expr) =
                                    self.transform_unsupported(callee, args, 3, |s| {
                                        self.transform_binary_io(
                                            s,
                                            name,
                                            args,
                                            *def_id,
                                            IndicatorCheck::default(),
                                        )
                                    })
                                {
                                    self.replace_expr(expr, new_expr);
                                }
                                return;
                            }
                            upgrade_deref_mut(&mut args[3]);
                            let ty = self.bound_expr_pot(&args[3]).unwrap().ty;
                            let stream = TypedExpr::new(&args[3], ty);
                            let ic = self.indicator_check(&args[3]);
                            let new_expr =
                                self.transform_binary_io(&stream, name, args, *def_id, ic);
                            self.replace_expr(expr, new_expr);
                        }
                        "exit"
                            if orig_name == "exit"
                                && self.hir.uses_stdout
                                && !self.is_stdout_unsupported
                                && matches!(
                                    self.tcx.hir_node_by_def_id(*def_id),
                                    hir::Node::ForeignItem(_)
                                )
                                && args.len() == 1 =>
                        {
                            // C exit flushes libc streams, but cannot see Rust's buffered stdout.
                            let status = pprust::expr_to_string(&args[0]);
                            let callee = pprust::expr_to_string(callee);
                            let flush = "let _ = std::io::Write::flush(&mut std::io::stdout());";
                            let flush = if self
                                .cleanup
                                .as_ref()
                                .is_some_and(|p| !p.discards.is_empty())
                            {
                                format!("if !crate::c_lib::STDOUT_DISCARDED {{ {flush} }}")
                            } else {
                                flush.to_owned()
                            };
                            self.replace_expr(
                                expr,
                                expr!(
                                    "{{
                                let ___status = {status};
                                {flush}
                                {callee}(___status)
                            }}"
                                ),
                            );
                        }
                        "fflush" => {
                            if let Some(loc) = self.loc_if_unsupported(&args[0]) {
                                let reasons = self.get_unsupported_reasons(loc);
                                self.unsupported_reasons.push(reasons);
                                if let Some(new_expr) =
                                    self.transform_unsupported(callee, args, 0, |s| {
                                        self.transform_fflush(s, IndicatorCheck::default())
                                    })
                                {
                                    self.replace_expr(expr, new_expr);
                                }
                                return;
                            }
                            if is_null_stream(&args[0]) {
                                let new_expr = self.transform_fflush_all(expr);
                                self.replace_expr(expr, new_expr);
                            } else {
                                upgrade_deref_mut(&mut args[0]);
                                let ty = self.bound_expr_pot(&args[0]).unwrap().ty;
                                let stream = TypedExpr::new(&args[0], ty);
                                let ic = self.indicator_check(&args[0]);
                                let new_expr = self.transform_fflush(&stream, ic);
                                self.replace_expr(expr, new_expr);
                            }
                        }
                        "fseek" | "fseeko" => {
                            if let Some(loc) = self.loc_if_unsupported(&args[0]) {
                                let reasons = self.get_unsupported_reasons(loc);
                                self.unsupported_reasons.push(reasons);
                                return;
                            }
                            upgrade_deref_mut(&mut args[0]);
                            let ty = self.bound_expr_pot(&args[0]).unwrap().ty;
                            let stream = TypedExpr::new(&args[0], ty);
                            let new_expr = self.transform_fseek(&stream, &args[1], &args[2]);
                            self.replace_expr(expr, new_expr);
                        }
                        "ftell" | "ftello" => {
                            if let Some(loc) = self.loc_if_unsupported(&args[0]) {
                                let reasons = self.get_unsupported_reasons(loc);
                                self.unsupported_reasons.push(reasons);
                                return;
                            }
                            upgrade_deref_mut(&mut args[0]);
                            let ty = self.bound_expr_pot(&args[0]).unwrap().ty;
                            let stream = TypedExpr::new(&args[0], ty);
                            let new_expr = self.transform_ftell(&stream);
                            self.replace_expr(expr, new_expr);
                        }
                        "rewind" => {
                            if let Some(loc) = self.loc_if_unsupported(&args[0]) {
                                let reasons = self.get_unsupported_reasons(loc);
                                self.unsupported_reasons.push(reasons);
                                return;
                            }
                            upgrade_deref_mut(&mut args[0]);
                            let ty = self.bound_expr_pot(&args[0]).unwrap().ty;
                            let stream = TypedExpr::new(&args[0], ty);
                            let new_expr = self.transform_rewind(&stream);
                            self.replace_expr(expr, new_expr);
                        }
                        "fgetpos" => {
                            if let Some(loc) = self.loc_if_unsupported(&args[0]) {
                                let reasons = self.get_unsupported_reasons(loc);
                                self.unsupported_reasons.push(reasons);
                                return;
                            }
                            todo!()
                        }
                        "fsetpos" => {
                            if let Some(loc) = self.loc_if_unsupported(&args[0]) {
                                let reasons = self.get_unsupported_reasons(loc);
                                self.unsupported_reasons.push(reasons);
                                return;
                            }
                            todo!()
                        }
                        "fileno" => {
                            if let Some(loc) = self.loc_if_unsupported(&args[0]) {
                                let reasons = self.get_unsupported_reasons(loc);
                                self.unsupported_reasons.push(reasons);
                                return;
                            }
                            upgrade_deref_mut(&mut args[0]);
                            let ty = self.bound_expr_pot(&args[0]).unwrap().ty;
                            let stream = TypedExpr::new(&args[0], ty);
                            let new_expr = self.transform_fileno(&stream);
                            self.replace_expr(expr, new_expr);
                        }
                        "flockfile" => {
                            if let Some(loc) = self.loc_if_unsupported(&args[0]) {
                                let reasons = self.get_unsupported_reasons(loc);
                                self.unsupported_reasons.push(reasons);
                                return;
                            }
                            upgrade_deref_mut(&mut args[0]);
                            let ty = self.bound_expr_pot(&args[0]).unwrap().ty;
                            let stream = TypedExpr::new(&args[0], ty);
                            let name = self.hir.callee_span_to_stream_name[&callee.span];
                            let (new_expr, guard) = self.transform_flockfile(&stream, name);
                            self.replace_expr(expr, new_expr);
                            if guard {
                                self.guards.insert(name);
                            }
                        }
                        "funlockfile" => {
                            if let Some(loc) = self.loc_if_unsupported(&args[0]) {
                                let reasons = self.get_unsupported_reasons(loc);
                                self.unsupported_reasons.push(reasons);
                                return;
                            }
                            upgrade_deref_mut(&mut args[0]);
                            let ty = self.bound_expr_pot(&args[0]).unwrap().ty;
                            let stream = TypedExpr::new(&args[0], ty);
                            let name = self.hir.callee_span_to_stream_name[&callee.span];
                            let new_expr = self.transform_funlockfile(&stream, name);
                            self.replace_expr(expr, new_expr);
                        }
                        "rename" | "remove" => {
                            self.dependencies.proctor_libc.set(true);
                            let paths = args
                                .iter()
                                .map(|arg| self.c_string_bytes(arg))
                                .collect::<Vec<_>>()
                                .join(", ");
                            self.replace_expr(expr, expr!("::proctor_libc::{name}({paths}).0"));
                        }
                        "setvbuf" | "setbuf" => {
                            if let Some(loc) = self.loc_if_unsupported(&args[0]) {
                                let reasons = self.get_unsupported_reasons(loc);
                                self.unsupported_reasons.push(reasons);
                                return;
                            }
                            panic!()
                        }
                        "ungetc" => {
                            if let Some(loc) = self.loc_if_unsupported(&args[1]) {
                                let reasons = self.get_unsupported_reasons(loc);
                                self.unsupported_reasons.push(reasons);
                                return;
                            }
                            panic!()
                        }
                        "freopen" => {
                            if let Some(loc) = self.loc_if_unsupported(&args[2]) {
                                let reasons = self.get_unsupported_reasons(loc);
                                self.unsupported_reasons.push(reasons);
                                return;
                            }
                            panic!()
                        }
                        _ => {
                            let hir::Node::Item(item) = self.tcx.hir_node_by_def_id(*def_id) else {
                                return;
                            };
                            let hir::ItemKind::Fn { sig, .. } = item.kind else { panic!() };
                            let mut targs = vec![];
                            for (i, arg) in args[..sig.decl.inputs.len()].iter_mut().enumerate() {
                                if self.loc_if_unsupported(arg).is_some() {
                                    continue;
                                }
                                let p = Parameter::new(*def_id, i);
                                let param_pot = some_or!(self.param_pot(p), continue);
                                let is_null = is_null_stream(arg);
                                let permissions = param_pot.permissions;
                                upgrade_deref_mut(arg);
                                self.convert_rhs(arg, param_pot);
                                if param_pot.ty.contains_impl() {
                                    if is_null {
                                        let targ = if permissions.contains(Permission::BufRead) {
                                            "std::io::BufReader<std::fs::File>"
                                        } else {
                                            "std::fs::File"
                                        };
                                        targs.push(targ);
                                    } else {
                                        targs.push("_");
                                    }
                                }
                            }
                            if targs.iter().any(|targ| *targ != "_") {
                                let c = pprust::expr_to_string(callee);
                                let new_expr = expr!("{}::<{}>", c, targs.join(", "));
                                self.replace_expr(callee, new_expr);
                            }
                            if let Some(params) = self.error_taking_fns.get(def_id) {
                                let curr = self.current_fn();
                                let trackings = &self.analysis_res.tracking_fns[&curr];
                                for (param_loc, param_indicator) in params {
                                    let (loc, indicator) = trackings
                                        .iter()
                                        .find(|(var_loc, var_indicator)| {
                                            param_indicator == var_indicator
                                                && self.can_propagate(
                                                    curr, var_loc, *def_id, param_loc,
                                                )
                                        })
                                        .unwrap();
                                    let ind = self.tracked_loc_to_index[loc];
                                    let arg = expr!("___v_{}_{}", ind, indicator);
                                    args.push(P(arg));
                                }
                            }
                            if let Some(returns) = self.error_returning_fns.get(def_id) {
                                let node = self.tcx.hir_node_by_def_id(*def_id);
                                let hir::Node::Item(item) = node else { panic!() };
                                let hir::ItemKind::Fn { sig, .. } = item.kind else { panic!() };
                                let mut vs = String::new();
                                let mut res = "";
                                if matches!(sig.decl.output, hir::FnRetTy::Return(_)) {
                                    vs.push_str("___v");
                                    res = "___v";
                                }
                                let mut multiple = false;
                                for i in 0..returns.len() {
                                    if !vs.is_empty() {
                                        vs.push_str(", ");
                                        multiple = true;
                                    }
                                    write!(vs, "___v{i}").unwrap();
                                }
                                if multiple {
                                    vs = format!("({vs})");
                                }

                                let mut assigns = String::new();
                                let curr = self.current_fn();
                                if let Some(trackings) = self.analysis_res.tracking_fns.get(&curr) {
                                    for (loc0, i0) in trackings {
                                        let ind = self.tracked_loc_to_index[loc0];
                                        for (i, (loc1, i1)) in returns.iter().enumerate() {
                                            if i0 == i1
                                                && self.can_propagate(curr, loc0, *def_id, loc1)
                                            {
                                                write!(assigns, "___v_{ind}_{i0} = ___v{i};")
                                                    .unwrap();
                                            }
                                        }
                                    }
                                }
                                let new_expr = expr!(
                                    "{{ let {} = {}; {} {} }}",
                                    vs,
                                    pprust::expr_to_string(expr),
                                    assigns,
                                    res
                                );
                                self.replace_expr(expr, new_expr);
                            }
                        }
                    }
                    if flush_stdout {
                        let io = pprust::expr_to_string(expr);
                        self.replace_expr(
                            expr,
                            expr!(
                                "{{
                            let ___result = {io};
                            let _ = std::io::Write::flush(&mut std::io::stdout());
                            ___result
                        }}"
                            ),
                        );
                    }
                } else if let ExprKind::MethodCall(box call) = &callee.kind {
                    if call.seg.ident.as_str() != "unwrap" {
                        return;
                    }
                    let pot = some_or!(self.bound_expr_pot(&call.receiver), return);
                    if let Some(index) = pot.file_param_index {
                        let arg = &mut args[index];
                        if self.is_unsupported(arg) {
                            return;
                        }
                        self.convert_rhs(arg, pot);
                    }
                }
            }
            ExprKind::Path(None, path) => {
                if let [seg] = &path.segments[..] {
                    let name = seg.ident.name.as_str();
                    if ((name == "stdin" && !self.is_stdin_unsupported)
                        || name == "stdout"
                        || name == "stderr")
                        && let Some(original) = self.ast_to_hir.get_expr(expr.id, self.tcx)
                        && let hir::ExprKind::Path(hir::QPath::Resolved(_, path)) = original.kind
                        && let Res::Def(hir::def::DefKind::Static { .. }, id) = path.res
                        && self.tcx.is_foreign_item(id)
                    {
                        let new_expr = expr!("std::io::{}()", name);
                        self.replace_expr(expr, new_expr);
                    }
                }
            }
            ExprKind::MethodCall(box MethodCall { receiver, seg, .. }) => {
                if seg.ident.as_str() != "is_null" {
                    return;
                }
                if self.is_unsupported(receiver) {
                    return;
                }
                let ty = some_or!(self.bound_expr_pot(receiver), return).ty;
                match ty {
                    StreamType::ManuallyDrop(StreamType::Option(_)) | StreamType::Option(_) => {
                        self.replace_ident(&mut seg.ident, Ident::from_str("is_none"));
                    }
                    StreamType::Ptr(_) => {}
                    _ => panic!(),
                }
            }
            ExprKind::Assign(lhs, rhs, _) => {
                if self.is_unsupported(lhs) || self.is_unsupported(rhs) {
                    return;
                }
                let lhs_pot = some_or!(self.bound_expr_pot(lhs), return);
                // A null store may initialize a stream field in malloc'd storage.
                // Assigning None would first drop the uninitialized stream.
                let init_raw_field = matches!(lhs_pot.ty, StreamType::Option(t) if !t.is_copyable())
                    && is_null_stream(rhs)
                    && self.is_raw_pointer_field(lhs);
                self.convert_rhs(rhs, lhs_pot);

                let ic = self.indicator_check(lhs);
                let s = self.clear(ic);

                if init_raw_field || self.should_prevent_drop(lhs) {
                    let lhs = pprust::expr_to_string(lhs);
                    let rhs = pprust::expr_to_string(rhs);
                    let new_expr = expr!("std::ptr::write(&raw mut ({}), {})", lhs, rhs);
                    self.replace_expr(expr, new_expr);
                }

                if s != "()" {
                    let expr_str = pprust::expr_to_string(expr);
                    let new_expr = expr!("{{ {}; {} }}", s, expr_str);
                    self.replace_expr(expr, new_expr);
                }
            }
            ExprKind::Struct(se) => {
                for f in se.fields.iter_mut() {
                    let lhs_pot = some_or!(self.bound_pot(f.ident.span), continue);
                    self.convert_rhs(&mut f.expr, lhs_pot);
                }
            }
            ExprKind::Ret(opt_e) => {
                let curr = self.current_fn();
                if let Some(e) = opt_e
                    && let Some(pot) = self.return_pot(curr)
                {
                    self.convert_rhs(e, pot);
                }
                if let Some(rets) = self.error_returning_fns.get(&curr) {
                    let mut new_v = String::new();
                    if let Some(e) = opt_e {
                        new_v.push_str(&pprust::expr_to_string(e));
                    }
                    for (loc, i) in rets {
                        if !new_v.is_empty() {
                            new_v.push_str(", ");
                        }
                        let ind = self.tracked_loc_to_index[loc];
                        write!(new_v, "___v_{ind}_{i}").unwrap();
                    }
                    let new_expr = expr!("return ({})", new_v);
                    self.replace_expr(expr, new_expr);
                }
            }
            ExprKind::Field(_, _) => {
                if self.manually_drop_projections.contains(&expr_span) {
                    let new_expr = expr!("(*({}))", pprust::expr_to_string(expr));
                    self.replace_expr(expr, new_expr);
                }
            }
            ExprKind::Cast(expr, ty) => {
                let loc = some_or!(self.hir.bound_span_to_loc.get(&expr.span), return);
                let HirLoc::Global(def_id) = loc else { return };
                let TyKind::BareFn(fn_ty) = &mut ty.kind else { return };
                for (i, param) in fn_ty.decl.inputs.iter_mut().enumerate() {
                    let p = Parameter::new(*def_id, i);
                    let pot = some_or!(self.param_pot(p), continue);
                    self.replace_ty_with_pot(&mut param.ty, pot);
                }
            }
            _ => {}
        }
    }
}

impl TransformVisitor<'_, '_, '_> {
    fn transform_unsupported(
        &self,
        callee: &Expr,
        args: &[P<Expr>],
        index: usize,
        transform: impl std::ops::Fn(&StdExpr) -> Expr,
    ) -> Option<Expr> {
        let origins = self.bound_expr_origins(&args[index]);
        let mut branches = String::new();
        for (origin, unsupported, item, symbol, stream) in [
            (
                Origin::Stdout,
                self.is_stdout_unsupported,
                LibItem::Stdout,
                "STDOUT",
                StdExpr::stdout(),
            ),
            (
                Origin::Stderr,
                self.is_stderr_unsupported,
                LibItem::Stderr,
                "STDERR",
                StdExpr::stderr(),
            ),
        ] {
            if !unsupported && origins.is_none_or(|o| o.contains(origin)) {
                self.lib_items.borrow_mut().insert(item);
                let e = pprust::expr_to_string(&transform(&stream));
                write!(
                    branches,
                    "if ___stream == crate::c_lib::{symbol} as _ {{ {e} }} else "
                )
                .unwrap();
            }
        }
        if branches.is_empty() {
            return None;
        }
        let stream = pprust::expr_to_string(&args[index]);
        let callee = pprust::expr_to_string(callee);
        let args = args
            .iter()
            .enumerate()
            .map(|(i, arg)| {
                if i == index {
                    "___stream".to_string()
                } else {
                    pprust::expr_to_string(arg)
                }
            })
            .collect::<Vec<_>>()
            .join(", ");
        Some(expr!(
            "{{ let ___stream = {stream}; {branches} {{ {callee}({args}) }} }}"
        ))
    }

    fn transform_unsupported_ferror(
        &mut self,
        c_name: &str,
        stream: &Expr,
        origins: Option<BitSet8<Origin>>,
    ) -> (Option<Expr>, bool) {
        let stdout =
            origins.is_none_or(|o| o.contains(Origin::Stdout)) && !self.is_stdout_unsupported;
        let stderr =
            origins.is_none_or(|o| o.contains(Origin::Stderr)) && !self.is_stderr_unsupported;
        if !stdout && !stderr {
            return (None, true);
        }
        let stream = pprust::expr_to_string(stream);
        if stream == "stdout" {
            self.lib_items.borrow_mut().insert(LibItem::StdoutError);
            return (Some(expr!("crate::c_lib::STDOUT_ERROR")), false);
        }
        if stream == "stderr" {
            self.lib_items.borrow_mut().insert(LibItem::StderrError);
            return (Some(expr!("crate::c_lib::STDERR_ERROR")), false);
        }
        let mut new_expr = String::new();
        if stdout {
            self.lib_items
                .borrow_mut()
                .extend([LibItem::Stdout, LibItem::StdoutError]);
            write!(
                new_expr,
                "if {stream} == crate::c_lib::STDOUT as _ {{ crate::c_lib::STDOUT_ERROR }} else ",
            )
            .unwrap();
        }
        if stderr {
            self.lib_items
                .borrow_mut()
                .extend([LibItem::Stderr, LibItem::StderrError]);
            write!(
                new_expr,
                "if {stream} == crate::c_lib::STDERR as _ {{ crate::c_lib::STDERR_ERROR }} else ",
            )
            .unwrap();
        }
        write!(new_expr, "{{ {c_name}({stream}) }}").unwrap();
        (Some(expr!("{}", new_expr)), true)
    }

    fn clear(&self, ic: IndicatorCheck<'_>) -> String {
        match (ic.eof, ic.error) {
            (true, true) => {
                let ind = self.tracked_loc_to_index[ic.name.unwrap()];
                format!("{{ ___v_{ind}_eof = 0; ___v_{ind}_error = 0; }}")
            }
            (true, false) => {
                let ind = self.tracked_loc_to_index[ic.name.unwrap()];
                format!("{{ ___v_{ind}_eof = 0; }}")
            }
            (false, true) => {
                let ind = self.tracked_loc_to_index[ic.name.unwrap()];
                format!("{{ ___v_{ind}_error = 0; }}")
            }
            (false, false) => "()".to_string(),
        }
    }

    pub(super) fn err_eof_args(&self, ic: IndicatorCheck<'_>) -> String {
        match (ic.error, ic.eof) {
            (true, true) => {
                let ind = self.tracked_loc_to_index[ic.name.unwrap()];
                format!("Some(&mut ___v_{ind}_error), Some(&mut ___v_{ind}_eof)")
            }
            (true, false) => {
                let ind = self.tracked_loc_to_index[ic.name.unwrap()];
                format!("Some(&mut ___v_{ind}_error), None")
            }
            (false, true) => {
                let ind = self.tracked_loc_to_index[ic.name.unwrap()];
                format!("None, Some(&mut ___v_{ind}_eof)")
            }
            (false, false) => "None, None".to_string(),
        }
    }

    pub(super) fn error_handling_no_eof<S: StreamExpr>(
        &self,
        ic: IndicatorCheck<'_>,
        stream: &S,
    ) -> String {
        let mut update = self.standard_error_update(stream, 1);
        if ic.error {
            let ind = self.tracked_loc_to_index[ic.name.unwrap()];
            write!(update, "___v_{ind}_error = 1;").unwrap();
        }
        update
    }

    fn standard_error_update<S: StreamExpr>(&self, stream: &S, value: i32) -> String {
        let mut update = String::new();
        let ty = stream.ty();
        if ty.must_stdout() {
            if self.analysis_res.unsupported_stdout_errors {
                self.lib_items.borrow_mut().insert(LibItem::StdoutError);
                write!(update, "crate::c_lib::STDOUT_ERROR = {value};").unwrap();
            }
        } else if ty.must_stderr() {
            if self.analysis_res.unsupported_stderr_errors {
                self.lib_items.borrow_mut().insert(LibItem::StderrError);
                write!(update, "crate::c_lib::STDERR_ERROR = {value};").unwrap();
            }
        } else if ty.may_std()
            && ty.can_flush()
            && (self.analysis_res.unsupported_stdout_errors
                || self.analysis_res.unsupported_stderr_errors)
        {
            let stream = stream.borrow_for(StreamTrait::AsRawFd);
            self.lib_items.borrow_mut().insert(LibItem::AsRawFd);
            write!(
                update,
                "{{ let fd = crate::c_lib::AsRawFd::as_raw_fd({stream});"
            )
            .unwrap();
            if self.analysis_res.unsupported_stdout_errors {
                self.lib_items.borrow_mut().insert(LibItem::StdoutError);
                write!(
                    update,
                    "if fd == 1 {{ crate::c_lib::STDOUT_ERROR = {value}; }}"
                )
                .unwrap();
            }
            if self.analysis_res.unsupported_stderr_errors {
                self.lib_items.borrow_mut().insert(LibItem::StderrError);
                write!(
                    update,
                    "if fd == 2 {{ crate::c_lib::STDERR_ERROR = {value}; }}"
                )
                .unwrap();
            }
            update.push('}');
        }
        update
    }

    pub(super) fn write_result<S: StreamExpr>(
        &self,
        ic: IndicatorCheck<'_>,
        call: String,
        stream: &S,
    ) -> Expr {
        self.dependencies.proctor_libc.set(true);
        let update = self.error_handling_no_eof(ic, stream);
        if update.is_empty() {
            expr!("{call}.0")
        } else {
            expr!("{{ let (___v, ___status) = {call}; if ___status.is_err() {{ {update} }} ___v }}")
        }
    }

    pub(super) fn read_result(&self, ic: IndicatorCheck<'_>, call: String, eof: &str) -> Expr {
        self.dependencies.proctor_libc.set(true);
        if !ic.error && !ic.eof {
            return expr!("{call}.0");
        }
        let ind = self.tracked_loc_to_index[ic.name.unwrap()];
        let mut update = String::new();
        if ic.error {
            write!(update, "if ___status.is_err() {{ ___v_{ind}_error = 1; }}").unwrap();
        }
        if ic.eof && !ic.check_stdin {
            write!(
                update,
                "if ___status.is_ok() && ({eof}) {{ ___v_{ind}_eof = 1; }}"
            )
            .unwrap();
        } else if ic.check_stdin {
            write!(update, "if ___status.is_ok() && ({eof}) {{").unwrap();
            // Stdin maps EBADF to a successful empty read. Only probe the
            // descriptor on apparent EOF, including in generic Read helpers.
            write!(
                update,
                "
                    use ::nix::fcntl::{{fcntl, FcntlArg, OFlag}};
                    use ::nix::errno::Errno;
                    if match fcntl(::std::io::stdin(), FcntlArg::F_GETFL) {{
                        Ok(flags) => flags & OFlag::O_ACCMODE.bits() == OFlag::O_WRONLY.bits()
                            || flags & OFlag::O_PATH.bits() != 0,
                        Err(e) => e == Errno::EBADF,
                    }} {{
                        Errno::EBADF.set();
                        ___v_{ind}_error = 1;
                    }}"
            )
            .unwrap();
            if ic.eof {
                write!(update, " else {{ ___v_{ind}_eof = 1; }}").unwrap();
            }
            update.push('}');
        }
        expr!("{{ let (___v, ___status) = {call}; {update} ___v }}")
    }
}

#[derive(Debug, Default, Clone, Copy)]
pub(super) struct IndicatorCheck<'a> {
    name: Option<&'a ExprLoc>,
    pub(super) eof: bool,
    error: bool,
    check_stdin: bool,
}
