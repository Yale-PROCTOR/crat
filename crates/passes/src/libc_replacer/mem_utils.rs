use rustc_ast::{ptr::P, *};
use rustc_ast_pretty::pprust;
use rustc_hir::{
    self as hir,
    def::{DefKind, Res},
    def_id::LocalDefId,
};
use rustc_middle::ty;
use rustc_span::{Symbol, sym};
use utils::{ast::unwrap_cast_and_paren, bytemuck::BytemuckRequirement};

fn byte_search<'e>(name: &str, rest: &'e [P<Expr>]) -> Option<(&'static str, Option<&'e Expr>)> {
    match (name, rest) {
        ("memchr", [n]) => Some(("position", Some(n))),
        ("memrchr", [n]) => Some(("rposition", Some(n))),
        ("rawmemchr", []) => Some(("position", None)),
        _ => None,
    }
}

// A zero fill only needs a valid zero value for each field. Unlike a
// mutable byte view this also works for nullable links and padded records.
fn zero_value<'tcx>(tcx: ty::TyCtxt<'tcx>, ty: ty::Ty<'tcx>, owner: LocalDefId) -> Option<String> {
    Some(match ty.kind() {
        ty::Int(_) | ty::Uint(_) => "0".into(),
        ty::Float(_) => "0.0".into(),
        ty::Bool => "false".into(),
        ty::Char => "'\\0'".into(),
        ty::RawPtr(inner, m) if inner.is_sized(tcx, ty::TypingEnv::post_analysis(tcx, owner)) => {
            if m.is_mut() {
                "::std::ptr::null_mut()"
            } else {
                "::std::ptr::null()"
            }
            .into()
        }
        ty::Adt(adt, args)
            if utils::ir::is_option(adt.did(), tcx)
                && (args.type_at(0).is_box()
                    || matches!(args.type_at(0).kind(), ty::Ref(..) | ty::FnPtr(..))) =>
        {
            "None".into()
        }
        ty::Array(elem, _) => format!(
            "::std::array::from_fn(|_| {})",
            zero_value(tcx, *elem, owner)?
        ),
        // Initializing one full-width member also zeroes the other numeric views.
        ty::Adt(adt, args)
            if adt.is_union()
                && adt.did().is_local()
                && adt.repr().c()
                && matches!(tcx.def_kind(tcx.parent(adt.did())), DefKind::Mod)
                && adt
                    .all_fields()
                    .all(|f| is_numeric_or_numeric_array(f.ty(tcx, args))) =>
        {
            let env = ty::TypingEnv::post_analysis(tcx, owner);
            let size = tcx.layout_of(env.as_query_input(ty)).ok()?.size;
            let field = adt.all_fields().find(|f| {
                f.vis.is_accessible_from(owner.to_def_id(), tcx)
                    && tcx
                        .layout_of(env.as_query_input(f.ty(tcx, args)))
                        .is_ok_and(|layout| layout.size == size)
            })?;
            let value = zero_value(tcx, field.ty(tcx, args), owner)?;
            format!(
                "crate::{} {{ {}: {value} }}",
                tcx.def_path_str(adt.did()),
                field.ident(tcx)
            )
        }
        ty::Adt(adt, args)
            if adt.is_struct()
                && adt.did().is_local()
                && adt.non_enum_variant().ctor.is_none()
                && !adt.has_dtor(tcx)
                && matches!(tcx.def_kind(tcx.parent(adt.did())), DefKind::Mod) =>
        {
            let mut fields = String::new();
            for field in adt.all_fields() {
                if !field.vis.is_accessible_from(owner.to_def_id(), tcx) {
                    return None;
                }
                let value = zero_value(tcx, field.ty(tcx, args), owner)?;
                fields.push_str(&format!("{}: {value},", field.ident(tcx)));
            }
            format!("crate::{} {{ {fields} }}", tcx.def_path_str(adt.did()))
        }
        _ => return None,
    })
}

impl<'tcx> super::TransformVisitor<'tcx> {
    pub(super) fn transform_pointer_copy(&mut self, call: &MethodCall) -> Option<Expr> {
        let [src, count] = call.args.as_slice() else { return None };
        let dst = self.ast_to_hir.get_expr(call.receiver.id, self.tcx)?;
        let typeck = self.tcx.typeck(dst.hir_id.owner);
        let ty::RawPtr(elem, Mutability::Mut) = *typeck.expr_ty(dst).kind() else { return None };
        // This method counts elements, whereas memcpy counts bytes. The
        // slice rewrite also uses the count once for each operand.
        if !is_i8_or_u8(elem, self.tcx) {
            return None;
        }
        if utils::ast::has_side_effects(count) {
            let ExprKind::MethodCall(c) = &count.kind else { return None };
            let base = self.ast_to_hir.get_expr(c.receiver.id, self.tcx)?;
            let ty = typeck.expr_ty(base).peel_refs();
            if c.seg.ident.as_str() != "len"
                || !c.args.is_empty()
                || utils::ast::has_side_effects(&c.receiver)
                || !(ty.is_slice()
                    || ty.is_array()
                    || matches!(ty.kind(), ty::Adt(adt, _) if self.tcx.is_diagnostic_item(sym::Vec, adt.did())))
            {
                return None;
            }
        }
        self.transform_memcpy(&call.receiver, src, count)
    }

    pub fn transform_memcpy(&mut self, s1: &Expr, s2: &Expr, n: &Expr) -> Option<Expr> {
        let ptr1 = self.array_of_ptr_or_offset(s1, true)?;
        if let Some(ptr2) = self.array_of_ptr_or_offset(s2, false) {
            let hir_n = self.ast_to_hir.get_expr(n.id, self.tcx)?;
            if let Some(copy) = self.copy_within(&ptr1, &ptr2, n, hir_n.hir_id.owner.def_id) {
                return Some(copy);
            }
            if ptr1.ty == ptr2.ty
                && is_i8_or_u8(ptr1.ty, self.tcx)
                && let Some(offset) = ptr1.offset
                && matches!(
                    utils::ast::unwrap_paren(ptr1.array).kind,
                    ExprKind::Field(..)
                )
                && let Some(input) = self.ast_to_hir.get_expr(s2.id, self.tcx)
                && !self.overlaps_mutable_input(input, &[P(s1.clone())])
            {
                // An append may read the offset and length through the same
                // optional records that supply the byte buffers.
                let dst = pprust::expr_to_string(ptr1.array);
                let offset = pprust::expr_to_string(offset);
                let src = ptr2.slice(false);
                let n = pprust::expr_to_string(n);
                return Some(utils::expr!(
                    "{{
                        let (___dst, ___len) = (({offset}) as usize, ({n}) as usize);
                        (&mut ({dst}))[___dst..][..___len].copy_from_slice(&({src})[..___len]);
                    }}"
                ));
            }
            if ptr1.ty == ptr2.ty
                && self.tcx.type_is_copy_modulo_regions(
                    ty::TypingEnv::post_analysis(self.tcx, hir_n.hir_id.owner.def_id),
                    ptr1.ty,
                )
                && let Some(len_expr) =
                    self.get_len_from_size(n, ptr1.ty, hir_n.hir_id.owner.def_id)
            {
                if self.current_fn_has_raw_deref && (!ptr1.is_plain() || !ptr2.is_plain()) {
                    return None;
                }
                let array1 = ptr1.slice(true);
                let array2 = ptr2.slice(false);
                let len = pprust::expr_to_string(&len_expr);
                if ptr1.same_array(&ptr2) {
                    return Some(utils::expr!(
                        "{{ let ___tmp = ({array2})[..({len}) as usize].to_vec(); ({array1})[..({len}) as usize].copy_from_slice(&___tmp); }}"
                    ));
                } else {
                    return Some(utils::expr!(
                        "({array1})[..({len}) as usize].copy_from_slice(&({array2})[..({len}) as usize])"
                    ));
                }
            } else if is_numeric_or_numeric_array(ptr1.ty) && is_numeric_or_numeric_array(ptr2.ty) {
                if self.current_fn_has_raw_deref
                    && (!ptr1.is_plain()
                        || !ptr2.is_plain()
                        || !ptr1.ty.is_numeric()
                        || !ptr2.ty.is_numeric())
                {
                    return None;
                }
                self.bytemuck = true;
                let array1 = if ptr1.ty == self.tcx.types.u8 {
                    ptr1.slice(true)
                } else {
                    ptr1.byte_slice(true)
                };
                let array2 = if ptr2.ty == self.tcx.types.u8 {
                    ptr2.slice(false)
                } else {
                    ptr2.byte_slice(false)
                };
                let n = pprust::expr_to_string(n);
                if ptr1.same_array(&ptr2) {
                    return Some(utils::expr!(
                        "{{ let ___tmp = ({array2})[..({n}) as usize].to_vec(); ({array1})[..({n}) as usize].copy_from_slice(&___tmp); }}"
                    ));
                } else {
                    return Some(utils::expr!(
                        "({array1})[..({n}) as usize].copy_from_slice(&({array2})[..({n}) as usize])",
                    ));
                }
            }
        }

        self.transform_memcpy_object_to_bytes(&ptr1, s2, n)
    }

    pub fn transform_memmove(&mut self, s1: &Expr, s2: &Expr, n: &Expr) -> Option<Expr> {
        let ptr1 = self.array_of_ptr_or_offset(s1, true)?;
        let ptr2 = self.array_of_ptr_or_offset(s2, false)?;
        let hir_n = self.ast_to_hir.get_expr(n.id, self.tcx)?;
        if let Some(copy) = self.copy_within(&ptr1, &ptr2, n, hir_n.hir_id.owner.def_id) {
            return Some(copy);
        }
        if self.current_fn_has_raw_deref {
            return None;
        }
        if ptr1.ty == ptr2.ty
            && ptr1.ty.is_numeric()
            && let Some(len_expr) = self.get_len_from_size(n, ptr1.ty, hir_n.hir_id.owner.def_id)
        {
            Some(utils::expr!(
                "{{ let ___tmp = ({0})[..({2}) as usize].to_vec(); ({1})[..({2}) as usize].copy_from_slice(&___tmp); }}",
                ptr2.slice(false),
                ptr1.slice(true),
                pprust::expr_to_string(&len_expr)
            ))
        } else if is_numeric_or_numeric_array(ptr1.ty) && is_numeric_or_numeric_array(ptr2.ty) {
            self.bytemuck = true;
            let array1 = if ptr1.ty == self.tcx.types.u8 {
                ptr1.slice(true)
            } else {
                ptr1.byte_slice(true)
            };
            let array2 = if ptr2.ty == self.tcx.types.u8 {
                ptr2.slice(false)
            } else {
                ptr2.byte_slice(false)
            };
            let n = pprust::expr_to_string(n);
            Some(utils::expr!(
                "{{ let ___tmp = ({array2})[..({n}) as usize].to_vec(); ({array1})[..({n}) as usize].copy_from_slice(&___tmp); }}"
            ))
        } else {
            None
        }
    }

    pub fn transform_memset(&mut self, s: &Expr, c: &Expr, n: &Expr) -> Option<Expr> {
        let ptr = self.array_of_ptr_or_offset(s, true);
        let record = if let ExprKind::AddrOf(_, Mutability::Mut, pointee) =
            &unwrap_cast_and_paren(s).kind
            && let Some(value) = self
                .ast_to_hir
                .get_expr(utils::ast::unwrap_paren(pointee).id, self.tcx)
            && super::unix::record_place(self.tcx, value)
        {
            let ty = self.tcx.typeck(value.hir_id.owner).expr_ty(value);
            Some((
                pprust::expr_to_string(pointee),
                ty,
                value.hir_id.owner.def_id,
            ))
        } else if let Some(ptr) = &ptr
            && let Some(base) = self.ast_to_hir.get_expr(ptr.array.id, self.tcx)
        {
            Some((
                format!("{}[0]", ptr.slice(true)),
                ptr.ty,
                base.hir_id.owner.def_id,
            ))
        } else {
            None
        };
        // Newly grown storage often contains nullable owners. Build a fresh
        // record per element so initializing the range needs no Clone bound.
        if let Some((_, ty, owner)) = record.as_ref()
            && matches!(ty.kind(), ty::Adt(adt, _) if adt.is_struct())
            && let Some(ptr) = &ptr
            && self.ast_to_hir.constant_int(c, self.tcx) == Some(0)
            && let Some(count) = self.get_len_from_size(n, *ty, *owner)
        {
            let value = zero_value(self.tcx, *ty, *owner)?;
            let dest = ptr.slice(true);
            let count = pprust::expr_to_string(&count);
            return Some(utils::expr!(
                "{dest}[..({count}) as usize].fill_with(|| {value})"
            ));
        }
        if let Some((place, ty, owner)) = record
            && matches!(ty.kind(), ty::Adt(adt, _) if adt.is_struct())
            && utils::ir::bytes::size_matches_type(&self.ast_to_hir, self.tcx, n, ty, owner)
        {
            if self.bytemuck_derives.require_type(
                self.tcx,
                &mut self.bytemuck_classifier,
                ty,
                BytemuckRequirement::Pod,
            ) {
                self.bytemuck = true;
                return Some(utils::expr!(
                    "bytemuck::bytes_of_mut(&mut ({place})).fill(({}) as u8)",
                    pprust::expr_to_string(c)
                ));
            }
            let fill = self
                .ast_to_hir
                .get_expr(utils::ast::unwrap_paren(c).id, self.tcx)?;
            if super::errno::eval_to_int(fill, self.tcx)? == 0 {
                let init = zero_value(self.tcx, ty, owner)?;
                return Some(utils::expr!("{place} = {init}"));
            }
        }
        let ptr = ptr?;
        if self.current_fn_has_raw_deref
            && (!ptr.is_plain() || (!ptr.ty.is_numeric() && !is_i8_or_u8(ptr.ty, self.tcx)))
        {
            return None;
        }
        let c = pprust::expr_to_string(c);
        let n = pprust::expr_to_string(n);
        if ptr.ty == self.tcx.types.u8 || ptr.ty == self.tcx.types.i8 {
            let array = ptr.slice(true);
            Some(utils::expr!(
                "{array}[..({n}) as usize].fill(({c}) as {0})",
                ptr.ty
            ))
        } else if is_numeric_or_numeric_array(ptr.ty) {
            self.bytemuck = true;
            let array = ptr.byte_slice(true);
            Some(utils::expr!("{array}[..({n}) as usize].fill(({c}) as u8)"))
        } else {
            None
        }
    }

    pub fn transform_memcmp(&mut self, s1: &Expr, s2: &Expr, n: &Expr) -> Option<Expr> {
        let s1 = self.c_byte_slice(s1)?;
        let s2 = self.c_byte_slice(s2)?;
        let n = pprust::expr_to_string(n);
        Some(utils::expr!(
            "::proctor_libc::memcmp({s1}, {s2}, ({n}) as usize)"
        ))
    }

    // The pointer pass can wrap a nullable search result in a slice or cursor.
    // Search only the requested bytes, but retain the entire suffix on success.
    pub(super) fn memchr_suffix(&self, expr: &Expr) -> Option<Expr> {
        use hir::ExprKind as E;
        let ExprKind::Block(block, _) = &expr.kind else { return None };
        let [stmt, _] = &block.stmts[..] else { return None };
        let StmtKind::Let(local) = &stmt.kind else { return None };
        let LocalKind::Init(init) = &local.kind else { return None };
        let ExprKind::Call(_, args) = &init.kind else { return None };
        let [input, needle, rest @ ..] = args.as_slice() else { return None };
        let call = self.ast_to_hir.get_expr(init.id, self.tcx)?;
        let name = utils::hir::foreign_c_symbol(self.tcx, utils::hir::called_function(call)?)?;
        let (find, len) = byte_search(name.as_str(), rest)?;
        let binding = self.ast_to_hir.get_let_stmt(local.id, self.tcx)?;
        let hir::PatKind::Binding(_, id, _, _) = binding.pat.kind else { return None };
        let result = self.ast_to_hir.get_expr(expr.id, self.tcx)?;
        let E::Block(body, _) = result.kind else { return None };
        let E::If(test, yes, Some(no)) = body.expr?.kind else { return None };
        let E::Block(yes, _) = yes.kind else { return None };
        let E::Block(no, _) = no.kind else { return None };
        let E::Call(make, [cast, len_hint]) = no.expr?.kind else { return None };
        let E::Cast(ptr, _) = cast.kind else { return None };
        let types = self.tcx.typeck(id.owner);
        let view = self.array_of_ptr_or_offset(input, false)?;
        if !is_i8_or_u8(view.ty, self.tcx)
            || !yes.stmts.is_empty()
            || !no.stmts.is_empty()
            || !utils::hir::tests_null(test, id)
            || utils::hir::local_id(ptr)? != id
            || utils::hir::eval_to_int(len_hint, self.tcx) != Some(super::ASSUMED_RAW_SLICE_LEN)
        {
            return None;
        }
        let ty::FnDef(def, _) = *types.expr_ty(make).kind() else { return None };
        let suffix = match (types.expr_ty(result).kind(), yes.expr?.kind) {
            (ty::Adt(adt, params), E::Call(empty, []))
                if adt.did().is_local()
                    && self.tcx.def_path_str(adt.did()) == "slice_cursor::SliceCursor"
                    && params.types().next()? == view.ty
                    && matches!(*types.expr_ty(empty).kind(), ty::FnDef(f, _) if self.tcx.item_name(f).as_str() == "empty")
                    && self.tcx.item_name(def).as_str() == "from_raw_parts" =>
            {
                "map_or_else(crate::slice_cursor::SliceCursor::empty, |i| crate::slice_cursor::SliceCursor::new(&__bytes[i..]))"
            }
            (ty::Ref(_, slice, Mutability::Not), E::AddrOf(_, _, array))
                if matches!(slice.kind(), ty::Slice(elem) if *elem == view.ty)
                    && matches!(array.kind, E::Array([]))
                    && self.tcx.is_diagnostic_item(sym::slice_from_raw_parts, def) =>
            {
                "map(|i| &__bytes[i..]).unwrap_or(&[])"
            }
            _ => return None,
        };
        let slice = view.slice(false);
        let needle = pprust::expr_to_string(needle);
        let range = len.map_or_else(String::new, |n| {
            format!("[..{}]", pprust::expr_to_string(n))
        });
        Some(utils::expr!(
            "{{
            let __bytes = &({slice})[..];
            let __byte = ({needle}) as i32 as u8;
            __bytes{range}.iter().{find}(|&b| b as u8 == __byte).{suffix}
        }}"
        ))
    }

    // A search result and the terminator returned by stpcpy both describe
    // positions in the original allocation. Compute the remaining length at
    // that position, then compare it with the independently evaluated origin.
    pub(super) fn byte_distance(&mut self, expr: &Expr) -> Option<Expr> {
        let ExprKind::MethodCall(step) = &expr.kind else { return None };
        if step.seg.ident.as_str() != "offset_from" {
            return None;
        }
        let [base] = &step.args[..] else { return None };
        let operation = unwrap_cast_and_paren(&step.receiver);
        let ExprKind::Call(_, args) = &operation.kind else { return None };
        let [first, second, rest @ ..] = &args[..] else { return None };
        let call = self.ast_to_hir.get_expr(operation.id, self.tcx)?;
        let name = utils::hir::foreign_c_symbol(self.tcx, utils::hir::called_function(call)?)?;
        let name = name.as_str();
        let method = self.ast_to_hir.get_expr(expr.id, self.tcx)?;
        let hir::ExprKind::MethodCall(_, ptr, _, _) = method.kind else { return None };
        let ty::RawPtr(elem, _) = self.tcx.typeck(method.hir_id.owner).expr_ty(ptr).kind() else {
            return None;
        };
        let copy = name == "stpcpy";
        let start = self.array_of_ptr_or_offset(first, copy)?;
        let origin = self.array_of_ptr_or_offset(base, false)?;
        if !is_i8_or_u8(*elem, self.tcx)
            || !is_i8_or_u8(start.ty, self.tcx)
            || start.ty != origin.ty
            || self.copy_place(start.copy_range()?.base)?
                != self.copy_place(origin.copy_range()?.base)?
        {
            return None;
        }
        let input = start.slice(copy);
        let base = origin.slice(false);
        if copy {
            if !rest.is_empty() || self.aliased_copy(first, second) {
                return None;
            }
            let signed = start.ty == self.tcx.types.i8;
            let source = self.byte_slice(second, signed, utils::ir::bytes::ByteAccess::Read)?;
            // Match keeps a temporary cursor alive for the copy and ends
            // its mutable borrow before evaluating the second pointer.
            return Some(utils::expr!(
                "{{
                    let ___tail = match ({input}, {source}) {{
                        (___dst, ___src) => {{
                            let ___len = ___src.iter().position(|&b| b == 0).unwrap();
                            ___dst[..=___len].copy_from_slice(&___src[..=___len]);
                            ___dst.len() - ___len
                        }}
                    }};
                    ({base}).len() as isize - ___tail as isize
                }}"
            ));
        }
        let (find, len) = byte_search(name, rest)?;
        let range = len.map_or_else(String::new, |n| {
            format!("[..({}) as usize]", pprust::expr_to_string(n))
        });
        let needle = pprust::expr_to_string(second);
        Some(utils::expr!(
            "{{
            let ___bytes = {input};
            let ___needle = ({needle}) as u8;
            let ___pos = ___bytes{range}.iter().{find}(|&b| b as u8 == ___needle).unwrap();
            let ___tail = ___bytes.len() - ___pos;
            ({base}).len() as isize - ___tail as isize
        }}"
        ))
    }

    pub fn transform_memchr(&mut self, name: &str, args: &[P<Expr>]) -> Option<Expr> {
        let [s, c, rest @ ..] = args else { return None };
        let (slice, suffix, ptr) = self.search_input(s, false)?;
        let c = pprust::expr_to_string(c);
        let borrow = if suffix.is_empty() { "&" } else { "&mut " };
        let (setup, input) = match rest {
            [] if name == "rawmemchr" => (String::new(), slice),
            [n] if name != "rawmemchr" => {
                let n = pprust::expr_to_string(n);
                (
                    format!("let ___n = ({n}) as usize;"),
                    format!("{borrow}({slice})[..___n]"),
                )
            }
            _ => return None,
        };
        if name == "memrchr" {
            return Some(utils::expr!(
                "{{
                    {setup}
                    let ___needle = ({c}) as i32 as u8;
                    let s = {input};
                    s.iter().rposition(|&b| b == ___needle)
                        .map_or(std::ptr::null_mut(), |i| {ptr}.wrapping_add(i).cast::<std::ffi::c_void>())
                }}"
            ));
        }
        Some(utils::expr!(
            "{{
                {setup}
                ::proctor_libc::memchr{suffix}({input}, ({c}) as i32)
                    .map_or(std::ptr::null_mut(), |s| {ptr}.cast::<std::ffi::c_void>())
            }}"
        ))
    }

    pub(super) fn get_len_from_size(
        &self,
        size_expr: &Expr,
        ty: rustc_middle::ty::Ty<'tcx>,
        def_id: LocalDefId,
    ) -> Option<Expr> {
        if let ExprKind::MethodCall(call) = &unwrap_cast_and_paren(size_expr).kind
            && call.seg.ident.name == sym::wrapping_mul
            && call.args.len() == 1
        {
            for (operand_1, operand_2) in [
                (&*call.receiver, &*call.args[0]),
                (&*call.args[0], &*call.receiver),
            ] {
                if utils::ir::bytes::size_matches_type(
                    &self.ast_to_hir,
                    self.tcx,
                    operand_1,
                    ty,
                    def_id,
                ) {
                    return Some(operand_2.clone());
                }
            }
        }
        None
    }

    fn transform_memcpy_object_to_bytes(
        &mut self,
        dst: &ArrayPtr<'_, 'tcx>,
        src: &Expr,
        n: &Expr,
    ) -> Option<Expr> {
        if self.current_fn_has_raw_deref || !is_i8_or_u8(dst.ty, self.tcx) {
            return None;
        }
        let pointee = addr_of_pointee(src)?;
        let hir_pointee = self.ast_to_hir.get_expr(pointee.id, self.tcx)?;
        let typeck = self.tcx.typeck(hir_pointee.hir_id.owner);
        let pointee_ty = typeck.expr_ty(hir_pointee);
        if !utils::ir::bytes::size_matches_type(
            &self.ast_to_hir,
            self.tcx,
            n,
            pointee_ty,
            hir_pointee.hir_id.owner.def_id,
        ) {
            return None;
        }

        match pointee_ty.kind() {
            ty::TyKind::Int(_) | ty::TyKind::Uint(_) | ty::TyKind::Float(_) => {}
            ty::TyKind::Adt(adt, _) if adt.is_struct() => {
                if !self.bytemuck_derives.require_type(
                    self.tcx,
                    &mut self.bytemuck_classifier,
                    pointee_ty,
                    BytemuckRequirement::NoUninit,
                ) {
                    return None;
                }
            }
            _ => return None,
        }

        self.bytemuck = true;
        let dst = if dst.ty == self.tcx.types.u8 {
            dst.slice(true)
        } else {
            dst.byte_slice(true)
        };
        let src = pprust::expr_to_string(pointee);
        // Bind the borrow directly so a temporary survives the bytes_of statement.
        Some(utils::expr!(
            "{{
                let ___src = &({src});
                let ___src = bytemuck::bytes_of(___src);
                ({dst})[..___src.len()].copy_from_slice(___src);
            }}"
        ))
    }

    // Both memcpy and memmove can use a single borrow of a common buffer.
    // Compute both positions and the count before taking that borrow.
    fn copy_within(
        &self,
        dst: &ArrayPtr<'_, 'tcx>,
        src: &ArrayPtr<'_, 'tcx>,
        n: &Expr,
        owner: LocalDefId,
    ) -> Option<Expr> {
        if dst.ty != src.ty
            || !self
                .tcx
                .type_is_copy_modulo_regions(ty::TypingEnv::post_analysis(self.tcx, owner), dst.ty)
        {
            return None;
        }
        let to = dst.copy_range()?;
        let from = src.copy_range()?;
        let count = if is_i8_or_u8(dst.ty, self.tcx) {
            pprust::expr_to_string(n)
        } else {
            pprust::expr_to_string(&self.get_len_from_size(n, dst.ty, owner)?)
        };
        if dst.slice_expr.is_none()
            && src.slice_expr.is_none()
            && let Some(copy) = self.copy_record_bytes(&to, &from, &count)
        {
            return Some(copy);
        }
        if self.copy_place(from.base)? != self.copy_place(to.base)? {
            return None;
        }
        let base = pprust::expr_to_string(to.base);
        // A reborrowed cursor can step behind its current position.
        // Move a temporary to the earlier endpoint before taking a slice.
        let relative = to.relative || from.relative;
        let (prepare, target) = if relative {
            (
                "let ___start = ___dst.min(___src);
              let (___dst, ___src) = ((___dst - ___start) as usize, (___src - ___start) as usize);",
                format!("({base}).as_deref_mut().offset_by(___start).as_slice_mut()"),
            )
        } else {
            ("", dst.slice_expr.clone().unwrap_or(base))
        };
        Some(utils::expr!(
            "{{
                let (___dst, ___src, ___len) = ({}, {}, ({count}) as usize);
                {prepare}
                ({target}).copy_within(___src..___src + ___len, ___dst);
            }}",
            to.position(relative),
            from.position(relative)
        ))
    }

    // Indexing the same table twice borrows the entire slice, even when the
    // chosen records are distinct. Capture the indices and byte counts first.
    fn copy_record_bytes(
        &self,
        to: &CopyRange<'_>,
        from: &CopyRange<'_>,
        count: &str,
    ) -> Option<Expr> {
        let (rows, dst_index, field) = to.indexed_field()?;
        let (other, src_index, source_field) = from.indexed_field()?;
        if field != source_field || self.copy_place(rows)? != self.copy_place(other)? {
            return None;
        }
        let table = self.ast_to_hir.get_expr(rows.id, self.tcx)?;
        let table_ty = self.tcx.typeck(table.hir_id.owner).expr_ty(table);
        utils::ir::buffer_element(self.tcx, table_ty)?;
        let rows = pprust::expr_to_string(rows);
        let dst = to.position(false);
        let src = from.position(false);
        Some(utils::expr!(
            "{{
                let (___i, ___dst, ___j, ___src, ___len) =
                    ({dst_index}, {dst}, {src_index}, {src}, ({count}) as usize);
                let ___rows = &mut ({rows})[..];
                if ___i == ___j {{
                    ___rows[___i].{field}.copy_within(___src..___src + ___len, ___dst);
                }} else {{
                    let [___to, ___from] = ___rows.get_disjoint_mut([___i, ___j]).unwrap();
                    ___to.{field}[___dst..___dst + ___len]
                        .copy_from_slice(&___from.{field}[___src..___src + ___len]);
                }}
            }}"
        ))
    }

    // An explicit (*s).field and an auto-dereferenced s.field denote the
    // same place for references and boxes. Other Deref impls can run code.
    fn copy_place(&self, base: &Expr) -> Option<(Res, Vec<Symbol>)> {
        let mut expr = self.ast_to_hir.get_expr(base.id, self.tcx)?;
        let typeck = self.tcx.typeck(expr.hir_id.owner);
        let mut fields = Vec::new();
        loop {
            match expr.kind {
                hir::ExprKind::Field(owner, name) => {
                    if typeck
                        .expr_adjustments(owner)
                        .iter()
                        .any(|adj| !matches!(adj.kind, ty::adjustment::Adjust::Deref(None)))
                    {
                        return None;
                    }
                    fields.push(name.name);
                    expr = owner;
                }
                hir::ExprKind::MethodCall(unwrap, view, fallback, _) => {
                    // Nullable slices generated by pointer can use an empty
                    // fallback. Other defaults need not be the same buffer.
                    match (unwrap.ident.as_str(), fallback) {
                        ("unwrap", []) => {}
                        ("unwrap_or", [empty])
                            if matches!(empty.kind, hir::ExprKind::AddrOf(_, _, array)
                                if matches!(array.kind, hir::ExprKind::Array([]))) => {}
                        _ => return None,
                    }
                    let hir::ExprKind::MethodCall(method, slot, [], _) = view.kind else {
                        return None;
                    };
                    let ty::Adt(adt, args) = typeck.expr_ty(slot).peel_refs().kind() else {
                        return None;
                    };
                    if !matches!(method.ident.as_str(), "as_deref" | "as_deref_mut")
                        || !utils::ir::is_option(adt.did(), self.tcx)
                        || !(args.type_at(0).is_box() || args.type_at(0).is_ref())
                    {
                        return None;
                    }
                    expr = slot;
                }
                hir::ExprKind::Unary(hir::UnOp::Deref, inner)
                    if typeck.expr_ty(inner).is_ref() || typeck.expr_ty(inner).is_box() =>
                {
                    expr = inner
                }
                hir::ExprKind::Path(hir::QPath::Resolved(_, path))
                    if matches!(
                        path.res,
                        Res::Local(_) | Res::Def(DefKind::Static { .. }, _)
                    ) =>
                {
                    return Some((path.res, fields));
                }
                _ => return None,
            }
        }
    }

    fn array_of_ptr_or_offset<'e>(
        &self,
        expr: &'e Expr,
        mutable: bool,
    ) -> Option<ArrayPtr<'e, 'tcx>> {
        let expr = if let ExprKind::MethodCall(call) = &unwrap_cast_and_paren(expr).kind
            && call.seg.ident.as_str() == "cast"
            && call.args.is_empty()
            && let Some(base) = self.ast_to_hir.get_expr(call.receiver.id, self.tcx)
            && self
                .tcx
                .typeck(base.hir_id.owner)
                .expr_ty(base)
                .is_raw_ptr()
        {
            &call.receiver
        } else {
            expr
        };
        if !mutable
            && let Some((slice, ty)) = self
                .borrowed_bytes(expr)
                .map(|view| (view.to_owned(), self.tcx.types.i8))
                .or_else(|| utils::ir::bytes::byte_literal(expr).map(|s| (s, self.tcx.types.u8)))
        {
            return Some(ArrayPtr {
                array: expr,
                ty,
                slice_expr: Some(slice),
                reborrow: false,
                offset: None,
            });
        }
        if let Some((array, ty)) = utils::ir::array_of_as_ptr(expr, &self.ast_to_hir, self.tcx) {
            if mutable && shared_address(expr) {
                return None;
            }
            let hir = self.ast_to_hir.get_expr(array.id, self.tcx)?;
            return Some(ArrayPtr {
                array,
                ty,
                slice_expr: None,
                reborrow: self
                    .tcx
                    .typeck(hir.hir_id.owner)
                    .expr_ty(hir)
                    .is_mutable_ptr(),
                offset: None,
            });
        }

        let ExprKind::MethodCall(call) = &unwrap_cast_and_paren(expr).kind else { return None };
        if let Some((slice, ty)) =
            utils::ir::bytes::slice_cursor_of_as_ptr(expr, mutable, &self.ast_to_hir, self.tcx)
        {
            return Some(ArrayPtr {
                array: &call.receiver,
                ty,
                slice_expr: Some(slice),
                reborrow: false,
                offset: None,
            });
        }
        if matches!(call.seg.ident.as_str(), "offset" | "add" | "wrapping_add")
            && call.args.len() == 1
            && let Some((array, ty)) =
                utils::ir::array_of_as_ptr(&call.receiver, &self.ast_to_hir, self.tcx)
        {
            // An intervening cast can change the unit of arithmetic. The
            // slice index is valid only in the original element units.
            let ptr = self.ast_to_hir.get_expr(call.receiver.id, self.tcx)?;
            let ty::RawPtr(element, _) = self.tcx.typeck(ptr.hir_id.owner).expr_ty(ptr).kind()
            else {
                return None;
            };
            if *element != ty || (mutable && shared_address(&call.receiver)) {
                return None;
            }
            Some(ArrayPtr {
                array,
                ty,
                slice_expr: None,
                reborrow: false,
                offset: Some(&call.args[0]),
            })
        } else {
            None
        }
    }
}

pub(super) fn shared_address(expr: &Expr) -> bool {
    matches!(&unwrap_cast_and_paren(expr).kind,ExprKind::MethodCall(c) if c.seg.ident.as_str()=="as_ptr")
}

fn addr_of_pointee(expr: &Expr) -> Option<&Expr> {
    if let ExprKind::AddrOf(BorrowKind::Raw | BorrowKind::Ref, _, pointee) =
        &unwrap_cast_and_paren(expr).kind
    {
        Some(pointee)
    } else {
        None
    }
}

struct ArrayPtr<'e, 'tcx> {
    array: &'e Expr,
    ty: ty::Ty<'tcx>,
    slice_expr: Option<String>,
    reborrow: bool,
    offset: Option<&'e Expr>,
}

struct CopyRange<'e> {
    base: &'e Expr,
    offset: Option<&'e Expr>,
    relative: bool,
}

impl<'e> CopyRange<'e> {
    fn slice(base: &'e Expr, mut offset: Option<&'e Expr>, relative: bool) -> Option<Self> {
        let mut base = utils::ast::unwrap_paren(base);
        loop {
            match &base.kind {
                ExprKind::AddrOf(BorrowKind::Ref, _, value) => {
                    base = utils::ast::unwrap_paren(value)
                }
                ExprKind::Index(array, index, _) => {
                    let ExprKind::Range(start, None, _) = &utils::ast::unwrap_paren(index).kind
                    else {
                        return None;
                    };
                    if start.is_some() && offset.is_some() {
                        return None;
                    }
                    offset = offset.or(start.as_deref());
                    base = utils::ast::unwrap_paren(array);
                }
                _ => break,
            }
        }
        Some(CopyRange {
            base,
            offset,
            relative,
        })
    }

    fn indexed_field(&self) -> Option<(&Expr, String, Symbol)> {
        let ExprKind::Field(row, field) = &self.base.kind else { return None };
        let ExprKind::Index(rows, index, _) = &utils::ast::unwrap_paren(row).kind else {
            return None;
        };
        let mut index = format!("({}) as usize", pprust::expr_to_string(index));
        // Pointer sometimes expresses rows[i] as (&rows[i..])[0].
        let range = CopyRange::slice(rows, None, false)?;
        if range.offset.is_some() {
            index = format!("{} + {index}", range.position(false));
        }
        Some((range.base, index, field.name))
    }

    fn position(&self, signed: bool) -> String {
        let ty = if signed { "isize" } else { "usize" };
        match self.offset {
            Some(index) => format!("({}) as {ty}", pprust::expr_to_string(index)),
            None => format!("0{ty}"),
        }
    }
}

impl ArrayPtr<'_, '_> {
    fn slice(&self, mutable: bool) -> String {
        if let Some(slice) = &self.slice_expr {
            return slice.clone();
        }
        let array = pprust::expr_to_string(self.array);
        let borrow = if mutable { "&mut" } else { "&" };
        if let Some(offset) = self.offset {
            let offset = pprust::expr_to_string(offset);
            format!("({borrow} ({array})[({offset}) as usize..])")
        } else if mutable && self.reborrow {
            format!("(&mut *({array}))")
        } else {
            format!("({borrow} ({array}))")
        }
    }

    fn byte_slice(&self, mutable: bool) -> String {
        let slice = self.slice(mutable);
        let cast = if mutable {
            "bytemuck::cast_slice_mut::<_, u8>"
        } else {
            "bytemuck::cast_slice::<_, u8>"
        };
        format!("{cast}({slice})")
    }

    // Recover the base place and element position from either form of
    // pointer arithmetic emitted by pointer. Only repeatable places can
    // identify a common allocation without evaluating a receiver twice.
    fn copy_range(&self) -> Option<CopyRange<'_>> {
        let mut base = utils::ast::unwrap_paren(self.array);
        let mut offset = self.offset;
        let mut relative = false;
        if self.slice_expr.is_some()
            && let ExprKind::MethodCall(step) = &base.kind
            && step.seg.ident.as_str() == "offset_by"
            && let [index] = &step.args[..]
        {
            let receiver = &utils::ast::unwrap_paren(&step.receiver).kind;
            let view = if let ExprKind::MethodCall(view) = receiver
                && view.seg.ident.as_str() == "as_deref_mut"
                && view.args.is_empty()
            {
                relative = true;
                view
            } else if let ExprKind::Call(ctor, args) = receiver
                && let ExprKind::Path(_, path) = &ctor.kind
                && path.segments.last()?.ident.as_str() == "new"
                && let [slice] = &args[..]
                && let ExprKind::MethodCall(view) = &utils::ast::unwrap_paren(slice).kind
                && view.seg.ident.as_str() == "as_slice"
                && view.args.is_empty()
            {
                view
            } else {
                return None;
            };
            base = utils::ast::unwrap_paren(&view.receiver);
            offset = Some(index);
        }
        CopyRange::slice(base, offset, relative)
    }

    fn same_array(&self, other: &Self) -> bool {
        pprust::expr_to_string(self.array) == pprust::expr_to_string(other.array)
    }

    fn is_plain(&self) -> bool {
        self.offset.is_none() && self.slice_expr.is_none()
    }
}

fn is_numeric_or_numeric_array(ty: ty::Ty<'_>) -> bool {
    if ty.is_numeric() {
        return true;
    }
    if let ty::TyKind::Array(elem, _) = ty.kind() {
        is_numeric_or_numeric_array(*elem)
    } else {
        false
    }
}

fn is_i8_or_u8<'tcx>(ty: ty::Ty<'tcx>, tcx: ty::TyCtxt<'tcx>) -> bool {
    ty == tcx.types.i8 || ty == tcx.types.u8
}

#[cfg(test)]
mod distance_tests {
    use super::super::tests::run_test;

    #[test]
    fn copied_terminator_uses_each_pointer_expression_once() {
        let result = run_test(
            r#"
extern "C" { fn stpcpy(dst:*mut i8,src:*const i8) -> *mut i8; }
fn at(n:usize)->usize { n }
fn text(x:i8)->[i8;3] { [x,0,1] }
unsafe fn append(dst:&mut [i8]) -> isize {
    stpcpy(dst[at(1)..].as_mut_ptr(), text(2).as_ptr()).offset_from(dst[at(3)..].as_ptr())
}
"#,
            &[
                "copy_from_slice",
                "..=___len",
                ".len() as isize - ___tail as isize",
            ],
            &[".offset_from(", "stpcpy(dst["],
        );
        for arg in ["at(1)", "text(2)", "at(3)"] {
            assert_eq!(result.code.matches(arg).count(), 1, "{}", result.code);
        }
    }

    #[test]
    fn copied_terminator_is_relative_to_the_original_or_shifted_cursor() {
        run_test(
            r#"
extern "C" { fn stpcpy(dst:*mut i8,src:*const i8) -> *mut i8; }
struct SliceCursorMut<'s,T>(&'s mut [T],usize);
impl<T> SliceCursorMut<'_,T> {
    fn as_deref_mut(&mut self)->SliceCursorMut<'_,T>{ SliceCursorMut(self.0,self.1) }
    fn offset_by(mut self,n:isize)->Self{ self.1=self.1.wrapping_add_signed(n);self }
    fn as_slice(&self)->&[T]{ &self.0[self.1..] }
    fn as_slice_mut(&mut self)->&mut[T]{ &mut self.0[self.1..] }
    fn as_ptr(&self)->*const T{ self.as_slice().as_ptr() }
    fn as_mut_ptr(&mut self)->*mut T{ self.as_slice_mut().as_mut_ptr() }
}
struct SliceCursor<'s,T>(&'s [T]);
impl<'s,T> SliceCursor<'s,T> {
    fn new(s:&'s[T])->Self{ Self(s) }
    fn offset_by(self,n:isize)->Self{ Self(&self.0[n as usize..]) }
    fn as_slice(&self)->&[T]{ self.0 }
    fn as_ptr(&self)->*const T{ self.0.as_ptr() }
}
unsafe fn append(mut dst:SliceCursorMut<'_,i8>, n:isize, s:&[i8]) {
    let _ = stpcpy(dst.as_deref_mut().offset_by(n).as_mut_ptr(), s.as_ptr()).offset_from(dst.as_ptr());
    let _ = stpcpy(dst.as_deref_mut().offset_by(n).as_mut_ptr(), s.as_ptr())
        .offset_from(SliceCursor::new(dst.as_slice()).offset_by(n).as_ptr());
}
"#,
            &["___tail", "copy_from_slice", ".offset_by(n)"],
            &[".offset_from("],
        );
    }

    #[test]
    fn mismatched_origins_truncated_slices_and_overlapping_sources_keep_the_call() {
        let result = run_test(
            r#"
extern "C" { fn stpcpy(dst:*mut i8,src:*const i8) -> *mut i8; }
unsafe fn append(dst:&mut [i8], other:&[i8]) {
    let _ = stpcpy(dst.as_mut_ptr(), other.as_ptr()).offset_from(other.as_ptr());
    let _ = stpcpy(dst[..4].as_mut_ptr(), other.as_ptr()).offset_from(dst.as_ptr());
    let _ = stpcpy(dst.as_mut_ptr(), dst[8..].as_ptr()).offset_from(dst.as_ptr());
    let _ = (stpcpy(dst.as_mut_ptr(),other.as_ptr()) as *mut i32).offset_from(dst.as_ptr() as *const i32);
}
"#,
            &["stpcpy(dst"],
            &["copy_from_slice"],
        );
        assert_eq!(
            result.code.matches(".offset_from(").count(),
            4,
            "{}",
            result.code
        );
    }
}
