//! Some parsers publish an end pointer and still inspect it locally. Keep
//! that interface, but read bytes and suffixes through the input slice once
//! the origin of the end pointer is known.
use rustc_hir::{
    self as hir, Expr, ExprKind as E, HirId,
    def::{DefKind, Res},
    def_id::LocalDefId,
};
use rustc_middle::ty::{self, TyCtxt};
use utils::{
    expr,
    hir::{
        called_function, eval_to_int, foreign_c_symbol, local_id, optional_reborrow, parent_expr,
    },
    ir::{callbacks, path_uses},
};

use super::super::{ASSUMED_RAW_SLICE_LEN, TransformVisitor};

fn output_value(tcx: TyCtxt<'_>, mut id: HirId) -> Option<&Expr<'_>> {
    for name in ["as_deref_mut", "unwrap"] {
        let call = parent_expr(tcx, id)?;
        let E::MethodCall(method, _, [], _) = call.kind else { return None };
        if method.ident.as_str() != name {
            return None;
        }
        id = call.hir_id;
    }
    let place = parent_expr(tcx, id)?;
    let E::Unary(hir::UnOp::Deref, _) = place.kind else { return None };
    let E::Assign(lhs, value, _) = parent_expr(tcx, place.hir_id)?.kind else { return None };
    (lhs.hir_id == place.hir_id).then_some(value)
}

fn stable_input(tcx: TyCtxt<'_>, input: HirId) -> Option<()> {
    let ty = tcx.typeck(input.owner).node_type(input);
    if !matches!(ty.kind(), ty::Ref(_, inner, hir::Mutability::Not)
        if matches!(inner.kind(), ty::Slice(elem) if *elem == tcx.types.i8))
    {
        return None;
    }
    for id in path_uses(tcx, Res::Local(input)) {
        let usage = tcx.hir_expect_expr(id);
        if id.owner != input.owner
            || matches!(
                tcx.typeck(id.owner).expr_ty_adjusted(usage).kind(),
                ty::Ref(_, _, hir::Mutability::Mut)
            )
            || matches!(parent_expr(tcx,id).map(|expr| expr.kind),
            Some(E::Assign(lhs, _, _) | E::AddrOf(_, hir::Mutability::Mut, lhs)) if lhs.hir_id == id)
        {
            return None;
        }
    }
    Some(())
}

fn pointer_source<'a>(e: &'a Expr<'a>) -> Option<&'a Expr<'a>> {
    let E::MethodCall(method, bytes, [], _) = e.kind else { return None };
    let ptr = if method.ident.as_str() == "cast_mut" {
        bytes
    } else {
        e
    };
    let E::MethodCall(method, bytes, [], _) = ptr.kind else { return None };
    (method.ident.as_str() == "as_ptr").then_some(bytes)
}

fn input_pointer(e: &Expr<'_>) -> Option<HirId> {
    local_id(pointer_source(e)?)
}

fn native_input(tcx: TyCtxt<'_>, call: &Expr<'_>) -> Option<HirId> {
    let E::Call(_, [input, _, ..]) = call.kind else { return None };
    let symbol = foreign_c_symbol(tcx, called_function(call)?)?;
    (super::conversion(symbol.as_str()).is_some() || symbol.as_str() == "strtod_l")
        .then_some(input_pointer(input)?)
}

fn some<'a>(tcx: TyCtxt<'_>, e: &'a Expr<'a>) -> Option<&'a Expr<'a>> {
    let E::Call(ctor, [arg]) = e.kind else { return None };
    let E::Path(hir::QPath::Resolved(_, path)) = ctor.kind else { return None };
    let Res::Def(DefKind::Ctor(..), id) = path.res else { return None };
    tcx.is_lang_item(tcx.parent(id), hir::LangItem::OptionSome)
        .then_some(arg)
}

fn writer(tcx: TyCtxt<'_>, id: HirId) -> Option<&Expr<'_>> {
    let addr = parent_expr(tcx, id)?;
    let E::AddrOf(_, hir::Mutability::Mut, _) = addr.kind else { return None };
    let outer = parent_expr(tcx, addr.hir_id)?;
    let arg = if some(tcx, outer).is_some() {
        outer
    } else {
        addr
    };
    let call = parent_expr(tcx, arg.hir_id)?;
    let E::Call(_, [_, slot, ..]) = call.kind else { return None };
    (arg.hir_id == slot.hir_id).then_some(call)
}

// The first use must write the position in the declaring block.
fn local_writer(tcx: TyCtxt<'_>, binding: HirId, first: HirId) -> Option<&Expr<'_>> {
    let hir::Node::LetStmt(stmt) = tcx.parent_hir_node(binding) else { return None };
    if stmt
        .init
        .is_some_and(|init| !utils::hir::is_null_pointer(tcx, init))
    {
        return None;
    }
    let call = writer(tcx, first)?;
    let enclosing = |id| {
        tcx.hir_parent_iter(id)
            .find_map(|(id, n)| matches!(n, hir::Node::Block(_)).then_some(id))
    };
    if enclosing(call.hir_id)? != enclosing(stmt.hir_id)? {
        return None;
    }
    match tcx.parent_hir_node(call.hir_id) {
        hir::Node::LetStmt(_) | hir::Node::Stmt(_) => Some(call),
        hir::Node::Expr(e)
            if matches!(e.kind, E::Assign(..))
                && matches!(tcx.parent_hir_node(e.hir_id), hir::Node::Stmt(_)) =>
        {
            Some(call)
        }
        _ => None,
    }
}

// A parser can choose between results from two numeric conversions (e.g.
// a locale fallback). Every candidate must use the same input. Follow at
// most one level of selection and one forwarding helper.
fn parsed_local(tcx: TyCtxt<'_>, input: HirId, end: HirId, alternate: bool) -> Option<()> {
    let uses = path_uses(tcx, Res::Local(end));
    let (&first, rest) = uses.split_first()?;
    let call = local_writer(tcx, end, first)?;
    if native_input(tcx, call) != Some(input)
        && (!alternate || forwarded_input(tcx, call)? != input)
    {
        return None;
    }
    for &id in rest {
        match parent_expr(tcx, id)?.kind {
            E::AddrOf(..) | E::AssignOp(..) => return None,
            E::Assign(lhs, rhs, _) if lhs.hir_id == id => {
                if alternate {
                    return None;
                }
                parsed_local(tcx, input, local_id(rhs)?, true)?;
            }
            _ => {}
        }
    }
    Some(())
}

fn forwarded_input(tcx: TyCtxt<'_>, call: &Expr<'_>) -> Option<HirId> {
    let E::Call(_, [arg, _, ..]) = call.kind else { return None };
    parser(tcx, called_function(call)?.as_local()?, false)?;
    local_id(arg)
}

// A local parser may advance the end past a suffix before publishing it.
// Its caller can still index the input if every store borrows that slice.
fn parser(tcx: TyCtxt<'_>, def: LocalDefId, inspect_locals: bool) -> Option<()> {
    let [first, second, ..] = tcx.hir_maybe_body_owned_by(def)?.params else { return None };
    let input = first.pat.hir_id;
    let output = second.pat.hir_id;
    stable_input(tcx, input)?;
    let mut written = false;
    for id in path_uses(tcx, Res::Local(output)) {
        let parent = parent_expr(tcx, id)?;
        if matches!(parent.kind, E::MethodCall(m, _, [], _) if matches!(m.ident.as_str(),"is_none"|"is_some"))
        {
            continue;
        }
        if let Some(value) = output_value(tcx, id) {
            let base = pointer_source(value).and_then(|bytes| match bytes.kind {
                E::Index(base, _, _) => local_id(base),
                _ => local_id(bytes),
            });
            if base != Some(input) {
                if !inspect_locals {
                    return None;
                }
                parsed_local(tcx, input, local_id(value)?, false)?;
            }
        } else {
            let arg = parent_expr(tcx, parent.hir_id)?;
            let call = parent_expr(tcx, arg.hir_id)?;
            let E::Call(_, [_, slot, ..]) = call.kind else { return None };
            if slot.hir_id != arg.hir_id
                || optional_reborrow(tcx, arg)?.hir_id != id
                || native_input(tcx, call)? != input
            {
                return None;
            }
        }
        written = true;
    }
    written.then_some(())
}

// Keep the expect/unwrap guard and the indirect call. Check its actual
// targets instead of guessing the callback's behavior from its signature.
fn callback_input(tcx: TyCtxt<'_>, call: &Expr<'_>) -> Option<HirId> {
    let E::Call(f, [arg, _]) = call.kind else { return None };
    let E::MethodCall(method, receiver, _, _) = f.kind else { return None };
    if !matches!(method.ident.as_str(), "unwrap" | "expect") {
        return None;
    }
    let binding = local_id(receiver)?;
    let owner = binding.owner.def_id;
    if tcx.def_kind(owner) != DefKind::Fn {
        return None;
    }
    let index = tcx
        .hir_body_owned_by(owner)
        .params
        .iter()
        .position(|p| p.pat.hir_id == binding)?;
    let signature = tcx.fn_sig(owner).instantiate_identity().skip_binder();
    let callback = callbacks::option_arg(tcx, signature.inputs()[index])?;
    if !callback.is_fn_ptr()
        || !callbacks::input_groups(tcx)
            .get(&tcx.anonymize_bound_vars(callback.fn_sig(tcx)))
            .copied()?
    {
        return None;
    }
    let paths = path_uses(tcx, Res::Def(DefKind::Fn, owner.to_def_id()));
    if paths.is_empty() {
        return None;
    }
    for path in paths {
        let E::Call(callee, args) = parent_expr(tcx, path)?.kind else { return None };
        if callee.hir_id != path {
            return None;
        }
        let target = some(tcx, args.get(index)?)?;
        let target = match target.kind {
            E::Cast(t, _) => t,
            _ => target,
        };
        let E::Path(hir::QPath::Resolved(_, path)) = target.kind else { return None };
        let Res::Def(DefKind::Fn, def) = path.res else { return None };
        parser(tcx, def.as_local()?, true)?;
    }
    local_id(arg)
}

impl TransformVisitor<'_> {
    pub(super) fn collect_position_reads(
        &mut self,
        stmt: &hir::LetStmt<'_>,
        uses: &[HirId],
    ) -> Option<()> {
        let tcx = self.tcx;
        let (&first, rest) = uses.split_first()?;
        let binding = stmt.pat.hir_id;
        let call = local_writer(tcx, binding, first)?;
        let input = native_input(tcx, call)
            .or_else(|| forwarded_input(tcx, call))
            .or_else(|| callback_input(tcx, call))?;
        stable_input(tcx, input)?;
        let base = tcx.hir_name(input);
        let end = tcx.hir_name(binding);
        let offset = format!("{end}.addr().wrapping_sub({base}.as_ptr().addr())");
        for &id in rest {
            if id.owner != binding.owner
                || tcx
                    .hir_parent_iter(id)
                    .any(|(_, n)| matches!(n,hir::Node::Expr(e) if matches!(e.kind,E::Loop(..))))
            {
                break;
            }
            let parent = parent_expr(tcx, id)?;
            match parent.kind {
                E::Unary(hir::UnOp::Deref, _)
                    if matches!(
                        parent_expr(tcx, parent.hir_id)?.kind,
                        E::Cast(..) | E::Binary(..)
                    ) =>
                {
                    self.replacements.insert(
                        parent.hir_id,
                        expr!("{base}.get({offset}).copied().unwrap_or(0)"),
                    );
                }
                E::MethodCall(m, recv, [arg], _)
                    if recv.hir_id == id
                        && m.ident.as_str() == "offset_from"
                        && input_pointer(arg) == Some(input) =>
                {
                    self.replacements
                        .insert(parent.hir_id, expr!("({offset} as isize)"));
                }
                E::MethodCall(..) => {
                    let skip = super::step(parent, binding, tcx)?;
                    let suffix = parent_expr(tcx, parent.hir_id)?;
                    let E::Call(_, [ptr, len]) = suffix.kind else { return None };
                    if ptr.hir_id != parent.hir_id
                        || eval_to_int(len, tcx)? != ASSUMED_RAW_SLICE_LEN
                        || !tcx.is_diagnostic_item(
                            rustc_span::sym::slice_from_raw_parts,
                            called_function(suffix)?,
                        )
                    {
                        break;
                    }
                    // A signed offset back into the prefix is represented
                    // modulo usize by step(). Check the resulting position.
                    self.replacements.insert(
                        suffix.hir_id,
                        expr!("{base}.get({offset}.wrapping_add({skip})..).unwrap_or_default()"),
                    );
                }
                E::Binary(..) => {}
                // Further assignments or address escapes end this borrow.
                _ => break,
            }
        }
        Some(())
    }
}

#[cfg(test)]
mod tests {
    use crate::libc_replacer::tests::run_test;

    const PARSERS: &str = r#"
extern "C" {
    fn strtod(input: *const i8, end: *mut *mut i8) -> f64;
    fn __errno_location() -> *mut i32;
}
unsafe fn second(bytes: &[i8], mut slot: Option<&mut *mut i8>) -> f64 {
    strtod(bytes.as_ptr(), slot.as_deref_mut().map_or(std::ptr::null_mut(), |p| p))
}
unsafe extern "C" fn parse(bytes: &[i8], mut output: Option<&mut *mut i8>) -> f64 {
    let mut end = std::ptr::null_mut();
    let mut number = strtod(bytes.as_ptr(), &raw mut end);
    if *end != 0 {
        let saved = *__errno_location();
        let mut next = std::ptr::null_mut();
        let value = second(bytes, Some(&mut next));
        if end < next { number = value; end = next; }
        else { *__errno_location() = saved; }
    }
    if !output.is_none() { *output.as_deref_mut().unwrap() = end; }
    number
}
type Convert = unsafe extern "C" fn(&[i8], Option<&mut *mut i8>) -> f64;
unsafe fn validate(mut text: &[i8], mut out: Option<&mut *const i8>, f: Option<Convert>) -> bool {
    *__errno_location() = 0;
    let mut last = std::ptr::null_mut();
    let value = f.expect("parser")(text, Some(&mut last));
    if last == text.as_ptr().cast_mut() || out.is_none() && *last != 0 {
        return false;
    }
    if out.is_some() { *out.as_deref_mut().unwrap() = last; }
    value == 0.0 || *__errno_location() != 34
}
unsafe fn run(text: &[i8]) -> bool {
    validate(text, None, Some(parse as Convert))
}
"#;

    #[test]
    fn checked_positions_keep_the_parser_choice_nullable_output_and_errno() {
        let result = run_test(
            PARSERS,
            &[
                "bytes.get(end.addr()",
                "text.get(last.addr()",
                "f.expect(\"parser\")",
                "if end < next",
                "if out.is_some()",
                "Errno::set_raw(saved)",
                "Errno::last_raw()",
                "Option<&mut *const i8>",
            ],
            &["*end !=", "*last !=", "from_raw_parts"],
        );
        assert!(result.nix);
    }

    #[test]
    fn checked_positions_require_stable_endpoints_and_all_known_callbacks() {
        for other in [
            PARSERS.replace("unsafe fn validate(", "pub unsafe fn validate("),
            PARSERS.replace("if last ==", "text = &[1, 2, 0]; if last =="),
            PARSERS.replace(
                "if last ==",
                "last = [4i8,0].as_ptr().cast_mut(); if last ==",
            ),
            PARSERS.replace("end = next;", "end = [4i8,0].as_ptr().cast_mut();"),
            PARSERS.replace("second(bytes,", "second(&[12, 0],"),
            PARSERS.replace("if last ==", "let _alias = &raw mut last; if last =="),
            format!(
                "{PARSERS} unsafe fn other(s:&[i8], f:Option<Convert>) -> bool {{ validate(s,None,f) }}"
            ),
        ] {
            run_test(&other, &["*last !="], &["text.get(last.addr()"]);
        }
    }
}
