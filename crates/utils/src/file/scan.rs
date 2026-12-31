use rustc_ast::{Expr, ExprKind, LitKind, Mutability, ptr::P};
use rustc_ast_pretty::pprust;
use rustc_hash::FxHashSet;
use rustc_hir::{
    self as hir,
    def::{DefKind, Res},
};
use rustc_middle::ty::{IntTy, Ty, TyCtxt, TyKind, UintTy};
use rustc_span::sym;
use xj_scanf_core::{DataModel, Format, IntKind, Slot, c_bytes};

use crate::{
    ast::unwrap_cast_and_paren,
    expr,
    ir::{buffer_element, path_uses},
};

#[derive(Debug)]
pub struct Scan {
    format: String,
    cast_format: bool,
    targets: Vec<Target>,
}

#[derive(Debug)]
enum Target {
    Scalar,
    Reference,
    First,
    Pointer,
    Bytes { signed: bool },
}

fn peel_casts<'a>(mut e: &'a hir::Expr<'a>) -> &'a hir::Expr<'a> {
    while let hir::ExprKind::Cast(inner, _) = e.kind {
        e = inner;
    }
    e
}

fn scalar_slot(ty: Ty<'_>) -> Option<Slot> {
    Some(match ty.kind() {
        TyKind::Int(IntTy::I8) | TyKind::Uint(UintTy::U8) => Slot::Int(IntKind::Char),
        TyKind::Int(IntTy::I16) | TyKind::Uint(UintTy::U16) => Slot::Int(IntKind::Short),
        TyKind::Int(IntTy::I32) | TyKind::Uint(UintTy::U32) => Slot::Int(IntKind::Int),
        TyKind::Int(IntTy::I64) | TyKind::Uint(UintTy::U64) => Slot::Int(IntKind::LongLong),
        TyKind::Int(IntTy::Isize) | TyKind::Uint(UintTy::Usize) => Slot::Int(IntKind::Size),
        TyKind::Float(rustc_middle::ty::FloatTy::F32) => Slot::Float,
        TyKind::Float(rustc_middle::ty::FloatTy::F64) => Slot::Double,
        _ => return None,
    })
}

// Byte strings passed to a signed slice parameter may already be converted.
pub fn literal_format<'tcx>(
    tcx: TyCtxt<'tcx>,
    mut arg: &'tcx hir::Expr<'tcx>,
) -> Option<&'tcx [u8]> {
    if let hir::ExprKind::Call(func, [bytes]) = arg.kind {
        let hir::ExprKind::Path(hir::QPath::Resolved(_, path)) = func.kind else { return None };
        let Res::Def(DefKind::Fn, def) = path.res else { return None };
        if tcx.crate_name(def.krate).as_str() != "bytemuck"
            || tcx.item_name(def).as_str() != "cast_slice"
        {
            return None;
        }
        arg = bytes;
    }
    let hir::ExprKind::Lit(lit) = arg.kind else { return None };
    let LitKind::ByteStr(bytes, _) = &lit.node else { return None };
    Some(bytes)
}

// A private helper may forward a format parameter. Use one literal for
// target inference only if all callers agree on the conversion requirements.
pub(super) fn caller_format<'tcx, T: PartialEq>(
    tcx: TyCtxt<'tcx>,
    id: hir::HirId,
    forwarded_once: impl Fn(hir::HirId, hir::HirId) -> bool,
    requirements: impl Fn(&[u8]) -> Option<T>,
) -> Option<&'tcx [u8]> {
    let mut sample = None;
    let mut pending = vec![id];
    let mut seen = FxHashSet::default();
    while let Some(id) = pending.pop() {
        let owner = id.owner.def_id;
        if !seen.insert(id)
            || tcx.def_kind(owner) != DefKind::Fn
            || tcx.visibility(owner).is_public()
        {
            return None;
        }
        let params = tcx.hir_body_owned_by(owner).params;
        let index = params.iter().position(|p| p.pat.hir_id == id)?;
        for use_id in path_uses(tcx, Res::Def(DefKind::Fn, owner.to_def_id())) {
            let call = crate::hir::parent_expr(tcx, use_id)?;
            let hir::ExprKind::Call(callee, args) = call.kind else { return None };
            if callee.hir_id != use_id {
                return None;
            }
            // Before pointer rewriting the caller still passes a raw C string.
            let mut arg = args.get(index)?;
            while let hir::ExprKind::Cast(inner, _) = arg.kind {
                if !tcx.typeck(arg.hir_id.owner).expr_ty(arg).is_raw_ptr() {
                    return None;
                }
                arg = inner;
            }
            if let hir::ExprKind::MethodCall(m, receiver, [], _) = arg.kind
                && m.ident.name == sym::as_ptr
            {
                arg = receiver;
            }
            if let Some(binding) = crate::hir::local_id(arg)
                && forwarded_once(binding, arg.hir_id)
            {
                pending.push(binding);
                continue;
            }
            let bytes = literal_format(tcx, arg)?;
            let current = requirements(bytes)?;
            if let Some((_, previous)) = &sample
                && previous != &current
            {
                return None;
            }
            sample = Some((bytes, current));
        }
    }
    Some(c_bytes(sample?.0))
}

fn forwarded_format<'tcx>(
    tcx: TyCtxt<'tcx>,
    receiver: &hir::Expr<'_>,
) -> Option<(&'tcx [u8], String, bool)> {
    let hir::ExprKind::Path(hir::QPath::Resolved(_, path)) = receiver.kind else { return None };
    let Res::Local(id) = path.res else { return None };
    let owner = id.owner.def_id;
    let hir::Node::Param(param) = tcx.parent_hir_node(id) else { return None };
    let hir::PatKind::Binding(mode, _, ident, None) = param.pat.kind else {
        return None;
    };
    // C2Rust marks even read-only parameters mut. A single use here rules
    // out assigning a different format or taking the binding's address.
    if mode != hir::BindingMode::NONE
        && (mode != hir::BindingMode::MUT
            || path_uses(tcx, path.res) != [receiver.hir_id]
            || tcx
                .typeck(owner)
                .closure_min_captures
                .items()
                .any(|(_, vars)| vars.contains_key(&id)))
    {
        return None;
    }
    let ty = tcx.typeck(owner).node_type(id);
    let TyKind::Slice(elem) = ty.peel_refs().kind() else { return None };
    let signed = *elem == tcx.types.i8;
    if !signed && *elem != tcx.types.u8 {
        return None;
    }
    let sample = caller_format(
        tcx,
        id,
        |_, _| false,
        |bytes| {
            Format::requirements(bytes)
                .collect::<Result<Vec<_>, _>>()
                .ok()
        },
    )?;
    let code = if signed {
        format!("bytemuck::cast_slice::<i8, u8>({ident})")
    } else {
        ident.to_string()
    };
    Some((sample, code, signed))
}

impl Scan {
    pub fn new<'tcx>(tcx: TyCtxt<'tcx>, name: &str, args: &[hir::Expr<'tcx>]) -> Option<Self> {
        let (fmt, args) = match (name, args) {
            ("scanf", [fmt, args @ ..]) | ("fscanf" | "sscanf", [_, fmt, args @ ..]) => (fmt, args),
            _ => return None,
        };
        let mut literal = peel_casts(fmt);
        if let hir::ExprKind::MethodCall(method, receiver, [], _) = literal.kind
            && method.ident.name == sym::as_ptr
        {
            literal = receiver;
        }
        let (bytes, format, cast_format) = if let hir::ExprKind::Lit(lit) = literal.kind
            && let LitKind::ByteStr(bytes, _) = &lit.node
        {
            let bytes = c_bytes(bytes);
            (bytes, format!("b\"{}\"", bytes.escape_ascii()), false)
        } else if name == "sscanf" {
            forwarded_format(tcx, literal)?
        } else {
            return None;
        };
        let mut requirements = Format::requirements(bytes);
        let typeck = tcx.typeck(fmt.hir_id.owner);
        let mut targets = Vec::with_capacity(args.len());
        let mut borrowed = FxHashSet::default();
        for arg in args {
            let requirement = requirements.next()?.ok()?;
            let ty = typeck.expr_ty(arg);
            let (TyKind::RawPtr(pointee, Mutability::Mut)
            | TyKind::Ref(_, pointee, Mutability::Mut)) = ty.kind()
            else {
                return None;
            };
            let inner = peel_casts(arg);
            let (target, place) = if requirement.accepts(Slot::Bytes, &DataModel::HOST)
                && let hir::ExprKind::MethodCall(method, receiver, [], _) = inner.kind
                && method.ident.name.as_str() == "as_mut_ptr"
                && let Some(elem) = buffer_element(tcx, typeck.expr_ty(receiver))
                && (elem == tcx.types.i8 || elem == tcx.types.u8)
            {
                (
                    Target::Bytes {
                        signed: elem == tcx.types.i8,
                    },
                    receiver,
                )
            } else {
                if !requirement.accepts(scalar_slot(*pointee)?, &DataModel::HOST) {
                    return None;
                }
                if let hir::ExprKind::AddrOf(_, Mutability::Mut, place) = inner.kind
                    && typeck.expr_ty(place) == *pointee
                {
                    (Target::Scalar, place)
                } else if let TyKind::Ref(_, inner_ty, Mutability::Mut) =
                    typeck.expr_ty(inner).kind()
                    && inner_ty == pointee
                {
                    (Target::Reference, inner)
                } else if let hir::ExprKind::MethodCall(method, receiver, [], _) = inner.kind
                    && method.ident.name.as_str() == "as_mut_ptr"
                    && buffer_element(tcx, typeck.expr_ty(receiver)) == Some(*pointee)
                {
                    (Target::First, receiver)
                } else {
                    (Target::Pointer, arg)
                }
            };
            // The target slice borrows every destination at once. A C call
            // can instead write the same object through successive arguments.
            if args.len() > 1 {
                let mut root = place;
                if matches!(target, Target::First) {
                    while let hir::ExprKind::Index(base, ..) | hir::ExprKind::AddrOf(_, _, base) =
                        root.kind
                    {
                        root = base;
                    }
                }
                let hir::ExprKind::Path(hir::QPath::Resolved(_, path)) = root.kind else {
                    return None;
                };
                let Res::Local(id) = path.res else { return None };
                if matches!(target, Target::Pointer) || !borrowed.insert(id) {
                    return None;
                }
            }
            targets.push(target);
        }
        if requirements.next().is_some() {
            return None;
        }
        Some(Self {
            format,
            cast_format,
            targets,
        })
    }

    pub fn call(&self, name: &str, input: String, args: &[P<Expr>]) -> (Expr, bool) {
        let mut targets = Vec::new();
        let mut bytemuck = self.cast_format;
        for (target, arg) in self.targets.iter().zip(args) {
            let target = match target {
                Target::Scalar => {
                    let ExprKind::AddrOf(_, _, place) = &unwrap_cast_and_paren(arg).kind else {
                        unreachable!()
                    };
                    format!("&mut ({})", pprust::expr_to_string(place))
                }
                Target::Reference => pprust::expr_to_string(unwrap_cast_and_paren(arg)),
                Target::First => {
                    let ExprKind::MethodCall(call) = &unwrap_cast_and_paren(arg).kind else {
                        unreachable!()
                    };
                    format!("&mut ({})[0]", pprust::expr_to_string(&call.receiver))
                }
                Target::Pointer => format!("&mut *({})", pprust::expr_to_string(arg)),
                Target::Bytes { signed } => {
                    let ExprKind::MethodCall(call) = &unwrap_cast_and_paren(arg).kind else {
                        unreachable!()
                    };
                    let buf = pprust::expr_to_string(&call.receiver);
                    if *signed {
                        bytemuck = true;
                        format!("&mut bytemuck::cast_slice_mut::<i8, u8>(&mut ({buf})[..])")
                    } else {
                        format!("&mut &mut ({buf})[..]")
                    }
                }
            };
            targets.push(target);
        }
        let function = if name == "sscanf" {
            "sscanf"
        } else {
            "brscanf"
        };
        let fmt = &self.format;
        let targets = targets.join(", ");
        (
            expr!("::xj_scanf::{function}({input}, {fmt}, &mut [{targets}])"),
            bytemuck,
        )
    }
}
