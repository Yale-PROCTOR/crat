use rustc_ast::{Expr, ExprKind, LitKind, Mutability, ptr::P};
use rustc_ast_pretty::pprust;
use rustc_hash::FxHashSet;
use rustc_hir::{self as hir, def::Res};
use rustc_middle::ty::{IntTy, Ty, TyCtxt, TyKind, UintTy};
use rustc_span::sym;
use utils::{ast::unwrap_cast_and_paren, expr};
use xj_scanf_core::{DataModel, Format, IntKind, Slot, c_bytes};

use super::visitor::TransformVisitor;

#[derive(Debug)]
pub(super) struct Scan {
    format: String,
    targets: Vec<Target>,
}

#[derive(Debug)]
enum Target {
    Scalar,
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

impl Scan {
    pub(super) fn new<'tcx>(
        tcx: TyCtxt<'tcx>,
        name: &str,
        args: &[hir::Expr<'tcx>],
    ) -> Option<Self> {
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
        let hir::ExprKind::Lit(lit) = literal.kind else { return None };
        let LitKind::ByteStr(bytes, _) = &lit.node else { return None };
        let bytes = c_bytes(bytes);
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
                && let TyKind::Array(elem, _) | TyKind::Slice(elem) =
                    typeck.expr_ty(receiver).peel_refs().kind()
                && (*elem == tcx.types.i8 || *elem == tcx.types.u8)
            {
                (
                    Target::Bytes {
                        signed: *elem == tcx.types.i8,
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
                } else {
                    (Target::Pointer, arg)
                }
            };
            // The target slice borrows every destination at once. A C call
            // can instead write the same object through successive arguments.
            if args.len() > 1 {
                let hir::ExprKind::Path(hir::QPath::Resolved(_, path)) = place.kind else {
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
            format: format!("b\"{}\"", bytes.escape_ascii()),
            targets,
        })
    }
}

impl TransformVisitor<'_, '_, '_> {
    pub(super) fn transform_scan(
        &self,
        scan: &Scan,
        name: &str,
        input: String,
        args: &[P<Expr>],
    ) -> Expr {
        let mut targets = Vec::new();
        for (target, arg) in scan.targets.iter().zip(args) {
            let target = match target {
                Target::Scalar => {
                    let ExprKind::AddrOf(_, _, place) = &unwrap_cast_and_paren(arg).kind else {
                        unreachable!()
                    };
                    format!("&mut ({})", pprust::expr_to_string(place))
                }
                Target::Pointer => format!("&mut *({})", pprust::expr_to_string(arg)),
                Target::Bytes { signed } => {
                    let ExprKind::MethodCall(call) = &unwrap_cast_and_paren(arg).kind else {
                        unreachable!()
                    };
                    let buf = pprust::expr_to_string(&call.receiver);
                    if *signed {
                        self.dependencies.bytemuck.set(true);
                        format!("&mut bytemuck::cast_slice_mut::<i8, u8>(&mut ({buf})[..])")
                    } else {
                        format!("&mut &mut ({buf})[..]")
                    }
                }
            };
            targets.push(target);
        }
        self.dependencies.xj_scanf.set(true);
        let function = if name == "sscanf" {
            "sscanf"
        } else {
            "brscanf"
        };
        let fmt = &scan.format;
        let targets = targets.join(", ");
        expr!("::xj_scanf::{function}({input}, {fmt}, &mut [{targets}])")
    }
}
