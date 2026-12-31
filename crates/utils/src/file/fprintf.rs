use rustc_hash::FxHashMap;
use rustc_hir::{self as hir, HirId};
use rustc_middle::ty::{IntTy, Ty, TyCtxt, TyKind, UintTy};
use rustc_span::{def_id::LocalDefId, sym};

use crate::hir::{Uses, parent_expr};

/// Carry the promoted C argument type through a dynamic format call.
/// The formatter applies the conversion and width from the actual format.
pub fn integer_argument(ty: Ty<'_>, code: &str) -> Option<String> {
    Some(match ty.kind() {
        TyKind::Int(IntTy::I64 | IntTy::Isize) => format!("Long(({code}) as i64)"),
        TyKind::Int(_) => format!("Int(({code}) as i32)"),
        TyKind::Uint(UintTy::U64 | UintTy::Usize) => format!("ULong(({code}) as u64)"),
        TyKind::Uint(_) => format!("UInt(({code}) as u32)"),
        _ => return None,
    })
}

#[derive(Clone, Copy)]
pub enum ForwardedFormat<'tcx> {
    SameSpecs(&'tcx [u8]),
    Integers,
}

fn integer_format(bytes: &[u8]) -> Option<()> {
    let text = std::ffi::CStr::from_bytes_until_nul(bytes).ok()?.to_bytes();
    try_parse_specs(text)?
        .iter()
        .all(|spec| {
            !spec.flags.contains(&FlagChar::Apostrophe)
                && spec.length != Some(LengthMod::LongDouble)
                && match spec.conversion {
                    Conversion::Percent
                    | Conversion::Int
                    | Conversion::Unsigned
                    | Conversion::Octal
                    | Conversion::Hexadecimal
                    | Conversion::HexadecimalUpper => true,
                    Conversion::Char => spec.length.is_none(),
                    _ => false,
                }
        })
        .then_some(())
}

// A private, fixed-arity helper can forward a format parameter to printf calls.
// Use a caller's literal only for inference. The formatter reads the actual
// parameter, since other callers may supply different literal text.
pub fn forwarded_formats<'tcx>(
    tcx: TyCtxt<'tcx>,
    uses: &Uses<'tcx>,
    exposed: impl Fn(LocalDefId) -> bool,
) -> FxHashMap<HirId, ForwardedFormat<'tcx>> {
    let private = |owner| {
        tcx.def_kind(owner) == hir::def::DefKind::Fn
            && !tcx.fn_sig(owner).skip_binder().c_variadic()
            && !tcx.codegen_fn_attrs(owner).contains_extern_indicator()
            && !exposed(owner)
    };
    // Intermediate helpers may forward a parameter untouched. Count uses
    // in nested bodies too, since C2Rust marks even read-only bindings mut.
    let forwarded_once = |id: HirId, read| {
        private(id.owner.def_id) && uses.locals.get(&id).is_some_and(|reads| reads == &[read])
    };
    uses.locals
        .iter()
        .filter_map(|(&id, reads)| {
            let hir::Node::Param(_) = tcx.parent_hir_node(id) else { return None };
            // Reject reassignment, borrowing the binding, and other escapes.
            let mut forwarded = false;
            for &read in reads {
                let mut arg = read;
                let mut call = parent_expr(tcx, read)?;
                if matches!(call.kind, hir::ExprKind::MethodCall(m, _, [], _) if m.ident.name == sym::as_ptr) {
                    arg = call.hir_id;
                    call = parent_expr(tcx, arg)?;
                }
                let hir::ExprKind::Call(f, args) = call.kind else { return None };
                let (index, output) = match crate::hir::foreign_name(tcx, call)?.as_str() {
                    "strlen" if args.len() == 1 && args[0].hir_id == arg => continue,
                    "printf" => (0, tcx.types.i32),
                    "fprintf" | "sprintf" => (1, tcx.types.i32),
                    "snprintf" => (2, tcx.types.i32),
                    "error" => (2, tcx.types.unit),
                    _ => return None,
                };
                forwarded = true;
                if args.get(index)?.hir_id != arg {
                    return None;
                }
                let TyKind::FnDef(def, _) = tcx.typeck(f.hir_id.owner).expr_ty(f).kind() else {
                    return None;
                };
                let sig = tcx.fn_sig(def).instantiate_identity().skip_binder();
                if tcx.codegen_fn_attrs(def).link_name.is_some()
                    || !sig.c_variadic
                    || sig.inputs().len() != index + 1
                    || sig.output() != output
                {
                    return None;
                }
            }
            if !forwarded || !private(id.owner.def_id) {
                return None;
            }
            let format = super::scan::caller_format(tcx, id, forwarded_once, |bytes| {
                try_parse_specs(std::ffi::CStr::from_bytes_until_nul(bytes).ok()?.to_bytes())
            }).map(ForwardedFormat::SameSpecs).or_else(|| {
                // Branches can consume different numbers of arguments. Never
                // use one caller's format as a sample for the other branches.
                super::scan::caller_format(tcx, id, forwarded_once, integer_format)
                    .map(|_| ForwardedFormat::Integers)
            })?;
            Some((id, format))
        })
        .collect()
}

pub fn parse_specs(format: &[u8]) -> Vec<ConversionSpec> {
    try_parse_specs(format).unwrap_or_else(|| panic!("{}", String::from_utf8_lossy(format)))
}

pub fn try_parse_specs(mut remaining: &[u8]) -> Option<Vec<ConversionSpec>> {
    let mut specs = vec![];
    loop {
        let res = try_parse_format(remaining)?;
        if let Some(rem) = res.remaining {
            remaining = rem;
            specs.push(res.conversion_spec?);
        } else {
            break Some(specs);
        }
    }
}

pub struct ParseResult<'a> {
    pub prefix: &'a [u8],
    pub conversion_spec: Option<ConversionSpec>,
    pub remaining: Option<&'a [u8]>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum State {
    Percent,
    Flag,
    Width,
    Period,
    Precision,
    Length,
    H,
    L,
    Conversion,
}

pub fn parse_format(s: &[u8]) -> ParseResult<'_> {
    try_parse_format(s).unwrap_or_else(|| panic!("{}", String::from_utf8_lossy(s)))
}

fn try_parse_format(s: &[u8]) -> Option<ParseResult<'_>> {
    let mut start_idx = None;
    let mut state = State::Percent;
    let mut flags = vec![];
    let mut width = None;
    let mut precision = None;
    let mut length = None;
    let mut conversion = None;
    for (i, c) in s.iter().enumerate() {
        if state == State::Percent {
            if *c == b'%' {
                start_idx = Some(i);
                state = State::Flag;
            }
        } else if (b'1'..=b'9').contains(c) || (*c == b'0' && state != State::Flag) {
            match state {
                State::Flag => {
                    width = Some(Width::Decimal((c - b'0') as usize));
                    state = State::Width;
                }
                State::Width => {
                    let Some(Width::Decimal(n)) = &mut width else { return None };
                    *n = n.checked_mul(10)?.checked_add((c - b'0') as usize)?;
                }
                State::Precision => match &mut precision {
                    None => precision = Some(Width::Decimal((c - b'0') as usize)),
                    Some(Width::Decimal(n)) => {
                        *n = n.checked_mul(10)?.checked_add((c - b'0') as usize)?
                    }
                    _ => return None,
                },
                _ => return None,
            }
        } else if let Some(flag) = FlagChar::from_u8(*c) {
            flags.push(flag);
        } else if *c == b'*' {
            match state {
                State::Flag => {
                    width = Some(Width::Asterisk);
                    state = State::Period;
                }
                State::Precision => {
                    precision = Some(Width::Asterisk);
                    state = State::Length;
                }
                _ => return None,
            }
        } else if *c == b'.' {
            if matches!(state, State::Flag | State::Width | State::Period) {
                state = State::Precision;
            } else {
                return None;
            }
        } else if let Some(len) = LengthMod::from_u8(*c) {
            match len {
                LengthMod::Short => match state {
                    State::Flag
                    | State::Width
                    | State::Period
                    | State::Precision
                    | State::Length => {
                        state = State::H;
                    }
                    State::H => {
                        length = Some(LengthMod::Char);
                        state = State::Conversion;
                    }
                    _ => return None,
                },
                LengthMod::Long => match state {
                    State::Flag
                    | State::Width
                    | State::Period
                    | State::Precision
                    | State::Length => {
                        state = State::L;
                    }
                    State::L => {
                        length = Some(LengthMod::LongLong);
                        state = State::Conversion;
                    }
                    _ => return None,
                },
                _ => {
                    length = Some(len);
                    state = State::Conversion;
                }
            }
        } else if let Some(conv) = Conversion::from_u8(*c) {
            match state {
                State::Flag
                | State::Width
                | State::Period
                | State::Precision
                | State::Length
                | State::Conversion => {
                    conversion = Some((conv, i));
                    break;
                }
                State::H => {
                    length = Some(LengthMod::Short);
                    conversion = Some((conv, i));
                    break;
                }
                State::L => {
                    length = Some(LengthMod::Long);
                    conversion = Some((conv, i));
                    break;
                }
                _ => unreachable!(),
            }
        } else {
            return None;
        }
    }

    Some(if let Some(start_idx) = start_idx {
        if let Some((conversion, last_idx)) = conversion {
            ParseResult {
                prefix: &s[..start_idx],
                conversion_spec: Some(ConversionSpec {
                    flags,
                    width,
                    precision,
                    length,
                    conversion,
                }),
                remaining: Some(&s[last_idx + 1..]),
            }
        } else {
            return None;
        }
    } else {
        ParseResult {
            prefix: s,
            conversion_spec: None,
            remaining: None,
        }
    })
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum FlagChar {
    Apostrophe,
    Minus,
    Plus,
    Space,
    Hash,
    Zero,
}

impl std::fmt::Display for FlagChar {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Apostrophe => write!(f, "'"),
            Self::Minus => write!(f, "-"),
            Self::Plus => write!(f, "+"),
            Self::Space => write!(f, " "),
            Self::Hash => write!(f, "#"),
            Self::Zero => write!(f, "0"),
        }
    }
}

impl FlagChar {
    #[inline]
    fn from_u8(c: u8) -> Option<Self> {
        match c {
            b'\'' => Some(Self::Apostrophe),
            b'-' => Some(Self::Minus),
            b'+' => Some(Self::Plus),
            b' ' => Some(Self::Space),
            b'#' => Some(Self::Hash),
            b'0' => Some(Self::Zero),
            _ => None,
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Width {
    Asterisk,
    Decimal(usize),
}

impl std::fmt::Display for Width {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Width::Asterisk => write!(f, "*"),
            Width::Decimal(n) => write!(f, "{n}"),
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum LengthMod {
    Char,
    Short,
    Long,
    LongLong,
    IntMax,
    Size,
    PtrDiff,
    LongDouble,
}

impl std::fmt::Display for LengthMod {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Char => write!(f, "hh"),
            Self::Short => write!(f, "h"),
            Self::Long => write!(f, "l"),
            Self::LongLong => write!(f, "ll"),
            Self::IntMax => write!(f, "j"),
            Self::Size => write!(f, "z"),
            Self::PtrDiff => write!(f, "t"),
            Self::LongDouble => write!(f, "L"),
        }
    }
}

impl LengthMod {
    #[inline]
    fn from_u8(c: u8) -> Option<Self> {
        match c {
            b'h' => Some(Self::Short),
            b'l' => Some(Self::Long),
            b'j' => Some(Self::IntMax),
            b'z' => Some(Self::Size),
            b't' => Some(Self::PtrDiff),
            b'L' => Some(Self::LongDouble),
            _ => None,
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Conversion {
    Int,
    Octal,
    Unsigned,
    Hexadecimal,
    HexadecimalUpper,
    Double,
    DoubleExp,
    DoubleAuto,
    DoubleHex,
    Char,
    Str,
    Pointer,
    Num,
    C,
    S,
    Percent,
}

impl std::fmt::Display for Conversion {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Int => write!(f, "d"),
            Self::Octal => write!(f, "o"),
            Self::Unsigned => write!(f, "u"),
            Self::Hexadecimal => write!(f, "x"),
            Self::HexadecimalUpper => write!(f, "X"),
            Self::Double => write!(f, "f"),
            Self::DoubleExp => write!(f, "e"),
            Self::DoubleAuto => write!(f, "g"),
            Self::DoubleHex => write!(f, "a"),
            Self::Char => write!(f, "c"),
            Self::Str => write!(f, "s"),
            Self::Pointer => write!(f, "p"),
            Self::Num => write!(f, "n"),
            Self::C => write!(f, "C"),
            Self::S => write!(f, "S"),
            Self::Percent => write!(f, "%"),
        }
    }
}

impl Conversion {
    #[inline]
    fn from_u8(c: u8) -> Option<Self> {
        match c {
            b'd' | b'i' => Some(Self::Int),
            b'o' => Some(Self::Octal),
            b'u' => Some(Self::Unsigned),
            b'x' => Some(Self::Hexadecimal),
            b'X' => Some(Self::HexadecimalUpper),
            b'f' | b'F' => Some(Self::Double),
            b'e' | b'E' => Some(Self::DoubleExp),
            b'g' | b'G' => Some(Self::DoubleAuto),
            b'a' | b'A' => Some(Self::DoubleHex),
            b'c' => Some(Self::Char),
            b's' => Some(Self::Str),
            b'p' => Some(Self::Pointer),
            b'n' => Some(Self::Num),
            b'C' => Some(Self::C),
            b'S' => Some(Self::S),
            b'%' => Some(Self::Percent),
            _ => None,
        }
    }

    pub fn ty(self, length: Option<LengthMod>) -> Option<&'static str> {
        use LengthMod::*;
        let t = match self {
            Self::Int => match length {
                None => "i32",
                Some(Char) => "i8",
                Some(Short) => "i16",
                Some(Long | LongLong | IntMax | Size) => "i64",
                Some(PtrDiff) => "u64",
                Some(LongDouble) => panic!(),
            },
            Self::Octal | Self::Unsigned => match length {
                None => "u32",
                Some(Char) => "u8",
                Some(Short) => "u16",
                Some(Long | LongLong | IntMax | Size | PtrDiff) => "u64",
                Some(LongDouble) => panic!(),
            },
            Self::Hexadecimal | Self::HexadecimalUpper => match length {
                None => "crate::c_lib::Xu32",
                Some(Char) => "crate::c_lib::Xu8",
                Some(Short) => "crate::c_lib::Xu16",
                Some(Long | LongLong | IntMax | Size | PtrDiff) => "crate::c_lib::Xu64",
                Some(LongDouble) => panic!(),
            },
            Self::Double | Self::DoubleExp => match length {
                None | Some(Long) => "f64",
                Some(LongDouble) => "f128::f128",
                _ => panic!(),
            },
            Self::DoubleAuto => match length {
                None | Some(Long) => "crate::c_lib::Gf64",
                _ => panic!(),
            },
            Self::DoubleHex => match length {
                None | Some(Long) => "crate::c_lib::Af64",
                _ => panic!(),
            },
            Self::Char => "u8 as char",
            Self::Str => match length {
                None => "&str",
                Some(Long) => "String",
                _ => panic!(),
            },
            Self::Pointer => "usize",
            Self::C | Self::S => panic!(),
            Self::Num | Self::Percent => return None,
        };
        Some(t)
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ConversionSpec {
    pub flags: Vec<FlagChar>,
    pub width: Option<Width>,
    pub precision: Option<Width>,
    pub length: Option<LengthMod>,
    pub conversion: Conversion,
}

impl std::fmt::Display for ConversionSpec {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "%")?;
        for flag in &self.flags {
            write!(f, "{flag}")?;
        }
        if let Some(width) = self.width {
            write!(f, "{width}")?;
        }
        if let Some(precision) = self.precision {
            write!(f, ".{precision}")?;
        }
        if let Some(length) = self.length {
            write!(f, "{length}")?;
        }
        write!(f, "{}", self.conversion)
    }
}
