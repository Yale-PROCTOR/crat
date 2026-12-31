#![feature(rustc_private)]
#![feature(box_patterns)]
#![warn(unused_extern_crates)]

extern crate rustc_abi;
extern crate rustc_ast;
extern crate rustc_ast_pretty;
extern crate rustc_data_structures;
extern crate rustc_hash;
extern crate rustc_hir;
extern crate rustc_index;
extern crate rustc_middle;
extern crate rustc_span;
extern crate smallvec;

mod descriptor;
mod error_analysis;
mod file_analysis;
mod likely_lit;
mod mir_loc;
mod transformation;

pub use transformation::transform::replace_io;

#[cfg(test)]
mod tests;

// A fresh temporary stream and an early standard stream replacement both
// require one execution. In a closed program follow unique direct callers
// to a private root or main, rejecting loops, re-entry and address escapes.
fn single_call_path(
    tcx: rustc_middle::ty::TyCtxt<'_>,
    call: &rustc_hir::Expr<'_>,
) -> Option<Vec<(rustc_span::def_id::LocalDefId, rustc_span::Span)>> {
    use rustc_hir::{
        ExprKind, Node,
        def::{DefKind, Res},
    };

    let mut path = Vec::new();
    let mut site = call.hir_id;
    loop {
        let owner = site.owner.def_id;
        if tcx.def_kind(owner) != DefKind::Fn
            || tcx.codegen_fn_attrs(owner).contains_extern_indicator()
            || (tcx.visibility(owner).is_public()
                && tcx.item_name(owner.to_def_id()).as_str() != "main")
            || path.iter().any(|&(id, _)| id == owner)
            || tcx.hir_parent_iter(site).any(
                |(_, node)| matches!(node, Node::Expr(e) if matches!(e.kind, ExprKind::Loop(..))),
            )
        {
            return None;
        }
        path.push((owner, tcx.hir_expect_expr(site).span));
        match utils::ir::path_uses(tcx, Res::Def(DefKind::Fn, owner.to_def_id()))[..] {
            [] => return Some(path),
            [id] => {
                let caller = utils::hir::parent_expr(tcx, id)?;
                if !matches!(caller.kind, ExprKind::Call(f, _) if f.hir_id == id) {
                    return None;
                }
                site = caller.hir_id;
            }
            _ => return None,
        }
    }
}
