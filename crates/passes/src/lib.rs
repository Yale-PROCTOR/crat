//! Collection of relatively simple passes

#![feature(rustc_private)]
#![feature(box_patterns)]
#![warn(unused_extern_crates)]

extern crate rustc_abi;
extern crate rustc_ast;
extern crate rustc_ast_pretty;
extern crate rustc_hash;
extern crate rustc_hir;
extern crate rustc_index;
extern crate rustc_literal_escaper;
extern crate rustc_middle;
extern crate rustc_mir_dataflow;
extern crate rustc_session;
extern crate rustc_span;
extern crate rustc_type_ir;
extern crate smallvec;
extern crate thin_vec;

pub mod bin_file_adder;
pub mod enum_replacer;
pub mod expander;
pub mod extern_resolver;
pub mod formatter;
pub mod interface_fixer;
pub mod libc_replacer;
pub mod preparer;
pub mod preprocessor;
pub mod simplifier;
pub mod splitter;
pub mod unexpander;
pub mod unsafe_resolver;
pub mod void_replacer;

fn exposed(
    tcx: rustc_middle::ty::TyCtxt<'_>,
    id: rustc_span::def_id::LocalDefId,
    names: &[String],
) -> bool {
    use rustc_span::sym;
    let name = tcx.item_name(id.to_def_id());
    names.iter().any(|n| n == name.as_str())
        || [sym::no_mangle, sym::export_name]
            .iter()
            .any(|&attr| tcx.get_attrs(id.to_def_id(), attr).next().is_some())
}

fn type_check_bodies(tcx: rustc_middle::ty::TyCtxt<'_>) {
    // Lower declared types before checking bodies that may use anonymous const arguments.
    let _ = tcx.ensure_ok().check_type_wf(());
    for owner in tcx.hir_body_owners() {
        if tcx.def_kind(owner) != rustc_hir::def::DefKind::AnonConst {
            tcx.ensure_ok().typeck(owner);
        }
    }
    tcx.dcx().abort_if_errors();
}
