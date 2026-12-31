#![feature(rustc_private)]
#![feature(array_windows)]
#![feature(box_patterns)]
#![feature(min_specialization)]
#![feature(allocator_api)]
#![feature(step_trait)]
#![feature(trusted_step)]
#![feature(impl_trait_in_assoc_type)]
#![warn(unused_extern_crates)]
// Since the master merge exposes these modules (`pub mod analyses`) to the new plugin, a few
// `pub fn new()` types become public API; master's code is unchanged.
#![allow(clippy::new_without_default)]

extern crate either;
extern crate rustc_abi;
extern crate rustc_ast;
extern crate rustc_ast_pretty;
extern crate rustc_const_eval;
extern crate rustc_data_structures;
extern crate rustc_hash;
extern crate rustc_hir;
extern crate rustc_index;
extern crate rustc_middle;
extern crate rustc_mir_dataflow;
extern crate rustc_span;
extern crate rustc_type_ir;
extern crate smallvec;
extern crate thin_vec;

pub mod analyses;
pub mod rewriter;
pub mod utils;

pub use analyses::ownership::whole_program::OwnershipSolver;
pub use rewriter::{
    BytemuckDependency, Config, InitialPointerDecisions, PointerDecisionOptions, PtrKind,
    SigDecision, SigDecisions, has_global_array_candidates, initial_pointer_decisions,
    replace_local_borrows, rewrite_array_local_provenance, rewrite_epoch_split,
    rewrite_global_arrays, rewrite_struct_arrays, rewrite_struct_param_fields,
};

#[cfg(test)]
mod tests;
