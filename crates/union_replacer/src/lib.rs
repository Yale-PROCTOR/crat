#![feature(rustc_private)]
#![feature(box_patterns)]
#![feature(iter_intersperse)]
#![warn(unused_extern_crates)]

extern crate rustc_abi;
extern crate rustc_ast;
extern crate rustc_ast_pretty;
extern crate rustc_data_structures;
extern crate rustc_hash;
extern crate rustc_hir;
extern crate rustc_index;
extern crate rustc_middle;
extern crate rustc_mir_dataflow;
extern crate rustc_span;
extern crate smallvec;
extern crate thin_vec;

mod must_analysis;
pub mod punning;
pub mod tag_analysis;
mod ty_finder;
mod util;

pub use tag_analysis::Config;

#[test]
fn union_search_accepts_structs_with_borrowed_fields() {
    let code = "pub struct View<'a> { pub data: &'a [u8], pub start: usize }";
    let stats = utils::compilation::run_compiler_on_str(code, |tcx| {
        tag_analysis::analyze(&Config::default(), false, tcx)
    })
    .unwrap();
    assert_eq!(stats.structs, 1);
    assert_eq!(stats.candidates, 0);
}
