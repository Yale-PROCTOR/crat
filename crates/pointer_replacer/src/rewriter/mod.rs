use etrace::some_or;
use points_to::andersen;
use rustc_ast::mut_visit::MutVisitor;
use rustc_ast_pretty::pprust;
use rustc_hash::{FxHashMap, FxHashSet};
use rustc_hir::{HirId, ItemKind, OwnerNode};
use rustc_middle::{
    mir::Local,
    ty::{self, TyCtxt},
};
use rustc_span::def_id::LocalDefId;
use serde::Deserialize;
use transform::TransformVisitor;

use crate::{
    analyses::{
        self,
        borrow::{
            BorrowPromotionResults, PromotedMutRefs as PromotedMutRefResult, StructFieldSlot,
            lifetime_flow::{LifetimeFlowResults, LifetimeFlowSummary},
        },
        fn_ptr_groups::FnPtrGroups,
        fn_ptr_rewrite_decision::FnPtrRewriteDecision,
        offset_sign::sign::OffsetSignResult,
        output_params::OutputParams,
        ownership::{
            AnalysisKind as OwnershipAnalysisKind, CrateCtxt, solidify::SolidifiedOwnershipSchemes,
            whole_program::WholeProgramAnalysis,
        },
        struct_copy::StructCopyAnalysisResult,
        type_qualifier::foster::{fatness::FatnessResult, mutability::MutabilityResult},
    },
    utils::rustc::RustProgram,
};

pub(crate) mod array_local_index_rewriter;
pub(crate) mod array_local_trace;
pub mod collector;
pub(crate) mod decision;
pub mod diagnostics;
mod epoch_split;
pub(crate) mod global_arrays;
pub(crate) mod growth;
pub use global_arrays::{has_global_array_candidates, rewrite_global_arrays};
mod lifetimes;
mod struct_array_field_pre;
mod struct_param_field_spec;
mod transform;

pub use decision::{PtrKind, SigDecision, SigDecisions};
pub use epoch_split::rewrite_epoch_split;

#[derive(Debug, Clone, Copy, Default)]
pub struct PointerDecisionOptions {
    pub assume_nonnegative_offsets: bool,
    pub skip_andersen: bool,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct InitialPointerDecisions {
    pub signatures: SigDecisions,
    pub bindings: FxHashMap<HirId, PtrKind>,
    pub fields: FxHashMap<StructFieldSlot, PtrKind>,
    pub non_null_locals: FxHashMap<LocalDefId, rustc_index::bit_set::DenseBitSet<Local>>,
    pub lifetime_flows: FxHashMap<LocalDefId, LifetimeFlowSummary>,
}

pub struct Analysis {
    pub(crate) opaque_pointer_accesses: decision::OpaquePointerAccesses,
    #[allow(dead_code)]
    pub(crate) borrow_promotion_result: BorrowPromotionResults,
    #[allow(dead_code)]
    pub(crate) borrow_lifetime_flows: LifetimeFlowResults,
    pub(crate) promoted_mut_ref_result: PromotedMutRefResult,
    pub(crate) promoted_shared_ref_result: PromotedMutRefResult,
    pub(crate) mutability_result: MutabilityResult,
    pub(crate) fatness_result: FatnessResult,
    pub(crate) aliases: FxHashMap<LocalDefId, FxHashMap<Local, FxHashSet<Local>>>,
    pub(crate) output_params: OutputParams,
    pub(crate) ownership_schemes: Option<SolidifiedOwnershipSchemes>,
    pub(crate) offset_sign_result: OffsetSignResult,
    pub(crate) nullity_result: analyses::nullity::NullityResult,
    pub(crate) struct_copy_result: StructCopyAnalysisResult,
}

#[derive(Debug, Default, Clone, Deserialize)]
pub struct Config {
    pub c_exposed_fns: FxHashSet<String>,
    #[serde(default)]
    pub verbose: bool,
    #[serde(default)]
    pub skip_andersen: bool,
    #[serde(default)]
    pub skip_reused_locals: bool,
    #[serde(default)]
    pub skip_in_place: bool,
    /// The solver of the ownership analysis: CaDiCaL (the default) or z3.
    #[serde(default)]
    pub solver: crate::analyses::ownership::whole_program::OwnershipSolver,
    #[cfg(test)]
    pub force_ownership_analysis_failure: bool,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum BytemuckDependency {
    None,
    Runtime,
    Derive,
}

impl BytemuckDependency {
    pub fn from_flags(runtime: bool, derive: bool) -> Self {
        match (runtime, derive) {
            (_, true) => Self::Derive,
            (true, false) => Self::Runtime,
            (false, false) => Self::None,
        }
    }

    pub fn needs_runtime(self) -> bool {
        !matches!(self, Self::None)
    }

    pub fn needs_derive(self) -> bool {
        matches!(self, Self::Derive)
    }
}

pub fn replace_local_borrows(config: &Config, tcx: TyCtxt<'_>) -> (String, BytemuckDependency) {
    let mut krate = utils::ast::expanded_ast(tcx);
    let ast_to_hir = utils::ast::make_ast_to_hir(&mut krate, tcx);
    utils::ast::remove_unnecessary_items_from_ast(&mut krate);

    let options = PointerDecisionOptions {
        skip_andersen: config.skip_andersen,
        ..PointerDecisionOptions::default()
    };
    let (input, analysis_results, fn_ptr_groups, fn_ptr_rewrite) = analyze(config, options, tcx);

    let diagnostics = diagnostics::DecisionDiagnostics::from_env();
    let mut visitor = TransformVisitor::new(
        config,
        &input,
        &analysis_results,
        ast_to_hir,
        fn_ptr_groups,
        fn_ptr_rewrite,
        diagnostics,
    );
    visitor.visit_crate(&mut krate);

    // add SliceCursor module to the crate if it was used
    let slice_cursor_used = visitor.slice_cursor.get();
    let mut code = pprust::crate_to_string_for_macros(&krate);
    if slice_cursor_used {
        append_slice_cursor_module(&mut code, visitor.raw_cursor.get());
    }

    visitor.emit_diagnostics();

    (code, visitor.bytemuck_dependency())
}

pub fn initial_pointer_decisions(
    config: &Config,
    options: PointerDecisionOptions,
    tcx: TyCtxt<'_>,
) -> InitialPointerDecisions {
    let (input, analysis, fn_ptr_groups, _) = analyze(config, options, tcx);
    let lifetime_plans = lifetimes::LifetimePlans::new(&input, &analysis);
    let signatures = SigDecisions::new(&input, &analysis, &lifetime_plans, &fn_ptr_groups);
    let bindings = collector::collect_diffs(&input, &analysis, &signatures, &fn_ptr_groups);
    let fields = transform::initial_field_decisions(tcx, &analysis);
    InitialPointerDecisions {
        signatures,
        bindings,
        fields,
        non_null_locals: analysis.nullity_result.non_null_locals,
        lifetime_flows: analysis
            .borrow_lifetime_flows
            .into_iter()
            .map(|(function, flow)| (function, flow.summary))
            .collect(),
    }
}

fn analyze<'tcx>(
    config: &Config,
    options: PointerDecisionOptions,
    tcx: TyCtxt<'tcx>,
) -> (
    RustProgram<'tcx>,
    Analysis,
    FnPtrGroups,
    FnPtrRewriteDecision,
) {
    let input = collect_input(tcx);
    let arena = typed_arena::Arena::new();
    let shapes =
        (!options.skip_andersen).then(|| utils::ty_shape::get_ty_shapes(&arena, tcx, false));
    let (points_to, aliases) = if let Some(tss) = &shapes {
        let config = andersen::Config {
            use_optimized_mir: false,
            c_exposed_fns: config.c_exposed_fns.clone(),
        };
        let pre = andersen::pre_analyze(&config, tss, tcx);
        let solutions = andersen::analyze(&config, &pre, tss, tcx);
        let aliases = find_param_aliases(&pre, &solutions, tcx);
        let result = andersen::post_analyze(&config, pre.clone(), solutions.clone(), tss, tcx);
        (Some((tss, pre, solutions, result)), aliases)
    } else {
        (None, conservative_param_aliases(&input))
    };

    let mutability_result =
        analyses::type_qualifier::foster::mutability::mutability_analysis(&input);
    let output_params =
        analyses::output_params::compute_output_params(&input, &mutability_result, &aliases);
    let ownership_schemes = maybe_solidified_ownership(config, &input, &output_params);
    let source_var_groups = analyses::mir_variable_grouping::SourceVarGroups::new(&input);
    let mutables = source_var_groups.postprocess_mut_res(&input, &mutability_result);
    let mut borrow_promotion_result =
        analyses::borrow::mutable_references_no_guarantee(&input, &mutables);
    let opaque_pointer_accesses =
        decision::opaque_pointer_accesses(&input, &mutability_result.struct_fields);
    borrow_promotion_result
        .mutable_fields
        .retain(|field| !opaque_pointer_accesses.fields.contains(field));
    borrow_promotion_result
        .shared_fields
        .retain(|field| !opaque_pointer_accesses.fields.contains(field));
    let borrow_lifetime_flows = borrow_promotion_result.lifetime_flows.clone();
    let struct_copy_result =
        analyses::struct_copy::analyze(&input, &borrow_promotion_result.mutable_fields);
    let promoted_mut_ref_result = source_var_groups
        .postprocess_promoted_mut_refs(borrow_promotion_result.mutable_locals.clone());
    let promoted_shared_ref_result = source_var_groups
        .postprocess_promoted_mut_refs(borrow_promotion_result.shared_locals.clone());
    let fatness_result = analyses::type_qualifier::foster::fatness::fatness_analysis(&input);
    let offset_sign_result = if options.assume_nonnegative_offsets {
        OffsetSignResult::default()
    } else {
        let mut result = analyses::offset_sign::sign::offset_sign_analysis(&input);
        result.access_signs = source_var_groups.postprocess_offset_signs(result.access_signs);
        result
    };
    let mut nullity_result = points_to
        .as_ref()
        .map(|(_, _, _, facts)| analyses::nullity::analyze(&input, facts))
        .unwrap_or_default();
    nullity_result.non_null_locals =
        source_var_groups.postprocess_non_null_locals(nullity_result.non_null_locals);
    let analysis_results = Analysis {
        opaque_pointer_accesses,
        borrow_promotion_result,
        borrow_lifetime_flows,
        promoted_mut_ref_result,
        promoted_shared_ref_result,
        mutability_result,
        fatness_result,
        aliases,
        output_params,
        ownership_schemes,
        offset_sign_result,
        nullity_result,
        struct_copy_result,
    };

    let (fn_ptr_groups, fn_ptr_rewrite) = if let Some((tss, pre, solutions, _)) = points_to {
        let groups = FnPtrGroups::build(&pre, &solutions, &input, &analysis_results, tss);
        let rewrite =
            FnPtrRewriteDecision::build(&pre, &solutions, &input, &analysis_results, &groups);
        (groups, rewrite)
    } else {
        // An empty group table keeps address-taken signatures locked.
        (FnPtrGroups::default(), FnPtrRewriteDecision::default())
    };
    (input, analysis_results, fn_ptr_groups, fn_ptr_rewrite)
}

pub fn rewrite_struct_arrays(config: &Config, tcx: TyCtxt<'_>) -> (String, bool) {
    let mut krate = utils::ast::expanded_ast(tcx);
    let ast_to_hir = utils::ast::make_ast_to_hir(&mut krate, tcx);
    utils::ast::remove_unnecessary_items_from_ast(&mut krate);

    let input = collect_input(tcx);
    let arena = typed_arena::Arena::new();
    let tss = utils::ty_shape::get_ty_shapes(&arena, tcx, false);
    let andersen_config = andersen::Config {
        use_optimized_mir: false,
        c_exposed_fns: config.c_exposed_fns.clone(),
    };
    let pre_points_to = andersen::pre_analyze(&andersen_config, &tss, tcx);
    let points_to = andersen::analyze(&andersen_config, &pre_points_to, &tss, tcx);
    let points_to = andersen::post_analyze(&andersen_config, pre_points_to, points_to, &tss, tcx);

    let candidates = analyses::struct_array_field::find_candidates(&input, &points_to);
    let changed = struct_array_field_pre::apply_struct_array_transform(
        &mut krate,
        &candidates,
        tcx,
        &ast_to_hir,
    );

    (pprust::crate_to_string_for_macros(&krate), changed)
}

pub fn rewrite_struct_param_fields(
    config: &Config,
    tcx: TyCtxt<'_>,
) -> (String, bool, utils::field_spec::FieldSpecMap) {
    let mut krate = utils::ast::expanded_ast(tcx);
    let ast_to_hir = utils::ast::make_ast_to_hir(&mut krate, tcx);
    utils::ast::remove_unnecessary_items_from_ast(&mut krate);

    let input = collect_input(tcx);
    let arena = typed_arena::Arena::new();
    let tss = utils::ty_shape::get_ty_shapes(&arena, tcx, false);
    let andersen_config = andersen::Config {
        use_optimized_mir: false,
        c_exposed_fns: config.c_exposed_fns.clone(),
    };
    let pre_points_to = andersen::pre_analyze(&andersen_config, &tss, tcx);
    let alloc_fns = pre_points_to.alloc_fns.clone();
    let points_to_solutions = andersen::analyze(&andersen_config, &pre_points_to, &tss, tcx);
    let points_to = andersen::post_analyze(
        &andersen_config,
        pre_points_to,
        points_to_solutions,
        &tss,
        tcx,
    );
    let nullity = analyses::nullity::analyze(&input, &points_to);
    let flows = analyses::pointer_flow::pointer_flow_analysis(&input, &alloc_fns);
    let plan = analyses::struct_param_field_spec::find_plan(
        &input,
        &flows,
        &nullity,
        &config.c_exposed_fns,
    );

    let (changed, field_specs) =
        struct_param_field_spec::apply_struct_param_field_spec(&mut krate, &plan, tcx, &ast_to_hir);
    (
        pprust::crate_to_string_for_macros(&krate),
        changed,
        field_specs,
    )
}

pub fn rewrite_array_local_provenance(config: &Config, tcx: TyCtxt<'_>) -> (String, bool) {
    let mut krate = utils::ast::expanded_ast(tcx);
    let ast_to_hir = utils::ast::make_ast_to_hir(&mut krate, tcx);
    utils::ast::remove_unnecessary_items_from_ast(&mut krate);

    let input = collect_input(tcx);
    let arena = typed_arena::Arena::new();
    let tss = utils::ty_shape::get_ty_shapes(&arena, tcx, false);
    let andersen_config = andersen::Config {
        use_optimized_mir: false,
        c_exposed_fns: config.c_exposed_fns.clone(),
    };
    let pre_points_to = andersen::pre_analyze(&andersen_config, &tss, tcx);
    let alloc_fns = pre_points_to.alloc_fns.clone();
    let points_to_solutions = andersen::analyze(&andersen_config, &pre_points_to, &tss, tcx);
    let points_to = andersen::post_analyze(
        &andersen_config,
        pre_points_to,
        points_to_solutions,
        &tss,
        tcx,
    );
    let mutability_result =
        analyses::type_qualifier::foster::mutability::mutability_analysis(&input);
    let source_var_groups = analyses::mir_variable_grouping::SourceVarGroups::new(&input);
    let mut nullity_result = analyses::nullity::analyze(&input, &points_to);
    nullity_result.non_null_locals =
        source_var_groups.postprocess_non_null_locals(nullity_result.non_null_locals);
    let provenances =
        analyses::array_local_provenance::array_local_provenance_analysis(&input, &alloc_fns);

    let changed = array_local_index_rewriter::apply_array_local_index_rewrite(
        &mut krate,
        &input,
        &provenances,
        &mutability_result,
        &nullity_result,
        &points_to,
        &ast_to_hir,
        &config.c_exposed_fns,
    );

    (pprust::crate_to_string_for_macros(&krate), changed)
}

/// Test-only entry point that runs the array-local pass with the decision trace
/// forced on (`enabled = true`) or off (`enabled = false`) and returns both the
/// rewritten source and the collected events. Mirrors
/// `rewrite_array_local_provenance`'s setup. Returning the source lets tests
/// assert the trace is behavior-neutral (enabled vs disabled output is equal).
#[cfg(test)]
pub(crate) fn rewrite_array_local_provenance_trace(
    config: &Config,
    tcx: TyCtxt<'_>,
    enabled: bool,
) -> (String, Vec<array_local_trace::TraceEvent>) {
    let mut krate = utils::ast::expanded_ast(tcx);
    let ast_to_hir = utils::ast::make_ast_to_hir(&mut krate, tcx);
    utils::ast::remove_unnecessary_items_from_ast(&mut krate);

    let input = collect_input(tcx);
    let arena = typed_arena::Arena::new();
    let tss = utils::ty_shape::get_ty_shapes(&arena, tcx, false);
    let andersen_config = andersen::Config {
        use_optimized_mir: false,
        c_exposed_fns: config.c_exposed_fns.clone(),
    };
    let pre_points_to = andersen::pre_analyze(&andersen_config, &tss, tcx);
    let alloc_fns = pre_points_to.alloc_fns.clone();
    let points_to_solutions = andersen::analyze(&andersen_config, &pre_points_to, &tss, tcx);
    let points_to = andersen::post_analyze(
        &andersen_config,
        pre_points_to,
        points_to_solutions,
        &tss,
        tcx,
    );
    let mutability_result =
        analyses::type_qualifier::foster::mutability::mutability_analysis(&input);
    let source_var_groups = analyses::mir_variable_grouping::SourceVarGroups::new(&input);
    let mut nullity_result = analyses::nullity::analyze(&input, &points_to);
    nullity_result.non_null_locals =
        source_var_groups.postprocess_non_null_locals(nullity_result.non_null_locals);
    let provenances =
        analyses::array_local_provenance::array_local_provenance_analysis(&input, &alloc_fns);

    let events = array_local_index_rewriter::apply_array_local_index_rewrite_traced(
        &mut krate,
        &input,
        &provenances,
        &mutability_result,
        &nullity_result,
        &points_to,
        &ast_to_hir,
        &config.c_exposed_fns,
        enabled,
    );
    (pprust::crate_to_string_for_macros(&krate), events)
}

pub(crate) fn collect_input(tcx: TyCtxt<'_>) -> RustProgram<'_> {
    let mut functions = vec![];
    let mut structs = vec![];
    for maybe_owner in tcx.hir_crate(()).owners.iter() {
        let Some(owner) = maybe_owner.as_owner() else {
            continue;
        };
        let OwnerNode::Item(item) = owner.node() else {
            continue;
        };
        match item.kind {
            ItemKind::Fn { .. } => functions.push(item.owner_id.def_id),
            ItemKind::Struct(..) => structs.push(item.owner_id.def_id),
            _ => {}
        };
    }

    RustProgram {
        tcx,
        functions,
        structs,
    }
}

fn maybe_solidified_ownership<'tcx>(
    _config: &Config,
    input: &RustProgram<'tcx>,
    output_params: &OutputParams,
) -> Option<SolidifiedOwnershipSchemes> {
    #[cfg(test)]
    if _config.force_ownership_analysis_failure {
        return None;
    }

    let _verbose_guard = crate::analyses::ownership::whole_program::set_verbose(_config.verbose);
    let _solver_guard = crate::analyses::ownership::whole_program::set_solver(_config.solver);
    let crate_ctxt = CrateCtxt::new(input);
    <WholeProgramAnalysis as OwnershipAnalysisKind>::analyze(crate_ctxt, output_params)
        .ok()
        .map(|results| results.solidify(input))
}

pub(crate) fn find_param_aliases<'tcx>(
    pre: &andersen::PreAnalysisData<'tcx>,
    points_to: &andersen::Solutions,
    tcx: TyCtxt<'tcx>,
) -> FxHashMap<LocalDefId, FxHashMap<Local, FxHashSet<Local>>> {
    let mut param_aliases = FxHashMap::default();
    for def_id in tcx.hir_body_owners() {
        let calls = some_or!(pre.call_args.get(&def_id), continue);
        let mut aliases: FxHashMap<_, FxHashSet<_>> = FxHashMap::default();
        let input_count = tcx
            .fn_sig(def_id)
            .skip_binder()
            .inputs()
            .skip_binder()
            .len();
        for call_args in calls {
            for i in 0..input_count {
                for j in 0..i {
                    let arg_i = some_or!(call_args[i], continue);
                    let arg_j = some_or!(call_args[j], continue);
                    let mut sol_i = points_to[arg_i].clone();
                    sol_i.intersect(&points_to[arg_j]);
                    if !sol_i.is_empty() {
                        let i = Local::from_usize(i + 1);
                        let j = Local::from_usize(j + 1);
                        aliases.entry(i).or_default().insert(j);
                        aliases.entry(j).or_default().insert(i);
                    }
                }
            }
        }
        if !aliases.is_empty() {
            param_aliases.insert(def_id, aliases);
        }
    }
    param_aliases
}

fn conservative_param_aliases(
    input: &RustProgram<'_>,
) -> FxHashMap<LocalDefId, FxHashMap<Local, FxHashSet<Local>>> {
    input
        .functions
        .iter()
        .filter_map(|&function| {
            // Use signature inputs, since C variadic MIR also has a va_list local.
            let count = input
                .tcx
                .fn_sig(function)
                .skip_binder()
                .inputs()
                .skip_binder()
                .len();
            (count > 1).then(|| {
                let aliases = (1..=count)
                    .map(|index| {
                        let others = (1..=count)
                            .filter(|&other| other != index)
                            .map(Local::from_usize)
                            .collect();
                        (Local::from_usize(index), others)
                    })
                    .collect();
                (function, aliases)
            })
        })
        .collect()
}

#[allow(unused)]
fn print_nullity_counts(
    input: &RustProgram<'_>,
    nullity_result: &analyses::nullity::NullityResult,
) {
    for &did in &input.functions {
        let body = input
            .tcx
            .mir_drops_elaborated_and_const_checked(did)
            .borrow();
        let raw_pointer_params = body
            .args_iter()
            .filter(|&local| matches!(body.local_decls[local].ty.kind(), ty::TyKind::RawPtr(..)))
            .collect::<Vec<_>>();
        let total = raw_pointer_params.len();
        if total == 0 {
            continue;
        }

        let non_null = nullity_result
            .non_null_params
            .get(&did)
            .map(|params| {
                raw_pointer_params
                    .iter()
                    .filter(|&&local| params.contains(local))
                    .count()
            })
            .unwrap_or(0);

        println!(
            "crat_nullity\t{}\t{}\t{}",
            input.tcx.def_path_str(did.to_def_id()),
            total,
            non_null
        );
    }
}

fn append_slice_cursor_module(code: &mut String, raw: bool) {
    code.push_str(
        r#"
pub mod slice_cursor {
    use std::ops::Index;
    use std::ops::IndexMut;
    use std::ops::Range;
    use std::ops::RangeFrom;
    use std::ops::RangeFull;
    use std::ops::RangeTo;

    pub struct SliceCursorMut<'a, T> {
        base: &'a mut [T],
        pos: usize,
    }

    impl<'a, T> SliceCursorMut<'a, T> {
        pub fn new(base: &'a mut [T]) -> Self {
            Self { base, pos: 0 }
        }

        pub fn with_pos(base: &'a mut [T], pos: usize) -> Self {
            Self { base, pos }
        }

        pub fn empty() -> Self {
            Self { base: &mut [], pos: 0 }
        }

        pub fn from_mut(val: &'a mut T) -> Self {
            Self { base: std::slice::from_mut(val), pos: 0 }
        }

"#,
    );
    if raw {
        code.push_str(
            r#"        pub unsafe fn from_raw_parts(ptr: *const T, len: usize) -> Self {
            unsafe { Self::from_raw_parts_mut(ptr as *mut T, len) }
        }

        pub unsafe fn from_raw_parts_mut(ptr: *mut T, len: usize) -> Self {
            Self { base: unsafe { std::slice::from_raw_parts_mut(ptr, len) }, pos: 0 }
        }

"#,
        );
    }
    code.push_str(
        r#"        pub fn as_deref_mut(&mut self) -> SliceCursorMut<'_, T> {
            SliceCursorMut { base: &mut self.base[..], pos: self.pos }
        }

        pub fn swap(&mut self, a: isize, b: isize) {
            self.base.swap(abs_idx(self.pos, a), abs_idx(self.pos, b));
        }

        pub fn as_shared(&self) -> SliceCursor<'_, T> {
            SliceCursor { base: self.base, pos: self.pos }
        }

        pub fn as_deref(self) -> SliceCursor<'a, T> {
            SliceCursor { base: self.base, pos: self.pos }
        }

        pub fn seek(&mut self, offset: isize) {
            self.pos = self.pos.wrapping_add_signed(offset);
        }

        pub fn offset_by(mut self, offset: isize) -> Self {
            self.seek(offset);
            self
        }

        pub fn is_empty(&self) -> bool {
            self.pos >= self.base.len()
        }

        pub fn as_mut_ptr(&mut self) -> *mut T {
            self.base[self.pos..].as_mut_ptr()
        }

        pub fn as_ptr(&self) -> *const T {
            self.base[self.pos..].as_ptr()
        }

        pub fn first(&self) -> Option<&T> {
            self.base.get(self.pos)
        }

        pub fn first_mut(&mut self) -> Option<&mut T> {
            self.base.get_mut(self.pos)
        }

        pub fn as_slice(&self) -> &[T] {
            &self.base[self.pos..]
        }

        pub fn as_slice_mut(&mut self) -> &mut [T] {
            &mut self.base[self.pos..]
        }

        pub fn into_slice_mut(self) -> &'a mut [T] {
            &mut self.base[self.pos..]
        }
    }

    pub struct SliceCursor<'a, T> {
        base: &'a [T],
        pos: usize,
    }

    impl<'a, T> Copy for SliceCursor<'a, T> {}

    impl<'a, T> Clone for SliceCursor<'a, T> {
        fn clone(&self) -> Self {
            *self
        }
    }

    impl<'a, T> SliceCursor<'a, T> {
        pub fn new(slice: &'a [T]) -> Self {
            Self { base: slice, pos: 0 }
        }

        pub fn with_pos(base: &'a [T], pos: usize) -> Self {
            Self { base, pos }
        }

        pub fn empty() -> Self {
            Self { base: &[], pos: 0 }
        }

        pub fn from_ref(val: &'a T) -> Self {
            Self { base: std::slice::from_ref(val), pos: 0 }
        }

"#,
    );
    if raw {
        code.push_str(
            r#"        pub unsafe fn from_raw_parts(ptr: *const T, len: usize) -> Self {
            Self { base: unsafe { std::slice::from_raw_parts(ptr, len) }, pos: 0 }
        }

"#,
        );
    }
    code.push_str(
        r#"        pub fn seek(&mut self, offset: isize) {
            self.pos = self.pos.wrapping_add_signed(offset);
        }

        pub fn offset_by(mut self, offset: isize) -> Self {
            self.seek(offset);
            self
        }

        pub fn is_empty(&self) -> bool {
            self.pos >= self.base.len()
        }

        pub fn as_ptr(&self) -> *const T {
            self.base[self.pos..].as_ptr()
        }

        pub fn first(&self) -> Option<&T> {
            self.base.get(self.pos)
        }

        pub fn as_slice(&self) -> &'a [T] {
            &self.base[self.pos..]
        }
    }

    #[inline(always)]
    fn abs_idx(pos: usize, index: isize) -> usize {
        pos.wrapping_add_signed(index)
    }

    macro_rules! impl_readable_index {
        ($cursor_type:ident, $($idx_type:ty),*) => {
            $(
                impl<T> Index<$idx_type> for $cursor_type<'_, T> {
                    type Output = T;
                    #[inline]
                    fn index(&self, index: $idx_type) -> &Self::Output {
                        &self.base[abs_idx(self.pos, index as isize)]
                    }
                }

                impl<T> Index<Range<$idx_type>> for $cursor_type<'_, T> {
                    type Output = [T];
                    #[inline]
                    fn index(&self, range: Range<$idx_type>) -> &Self::Output {
                        let start = abs_idx(self.pos, range.start as isize);
                        let end = abs_idx(self.pos, range.end as isize);
                        &self.base[start..end]
                    }
                }

                impl<T> Index<RangeFrom<$idx_type>> for $cursor_type<'_, T> {
                    type Output = [T];
                    #[inline]
                    fn index(&self, range: RangeFrom<$idx_type>) -> &Self::Output {
                        let start = abs_idx(self.pos, range.start as isize);
                        &self.base[start..]
                    }
                }

                impl<T> Index<RangeTo<$idx_type>> for $cursor_type<'_, T> {
                    type Output = [T];
                    #[inline]
                    fn index(&self, range: RangeTo<$idx_type>) -> &Self::Output {
                        let end = abs_idx(self.pos, range.end as isize);
                        &self.base[self.pos..end]
                    }
                }
            )*

            impl<T> Index<RangeFull> for $cursor_type<'_, T> {
                type Output = [T];
                #[inline]
                fn index(&self, _: RangeFull) -> &Self::Output {
                    &self.base[self.pos..]
                }
            }
        };
    }

    macro_rules! impl_mutable_index {
        ($($idx_type:ty),*) => {
            $(
                impl<T> IndexMut<$idx_type> for SliceCursorMut<'_, T> {
                    #[inline]
                    fn index_mut(&mut self, index: $idx_type) -> &mut Self::Output {
                        let i = abs_idx(self.pos, index as isize);
                        &mut self.base[i]
                    }
                }

                impl<T> IndexMut<Range<$idx_type>> for SliceCursorMut<'_, T> {
                    #[inline]
                    fn index_mut(&mut self, range: Range<$idx_type>) -> &mut Self::Output {
                        let start = abs_idx(self.pos, range.start as isize);
                        let end = abs_idx(self.pos, range.end as isize);
                        &mut self.base[start..end]
                    }
                }

                impl<T> IndexMut<RangeFrom<$idx_type>> for SliceCursorMut<'_, T> {
                    #[inline]
                    fn index_mut(&mut self, range: RangeFrom<$idx_type>) -> &mut Self::Output {
                        let start = abs_idx(self.pos, range.start as isize);
                        &mut self.base[start..]
                    }
                }

                impl<T> IndexMut<RangeTo<$idx_type>> for SliceCursorMut<'_, T> {
                    #[inline]
                    fn index_mut(&mut self, range: RangeTo<$idx_type>) -> &mut Self::Output {
                        let end = abs_idx(self.pos, range.end as isize);
                        &mut self.base[self.pos..end]
                    }
                }
            )*

            impl<T> IndexMut<RangeFull> for SliceCursorMut<'_, T> {
                #[inline]
                fn index_mut(&mut self, _: RangeFull) -> &mut Self::Output {
                    &mut self.base[self.pos..]
                }
            }
        };
    }

    impl_readable_index!(SliceCursorMut, isize, usize, i32);
    impl_readable_index!(SliceCursor, isize, usize, i32);
    impl_mutable_index!(isize, usize, i32);
}"#,
    );
}

#[cfg(test)]
mod parameter_alias_tests {
    use super::*;

    fn parameter_aliases(source: &str) -> Vec<(String, usize, usize)> {
        ::utils::compilation::run_compiler_on_str(source, |tcx| {
            let arena = typed_arena::Arena::new();
            let tss = ::utils::ty_shape::get_ty_shapes(&arena, tcx, false);
            let config = andersen::Config::default();
            let pre = andersen::pre_analyze(&config, &tss, tcx);
            let solutions = andersen::analyze(&config, &pre, &tss, tcx);
            let mut result = vec![];
            for (def_id, parameters) in find_param_aliases(&pre, &solutions, tcx) {
                let name = tcx.item_name(def_id.to_def_id()).to_string();
                for (parameter, aliases) in parameters {
                    for alias in aliases {
                        result.push((name.clone(), parameter.as_usize(), alias.as_usize()));
                    }
                }
            }
            result.sort();
            result
        })
        .unwrap()
    }

    #[test]
    fn checked_allocations_distinguish_call_sites_and_preserve_reused_pointers() {
        let aliases = parameter_aliases(
            r#"
use core::ffi::c_void;
extern "C" {
    fn reallocarray(ptr: *mut c_void, count: usize, size: usize) -> *mut c_void;
    fn abort() -> !;
}
unsafe fn resize<T>(ptr: *mut T, count: usize, size: usize) -> *mut T {
    let result = reallocarray(ptr as *mut c_void, count, size) as *mut T;
    if result.is_null() { abort(); }
    result
}
unsafe fn allocate<T>(count: usize, size: usize) -> *mut T {
    resize(0 as *mut T, count, size)
}
unsafe fn distinct(dst: *mut u8, src: *const u8) {}
unsafe fn shared(dst: *mut u8, src: *const u8) {}
unsafe fn caller() {
    let left = allocate::<u8>(4, 1);
    let right = allocate::<u8>(4, 1);
    distinct(left, right);
    shared(left, left);
}
"#,
        );
        assert_eq!(
            aliases,
            [("shared".to_owned(), 1, 2), ("shared".to_owned(), 2, 1)]
        );
    }

    #[test]
    fn aligned_allocations_have_distinct_sites_unless_a_wrapper_can_reuse_storage() {
        let aliases = parameter_aliases(
            r#"
use core::ffi::c_void;
extern "C" {
    #[link_name = "aligned_alloc"]
    fn reserve(align: usize, size: usize) -> *mut c_void;
    fn abort() -> !;
}
unsafe fn allocate<T>(align: isize, mut size: isize) -> *mut T {
    if size < 0 { size = -1; }
    reserve(align as usize, size as usize) as *mut T
}
unsafe fn checked<T>(align: isize, size: isize) -> *mut T {
    let result: *mut T = allocate(align, size);
    if result.is_null() { abort(); }
    result
}
static mut BYTE: u8 = 0;
unsafe fn cached(size: usize) -> *mut u8 {
    if size == 1 { return &raw mut BYTE; }
    reserve(8, size) as *mut u8
}
unsafe fn distinct(dst: *mut u8, src: *const u8) {}
unsafe fn reused(dst: *mut u8, src: *const u8) {}
unsafe fn uncertain(dst: *mut u8, src: *const u8) {}
unsafe fn caller(n: usize) {
    let left = checked::<u8>(8, 64);
    let right = checked::<u8>(8, 64);
    distinct(left, right);
    reused(left, left);
    uncertain(cached(n), cached(n));
}
"#,
        );
        assert_eq!(
            aliases,
            [
                ("reused".to_owned(), 1, 2),
                ("reused".to_owned(), 2, 1),
                ("uncertain".to_owned(), 1, 2),
                ("uncertain".to_owned(), 2, 1),
            ]
        );
    }

    #[test]
    fn variadic_calls_without_optional_arguments_have_no_synthetic_aliases() {
        assert!(
            parameter_aliases(
                r#"
#![feature(c_variadic)]
unsafe extern "C" fn variadic(fixed: *mut i32, mut args: ...) {}
unsafe fn caller(fixed: *mut i32) { variadic(fixed); }
"#,
            )
            .is_empty()
        );
    }

    #[test]
    fn optional_arguments_do_not_become_formal_parameter_aliases() {
        assert!(
            parameter_aliases(
                r#"
#![feature(c_variadic)]
unsafe extern "C" fn variadic(fixed: *mut i32, mut args: ...) {}
unsafe fn caller() {
    let mut value = 1;
    let pointer = &mut value as *mut i32;
    variadic(pointer, pointer, 7i32, pointer);
}
"#,
            )
            .is_empty()
        );
    }

    #[test]
    fn fixed_parameter_aliases_keep_their_mir_local_indices() {
        let aliases = parameter_aliases(
            r#"
#![feature(c_variadic)]
unsafe extern "C" fn variadic(left: *mut i32, right: *mut i32, mut args: ...) {}
unsafe fn ordinary(left: *mut i32, right: *mut i32) {}
unsafe fn caller() {
    let mut value = 1;
    let pointer = &mut value as *mut i32;
    ordinary(pointer, pointer);
    variadic(pointer, pointer);
    variadic(pointer, pointer, pointer, 7i32);
}
"#,
        );
        assert_eq!(
            aliases,
            [
                ("ordinary".to_owned(), 1, 2),
                ("ordinary".to_owned(), 2, 1),
                ("variadic".to_owned(), 1, 2),
                ("variadic".to_owned(), 2, 1),
            ]
        );
    }
}
