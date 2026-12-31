#![feature(rustc_private)]

use std::{
    collections::HashSet,
    fs,
    fs::File,
    path::{Component, Path, PathBuf},
};

use clap::{Parser, ValueEnum};
use passes::*;
use serde::Deserialize;
use utils::compilation::run_compiler_on_path;

#[derive(Parser)]
#[command(version)]
struct Args {
    // Expand
    #[arg(long, help = "Keep allow attributes inserted by C2Rust")]
    expand_keep_allows: bool,

    // Extern
    #[arg(long, help = "Path to the CMake reply index file")]
    extern_cmake_reply_index_file: Option<PathBuf>,
    #[arg(long, help = "Path to the top-level build directory for CMake")]
    extern_build_dir: Option<PathBuf>,
    #[arg(long, help = "Path to the top-level source directory for CMake")]
    extern_source_dir: Option<PathBuf>,
    #[arg(long, help = "Choose an arbitrary one when multiple candidates exist")]
    extern_choose_arbitrary: bool,
    #[arg(long, help = "Ignore return types when resolving extern functions")]
    extern_ignore_return_type: bool,
    #[arg(long, help = "Ignore parameter types when resolving extern functions")]
    extern_ignore_param_type: bool,
    #[arg(long, num_args = 2, value_names = ["FROM", "TO"], help = "Resolve hint for extern functions (example: `from::foo to::foo`)")]
    extern_function_hints: Vec<String>,
    #[arg(long, num_args = 2, value_names = ["FROM", "TO"], help = "Resolve hint for extern static variables (example: `from::foo to::foo`)")]
    extern_static_hints: Vec<String>,
    #[arg(long, num_args = 2, value_names = ["FROM", "TO"], help = "Resolve hint for extern types (example: `from::foo to::foo`)")]
    extern_type_hints: Vec<String>,

    // Simpl
    #[arg(
        long,
        help = "Keep local initializers even when overwritten before use"
    )]
    simpl_keep_initializers: bool,

    // Unsafe
    #[arg(long, help = "Keep names on unused parameters and retained locals")]
    unsafe_keep_binding_names: bool,
    #[arg(long, help = "Remove unused items")]
    unsafe_remove_unused: bool,
    #[arg(long, help = "Remove no_mangle attributes")]
    unsafe_remove_no_mangle: bool,
    #[arg(long, help = "Remove extern \"C\" annotations")]
    unsafe_remove_extern_c: bool,
    #[arg(long, help = "Replace `pub` with `pub(crate)`")]
    unsafe_replace_pub: bool,

    // Bin
    #[arg(
        long,
        value_delimiter = ',',
        help = "Main function to ignore when adding bin files"
    )]
    bin_ignore: Vec<String>,
    #[arg(
        long,
        help = "Name of the binary. Works only when there is a single main function."
    )]
    bin_name: Option<String>,

    // Andersen
    #[arg(long, help = "Use optimized MIR for points-to analysis")]
    andersen_use_optimized_mir: bool,

    // Union
    #[arg(long, value_delimiter = ',', help = "Target unions to replace")]
    union_target: Vec<String>,

    // OutParam
    #[arg(long, value_parser = max_sensitivity_in_range, help = "Maximum number of states at loop heads")]
    outparam_max_loop_head_states: Option<usize>,
    #[arg(
        long,
        help = "Check aliasing of function parameters with global variables"
    )]
    outparam_check_global_alias: bool,
    #[arg(long, help = "Check aliasing of function parameters with each other")]
    outparam_check_param_alias: bool,
    #[arg(long, help = "Disable widening in the analysis")]
    outparam_no_widening: bool,
    #[arg(
        long,
        help = "Enable simplification during output parameter transformation"
    )]
    outparam_simplify: bool,
    #[arg(long, help = "File containing the result of output parameter analysis")]
    outparam_analysis_file: Option<PathBuf>,
    #[arg(
        long,
        help = "Print the analysis times for the n functions with the longest times."
    )]
    outparam_function_times: Option<usize>,
    #[arg(
        long,
        value_delimiter = ',',
        help = "Print analysis results of the specified functions"
    )]
    outparam_print_functions: Vec<String>,
    #[arg(long, help = "File to write transformed function paths to")]
    outparam_transformed_fns_file: Option<PathBuf>,

    // Unexpand
    #[arg(
        long,
        help = "Use `print!` or `eprint!` instead of `write!` if possible"
    )]
    unexpand_use_print: bool,

    // Pointer
    #[arg(
        long,
        help = "Enable verbose ownership solver output for the pointer pass"
    )]
    pointer_verbose: bool,
    #[arg(
        long,
        value_name = "cadical|z3",
        help = "Solver of the ownership analysis for the pointer pass (default: cadical)"
    )]
    pointer_solver: Option<pointer_replacer::OwnershipSolver>,
    #[arg(long, help = "Skip the pointer pass's preprocessing rewrites")]
    pointer_skip_preprocessing: bool,
    #[arg(
        long,
        help = "Keep reused pointer locals intact during pointer-epoch-split"
    )]
    pointer_skip_reused_locals: bool,
    #[arg(
        long,
        help = "Keep separate input and output parameters for in-place record updates"
    )]
    pointer_skip_in_place: bool,
    #[arg(
        long,
        help = "Skip Andersen analysis and the pointer preprocessing rewrites that require it"
    )]
    pointer_skip_andersen: bool,
    #[arg(short, long, help = "Enable verbose output")]
    verbose: bool,
    #[arg(long, value_delimiter = ',', help = "Transformation passes to run")]
    pass: Vec<Pass>,
    #[arg(long, help = "Analysis to run")]
    analysis: Option<Analysis>,
    #[arg(long, help = "Path to the configuration file")]
    config: Option<PathBuf>,
    #[arg(long, help = "File containing the result of points-to analysis")]
    points_to_file: Option<PathBuf>,
    #[arg(long, value_delimiter = ',', help = "Names of functions exposed to C")]
    c_exposed_fn: Vec<String>,
    #[arg(
        long,
        help = "Write the pointer-bo pass's emission receipt to this file"
    )]
    bo_receipt: Option<PathBuf>,
    #[arg(
        long,
        value_name = "SECS",
        value_parser = clap::value_parser!(u32).range(1..=4_294_967),
        help = "Per-query z3 budget of the pointer-bo pass in seconds (default 600); outranks CRAT_BO_QUERY_TIMEOUT_MS"
    )]
    bo_query_timeout: Option<u32>,

    #[arg(long, help = "Enable in-place transformation of the input directory")]
    inplace: bool,
    #[arg(short, long, help = "Path to the output directory")]
    output: Option<PathBuf>,
    #[arg(short, long, help = "Path to the analysis output file")]
    analysis_output: Option<PathBuf>,
    #[arg(short, long, help = "Path to the log file")]
    log_file: Option<PathBuf>,
    #[arg(help = "Path to the input directory containing Cargo.toml")]
    input: PathBuf,
}

#[derive(Clone, Debug, ValueEnum, Deserialize)]
#[clap(rename_all = "lower")]
#[serde(rename_all = "lowercase")]
enum Pass {
    Expand,
    Preprocess,
    Prepare,
    Extern,
    Unsafe,
    Unexpand,
    Split,
    Bin,
    Check,
    Format,
    Interface,
    Libc,
    OutParam,
    Lock,
    Union,
    Void,
    Punning,
    Enum,
    Io,
    Pointer,
    #[value(name = "pointer-bo")]
    #[serde(rename = "pointer-bo")]
    PointerBo,
    #[value(name = "pointer-struct-arrays")]
    #[serde(rename = "pointer-struct-arrays")]
    PointerStructArrays,
    #[value(name = "pointer-struct-param-fields")]
    #[serde(rename = "pointer-struct-param-fields")]
    PointerStructParamFields,
    #[value(name = "pointer-epoch-split")]
    #[serde(rename = "pointer-epoch-split")]
    PointerEpochSplit,
    #[value(name = "pointer-array-local-provenance")]
    #[serde(rename = "pointer-array-local-provenance")]
    PointerArrayLocalProvenance,
    Static,
    Simpl,
}

#[derive(Clone, Debug, ValueEnum, Deserialize)]
#[clap(rename_all = "lower")]
#[serde(rename_all = "lowercase")]
enum Analysis {
    Andersen,
    OutParam,
}

#[derive(Debug, Default, Deserialize)]
struct Config {
    #[serde(default)]
    expand: expander::Config,
    #[serde(default)]
    r#extern: extern_resolver::Config,
    #[serde(default)]
    simpl: simplifier::Config,
    #[serde(default)]
    r#unsafe: unsafe_resolver::Config,
    #[serde(default)]
    bin: bin_file_adder::Config,
    #[serde(default)]
    r#union: union_replacer::Config,
    #[serde(default)]
    outparam: outparam_replacer::Config,
    #[serde(default)]
    interface: interface_fixer::Config,
    #[serde(default)]
    unexpand: unexpander::Config,
    #[serde(default)]
    pointer: pointer_replacer::Config,
    #[serde(default, rename = "pointer-bo")]
    pointer_bo: pointer_replacer_bo::Config,
    #[serde(default)]
    andersen: points_to::andersen::Config,
    #[serde(default)]
    punning: union_replacer::punning::Config,

    #[serde(default)]
    c_exposed_fns: Vec<String>,

    #[serde(default)]
    verbose: bool,
    #[serde(default)]
    passes: Vec<Pass>,
    analysis: Option<Analysis>,
    #[serde(default)]
    inplace: bool,
    log_file: Option<PathBuf>,
    output: Option<PathBuf>,
    analysis_output: Option<PathBuf>,
}

fn publish_library_dependencies(
    dir: &std::path::Path,
    proctor_libc: bool,
    xj_scanf: bool,
    dns_lookup: bool,
) {
    if dns_lookup {
        utils::dependency::ensure_crates_io_dependency(
            &dir.join("Cargo.toml"),
            "dns-lookup",
            "4.0.2",
        )
        .unwrap();
    }
    if proctor_libc {
        utils::dependency::ensure_crates_io_dependency(
            &dir.join("Cargo.toml"),
            "proctor-libc",
            "0.6.0",
        )
        .unwrap();
    }
    if xj_scanf {
        utils::dependency::ensure_crates_io_dependency(
            &dir.join("Cargo.toml"),
            "xj_scanf",
            "0.3.0",
        )
        .unwrap();
    }
}

fn publish_unix_dependencies(dir: &Path, nix: bool, features: &[&str], rustix: &[&str]) {
    if nix || !features.is_empty() {
        utils::dependency::ensure_crates_io_dependency_with_features(
            &dir.join("Cargo.toml"),
            "nix",
            "0.31.3",
            features,
        )
        .unwrap();
    }
    if !rustix.is_empty() {
        utils::dependency::ensure_crates_io_dependency_with_features(
            &dir.join("Cargo.toml"),
            "rustix",
            "1",
            rustix,
        )
        .unwrap();
    }
}

fn main() {
    let args = Args::parse();

    let mut config = args
        .config
        .map(|path| {
            let content = fs::read_to_string(path).unwrap();
            toml::from_str::<Config>(&content).unwrap()
        })
        .unwrap_or_default();
    config.c_exposed_fns.extend(args.c_exposed_fn);
    config.verbose |= args.verbose;
    config.inplace |= args.inplace;
    config.pointer.verbose |= args.pointer_verbose;
    config.pointer.skip_andersen |= args.pointer_skip_andersen;
    config.pointer.skip_reused_locals |= args.pointer_skip_reused_locals;
    config.pointer.skip_in_place |= args.pointer_skip_in_place;
    if let Some(solver) = args.pointer_solver {
        config.pointer.solver = solver;
    }
    config.passes.extend(args.pass);
    if args.analysis.is_some() {
        config.analysis = args.analysis;
    }
    if args.output.is_some() {
        config.output = args.output;
    }
    if args.analysis_output.is_some() {
        config.analysis_output = args.analysis_output;
    }

    if config.passes.is_empty() && config.analysis.is_none() {
        eprintln!("No passes or analysis specified");
        std::process::exit(1);
    }

    if !config.passes.is_empty() && config.analysis.is_some() {
        eprintln!("Cannot run analysis and passes at the same time");
        std::process::exit(1);
    }

    if let Some(log) = args.log_file.or(config.log_file) {
        let log_file = File::create(log).unwrap();
        tracing_subscriber::fmt()
            .with_max_level(tracing::Level::INFO)
            .without_time()
            .with_ansi(false)
            .with_level(false)
            .with_writer(log_file)
            .init();
    }

    config.expand.keep_allows |= args.expand_keep_allows;

    if args.extern_cmake_reply_index_file.is_some() {
        config.r#extern.cmake_reply_index_file = args.extern_cmake_reply_index_file;
    }
    if args.extern_build_dir.is_some() {
        config.r#extern.build_dir = args.extern_build_dir;
    }
    if args.extern_source_dir.is_some() {
        config.r#extern.source_dir = args.extern_source_dir;
    }
    config.r#extern.ignore_return_type |= args.extern_ignore_return_type;
    config.r#extern.ignore_param_type |= args.extern_ignore_param_type;
    config.r#extern.choose_arbitrary |= args.extern_choose_arbitrary;
    for args in args.extern_function_hints.chunks(2) {
        let [from, to] = args else { panic!() };
        config
            .r#extern
            .function_hints
            .push(extern_resolver::LinkHint::new(from.clone(), to.clone()));
    }
    for args in args.extern_static_hints.chunks(2) {
        let [from, to] = args else { panic!() };
        config
            .r#extern
            .static_hints
            .push(extern_resolver::LinkHint::new(from.clone(), to.clone()));
    }
    for args in args.extern_type_hints.chunks(2) {
        let [from, to] = args else { panic!() };
        config
            .r#extern
            .type_hints
            .push(extern_resolver::LinkHint::new(from.clone(), to.clone()));
    }

    config.simpl.keep_initializers |= args.simpl_keep_initializers;

    config.r#unsafe.keep_binding_names |= args.unsafe_keep_binding_names;
    config.r#unsafe.remove_unused |= args.unsafe_remove_unused;
    config.r#unsafe.remove_no_mangle |= args.unsafe_remove_no_mangle;
    config.r#unsafe.remove_extern_c |= args.unsafe_remove_extern_c;
    config.r#unsafe.replace_pub |= args.unsafe_replace_pub;

    for arg in args.bin_ignore {
        config.bin.ignores.push(arg);
    }
    if args.bin_name.is_some() {
        config.bin.name = args.bin_name;
    }

    config.andersen.use_optimized_mir |= args.andersen_use_optimized_mir;

    for u in args.union_target {
        config.r#union.targets.insert(u);
    }
    if args.points_to_file.is_some() {
        config.r#union.points_to_file = args.points_to_file.clone();
    }

    if let Some(v) = args.outparam_max_loop_head_states {
        config.outparam.max_loop_head_states = v;
    }

    if config.outparam.max_loop_head_states == 0 {
        config.outparam.max_loop_head_states = usize::MAX;
    }

    config.outparam.check_global_alias |= args.outparam_check_global_alias;
    config.outparam.check_param_alias |= args.outparam_check_param_alias;
    config.outparam.no_widening |= args.outparam_no_widening;
    config.outparam.simplify |= args.outparam_simplify;

    config
        .outparam
        .print_functions
        .extend(args.outparam_print_functions);

    if args.outparam_function_times.is_some() {
        config.outparam.function_times = args.outparam_function_times;
    }
    if args.outparam_analysis_file.is_some() {
        config.outparam.analysis_file = args.outparam_analysis_file;
    }
    if args.outparam_transformed_fns_file.is_some() {
        config.outparam.transformed_fns_file = args.outparam_transformed_fns_file;
    }
    if args.points_to_file.is_some() {
        config.outparam.points_to_file = args.points_to_file;
    }

    config.unexpand.use_print |= args.unexpand_use_print;

    config
        .interface
        .c_exposed_fns
        .extend(config.c_exposed_fns.iter().cloned());
    config
        .r#unsafe
        .c_exposed_fns
        .extend(config.c_exposed_fns.iter().cloned());
    config
        .pointer
        .c_exposed_fns
        .extend(config.c_exposed_fns.iter().cloned());
    config
        .pointer_bo
        .c_exposed_fns
        .extend(config.c_exposed_fns.iter().cloned());
    config
        .andersen
        .c_exposed_fns
        .extend(config.c_exposed_fns.iter().cloned());
    config
        .outparam
        .c_exposed_fns
        .extend(config.c_exposed_fns.iter().cloned());
    config
        .punning
        .c_exposed_fns
        .extend(config.c_exposed_fns.iter().cloned());

    let bo_receipt = args.bo_receipt;
    let bo_query_timeout = args.bo_query_timeout;

    let dir = if !config.passes.is_empty() {
        if config.analysis_output.is_some() {
            eprintln!("Analysis output is not supported when running passes");
            std::process::exit(1);
        }
        if let Some(mut output) = config.output {
            output.push(args.input.file_name().unwrap());
            if output.exists() {
                if !output.is_dir() {
                    eprintln!("{output:?} is not a directory");
                    std::process::exit(1);
                }
                clear_dir(&output);
            } else if fs::create_dir(&output).is_err() {
                eprintln!("Cannot create {output:?}");
                std::process::exit(1);
            }
            copy_dir(&args.input, &output, true);
            output
        } else if config.inplace {
            args.input
        } else {
            eprintln!("Output directory should be specified when not running in-place");
            std::process::exit(1)
        }
    } else {
        if config.output.is_some() {
            eprintln!("Output directory is not supported when running analysis");
            std::process::exit(1);
        }
        if config.analysis_output.is_none() {
            eprintln!("Analysis output file should be specified when running analysis");
            std::process::exit(1);
        }
        args.input
    };

    let lib_path = utils::find_lib_path(&dir).unwrap_or_else(|e| {
        eprintln!("{e}");
        std::process::exit(1);
    });
    let file = dir.join(&lib_path);
    let executable = config.bin.name.is_some() || !config.bin.targets.is_empty();

    for pass in config.passes {
        if config.verbose {
            println!("{pass:?}");
        }
        match pass {
            Pass::Expand => {
                let s = run_compiler_on_path(&file, |tcx| expander::expand(config.expand, tcx))
                    .unwrap();
                let preserved_bins = explicit_bin_paths(&dir).unwrap_or_else(|error| {
                    eprintln!("{error}");
                    std::process::exit(1);
                });
                remove_rs_files(&dir, true, &preserved_bins);
                std::fs::write(&file, s).unwrap();
            }
            Pass::Extern => {
                let s = run_compiler_on_path(&file, |tcx| {
                    extern_resolver::resolve_extern(&config.r#extern, tcx)
                })
                .unwrap();
                std::fs::write(&file, s).unwrap();
            }
            Pass::Unsafe => {
                let s = run_compiler_on_path(&file, |tcx| {
                    unsafe_resolver::resolve_unsafe_with_executable_scope(
                        &config.r#unsafe,
                        tcx,
                        executable,
                    )
                })
                .unwrap();
                std::fs::write(&file, s).unwrap();
            }
            Pass::Preprocess => {
                let s = run_compiler_on_path(&file, |tcx| {
                    preprocessor::preprocess_with_executable_scope(tcx, executable)
                })
                .unwrap();
                std::fs::write(&file, s).unwrap();
            }
            Pass::Prepare => {
                let manifest = dir.join("Cargo.toml");
                match run_compiler_on_path(&file, preparer::prepare) {
                    Ok(Ok(result)) => {
                        if let Err(error) = result.publish(&file, &manifest) {
                            eprintln!("{error}");
                            std::process::exit(1);
                        }
                    }
                    Ok(Err(error)) => {
                        eprintln!("prepare failed: {error}");
                        std::process::exit(1);
                    }
                    Err(error) => {
                        error.raise();
                    }
                }
            }
            Pass::Unexpand => {
                let s =
                    run_compiler_on_path(&file, |tcx| unexpander::unexpand(config.unexpand, tcx))
                        .unwrap();
                std::fs::write(&file, s).unwrap();
            }
            Pass::Split => {
                run_compiler_on_path(&file, |_| splitter::split(&dir, &lib_path)).unwrap();
            }
            Pass::Bin => {
                run_compiler_on_path(&file, |tcx| {
                    bin_file_adder::add_bin_files(&dir, &config.bin, tcx)
                })
                .unwrap();
            }
            Pass::Check => {
                run_compiler_on_path(&file, utils::type_check).unwrap();
            }
            Pass::Format => {
                run_compiler_on_path(&file, formatter::format).unwrap();
            }
            Pass::Interface => {
                let mut icfg = config.interface.clone();
                let field_spec_path = dir.join("field_spec_map.json");
                if let Ok(text) = std::fs::read_to_string(&field_spec_path) {
                    icfg.field_spec = serde_json::from_str(&text).unwrap();
                }
                let s =
                    run_compiler_on_path(&file, |tcx| interface_fixer::fix_interfaces(&icfg, tcx))
                        .unwrap();
                std::fs::write(&file, s).unwrap();
            }
            Pass::Libc => {
                let res = run_compiler_on_path(&file, |tcx| {
                    libc_replacer::replace_libc_with_exports(tcx, &config.c_exposed_fns)
                })
                .unwrap();
                publish_library_dependencies(&dir, res.proctor_libc, res.xj_scanf, false);
                let mut features = vec![];
                if res.nix {
                    features.push("user");
                }
                if res.nix_process {
                    features.push("process");
                }
                if res.nix_signal {
                    features.push("signal");
                }
                if res.nix_resource {
                    features.push("resource");
                }
                publish_unix_dependencies(&dir, res.nix, &features, &res.rustix_features);
                if res.regex {
                    utils::dependency::ensure_crates_io_dependency(
                        &dir.join("Cargo.toml"),
                        "regex",
                        "1",
                    )
                    .unwrap();
                }
                if res.fastrand {
                    utils::dependency::ensure_crates_io_dependency(
                        &dir.join("Cargo.toml"),
                        "fastrand",
                        "2",
                    )
                    .unwrap();
                }
                std::fs::write(&file, res.code).unwrap();
                if res.bytemuck_derive {
                    utils::bytemuck::ensure_bytemuck_with_derive(&dir);
                } else if res.bytemuck && !utils::has_dependency(&dir, "bytemuck") {
                    utils::add_dependency(&dir, "bytemuck", "1.24.0");
                }
            }
            Pass::OutParam => {
                let res = run_compiler_on_path(&file, |tcx| {
                    outparam_replacer::transform::transform(tcx, &config.outparam, config.verbose)
                })
                .unwrap();
                std::fs::write(&file, res).unwrap();
            }
            Pass::Lock => {
                todo!()
            }
            Pass::Union => {
                let _res = run_compiler_on_path(&file, |tcx| {
                    union_replacer::tag_analysis::analyze(&config.r#union, config.verbose, tcx)
                })
                .unwrap();
            }
            Pass::Void => {
                let code = run_compiler_on_path(&file, |tcx| {
                    void_replacer::recover(tcx, &config.c_exposed_fns)
                })
                .unwrap();
                if let Some(code) = code {
                    std::fs::write(&file, code).unwrap();
                }
            }
            Pass::Punning => {
                let had_bytemuck = utils::has_dependency(&dir, "bytemuck");
                let res = run_compiler_on_path(&file, |tcx| {
                    union_replacer::punning::replace_unions(tcx, config.verbose, &config.punning)
                })
                .unwrap();

                if res.needs_bytemuck {
                    // ensure that bytemuck with derive feature is added if needed
                    // i.e. bytemuck = { version = "1.24.0", features = ["derive", "min_const_generics"] }
                    union_replacer::punning::utils::ensure_bytemuck_with_derive(&dir);
                } else if !had_bytemuck {
                    // remove the dependency if it is unnecessary
                    utils::remove_dependency(&dir, "bytemuck");
                }

                std::fs::write(&file, res.code).unwrap();
            }
            Pass::Enum => {
                let s = run_compiler_on_path(&file, enum_replacer::replace_enums).unwrap();
                std::fs::write(&file, s).unwrap();
            }
            Pass::Io => {
                let res = run_compiler_on_path(&file, io_replacer::replace_io).unwrap();
                publish_library_dependencies(
                    &dir,
                    res.dependencies.proctor_libc.get(),
                    res.dependencies.xj_scanf.get(),
                    res.dependencies.dns_lookup.get(),
                );
                std::fs::write(&file, res.code).unwrap();
                let deps = &res.dependencies;
                publish_unix_dependencies(
                    &dir,
                    deps.nix,
                    if deps.nix_fs { &["fs"] } else { &[] },
                    &deps.rustix_features,
                );
                if deps.socket2 {
                    utils::dependency::ensure_crates_io_dependency_with_features(
                        &dir.join("Cargo.toml"),
                        "socket2",
                        "0.6.3",
                        &["all"],
                    )
                    .unwrap();
                }
                if res.dependencies.tempfile.get() {
                    utils::add_dependency(&dir, "tempfile", "3.19.1");
                }
                if deps.bytemuck_derive {
                    utils::bytemuck::ensure_bytemuck_with_derive(&dir);
                } else if res.dependencies.bytemuck.get()
                    && !utils::has_dependency(&dir, "bytemuck")
                {
                    utils::add_dependency(&dir, "bytemuck", "1.24.0");
                }
            }
            Pass::PointerStructArrays
            | Pass::PointerStructParamFields
            | Pass::PointerEpochSplit
            | Pass::PointerArrayLocalProvenance => {
                run_pointer_preprocessing(pass, &file, &dir, &config.pointer);
            }
            Pass::Pointer => {
                if !args.pointer_skip_preprocessing {
                    for preprocessing in [
                        Pass::PointerStructArrays,
                        Pass::PointerStructParamFields,
                        Pass::PointerEpochSplit,
                        Pass::PointerArrayLocalProvenance,
                    ] {
                        run_pointer_preprocessing(preprocessing, &file, &dir, &config.pointer);
                    }
                }
                let ((s, bytemuck), globals) = run_compiler_on_path(&file, |tcx| {
                    (
                        pointer_replacer::replace_local_borrows(&config.pointer, tcx),
                        pointer_replacer::has_global_array_candidates(tcx),
                    )
                })
                .unwrap();
                std::fs::write(&file, s).unwrap();
                // Use the rewritten signatures, fields and cursor constructors.
                let mut needs_runtime = bytemuck.needs_runtime();
                if globals
                    && let Some((s, runtime)) =
                        run_compiler_on_path(&file, pointer_replacer::rewrite_global_arrays)
                            .unwrap()
                {
                    std::fs::write(&file, s).unwrap();
                    needs_runtime |= runtime;
                }
                if bytemuck.needs_derive() {
                    utils::bytemuck::ensure_bytemuck_with_derive(&dir);
                } else if needs_runtime && !utils::has_dependency(&dir, "bytemuck") {
                    utils::add_dependency(&dir, "bytemuck", "1.24.0");
                }
            }
            Pass::PointerBo => {
                // Relay main/388 O2 (R1386-1): the flag's budget: the flag > the variable > 600 s.
                if let Some(secs) = bo_query_timeout {
                    let ms =
                        pointer_replacer_bo::query_timeout_env_value(secs).unwrap_or_else(|e| {
                            eprintln!("{e}");
                            std::process::exit(2);
                        });
                    // Safety: the driver's main thread, before the analysis starts any thread; nothing
                    // reads the environment concurrently.
                    unsafe { std::env::set_var("CRAT_BO_QUERY_TIMEOUT_MS", ms) };
                }
                let receipt = pointer_replacer_bo::rewrite_bo(
                    &file,
                    config.pointer_bo.c_exposed_fns.iter().cloned(),
                )
                .unwrap_or_else(|e| {
                    eprintln!("{e}");
                    std::process::exit(1);
                });
                println!("{}", receipt.summary());
                if let Some(path) = &bo_receipt {
                    std::fs::write(path, receipt.render()).unwrap();
                }
            }
            Pass::Static => {
                let s = run_compiler_on_path(&file, static_replacer::replace_static).unwrap();
                std::fs::write(&file, s).unwrap();
            }
            Pass::Simpl => {
                let s = run_compiler_on_path(&file, |tcx| simplifier::simplify(config.simpl, tcx))
                    .unwrap();
                std::fs::write(&file, s).unwrap();
            }
        }
    }

    if let Some(analysis) = config.analysis {
        if config.verbose {
            println!("{analysis:?}");
        }
        let analysis_output = config.analysis_output.unwrap();
        match analysis {
            Analysis::Andersen => {
                run_compiler_on_path(&file, |tcx| {
                    let solutions = points_to::andersen::run_analysis(&config.andersen, tcx);
                    let file = std::fs::File::create(analysis_output).unwrap();
                    let file = std::io::BufWriter::new(file);
                    points_to::andersen::write_solutions(file, &solutions).unwrap();
                })
                .unwrap();
            }
            Analysis::OutParam => {
                run_compiler_on_path(&file, |tcx| {
                    let res = outparam_replacer::ai::analysis::analyze(
                        &config.outparam,
                        config.verbose,
                        tcx,
                    )
                    .0;
                    let fns = res
                        .iter()
                        .filter(|(_, res)| !res.output_params.is_empty())
                        .count();
                    let musts = res
                        .values()
                        .map(|res| res.output_params.iter().filter(|p| p.must).count())
                        .sum::<usize>();
                    let mays = res
                        .values()
                        .map(|res| res.output_params.iter().filter(|p| !p.must).count())
                        .sum::<usize>();
                    println!("{fns} {musts} {mays}");

                    outparam_replacer::ai::analysis::write_analysis_result(&analysis_output, &res);
                })
                .unwrap();
            }
        }
    }
}

fn run_pointer_preprocessing(
    pass: Pass,
    file: &Path,
    dir: &Path,
    config: &pointer_replacer::Config,
) {
    let (source, changed) = match pass {
        Pass::PointerStructArrays
        | Pass::PointerStructParamFields
        | Pass::PointerArrayLocalProvenance
            if config.skip_andersen =>
        {
            return;
        }
        Pass::PointerStructArrays => run_compiler_on_path(file, |tcx| {
            pointer_replacer::rewrite_struct_arrays(config, tcx)
        })
        .unwrap(),
        Pass::PointerStructParamFields => {
            let (source, changed, field_specs) = run_compiler_on_path(file, |tcx| {
                pointer_replacer::rewrite_struct_param_fields(config, tcx)
            })
            .unwrap();
            if !field_specs.is_empty() {
                // Preserve earlier specialization records when a rerun finds no new fields.
                std::fs::write(
                    dir.join("field_spec_map.json"),
                    serde_json::to_string_pretty(&field_specs).unwrap(),
                )
                .unwrap();
            }
            (source, changed)
        }
        Pass::PointerEpochSplit => run_compiler_on_path(file, |tcx| {
            pointer_replacer::rewrite_epoch_split(config, tcx)
        })
        .unwrap(),
        Pass::PointerArrayLocalProvenance => run_compiler_on_path(file, |tcx| {
            pointer_replacer::rewrite_array_local_provenance(config, tcx)
        })
        .unwrap(),
        _ => unreachable!("expected a pointer preprocessing pass"),
    };
    if changed {
        std::fs::write(file, source).unwrap();
    }
}

fn clear_dir(path: &Path) {
    for entry in fs::read_dir(path).unwrap() {
        let entry_path = entry.unwrap().path();
        if entry_path.is_dir() {
            let name = entry_path.file_name().unwrap();
            if name != "target" {
                fs::remove_dir_all(entry_path).unwrap();
            }
        } else {
            fs::remove_file(entry_path).unwrap();
        }
    }
}

fn explicit_bin_paths(crate_root: &Path) -> Result<HashSet<PathBuf>, String> {
    let manifest_path = crate_root.join("Cargo.toml");
    let manifest = fs::read_to_string(&manifest_path)
        .map_err(|error| format!("cannot read {}: {error}", manifest_path.display()))?;
    let manifest: toml::Value = toml::from_str(&manifest)
        .map_err(|error| format!("cannot parse {}: {error}", manifest_path.display()))?;
    let mut paths = HashSet::new();
    let Some(bins) = manifest.get("bin").and_then(toml::Value::as_array) else {
        return Ok(paths);
    };
    for bin in bins {
        let Some(path) = bin.get("path") else {
            continue;
        };
        let path = path
            .as_str()
            .ok_or_else(|| "explicit [[bin]].path must be a string".to_owned())?;
        let path = normalize_in_crate_path(Path::new(path))?;
        paths.insert(crate_root.join(path));
    }
    Ok(paths)
}

fn normalize_in_crate_path(path: &Path) -> Result<PathBuf, String> {
    if path.is_absolute() {
        return Err(format!(
            "explicit [[bin]].path must be relative: {}",
            path.display()
        ));
    }
    let mut normalized = PathBuf::new();
    for component in path.components() {
        match component {
            Component::CurDir => {}
            Component::Normal(component) => normalized.push(component),
            Component::ParentDir => {
                if !normalized.pop() {
                    return Err(format!(
                        "explicit [[bin]].path escapes the crate root: {}",
                        path.display()
                    ));
                }
            }
            Component::RootDir | Component::Prefix(_) => unreachable!(),
        }
    }
    if normalized.as_os_str().is_empty() {
        return Err("explicit [[bin]].path must name a source file".to_owned());
    }
    Ok(normalized)
}

fn remove_rs_files(path: &Path, root: bool, preserved: &HashSet<PathBuf>) {
    for entry in fs::read_dir(path).unwrap() {
        let entry_path = entry.unwrap().path();
        let name = entry_path.file_name().unwrap();
        if root && (name == "target" || name == "build.rs") {
            continue;
        }
        if preserved.contains(&entry_path) {
            continue;
        }
        let file_type = fs::symlink_metadata(&entry_path).unwrap().file_type();
        if file_type.is_dir() && !file_type.is_symlink() {
            remove_rs_files(&entry_path, false, preserved);
            if fs::read_dir(&entry_path).unwrap().next().is_none() {
                fs::remove_dir(entry_path).unwrap();
            }
        } else if name.to_str().unwrap().ends_with(".rs") {
            fs::remove_file(entry_path).unwrap();
        }
    }
}

fn copy_dir(src: &Path, dst: &Path, root: bool) {
    for entry in fs::read_dir(src).unwrap() {
        let src_path = entry.unwrap().path();
        let name = src_path.file_name().unwrap();
        let dst_path = dst.join(name);
        if src_path.is_file() {
            fs::copy(src_path, dst_path).unwrap();
        } else if src_path.is_dir() && (!root || name != "target") {
            fs::create_dir(&dst_path).unwrap();
            copy_dir(&src_path, &dst_path, false);
        }
    }
}

fn max_sensitivity_in_range(s: &str) -> Result<usize, String> {
    let m: usize = s
        .parse()
        .map_err(|_| "max_loop_head_states must be a positive integer".to_string())?;
    if m == 0 {
        Err("max_loop_head_states must be greater than 0".to_string())
    } else {
        Ok(m)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Relay main/388 O2 (R1386-1, R3): `--bo-query-timeout` takes whole seconds 1..=4,294,967; 0, a
    /// non-number and a value whose milliseconds would overflow a `u32` are refused at parse time.
    #[test]
    fn r1386_bo_query_timeout_parses_seconds_in_range() {
        let parse =
            |value: &str| Args::try_parse_from(["crat", "--bo-query-timeout", value, "input"]);
        assert_eq!(parse("600").unwrap().bo_query_timeout, Some(600));
        assert_eq!(parse("1").unwrap().bo_query_timeout, Some(1));
        assert_eq!(parse("4294967").unwrap().bo_query_timeout, Some(4_294_967));
        assert!(parse("0").is_err());
        assert!(parse("ten").is_err());
        assert!(parse("4294968").is_err());
        assert_eq!(
            Args::try_parse_from(["crat", "input"])
                .unwrap()
                .bo_query_timeout,
            None,
            "unset: the variable, the file or 600 s decide"
        );
    }

    #[test]
    fn keep_initializers_and_binding_names_are_opt_in() {
        let defaults = Args::try_parse_from(["crat", "input"]).unwrap();
        assert!(!defaults.simpl_keep_initializers);
        assert!(!defaults.unsafe_keep_binding_names);

        let args = Args::try_parse_from([
            "crat",
            "--simpl-keep-initializers",
            "--unsafe-keep-binding-names",
            "input",
        ])
        .unwrap();
        assert!(args.simpl_keep_initializers);
        assert!(args.unsafe_keep_binding_names);

        let config: Config = toml::from_str(
            "[simpl]\nkeep_initializers = true\n[unsafe]\nkeep_binding_names = true",
        )
        .unwrap();
        assert!(config.simpl.keep_initializers);
        assert!(config.r#unsafe.keep_binding_names);
        assert!(!config.r#unsafe.remove_unused);
    }

    #[test]
    fn pointer_skips_are_opt_in() {
        let defaults = Args::try_parse_from(["crat", "--pass", "pointer", "input"]).unwrap();
        assert!(!defaults.pointer_skip_andersen);
        assert!(!defaults.pointer_skip_reused_locals);
        assert!(!defaults.pointer_skip_in_place);

        let args = Args::try_parse_from([
            "crat",
            "--pass",
            "pointer",
            "--pointer-skip-preprocessing",
            "--pointer-skip-andersen",
            "--pointer-skip-reused-locals",
            "--pointer-skip-in-place",
            "input",
        ])
        .unwrap();
        assert!(args.pointer_skip_andersen);
        assert!(args.pointer_skip_reused_locals);
        assert!(args.pointer_skip_in_place);
        assert!(args.pointer_skip_preprocessing);
    }

    /// S15 (the user's word in main's session 11-04: "pointer bo 로 하자"): `pointer` and `[pointer]` are
    /// master's pass again; the borrow/ownership pass is `pointer-bo`, read from `[pointer-bo]`.
    #[test]
    fn s15_pointer_is_masters_pass_and_the_new_one_is_pointer_bo() {
        let pass =
            |name: &str| Args::try_parse_from(["crat", "--pass", name, "input"]).map(|a| a.pass);
        assert!(matches!(pass("pointer").unwrap()[..], [Pass::Pointer]));
        assert!(matches!(pass("pointer-bo").unwrap()[..], [Pass::PointerBo]));
        assert!(pass("pointer-old").is_err());
        let config: Config = toml::from_str(
            "passes = [\"pointer\", \"pointer-bo\"]\n\
             [pointer]\nc_exposed_fns = []\nverbose = true\n\
             [pointer-bo]\nc_exposed_fns = [\"f\"]\n",
        )
        .unwrap();
        assert!(matches!(
            config.passes[..],
            [Pass::Pointer, Pass::PointerBo]
        ));
        assert!(config.pointer.verbose);
        assert!(config.pointer_bo.c_exposed_fns.contains("f"));
    }
}
