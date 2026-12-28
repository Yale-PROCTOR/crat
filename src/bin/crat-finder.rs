#![feature(rustc_private)]

extern crate rustc_driver;
extern crate rustc_interface;
extern crate rustc_middle;
extern crate rustc_span;

use std::{
    collections::BTreeSet,
    env,
    path::{Path, PathBuf},
    process::{self, Command},
};

use clap::{Parser, ValueEnum};
use serde::Serialize;
use utils::compilation::run_compiler_on_path;

#[derive(Parser)]
#[command(version)]
struct Args {
    #[arg(long, help = "Show spans for unsafe operations")]
    unsafe_show_spans: bool,

    #[arg(help = "Finder to run")]
    finder: Finder,

    #[arg(help = "Path to the input directory containing Cargo.toml")]
    input: PathBuf,
}

#[derive(Clone, Debug, ValueEnum)]
#[clap(rename_all = "lower")]
enum Finder {
    Example,
    Macro,
    Mapper,
    Mir,
    #[value(
        name = "restricted-types",
        help = "Check Cargo targets for NonNull and MaybeUninit"
    )]
    RestrictedTypes,
    Unsafe,
    Void,
}

fn main() {
    if env::var_os("CRAT_RESTRICTED_TYPES_DRIVER").is_some() {
        let mut args: Vec<_> = env::args().skip(1).collect();
        if let Ok(sysroot) = env::var("SYSROOT")
            && !args.iter().any(|arg| arg == "--sysroot")
        {
            args.extend(["--sysroot".to_owned(), sysroot]);
        }
        process::exit(rustc_driver::catch_with_exit_code(|| {
            rustc_driver::run_compiler(&args, &mut RestrictedTypes);
        }));
    }
    let args = Args::parse();
    if matches!(args.finder, Finder::RestrictedTypes) {
        return check_restricted_types(&args.input);
    }
    let lib_path = utils::find_lib_path(&args.input).unwrap_or_else(|e| {
        eprintln!("{e}");
        std::process::exit(1);
    });
    let file = args.input.join(&lib_path);
    match args.finder {
        Finder::Example => {
            run_compiler_on_path(&file, finders::example::run).unwrap();
        }
        Finder::Macro => {
            run_compiler_on_path(&file, finders::macro_finder::find_macros).unwrap();
        }
        Finder::Mapper => {
            run_compiler_on_path(&file, |tcx| {
                finders::mapper::run(&args.input, &lib_path, true, tcx)
            })
            .unwrap();
        }
        Finder::Mir => {
            run_compiler_on_path(&file, finders::mir::run).unwrap();
        }
        Finder::RestrictedTypes => unreachable!(),
        Finder::Unsafe => {
            run_compiler_on_path(&file, |tcx| {
                finders::unsafe_finder::find_unsafe(args.unsafe_show_spans, tcx)
            })
            .unwrap();
        }
        Finder::Void => {
            let findings = run_compiler_on_path(&file, finders::void_finder::find_void).unwrap();
            println!("{}", serde_json::to_string(&findings).unwrap());
        }
    }
}

// Use Cargo's actual crate roots, dependencies and cfgs, including binary targets
// that the library-oriented finders never see. Do not inspect dependency crates.
struct RestrictedTypes;

const RESTRICTED: &str = "crat-finder restricted type: ";

impl rustc_driver::Callbacks for RestrictedTypes {
    fn config(&mut self, config: &mut rustc_interface::interface::Config) {
        // Cargo replays cached diagnostics. Recheck when the finder itself changes.
        config.psess_created = Some(Box::new(|psess| {
            let path = env::current_exe().unwrap();
            psess
                .file_depinfo
                .borrow_mut()
                .insert(rustc_span::Symbol::intern(&path.to_string_lossy()));
        }));
    }

    fn after_analysis<'tcx>(
        &mut self,
        _: &rustc_interface::interface::Compiler,
        tcx: rustc_middle::ty::TyCtxt<'tcx>,
    ) -> rustc_driver::Compilation {
        for (span, name) in finders::restricted_types::find(tcx) {
            // Keep checking the binaries even when the library has findings.
            tcx.dcx().span_note(span, format!("{RESTRICTED}{name}"));
        }
        rustc_driver::Compilation::Continue
    }
}

fn check_restricted_types(input: &Path) {
    let output = Command::new("cargo")
        .args([
            "check",
            "--manifest-path",
            "Cargo.toml",
            "--message-format=json",
        ])
        .current_dir(input)
        .env("RUSTC_WORKSPACE_WRAPPER", env::current_exe().unwrap())
        .env("CRAT_RESTRICTED_TYPES_DRIVER", "1")
        .output()
        .expect("cannot run cargo check");
    #[derive(Ord, PartialOrd, Eq, PartialEq, Serialize)]
    struct Finding {
        file: String,
        line: u64,
        col: u64,
        r#type: String,
    }
    let mut findings = BTreeSet::new();
    for event in
        serde_json::Deserializer::from_slice(&output.stdout).into_iter::<serde_json::Value>()
    {
        let event = event.unwrap();
        let message = &event["message"];
        if message["level"] == "note"
            && let Some(name) = message["message"]
                .as_str()
                .and_then(|s| s.strip_prefix(RESTRICTED))
        {
            let span = &message["spans"][0];
            findings.insert(Finding {
                file: span["file_name"].as_str().unwrap().to_string(),
                line: span["line_start"].as_u64().unwrap(),
                col: span["column_start"].as_u64().unwrap(),
                r#type: name.to_string(),
            });
        } else if message["level"] == "error" {
            eprint!("{}", message["rendered"].as_str().unwrap_or_default());
        }
    }
    if !output.status.success() {
        eprint!("{}", String::from_utf8_lossy(&output.stderr));
        process::exit(1);
    }
    println!("{}", serde_json::to_string(&findings).unwrap());
}
