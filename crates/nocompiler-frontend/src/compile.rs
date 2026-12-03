//! `nocompiler compile`: C, C++ and Rust source in, type-checked (or proved) RV64 code out.
//!
//! The command line is defined here, next to the implementation (docs/typed/frontend.md,
//! "One command for source code"); `nocompiler compile ARGS` calls `main` with ARGS.
use crate::{Args, Frontend, Mode, RustArgs, clang::ClangArgs};
use clap::{CommandFactory, FromArgMatches, parser::ValueSource};
use std::{
    ffi::OsString,
    fs,
    path::{Path, PathBuf},
};

/// Exit codes shared with the rest of `nocompiler`.
pub mod exit {
    pub const OK: u8 = 0;
    /// A requested function was rejected, not checked, or (with `--prove`) not proved.
    pub const FAILED: u8 = 1;
    pub const USAGE: u8 = 2;
    pub const BAD_INPUT: u8 = 3;
}

const ABOUT: &str =
    "Build C, C++ or Rust source for RV64, generate its annotations and type-check the linked code";

const LONG_ABOUT: &str = "\
Build C, C++ or Rust source for RV64 (riscv64), generate the annotations from the compiler \
(MIR, LLVM IR) and the machine code, and type-check the linked code with the checker of \
`nocompiler safe check`. With --prove the Lean kernel also proves the checked functions.

Input:
  FILE.c                        C
  FILE.cpp, FILE.cc, FILE.cxx   C++ (several files are linked into one LLVM module)
  --bin NAME [--manifest-path Cargo.toml]
                                a binary of a Cargo project (Rust)

Output directory (-o DIR; default: nocompiler-out/ next to the first source file or the
Cargo.toml):
  linked.elf          the linked RV64 ELF the checker read
  annotated.s           the annotated assembly the checker read;
                        `nocompiler safe check DIR/annotated.s --image DIR/linked.elf`
                        checks it again
  report.json           per-function results, assumptions and the build record
  contracts.s, contracts.json, entry-contracts.json
                        the generated contracts and where each condition came from
  ledger.json           the checker's ledger
  Proof.lean, Proof.lean.certs.lean
                        with --prove: the Lean record and the proof module
The report defines the scope and assumptions of each result. Completed runs replace
managed files. Build failures and checker crashes preserve the previous results.

Stdout: the per-function lines of `nocompiler safe check` (a Rust function under the path
given to --function), then `NAME: not checked [STATUS] (REASON)` for each requested function
that did not reach the checker. With --prove, the `prove:` line of the kernel check.

Exit codes: 0 every requested function checked (with --prove: proved); 1 a function was
rejected, not checked or not proved; 2 bad usage; 3 bad input (an unreadable source, a failed
build or a failed checker run).";

#[derive(clap::Parser)]
#[command(name = "nocompiler compile", about = ABOUT, long_about = LONG_ABOUT)]
pub struct CompileCli {
    /// C or C++ translation units; repeat for several.
    #[arg(value_name = "FILE")]
    inputs: Vec<PathBuf>,
    /// Write the artifacts to DIR (see above). `--artifacts DIR` is the same.
    #[arg(short = 'o', long, value_name = "DIR", conflicts_with = "artifacts")]
    output: Option<PathBuf>,
    /// Also prove the checked functions in the Lean kernel.
    #[arg(long)]
    prove: bool,
    /// The target architecture. Only RV64 is supported.
    #[arg(long, value_name = "ARCH", default_value = "riscv64",
          value_parser = clap::builder::PossibleValuesParser::new(["riscv64"]))]
    target: String,
    #[command(flatten, next_help_heading = "Rust input (Cargo)")]
    rust: RustArgs,
    #[command(flatten, next_help_heading = "C and C++ input")]
    clang: ClangArgs,
    #[command(flatten, next_help_heading = "Annotations and checking")]
    common: Args,
}

/// Flags that only apply to one kind of input, by clap id.
const RUST_ONLY: &[&str] = &[
    "manifest_path",
    "package",
    "features",
    "no_default_features",
    "all_features",
    "locked",
    "profile",
    "no_mir_hints",
    "llvm_hints",
];
const CLANG_ONLY: &[&str] = &["link", "compiler", "include", "define"];

fn command() -> clap::Command {
    // `Args` makes `--bin` and `--source` required; here the input decides.
    CompileCli::command()
        .mut_arg("bin", |arg| {
            arg.required(false)
                .default_value("")
                .hide_default_value(true)
                .help("The Cargo binary target that contains the functions (selects Rust input)")
        })
        .mut_arg("source", |arg| {
            arg.required(false)
                .help("Same as a FILE argument")
        })
        .mut_arg("artifacts", |arg| arg.help("Same as -o DIR"))
        .mut_arg("checker", |arg| {
            arg.help("The typed checker (default: `nocompiler-typed`, else `nocompiler safe`, next to nocompiler)")
        })
        .mut_arg("lean_dir", |arg| arg.help("The Lean project for --prove (default: the checkout's or the installed one)"))
}

#[derive(Debug, PartialEq)]
pub enum Kind {
    C,
    Cpp,
    Rust,
}

const ACCEPTED: &str = "accepted inputs: FILE.c (C), FILE.cpp, FILE.cc or FILE.cxx (C++), \
                        or --bin NAME [--manifest-path Cargo.toml] (a Cargo project)";

/// The kind of one source file, by extension.
pub fn source_kind(path: &Path) -> Result<Kind, String> {
    let ext = path.extension().and_then(|e| e.to_str()).unwrap_or("");
    match ext {
        "c" => Ok(Kind::C),
        "cpp" | "cc" | "cxx" => Ok(Kind::Cpp),
        "s" | "S" => Err(format!(
            "{}: assembly is checked with `nocompiler safe check FILE.s`; {ACCEPTED}",
            path.display()
        )),
        "rs" => Err(format!(
            "{}: Rust is compiled from its Cargo project: --bin NAME [--manifest-path Cargo.toml]; {ACCEPTED}",
            path.display()
        )),
        _ => Err(format!(
            "{}: unknown input kind; {ACCEPTED}",
            path.display()
        )),
    }
}

/// The input kind of a command line: source files, or a Cargo project when `--bin` or
/// `--manifest-path` is given, but not both.
pub fn input_kind(sources: &[PathBuf], bin: bool, manifest: bool) -> Result<Kind, String> {
    match (sources.is_empty(), bin || manifest) {
        (true, false) => Err(format!("no input; {ACCEPTED}")),
        (false, true) => Err(format!(
            "both source files and a Cargo project (--bin/--manifest-path) are given; {ACCEPTED}"
        )),
        (true, true) if !bin => Err(format!(
            "a Cargo project needs --bin NAME, the binary to build; {ACCEPTED}"
        )),
        (true, true) => Ok(Kind::Rust),
        (false, false) => {
            let kinds = sources
                .iter()
                .map(|path| source_kind(path))
                .collect::<Result<Vec<_>, _>>()?;
            Ok(if kinds.contains(&Kind::Cpp) {
                Kind::Cpp
            } else {
                Kind::C
            })
        }
    }
}

// The manifest lists files committed by the previous run.
const MARKER: &str = ".nocompiler-compile";

fn publish(stage: &Path, dir: &Path, inputs: &[PathBuf]) -> crate::Result<()> {
    let lock = dir.join(".nocompiler-compile.lock");
    fs::OpenOptions::new()
        .write(true)
        .create_new(true)
        .open(&lock)?;
    let _lock = tempfile::TempPath::try_from_path(lock)?;
    let marker = dir.join(MARKER);
    let previous: Vec<String> = match fs::symlink_metadata(&marker) {
        Ok(info) if info.is_file() => serde_json::from_str(&fs::read_to_string(&marker)?)
            .map_err(|_| "legacy or invalid output manifest; choose a new -o directory")?,
        Ok(_) => return Err("output manifest is not a regular file".into()),
        Err(err) if err.kind() == std::io::ErrorKind::NotFound => Vec::new(),
        Err(err) => return Err(err.into()),
    };
    let mut files = Vec::new();
    for entry in fs::read_dir(stage)? {
        let entry = entry?;
        if entry.file_type()?.is_file() {
            files.push(
                entry
                    .file_name()
                    .into_string()
                    .map_err(|_| "non-UTF-8 artifact name")?,
            );
        }
    }
    let mut old = std::collections::BTreeSet::new();
    for name in previous.iter().chain(&files) {
        let path = dir.join(name);
        if name.starts_with('.')
            || Path::new(name).components().count() != 1
            || path.file_name().and_then(|part| part.to_str()) != Some(name)
        {
            return Err("invalid artifact name in output manifest".into());
        }
        match fs::symlink_metadata(&path) {
            Ok(info) if info.is_file() && previous.contains(name) && !inputs.contains(&path) => {
                old.insert(name.clone());
            }
            Ok(_) => {
                return Err(format!(
                    "{}: refusing to replace an input or unmanaged file",
                    path.display()
                )
                .into());
            }
            Err(err) if err.kind() == std::io::ErrorKind::NotFound => {}
            Err(err) => return Err(err.into()),
        }
    }
    fs::write(stage.join(MARKER), serde_json::to_vec_pretty(&files)?)?;
    let backup = tempfile::tempdir_in(dir)?;
    let mut saved = Vec::new();
    let mut moved = Vec::new();
    if marker.is_file() {
        old.insert(MARKER.to_owned());
    }
    let mut old: Vec<_> = old.into_iter().collect();
    old.sort_by_key(|name| name != "report.json");
    files.push(MARKER.to_owned());
    files.sort_by_key(|name| name == "report.json");
    let result = (|| -> std::io::Result<()> {
        for name in old {
            fs::rename(dir.join(&name), backup.path().join(&name))?;
            saved.push(name);
        }
        for name in files {
            fs::rename(stage.join(&name), dir.join(&name))?;
            moved.push(name);
        }
        Ok(())
    })();
    if let Err(error) = result {
        let backup = backup.keep();
        for name in moved.into_iter().rev() {
            fs::rename(dir.join(&name), stage.join(&name))?;
        }
        for name in saved.into_iter().rev() {
            fs::rename(backup.join(&name), dir.join(&name))?;
        }
        fs::remove_dir(backup)?;
        return Err(error.into());
    }
    Ok(())
}

/// `nocompiler compile ARGS`; `args` are the arguments after `compile`.
pub fn main(args: Vec<OsString>) -> u8 {
    match execute(args) {
        Ok(code) => code,
        Err((code, message)) => {
            eprintln!("nocompiler compile: {message}");
            code
        }
    }
}

fn execute(args: Vec<OsString>) -> Result<u8, (u8, String)> {
    let matches = command()
        .try_get_matches_from(std::iter::once(OsString::from("nocompiler compile")).chain(args))
        .unwrap_or_else(|error| error.exit());
    let given = |id: &str| matches.value_source(id) == Some(ValueSource::CommandLine);
    let mut cli =
        CompileCli::from_arg_matches(&matches).map_err(|e| (exit::USAGE, e.to_string()))?;
    let usage = |message: String| (exit::USAGE, message);
    let mut sources = std::mem::take(&mut cli.inputs);
    sources.append(&mut cli.clang.source);
    let kind = input_kind(&sources, given("bin"), given("manifest_path")).map_err(usage)?;
    let (others, label) = if kind == Kind::Rust {
        (CLANG_ONLY, "C and C++")
    } else {
        (RUST_ONLY, "Cargo")
    };
    if let Some(id) = others.iter().find(|id| given(id)) {
        let flag = command()
            .get_arguments()
            .find(|arg| arg.get_id() == *id)
            .map(|arg| match (arg.get_long(), arg.get_short()) {
                (Some(long), _) => format!("--{long}"),
                (None, Some(short)) => format!("-{short}"),
                (None, None) => id.to_string(),
            })
            .unwrap_or_default();
        return Err(usage(format!("{flag} applies to {label} input only")));
    }
    crate::check_function_names(&cli.common).map_err(|e| usage(e.to_string()))?;
    let input = if kind == Kind::Rust {
        cli.rust.manifest_path.clone()
    } else {
        sources[0].clone()
    };
    for path in sources.iter().chain((kind == Kind::Rust).then_some(&input)) {
        if !path.is_file() {
            return Err((exit::BAD_INPUT, format!("{}: no such file", path.display())));
        }
    }
    let dir = match cli.output.take().or_else(|| cli.common.artifacts.take()) {
        Some(dir) => dir,
        None => input
            .parent()
            .map(Path::to_path_buf)
            .unwrap_or_default()
            .join("nocompiler-out"),
    };
    let bad = |error: std::io::Error| (exit::BAD_INPUT, error.to_string());
    fs::create_dir_all(&dir).map_err(bad)?;
    let dir = dir.canonicalize().map_err(bad)?;
    let inputs: Vec<_> = sources
        .iter()
        .chain(&cli.clang.link)
        .chain([&input])
        .chain(
            [
                &cli.common.entry_contracts,
                &cli.common.deployment_elf,
                &cli.common.extern_contracts,
                &cli.common.allocator_contracts,
                &cli.common.invariants,
            ]
            .into_iter()
            .flatten(),
        )
        .filter_map(|path| path.canonicalize().ok())
        .collect();
    let stage = tempfile::Builder::new()
        .prefix(".compile-")
        .tempdir_in(&dir)
        .map_err(bad)?;
    let frontend = if kind == Kind::Rust {
        Frontend::Rust(cli.rust)
    } else {
        cli.clang.source = sources;
        Frontend::Clang(cli.clang)
    };
    let mode = Mode { prove: cli.prove };
    match crate::run(&frontend, &cli.common, stage.path(), &dir, mode) {
        Ok(code @ (exit::OK | exit::FAILED)) => {
            publish(stage.path(), &dir, &inputs).map_err(|e| (exit::BAD_INPUT, e.to_string()))?;
            eprintln!("Artifacts: {}", dir.display());
            Ok(code)
        }
        // The checker failed without a verdict.
        Ok(_) => Ok(exit::BAD_INPUT),
        Err(error) => Err((exit::BAD_INPUT, error.to_string())),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn command_line_is_consistent() {
        command().debug_assert();
    }

    #[test]
    fn input_kind_from_the_arguments() {
        let p = |names: &[&str]| names.iter().map(PathBuf::from).collect::<Vec<_>>();
        assert_eq!(input_kind(&p(&["a.c"]), false, false), Ok(Kind::C));
        assert_eq!(input_kind(&p(&["a.c", "b.c"]), false, false), Ok(Kind::C));
        for cpp in ["a.cpp", "a.cc", "a.cxx"] {
            assert_eq!(input_kind(&p(&[cpp]), false, false), Ok(Kind::Cpp));
        }
        assert_eq!(
            input_kind(&p(&["a.c", "b.cc"]), false, false),
            Ok(Kind::Cpp)
        );
        assert_eq!(input_kind(&[], true, false), Ok(Kind::Rust));
        assert_eq!(input_kind(&[], true, true), Ok(Kind::Rust));
        for (sources, bin, manifest, needle) in [
            (p(&[]), false, false, "no input"),
            (p(&["a.c"]), true, false, "both"),
            (p(&["a.c"]), false, true, "both"),
            (p(&[]), false, true, "needs --bin"),
            (p(&["a.rs"]), false, false, "Cargo project"),
            (p(&["a.s"]), false, false, "nocompiler safe check"),
            (p(&["a.c", "b.txt"]), false, false, "unknown input kind"),
            (p(&["Makefile"]), false, false, "unknown input kind"),
        ] {
            let error = input_kind(&sources, bin, manifest).unwrap_err();
            assert!(error.contains(needle), "{error}");
            assert!(error.contains("accepted inputs"), "{error}");
        }
    }

    #[test]
    fn output_preserves_inputs_and_results_until_publication() {
        let dir = tempfile::tempdir().unwrap();
        let reviewed = dir.path().join("reviewed.json");
        fs::write(&reviewed, "reviewed").unwrap();
        let first = tempfile::tempdir_in(dir.path()).unwrap();
        fs::write(first.path().join("report.json"), "first").unwrap();
        fs::write(first.path().join("Proof.lean"), "proof").unwrap();
        publish(first.path(), dir.path(), &[]).unwrap();

        let failed = tempfile::tempdir_in(dir.path()).unwrap();
        fs::write(failed.path().join("report.json"), "partial").unwrap();
        drop(failed);
        assert_eq!(
            fs::read_to_string(dir.path().join("report.json")).unwrap(),
            "first"
        );

        let next = tempfile::tempdir_in(dir.path()).unwrap();
        fs::write(next.path().join("report.json"), "second").unwrap();
        fs::write(next.path().join("reviewed.json"), "collision").unwrap();
        assert!(publish(next.path(), dir.path(), &[]).is_err());
        fs::remove_file(next.path().join("reviewed.json")).unwrap();
        assert!(publish(next.path(), dir.path(), &[dir.path().join("report.json")]).is_err());
        publish(next.path(), dir.path(), std::slice::from_ref(&reviewed)).unwrap();
        assert_eq!(
            fs::read_to_string(dir.path().join("report.json")).unwrap(),
            "second"
        );
        assert_eq!(fs::read_to_string(reviewed).unwrap(), "reviewed");
        assert!(!dir.path().join("Proof.lean").exists());
    }

    #[test]
    fn flags_of_the_other_input_kind_are_usage_errors() {
        for (args, needle) in [
            (
                &["a.c", "--function", "f", "--profile", "dev"][..],
                "--profile",
            ),
            (
                &["a.c", "--function", "f", "--llvm-hints"][..],
                "--llvm-hints",
            ),
            (&["--bin", "x", "--function", "f", "-I", "inc"][..], "-I"),
            (
                &["--bin", "x", "--function", "f", "--link", "l.a"][..],
                "--link",
            ),
        ] {
            let (code, message) = execute(args.iter().map(OsString::from).collect()).unwrap_err();
            assert_eq!(code, exit::USAGE, "{message}");
            assert!(message.contains(needle), "{message}");
        }
    }
}
