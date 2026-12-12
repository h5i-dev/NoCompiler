//! `equiv …` (the `nocompiler equiv` group and the `nocompiler-rel` binary): equivalence or
//! refinement of an original and a candidate, at every scope.
//!
//! ```text
//! equiv check ORIG CAND [options]          the checkers; never a proof
//! equiv prove ORIG CAND [options]          the Lean theorem; exit 0 only when it is established
//! equiv cert infer|explore|replay|explain|convert|refute …
//! equiv dev …                              developer tools (hidden)
//! ```
//!
//! ORIG and CAND are `FILE.s[:FUNCTION]`, a linked `FILE.elf:FUNCTION` or `FILE.elf:START:END`,
//! or a whole `ORIG.elf` with `--function F[,G…]` (the functions of the program the candidate
//! replaces). The route follows from the parsed inputs ([`EquivArgs::route`]): two functions go
//! to the relational checker; a program (`--function`, a whole ELF file, `--scope
//! program|deployment`, or an option only the replacement route has) to the replacement route.
//! An option of the other route is an error, not ignored.

use std::process::ExitCode;

use clap::{Args, Subcommand};
use nocompiler_typed::target::Target;
use serde_json::{Map, Value, json};

use crate::cli::{self, BAD_INPUT};
use crate::prove::{self, Opts, Property, Scope, Strategy, VerificationMode, VerifyArgs};

#[derive(Subcommand)]
pub enum EquivCommand {
    /// Run the equivalence checkers; reports `checker-accepted`, never a proof.
    ///
    /// `equiv check ORIG.s[:F] CAND.s[:F]` (or linked `FILE.elf:F`). Program scope has no check
    /// of its own: use `equiv prove` (or `proof export` for the modules).
    Check(Box<EquivArgs>),
    /// Prove equivalence (or refinement) in Lean; exits 0 only when the theorem is established.
    ///
    /// `equiv prove ORIG.s[:F] CAND.s[:F]`: two functions. `equiv prove ORIG.elf CAND.elf`: two
    /// programs. `equiv prove ORIG.elf CAND.s --function F[,G]`: the program with F, G replaced.
    /// The report's `scope` (function, region, program, deployment) and `property` say what
    /// was proved.
    Prove(Box<EquivArgs>),
    /// Certificates: infer, explore, replay, explain, convert, refute.
    Cert {
        #[command(subcommand)]
        command: crate::cert_cli::CertCommand,
    },
    /// Developer tools: segment derivations, linking, signatures, solvers, lemma files, the
    /// dead-map and address-origin tables, the linked-range checker.
    #[command(hide = true)]
    Dev {
        #[command(subcommand)]
        command: DevCommand,
    },
}

#[derive(Subcommand)]
pub enum DevCommand {
    /// Produce an untrusted RV64 segment derivation for Lean replay.
    Segment(crate::segment::SegmentArgs),
    /// Assemble and link a function and print ELF:ENTRY:SIZE.
    Link {
        source: String,
        dir: String,
        #[arg(value_parser = cli::link_tag)]
        tag: Option<String>,
    },
    /// Print the regions and input ranges of an RV64 signature as JSON.
    Sig { source: String },
    /// Print the active SMT solvers.
    Solvers,
    /// Check lemmas and report their provenance.
    Lemmas(cli::LemmaArgs),
    /// The dead map of a function and its leaf callees for a lockstep (Lean-checked table).
    FnMask(crate::deployment::analysis::fnmask::FnMaskArgs),
    /// Enumerate candidate RV64 code address origins from a static ELF.
    AddrOrigins(crate::deployment::analysis::addr_origins::AddrOriginsArgs),
    /// Run the RV64 straight-line Rust checker on linked ELF ranges
    /// (`--left FILE:ENTRY:SIZE --right FILE:ENTRY:SIZE`).
    CheckRanges(cli::CheckArgs),
}

/// Certificate proposer.
#[derive(Clone, Copy, PartialEq, Eq, clap::ValueEnum)]
pub enum Inference {
    Rust,
    Lean,
}

impl Inference {
    fn as_str(self) -> &'static str {
        match self {
            Self::Rust => "rust",
            Self::Lean => "lean",
        }
    }
}

/// `equiv check|prove`: the inputs, the scope, and both routes' options.
#[derive(Args)]
pub struct EquivArgs {
    /// The original: `FILE.s[:FUNCTION]`, `FILE.elf:FUNCTION`, `FILE.elf:START:END`, or a whole
    /// `FILE.elf` (a program; with `--function`).
    #[arg(value_name = "ORIG")]
    orig: String,
    /// The candidate: `FILE.s[:FUNCTION]` (one per function, comma-separated), or a linked
    /// ELF file.
    #[arg(value_name = "CAND")]
    cand: String,
    /// The functions of ORIG.elf the candidate replaces (`F[,G…]`, one candidate per function;
    /// `F=G` or `F=0xSTART:0xEND` names the candidate ELF's code).
    #[arg(long, value_name = "F[,G…]")]
    function: Option<String>,
    /// What the theorem must cover at least: `function`, `region` (the replacement theorem: the
    /// function replaced, the rest unchanged), `program`, or `deployment` (from launch or reset
    /// to exit). Default: what the inputs give.
    #[arg(long, value_enum)]
    scope: Option<Scope>,
    /// The relation required: `equivalence` (the default where it is defined) or `refinement`
    /// (deployment results are refinement).
    #[arg(long, value_enum)]
    property: Option<Property>,
    /// Write proof artifacts under DIR.
    #[arg(long, value_name = "DIR")]
    keep: Option<String>,
    /// Certificate proposer (default: Rust on RV64 functions, Lean on AArch64 and for regions).
    #[arg(long, value_enum)]
    infer: Option<Inference>,
    /// Read the certificate from FILE instead of inferring one.
    #[arg(long, value_name = "FILE")]
    cert: Option<String>,
    /// Memory limit per Lean job (REL_MEM, default 4G).
    #[arg(long, value_parser = cli::memory_limit)]
    mem: Option<String>,
    /// The time budget in seconds (REL_TIMEOUT, default 3600). The stages get fixed shares of
    /// it: the safety attempt 1/20, certificate checking and lemma search 1/12 each, the
    /// bit-vector route 1/3.
    #[arg(long, value_parser = clap::value_parser!(u64).range(1..=i64::MAX as u64))]
    timeout: Option<u64>,
    #[command(flatten)]
    functions: FunctionOptions,
    #[command(flatten)]
    replacement: prove::ReplacementOptions,
    #[command(flatten)]
    dev: DevOptions,
}

/// The options of two functions (the relational checker).
#[derive(Args)]
pub struct FunctionOptions {
    /// Output registers (default: a0 on RV64, x0 on AArch64).
    #[arg(long)]
    outs: Option<String>,
    /// Unobserved stack bytes below the entry stack pointer.
    #[arg(long)]
    zone: Option<u64>,
    /// Bytes below the entry stack pointer where the right function's entry memory may differ
    /// (RV64 general checker; `total_equiv_left_zone` in kernel mode).
    #[arg(long)]
    entry_zone: Option<u64>,
    /// Additional entry fact in the selected proof route's term syntax (repeatable).
    #[arg(long)]
    pre: Vec<String>,
    /// RV64 entry registers that hold sign-extended 32-bit values.
    #[arg(long)]
    sext: Option<String>,
    /// RV64 signed entry range REG:LO:HI (repeatable).
    #[arg(long)]
    range: Vec<String>,
    /// DAG memory range REG:OFF:LEN (AArch64 also allows :ro).
    #[arg(long)]
    region: Vec<String>,
    /// RV64 normalization rules and their proof provenance; its `(goal …)` items are goals of
    /// the path checker proved by hand (docs/implementation/relational-checker.md).
    #[arg(long)]
    lemmas: Option<String>,
    /// Report each path-checker goal still undecided after N seconds as a goal to prove by hand
    /// (0: off; default 60).
    #[arg(long)]
    goal_secs: Option<u64>,
    /// After a rejection with an open goal, assume it and check again, up to N times (default 0).
    #[arg(long)]
    goal_rounds: Option<u32>,
    /// Which checker runs (default auto).
    #[arg(long, value_enum)]
    strategy: Option<Strategy>,
    /// Omit the typed checker's unary facts at cuts (RV64 STy, AArch64 point types).
    #[arg(long)]
    no_sty: bool,
    /// Omit RV64 capability separation facts.
    #[arg(long)]
    no_cap: bool,
    /// Select the architecture of the assembly pair.
    #[arg(long, value_parser = proof_target)]
    target: Option<Target>,
}

/// Developer overrides (hidden): the per-stage budgets, the path checker's mode, and the
/// switches the replacement route passes to the checker it runs.
#[derive(Args)]
pub struct DevOptions {
    /// Override the safety attempt's share of --timeout (REL_SAFE_SECS).
    #[arg(long, hide = true)]
    safe_secs: Option<u64>,
    /// Override certificate checking's share (REL_SAT_SECS).
    #[arg(long, hide = true)]
    sat_secs: Option<u64>,
    /// Override the bit-vector route's share (REL_BV_SECS).
    #[arg(long, hide = true)]
    bv_secs: Option<u64>,
    /// Override lemma search's share (REL_LEMMA_SECS).
    #[arg(long, hide = true)]
    lemma_secs: Option<u64>,
    /// The path checker over individual paths rather than blocks.
    #[arg(long, hide = true)]
    paths: bool,
    /// Kernel-mode artifacts (as `--kernel-only` selects), for a checker run from the
    /// replacement route.
    #[arg(long, hide = true)]
    kernel: bool,
    /// Require typed exports before running the RV64 equivalence checker.
    #[arg(long, hide = true)]
    require_typed: bool,
    /// Report the linked images and label mappings instead of checking.
    #[arg(long, hide = true)]
    sides: bool,
}

pub(crate) fn proof_target(value: &str) -> Result<Target, &'static str> {
    match value {
        "riscv64-unknown-elf" => Ok(Target::Riscv64),
        "aarch64-unknown-elf" => Ok(Target::Aarch64),
        "thumbv7em-none-eabi" | "thumbv7m-none-eabi" => Ok(Target::Thumb),
        _ => Target::parse(value).ok_or("expected riscv64, aarch64, or thumb"),
    }
}

/// The route of a command line.
#[derive(Debug, PartialEq, Eq)]
enum Route {
    /// Two functions: the relational checker.
    Functions,
    /// A program with functions replaced, two programs, or deployment: the replacement route,
    /// with the inputs `ORIG.elf:F,G CAND`.
    Replacement { left: String, right: String },
}

/// A whole ELF file given as an input (no `:FUNCTION` or `:START:END` after it).
fn whole_elf(arg: &str) -> bool {
    !arg.contains(':') && prove::elf_machine(arg).is_some()
}

impl FunctionOptions {
    /// The first option given (whatever its value) that only two functions take.
    fn first_given(&self) -> Option<&'static str> {
        [
            ("--outs", self.outs.is_some()),
            ("--zone", self.zone.is_some()),
            ("--entry-zone", self.entry_zone.is_some()),
            ("--pre", !self.pre.is_empty()),
            ("--sext", self.sext.is_some()),
            ("--range", !self.range.is_empty()),
            ("--region", !self.region.is_empty()),
            ("--lemmas", self.lemmas.is_some()),
            ("--goal-secs", self.goal_secs.is_some()),
            ("--goal-rounds", self.goal_rounds.is_some()),
            ("--strategy", self.strategy.is_some()),
            ("--no-sty", self.no_sty),
            ("--no-cap", self.no_cap),
            ("--target", self.target.is_some()),
        ]
        .into_iter()
        .find_map(|(n, on)| on.then_some(n))
    }
}

impl DevOptions {
    fn first_function_only(&self) -> Option<&'static str> {
        [
            ("--paths", self.paths),
            ("--kernel", self.kernel),
            ("--require-typed", self.require_typed),
            ("--sides", self.sides),
        ]
        .into_iter()
        .find_map(|(n, on)| on.then_some(n))
    }
}

impl EquivArgs {
    /// The route the inputs and options select (`Err`: a usage error).
    fn route(&self) -> Result<Route, String> {
        let program = self.function.is_some()
            || self.scope.is_some_and(|s| s > Scope::Function)
            || whole_elf(&self.orig)
            || whole_elf(&self.cand)
            || self.replacement.first_given().is_some();
        if !program {
            return Ok(Route::Functions);
        }
        let only = self
            .functions
            .first_given()
            .or_else(|| self.dev.first_function_only());
        if let Some(flag) = only {
            return Err(format!(
                "{flag} applies to two functions, not to a program (ORIG.elf CAND --function F)"
            ));
        }
        let (left, right) = fold_functions(&self.orig, &self.cand, self.function.as_deref())?;
        Ok(Route::Replacement { left, right })
    }

    pub fn run(self, mode: VerificationMode) -> ExitCode {
        let route = match self.route() {
            Ok(r) => r,
            Err(e) => return usage(e),
        };
        self.settings();
        match route {
            Route::Functions => self.run_functions(mode),
            Route::Replacement { left, right } => {
                if mode == VerificationMode::Check {
                    return usage(
                        "a program has no check of its own: use `equiv prove` (or `proof export \
                         --modules` for the modules without building them)",
                    );
                }
                VerifyArgs {
                    left,
                    right,
                    keep: self.keep,
                    mode,
                    scope: self.scope,
                    property: self.property,
                    infer: self.infer.map(Inference::as_str).map(Into::into),
                    cert: self.cert,
                    opts: self.replacement,
                }
                .run()
            }
        }
    }

    /// `--mem`, `--timeout` and the stages' shares, for every Lean job of the run.
    fn settings(&self) {
        if let Some(mem) = self
            .mem
            .clone()
            .or_else(|| std::env::var("REL_MEM").is_err().then(|| "4G".into()))
        {
            prove::set_setting("REL_MEM", mem);
        }
        let budgets = self.timeout.map(stage_budgets);
        let d = &self.dev;
        for (key, total, share, dev) in [
            ("REL_TIMEOUT", self.timeout, None, None),
            ("REL_SAFE_SECS", None, budgets.map(|b| b.safe), d.safe_secs),
            ("REL_SAT_SECS", None, budgets.map(|b| b.sat), d.sat_secs),
            ("REL_BV_SECS", None, budgets.map(|b| b.bv), d.bv_secs),
            (
                "REL_LEMMA_SECS",
                None,
                budgets.map(|b| b.lemma),
                d.lemma_secs,
            ),
        ] {
            if let Some(v) = dev.or(share).or(total) {
                prove::set_setting(key, v.to_string());
            }
        }
    }

    fn run_functions(self, mode: VerificationMode) -> ExitCode {
        if mode == VerificationMode::Export {
            return usage("two functions have no modules to export: use `equiv prove`");
        }
        if self.dev.sides && mode == VerificationMode::Prove {
            return usage("--sides applies to `equiv check`");
        }
        // Two functions are proved equivalent (`Rel` certificates); no Lean theorem states a
        // function-level refinement for the generated proof to target.
        if self.property == Some(Property::Refinement) {
            return usage(
                "--property refinement: two functions are proved equivalent only (no function-level \
                 refinement theorem); omit --property or give --property equivalence",
            );
        }
        let f = self.functions;
        let d = self.dev;
        let o = Opts {
            left: self.orig,
            right: self.cand,
            outs: f.outs,
            zone: f.zone,
            entry_zone: f.entry_zone.unwrap_or(0),
            pre: f.pre,
            sext: f.sext.unwrap_or_default(),
            range: f.range,
            region: f.region,
            keep: self.keep,
            lemmas: f.lemmas,
            goal_secs: f.goal_secs,
            goal_rounds: f.goal_rounds.unwrap_or(0),
            kernel: d.kernel || nocompiler_proof::axioms::kernel_only(),
            require_typed: d.require_typed,
            strategy: f.strategy.unwrap_or(Strategy::Auto),
            cert: self.cert,
            mode,
            infer: self.infer.map_or("", Inference::as_str).into(),
            paths: d.paths,
            no_sty: f.no_sty,
            no_cap: f.no_cap,
            sides: d.sides,
            target: f.target.map(|t| t.as_str().to_owned()),
            replacement: false,
        };
        let (mut report, code) = prove_functions(&o, f.target);
        let (status, code) = cli::prove_result(&report, code, o.proves(), o.kernel);
        if status == "proof-mode-mismatch" {
            report.insert("requested_mode".into(), json!("kernel"));
        }
        report.insert("schema_version".into(), json!(1));
        report.insert("status".into(), json!(status));
        // What the statement is about (docs/reference/cli.md, "Equivalence scopes").
        report.insert("scope".into(), json!(Scope::Function.as_str()));
        report.insert("property".into(), json!(Property::Equivalence.as_str()));
        println!("{}", Value::Object(report));
        ExitCode::from(code)
    }
}

/// The stages' shares of the time budget (the defaults are the shares of 3600 s).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Budgets {
    safe: u64,
    sat: u64,
    bv: u64,
    lemma: u64,
}

fn stage_budgets(total: u64) -> Budgets {
    Budgets {
        safe: (total / 20).max(1),
        sat: (total / 12).max(1),
        bv: (total / 3).max(1),
        lemma: (total / 12).max(1),
    }
}

/// `ORIG.elf CAND --function F[,G…]` as the replacement route's inputs `ORIG.elf:F,G CAND`: an
/// item `F=G` names the original's function and the candidate's (a symbol or
/// `0xSTART:0xEND`), which a whole candidate ELF takes as `CAND.elf:G`.
pub fn fold_functions(
    orig: &str,
    cand: &str,
    function: Option<&str>,
) -> Result<(String, String), String> {
    let Some(v) = function else {
        return Ok((orig.to_owned(), cand.to_owned()));
    };
    if !whole_elf(orig) {
        return Err(format!(
            "--function takes a whole ORIG.elf; {orig} already names its code"
        ));
    }
    let items: Vec<(&str, &str)> = v
        .split(',')
        .map(|f| f.split_once('=').unwrap_or((f, f)))
        .collect();
    let lefts: Vec<&str> = items.iter().map(|p| p.0).collect();
    let rights: Vec<&str> = items.iter().map(|p| p.1).collect();
    let right = if whole_elf(cand) {
        format!("{cand}:{}", rights.join(","))
    } else {
        cand.to_owned()
    };
    Ok((format!("{orig}:{}", lefts.join(",")), right))
}

fn usage(message: impl std::fmt::Display) -> ExitCode {
    eprintln!("error: {message}");
    ExitCode::from(2)
}

/// Two functions: the target (from the ELF files, else `--target` or the sources), the inputs'
/// checks, and the relational checker's report.
fn prove_functions(o: &Opts, target: Option<Target>) -> (Map<String, Value>, u8) {
    let requested_target = target.or_else(|| proof_target(&std::env::var("REL_TARGET").ok()?).ok());
    if let Some(target) = requested_target {
        prove::set_setting("REL_TARGET", target.as_str().into());
    }
    let preflight = [(&o.left, "left"), (&o.right, "right")].map(|(spec, side)| {
        if let Some(elf_path) = crate::deployment::image::elf_path(spec) {
            return std::fs::read(elf_path)
                .map_err(|e| format!("{side}: {elf_path}: {e}"))
                .and_then(|bytes| {
                    let detected = Target::of_elf(&bytes)
                        .ok_or_else(|| format!("{side}: {elf_path}: unsupported ELF machine"))?;
                    if let Some(req) = requested_target
                        && req != detected
                    {
                        return Err(format!(
                            "{side}: --target {}, but {elf_path} is {}",
                            req.as_str(),
                            detected.as_str()
                        ));
                    }
                    Ok(detected)
                });
        }
        let path = match spec.rsplit_once(':') {
            Some((path, name)) if !name.is_empty() && !name.contains('/') => path,
            _ => spec,
        };
        std::fs::read_to_string(path)
            .map(|text| {
                requested_target
                    .or_else(|| Target::detect(&text))
                    .unwrap_or(Target::Riscv64)
            })
            .map_err(|e| format!("{side}: {path}: {e}"))
    });
    let error = |e: String| Map::from_iter([("error".into(), json!(e))]);
    match preflight {
        [Err(e), _] | [_, Err(e)] => (error(e), BAD_INPUT),
        [Ok(left), Ok(right)] if left != right => (
            error(
                "the two sources select different targets; use --target for an ambiguous source"
                    .into(),
            ),
            BAD_INPUT,
        ),
        [Ok(target), Ok(_)] => {
            let (mut report, code) = match cli::validate_prove_inputs(o, target) {
                Ok(()) => prove::prove(o).unwrap_or_else(|e| (error(e), 6)),
                Err(e) => (error(e), BAD_INPUT),
            };
            report
                .entry("target")
                .or_insert_with(|| json!(target.as_str()));
            (report, code)
        }
    }
}

impl EquivCommand {
    pub fn run(self) -> ExitCode {
        match self {
            Self::Check(args) => args.run(VerificationMode::Check),
            Self::Prove(args) => args.run(VerificationMode::Prove),
            Self::Cert { command } => command.run(),
            Self::Dev { command } => command.run(),
        }
    }
}

impl DevCommand {
    pub fn run(self) -> ExitCode {
        match self {
            Self::Segment(args) => args.run(),
            Self::Link { source, dir, tag } => {
                let mut args = vec![source, dir];
                args.extend(tag);
                prove::link_main(&args)
            }
            Self::Sig { source } => cli::sig(&source),
            Self::Solvers => {
                println!("{}", crate::smt::describe());
                ExitCode::SUCCESS
            }
            Self::Lemmas(args) => cli::lemmas_cmd(args),
            Self::FnMask(args) => args.run(),
            Self::AddrOrigins(args) => args.run(),
            Self::CheckRanges(args) => args.run(),
        }
    }
}

/// `nocompiler-rel ARGS…`: the `equiv` tree as its own binary.
pub fn run(args: Vec<String>) -> ExitCode {
    use clap::Parser;
    #[derive(Parser)]
    #[command(name = "nocompiler-rel")]
    struct Cli {
        #[command(subcommand)]
        command: EquivCommand,
    }
    // `--kernel-only`: kernel-only proof mode (docs/trust.md "Proof modes"), for any subcommand
    let args = nocompiler_proof::axioms::take_kernel_only_flag(args);
    match Cli::try_parse_from(std::iter::once("nocompiler-rel".to_owned()).chain(args)) {
        Ok(cli) => cli.command.run(),
        Err(err) => {
            let code = err.exit_code();
            let _ = err.print();
            ExitCode::from(code as u8)
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use clap::Parser;

    #[derive(Parser)]
    struct T {
        #[command(subcommand)]
        c: EquivCommand,
    }

    fn args(line: &str) -> Result<EquivArgs, String> {
        match T::try_parse_from(std::iter::once("t").chain(line.split_whitespace())) {
            Ok(T {
                c: EquivCommand::Check(a) | EquivCommand::Prove(a),
            }) => Ok(*a),
            Ok(_) => Err("not check/prove".into()),
            Err(e) => Err(e.to_string()),
        }
    }

    fn route(line: &str) -> Result<Route, String> {
        args(line)?.route()
    }

    /// A scratch directory with two files that start like ELF files, removed when dropped.
    struct Elves(std::path::PathBuf);

    impl Drop for Elves {
        fn drop(&mut self) {
            let _ = std::fs::remove_dir_all(&self.0);
        }
    }

    fn elves() -> (Elves, String, String) {
        use std::sync::atomic::{AtomicU32, Ordering};
        static N: AtomicU32 = AtomicU32::new(0);
        let dir = std::env::temp_dir().join(format!(
            "nc-equiv-{}-{}",
            std::process::id(),
            N.fetch_add(1, Ordering::Relaxed)
        ));
        std::fs::create_dir_all(&dir).unwrap();
        let file = |name: &str| {
            let p = dir.join(name);
            let mut head = vec![0u8; 20];
            head[..4].copy_from_slice(b"\x7fELF");
            head[18] = 243;
            std::fs::write(&p, head).unwrap();
            p.to_str().unwrap().to_owned()
        };
        let (a, b) = (file("o.elf"), file("c.elf"));
        (Elves(dir), a, b)
    }

    #[test]
    fn two_functions_stay_with_the_checker() {
        assert_eq!(route("prove l.s r.s"), Ok(Route::Functions));
        assert_eq!(
            route("check l.s:f r.s:f --outs a0,a1"),
            Ok(Route::Functions)
        );
        assert_eq!(
            route("prove o.elf:f c.s --scope function"),
            Ok(Route::Functions)
        );
        assert_eq!(
            route("prove l.s r.s --strategy bitvector"),
            Ok(Route::Functions)
        );
        assert!(args("prove l.s r.s --strategy bv").is_ok());
        // the old flags are gone
        for gone in ["--dag", "--no-dag", "--bv", "--prove", "--hot-patch"] {
            assert!(args(&format!("prove l.s r.s {gone}")).is_err(), "{gone}");
        }
    }

    #[test]
    fn programs_take_the_replacement_route() {
        let (_d, o, c) = elves();
        let r = |left: &str, right: &str| {
            Ok(Route::Replacement {
                left: left.into(),
                right: right.into(),
            })
        };
        assert_eq!(
            route(&format!("prove {o} c.s --function f")),
            r(&format!("{o}:f"), "c.s")
        );
        assert_eq!(
            route(&format!(
                "prove {o} c1.s,c2.s --function f,g --scope program"
            )),
            r(&format!("{o}:f,g"), "c1.s,c2.s")
        );
        assert_eq!(
            route(&format!("prove {o} {c} --function=sum=0x10:0x20")),
            r(&format!("{o}:sum"), &format!("{c}:0x10:0x20"))
        );
        assert_eq!(
            route(&format!("prove {o} {c} --scope deployment")),
            r(&o, &c)
        );
        assert_eq!(
            route("prove o.elf:f c.elf:f --in-place"),
            r("o.elf:f", "c.elf:f")
        );
        assert_eq!(route("prove o.s c.s --scope program"), r("o.s", "c.s"));
        assert_eq!(route("prove o.s c.s --scope region"), r("o.s", "c.s"));
        // an option of the other route is an error
        assert!(route(&format!("prove {o} c.s --function f --outs a1")).is_err());
        assert!(route(&format!("prove {o} c.s --function f --strategy dag")).is_err());
        // given with its default value, still given: not silently dropped
        for flag in [
            "--outs a0",
            "--entry-zone 0",
            "--goal-rounds 0",
            "--strategy auto",
            "--sext a0",
        ] {
            assert!(
                route(&format!("prove {o} c.s --function f {flag}")).is_err(),
                "{flag}"
            );
        }
        // --stack-zone 0 asks for the replacement route like any other value
        assert_eq!(route("prove o.s c.s --stack-zone 0"), r("o.s", "c.s"));
        assert!(route("prove o.elf:g c.s --function f").is_err());
    }

    #[test]
    fn budgets_are_shares_of_the_timeout() {
        assert_eq!(
            stage_budgets(3600),
            Budgets {
                safe: 180,
                sat: 300,
                bv: 1200,
                lemma: 300
            }
        );
        assert_eq!(stage_budgets(1).safe, 1);
    }
}
