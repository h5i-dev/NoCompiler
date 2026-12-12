//! `equiv cert …`: the advanced certificate operations, one subcommand (and one argument type)
//! per operation.
//!
//! ```text
//! cert convert --to lean|text FILE [--target T] [--labels-left L.json] [--labels-right R.json]
//! cert explain FILE
//! cert explore CERT --elf ELF --side L|R (riscv64 only) [--block N] [--budget N]
//!              [--emit values|replay] [--exit-cert CERT2 [--exit-side L|R] [--exit-block N]]
//! cert queries FILE.lean [--def NAME…] [--refute]
//! cert refute ROWS
//! cert infer --left FILE:ENTRY:SIZE --right FILE:ENTRY:SIZE …
//! cert replay --plans PLANS.toml --elf ELF --out DIR | --recheck --out DIR
//! ```
//!
//! Nothing any of these prints is trusted: the Lean checker decides.

use std::process::ExitCode;

use clap::{Args, Subcommand, ValueEnum};

use crate::certificate::{Labels, Target, explain_text, format_certificate, parse_certificate};

/// A side of a relational certificate.
#[derive(Clone, Copy, Debug, PartialEq, Eq, ValueEnum)]
pub enum Side {
    /// The original (left).
    #[value(name = "L", alias = "l")]
    L,
    /// The candidate (right).
    #[value(name = "R", alias = "r")]
    R,
}

impl Side {
    /// The certificate's side index: 0 left, 1 right.
    pub fn index(self) -> usize {
        match self {
            Self::L => 0,
            Self::R => 1,
        }
    }
}

#[derive(Subcommand)]
pub enum CertCommand {
    /// Propose RV64 certificates relating two linked ranges (text notation, best first).
    Infer(crate::cli::InferArgs),
    /// Explore one side of a `reorder` block (RV64 code only): its paths, the branches decided by SMT, and the
    /// pc a looping path revisits; optionally the Lean replay certificate.
    Explore(ExploreArgs),
    /// Generate and verify a relocatable ELF replay bundle in Lean.
    Replay(Box<crate::replay::ReplayArgs>),
    /// Print a Lean certificate line (or a checker message) with its terms in the text notation.
    Explain(FileArgs),
    /// Convert a certificate between the text notation and the Lean `Cert` term.
    Convert(ConvertArgs),
    /// Print the refutation queries of a table's rows, as Lean's `rowQueries` (plain, then
    /// extended); with `--refute`, the `RowCert` list `refute` makes of them.
    Queries(QueriesArgs),
    /// Read `rowQueries` output (`queries`) and print a `RowCert` per row (cutting-plane
    /// certificates found by Fourier–Motzkin, for Lean's `certRowsOk`).
    Refute(FileArgs),
    /// Rewrite a replay data file in the shared form (`NoCompiler.Rel.Symbolic.TermTable`):
    /// terms, paths and row certificates once each, the rows by index.
    Pack(PackArgs),
    /// Move one side's addresses (and its labels) by a fixed offset: the certificate of the
    /// same code linked elsewhere.
    Relocate(crate::cert_edit::RelocateArgs),
}

#[derive(Args)]
pub struct PackArgs {
    /// The replay data file (Lean).
    file: String,
    /// Write the packed file here (default: stdout).
    #[arg(short, long, value_name = "FILE.lean")]
    out: Option<String>,
    /// `replayCert` is this shared definition instead of its literal.
    #[arg(long, value_name = "NAME", requires = "cert_module")]
    cert_def: Option<String>,
    /// The module of `--cert-def` (imported).
    #[arg(long, value_name = "MODULE", requires = "cert_def")]
    cert_module: Option<String>,
    /// Print the counts (term and path uses, distinct ones, bytes) to stderr.
    #[arg(long)]
    stats: bool,
}

#[derive(Args)]
pub struct FileArgs {
    file: String,
}

#[derive(Args)]
pub struct QueriesArgs {
    /// A Lean file with the table (`cert explore --emit replay` output).
    file: String,
    /// The table's definitions, concatenated in order: each a `TabN` or a
    /// `List (Word × TabN)`.
    #[arg(long = "def", default_value = "replayFacts", num_args = 1..)]
    def: Vec<String>,
    /// Print the rows' certificates (`List (Option RowCert)`, one per row) instead.
    #[arg(long)]
    refute: bool,
}

/// The format `convert` writes.
#[derive(Clone, Copy, ValueEnum)]
pub enum Format {
    /// The text notation (from a Lean `Cert` term).
    Text,
    /// The Lean `Cert` term, then each `reorder` block's `ReorderCert` on its own line.
    Lean,
}

#[derive(Args)]
pub struct Labeled {
    /// Label addresses of the left side (JSON object name → address).
    #[arg(long, value_name = "L.json")]
    labels_left: Option<String>,
    /// Label addresses of the right side.
    #[arg(long, value_name = "R.json")]
    labels_right: Option<String>,
}

impl Labeled {
    fn read(&self) -> Result<(Option<Labels>, Option<Labels>), String> {
        Ok((
            read_labels(self.labels_left.as_deref())?,
            read_labels(self.labels_right.as_deref())?,
        ))
    }
}

#[derive(Args)]
pub struct ConvertArgs {
    /// The format to write.
    #[arg(long, value_enum)]
    to: Format,
    file: String,
    /// The architecture whose register names the certificate text uses (riscv64, aarch64,
    /// thumb; default riscv64).
    #[arg(long, value_parser = crate::equiv_cli::proof_target)]
    target: Option<Target>,
    #[command(flatten)]
    labels: Labeled,
}

/// What `explore` prints after the exploration.
#[derive(Clone, Copy, ValueEnum)]
pub enum Emit {
    /// Candidate Lean terms for `Spec.valOk`, loop exits included.
    Values,
    /// A Lean replay file fragment: the spec, exits, facts and values.
    Replay,
}

/// RV64 only: the explorer decodes RV64 code.
#[derive(Args)]
pub struct ExploreArgs {
    /// The certificate (text notation) holding the `reorder` block.
    file: String,
    /// The architecture of the code (only riscv64: the explorer decodes RV64; others are rejected).
    #[arg(long, value_parser = crate::equiv_cli::proof_target)]
    target: Option<Target>,
    #[command(flatten)]
    labels: Labeled,
    /// The ELF holding the side's code.
    #[arg(long)]
    elf: String,
    /// The side to explore.
    #[arg(long, value_enum)]
    side: Side,
    /// Which reorder block (0-based).
    #[arg(long, default_value_t = 0)]
    block: usize,
    /// The instruction budget over all paths.
    #[arg(long, default_value_t = 20000)]
    budget: usize,
    /// Print Lean terms after the exploration (default: diagnostics only).
    #[arg(long, value_enum, conflicts_with = "exit_cert")]
    emit: Option<Emit>,
    /// With `--emit replay`: print the packed form (as `cert pack`: shared term table, each data
    /// definition expanded by `unpack%`).
    #[arg(long)]
    pack: bool,
    /// With `--pack`: `replayCert` is this shared definition instead of its literal.
    #[arg(long, value_name = "NAME", requires = "pack", requires = "cert_module")]
    cert_def: Option<String>,
    /// The module of `--cert-def` (imported).
    #[arg(long, value_name = "MODULE", requires = "cert_def")]
    cert_module: Option<String>,
    /// Check the ends at the head of a reorder block of this certificate instead.
    #[arg(long, value_name = "CERT")]
    exit_cert: Option<String>,
    /// Right-side labels of `--exit-cert`.
    #[arg(long, requires = "exit_cert")]
    exit_labels_right: Option<String>,
    /// The side of `--exit-cert` whose head is the exit (default: `--side`).
    #[arg(long, value_enum, requires = "exit_cert")]
    exit_side: Option<Side>,
    /// The reorder block of `--exit-cert` whose head is the exit (default: `--block`).
    #[arg(long, requires = "exit_cert")]
    exit_block: Option<usize>,
}

fn read_labels(path: Option<&str>) -> Result<Option<Labels>, String> {
    path.map(|p| {
        let bytes = std::fs::read(p).map_err(|e| format!("{p}: {e}"))?;
        serde_json::from_slice(&bytes).map_err(|e| format!("{p}: {e}"))
    })
    .transpose()
}

fn read(path: &str) -> Result<String, String> {
    std::fs::read_to_string(path).map_err(|e| format!("{path}: {e}"))
}

/// Print the text, or the error with exit code 3.
fn print(result: Result<String, String>) -> ExitCode {
    match result {
        Ok(text) => {
            print!("{text}");
            ExitCode::SUCCESS
        }
        Err(e) => {
            eprintln!("{e}");
            ExitCode::from(3)
        }
    }
}

impl CertCommand {
    pub fn run(self) -> ExitCode {
        match self {
            Self::Infer(args) => args.run(),
            Self::Replay(args) => args.run(),
            Self::Explore(args) => print(args.run()),
            Self::Explain(FileArgs { file }) => print(
                read(&file)
                    .map(|src| src.lines().map(explain_text).collect::<Vec<_>>().join("\n") + "\n"),
            ),
            Self::Convert(args) => print(args.run()),
            Self::Pack(args) => print(args.run()),
            Self::Relocate(args) => print(args.run()),
            Self::Refute(FileArgs { file }) => print(read(&file).and_then(|src| refute(&src))),
            Self::Queries(a) => print(read(&a.file).and_then(|src| {
                let rows = crate::symbolic::decision::rows_of(&src, &a.def)?;
                let q = crate::symbolic::decision::row_queries(&rows);
                if a.refute { refute(&q) } else { Ok(q) }
            })),
        }
    }
}

/// `RowCert`s for `rowQueries` text; the rows without one are reported.
fn refute(queries: &str) -> Result<String, String> {
    let (lean, failed) = nocompiler_logic::integer::certificate::certify(queries)?;
    if !failed.is_empty() {
        eprintln!("refute: no certificate for rows {failed:?}");
    }
    Ok(lean + "\n")
}

impl PackArgs {
    fn run(&self) -> Result<String, String> {
        let src = read(&self.file)?;
        let (out, stats) = crate::certificate::pack::pack(
            &src,
            &crate::certificate::pack::PackOptions {
                cert_def: self.cert_def.clone(),
                cert_module: self.cert_module.clone(),
            },
        )?;
        if self.stats {
            eprint!("{stats}");
        }
        match &self.out {
            Some(path) => {
                std::fs::write(path, out).map_err(|e| format!("{path}: {e}"))?;
                Ok(String::new())
            }
            None => Ok(out),
        }
    }
}

impl ConvertArgs {
    fn run(&self) -> Result<String, String> {
        let src = read(&self.file)?;
        let (left, right) = self.labels.read()?;
        let target = self.target.unwrap_or(Target::Riscv64);
        match self.to {
            Format::Text => format_certificate(&src, target, left.as_ref(), right.as_ref()),
            Format::Lean => {
                parse_certificate(&src, target, None, None, left.as_ref(), right.as_ref()).map(
                    |c| {
                        std::iter::once(c.cert)
                            .chain(c.reorders)
                            .collect::<Vec<_>>()
                            .join("\n")
                            + "\n"
                    },
                )
            }
        }
    }
}

impl ExploreArgs {
    fn run(&self) -> Result<String, String> {
        use crate::reorder::Output;
        if let Some(t) = self.target.filter(|t| *t != Target::Riscv64) {
            return Err(format!(
                "cert explore: --target {}: the explorer handles riscv64 code only",
                t.as_str()
            ));
        }
        let src = read(&self.file)?;
        let (left, right) = self.labels.read()?;
        let ct = parse_certificate(
            &src,
            Target::Riscv64,
            None,
            None,
            left.as_ref(),
            right.as_ref(),
        )?;
        let elf = &self.elf;
        let bytes = std::fs::read(elf).map_err(|e| format!("{elf}: {e}"))?;
        let t = nocompiler_rv::Text::of_elf_words(&bytes).map_err(|e| format!("{elf}: {e}"))?;
        let image = nocompiler_rv::elf::Elf::parse(&bytes).map_err(|e| format!("{elf}: {e}"))?;
        let fetch = |pc: u64| {
            if pc % 4 != 0 {
                return None;
            }
            let word = pc
                .checked_sub(t.text_addr)
                .and_then(|offset| usize::try_from(offset / 4).ok())
                .and_then(|i| t.text.get(i).copied())
                .or_else(|| {
                    // Hot-patch code can occupy an executable load outside .text.
                    let bytes = image.executable_load_bytes(pc, 4)?;
                    Some(u32::from_le_bytes(bytes.try_into().ok()?))
                })?;
            nocompiler_rv::isa::decode(word)
        };
        let side = self.side.index();
        let exit_cut = match &self.exit_cert {
            Some(f) => {
                let r2 = read_labels(self.exit_labels_right.as_deref())?;
                let c2 = parse_certificate(
                    &read(f)?,
                    Target::Riscv64,
                    None,
                    None,
                    left.as_ref(),
                    r2.as_ref(),
                )?;
                let es = self.exit_side.map_or(side, Side::index);
                let eb = self.exit_block.unwrap_or(self.block);
                Some(crate::reorder::head_as_exit(&c2.raw, eb, es)?)
            }
            None => None,
        };
        if self.pack && !matches!(self.emit, Some(Emit::Replay)) {
            return Err("--pack needs --emit replay".into());
        }
        let mode = match self.emit {
            Some(Emit::Replay) => Output::Replay,
            Some(Emit::Values) => Output::Values,
            None => Output::Diagnostics,
        };
        let output = crate::reorder::explore(
            &ct.raw,
            self.block,
            side,
            &fetch,
            self.budget,
            exit_cut,
            mode,
        )?;
        if !matches!(self.emit, Some(Emit::Replay)) {
            return Ok(output);
        }
        let spec = ct.reorders.get(self.block).ok_or("no such reorder block")?;
        let (kind, cert) = if ct.raw.reorders[self.block].block {
            ("Block", "replayCert.R")
        } else {
            ("ReorderCert", "replayCert")
        };
        let field = ["left", "right"][side];
        let replay = format!(
            "def replayCert : {kind} := {spec}\ndef replaySpec : Reorder.Spec := {{ {cert}.{field} with search := false }}\n{output}"
        );
        if !self.pack {
            return Ok(replay);
        }
        let opts = crate::certificate::pack::PackOptions {
            cert_def: self.cert_def.clone(),
            cert_module: self.cert_module.clone(),
        };
        crate::certificate::pack::pack(&replay, &opts).map(|(packed, _)| packed)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use clap::Parser;

    #[derive(Parser)]
    struct T {
        #[command(subcommand)]
        c: CertCommand,
    }

    fn parse(line: &str) -> Result<T, clap::Error> {
        T::try_parse_from(std::iter::once("t").chain(line.split_whitespace()))
    }

    #[test]
    fn sides_are_l_or_r_only() {
        assert!(parse("explore c --elf e --side L").is_ok());
        assert!(parse("explore c --elf e --side r").is_ok());
        // a typo is an error, not the left side
        assert!(parse("explore c --elf e --side Right").is_err());
        assert!(parse("explore c --elf e --side X").is_err());
        assert!(parse("explore c --elf e").is_err());
        assert!(parse("explore c --elf e --side L --exit-cert x --exit-side Q").is_err());
    }

    #[test]
    fn exit_options_need_an_exit_certificate() {
        assert!(parse("explore c --elf e --side L --exit-side R").is_err());
        assert!(parse("explore c --elf e --side L --exit-block 1").is_err());
        assert!(parse("explore c --elf e --side L --exit-cert x --emit replay").is_err());
        let Ok(T {
            c: CertCommand::Explore(a),
        }) = parse("explore c --elf e --side L --block 2 --exit-cert x")
        else {
            panic!()
        };
        assert_eq!(a.exit_block.unwrap_or(a.block), 2);
    }

    #[test]
    fn convert_names_its_format() {
        assert!(parse("convert --to lean f").is_ok());
        assert!(parse("convert --to text f --labels-right r.json").is_ok());
        assert!(parse("convert f").is_err());
    }
}
