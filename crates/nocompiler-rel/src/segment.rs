//! Untrusted derivation production using the relational checker's RV64 symbolic step.

use crate::certificate::T;
use crate::check::{
    Atom, Graph, Side, SymbolicStep, V, branch_cond, smt_equal_under, symbolic_entry, symbolic_step,
};
use crate::emu::Code;
use clap::Args;
use nocompiler_rv::isa::{BrOp, Instr, ROp};
use std::collections::BTreeMap;
use std::fmt::Write as _;
use std::path::PathBuf;
use std::process::ExitCode;

const NODE_LIMIT: usize = 16_384;
const MAX_FUEL: usize = 256;

#[derive(Debug)]
enum Tree {
    Stop(Option<u64>),
    Next(u64, u32, Box<Tree>),
    Fork(u64, u32, Box<Tree>, Box<Tree>),
    Pick(u64, u32, bool, Box<Tree>),
    Dead(u64, u32),
}

impl Tree {
    fn write_lean(&self, out: &mut String) {
        match self {
            Self::Stop(None) => out.push_str("(.stop none)"),
            Self::Stop(Some(pc)) => write!(out, "(.stop (some 0x{pc:x}))").unwrap(),
            Self::Dead(pc, bits) => write!(out, "(.dead 0x{pc:x} 0x{bits:08x})").unwrap(),
            Self::Next(pc, bits, tail) => {
                write!(out, "(.next 0x{pc:x} 0x{bits:08x} ").unwrap();
                tail.write_lean(out);
                out.push(')');
            }
            Self::Fork(pc, bits, yes, no) => {
                write!(out, "(.fork 0x{pc:x} 0x{bits:08x} ").unwrap();
                yes.write_lean(out);
                out.push(' ');
                no.write_lean(out);
                out.push(')');
            }
            Self::Pick(pc, bits, taken, tail) => {
                write!(out, "(.pick 0x{pc:x} 0x{bits:08x} {taken} ").unwrap();
                tail.write_lean(out);
                out.push(')');
            }
        }
    }
}

type Visits = BTreeMap<u64, usize>;

struct Producer<'a> {
    code: &'a Code,
    cuts: &'a Visits,
    choices: &'a BTreeMap<u64, bool>,
    graph: Graph,
    ra: V,
    prune_constants: bool,
    nodes: usize,
    queries: usize,
    automatic: bool,
    witnesses: usize,
}

impl Producer<'_> {
    fn arrive(
        &mut self,
        state: Side,
        pc: u64,
        fuel: usize,
        mut visits: Visits,
        path: Vec<(V, bool)>,
    ) -> Result<Tree, String> {
        if let Some(limit) = self.cuts.get(&pc) {
            let count = visits.entry(pc).or_default();
            *count += 1;
            if *count >= *limit {
                return Ok(Tree::Stop(Some(pc)));
            }
        }
        self.step(state, pc, fuel, visits, path)
    }

    fn step(
        &mut self,
        mut state: Side,
        pc: u64,
        fuel: usize,
        visits: Visits,
        path: Vec<(V, bool)>,
    ) -> Result<Tree, String> {
        let fail = |reason| format!("0x{pc:x}: {reason}");
        if fuel == 0 {
            return Err(fail("ran out of segment fuel"));
        }
        if self.nodes == NODE_LIMIT {
            return Err(fail("ran out of certificate nodes"));
        }
        self.nodes += 1;
        if !self.code.contains(pc) {
            return Err(fail(
                "left the declared image domain before a cut or return",
            ));
        }
        let bits = self
            .code
            .word(pc)
            .ok_or_else(|| fail("could not fetch instruction"))?;
        if matches!(self.code.instr(pc), Some(Instr::Unimp)) {
            return Ok(Tree::Dead(pc, bits));
        }
        match symbolic_step(&mut self.graph, self.code, &mut state, pc, self.ra).map_err(fail)? {
            SymbolicStep::Return => Ok(Tree::Next(pc, bits, Box::new(Tree::Stop(None)))),
            SymbolicStep::Next(next) => {
                if next % 4 != 0 {
                    return Err(fail("unaligned successor PC"));
                }
                Ok(Tree::Next(
                    pc,
                    bits,
                    Box::new(self.arrive(state, next, fuel - 1, visits, path)?),
                ))
            }
            SymbolicStep::Fork {
                condition,
                taken,
                fallthrough,
            } => {
                if taken % 4 != 0 {
                    return Err(fail("unaligned branch target"));
                }
                let choice = self.choices.get(&pc).copied().or_else(|| {
                    if self.prune_constants {
                        self.graph.as_const(condition).map(|value| value != 0)
                    } else {
                        None
                    }
                });
                let choice = choice.or_else(|| self.witness(condition, &path));
                if let Some(select_taken) = choice {
                    let next = if select_taken { taken } else { fallthrough };
                    let tail = self.arrive(state, next, fuel - 1, visits, path)?;
                    return Ok(Tree::Pick(pc, bits, select_taken, Box::new(tail)));
                }
                let mut yes_path = path.clone();
                yes_path.push((condition, true));
                let mut no_path = path;
                no_path.push((condition, false));
                let yes = self.arrive(state.clone(), taken, fuel - 1, visits.clone(), yes_path)?;
                let no = self.arrive(state, fallthrough, fuel - 1, visits, no_path)?;
                Ok(Tree::Fork(pc, bits, Box::new(yes), Box::new(no)))
            }
        }
    }

    fn witness(&mut self, condition: V, path: &[(V, bool)]) -> Option<bool> {
        if !self.automatic || path.is_empty() {
            return None;
        }
        let direct = path
            .iter()
            .find(|(fact, _)| *fact == condition)
            .map(|(_, b)| *b);
        let answer = direct.or_else(|| {
            if self.queries >= 32 {
                return None;
            }
            for taken in [true, false] {
                self.queries += 1;
                let value = self.graph.konst(u64::from(taken));
                if smt_equal_under(&self.graph, condition, value, &Default::default(), path, 1) {
                    return Some(taken);
                }
            }
            None
        });
        self.witnesses += usize::from(answer.is_some());
        answer
    }
}

// The producer may ignore seeds it cannot express in its graph. Lean checks
// the full caller-supplied seed in the current-state environment.
fn seed_word(graph: &mut Graph, regs: &[V; 32], term: &T) -> Option<V> {
    match term {
        T::Var(r) => regs.get(usize::try_from(*r).ok()?).copied(),
        T::Lit(k) => Some(graph.konst(*k)),
        T::Rop(op, x, y) => {
            let op = match op.as_str() {
                "add" => ROp::Add,
                "sub" => ROp::Sub,
                "mul" => ROp::Mul,
                "and" => ROp::And,
                "or" => ROp::Or,
                "xor" => ROp::Xor,
                _ => return None,
            };
            let x = seed_word(graph, regs, x)?;
            let y = seed_word(graph, regs, y)?;
            Some(graph.rop(op, x, y))
        }
        T::Ld(op, memory, addr) if matches!(**memory, T::Mvar(0)) => {
            let (width, signed) = match op.as_str() {
                "lb" => (1, true),
                "lh" => (2, true),
                "lw" => (4, true),
                "ld" => (8, false),
                "lbu" => (1, false),
                "lhu" => (2, false),
                "lwu" => (4, false),
                _ => return None,
            };
            let addr = seed_word(graph, regs, addr)?;
            Some(graph.atom(Atom::Init(addr, width, signed)))
        }
        _ => None,
    }
}

fn seed_fact(graph: &mut Graph, regs: &[V; 32], term: &T) -> Option<(V, bool)> {
    match term {
        T::Br(op, x, y) => {
            let op = match op.as_str() {
                "beq" => BrOp::Beq,
                "bne" => BrOp::Bne,
                "blt" => BrOp::Blt,
                "bge" => BrOp::Bge,
                "bltu" => BrOp::Bltu,
                "bgeu" => BrOp::Bgeu,
                _ => return None,
            };
            let x = seed_word(graph, regs, x)?;
            let y = seed_word(graph, regs, y)?;
            Some((branch_cond(graph, op, x, y), true))
        }
        T::Bnot(inner) => seed_fact(graph, regs, inner).map(|(v, b)| (v, !b)),
        _ => None,
    }
}

fn number(input: &str) -> Result<u64, String> {
    let input = input.trim();
    match input.strip_prefix("0x") {
        Some(hex) => u64::from_str_radix(hex, 16),
        None => input.parse(),
    }
    .map_err(|err| format!("{input:?}: {err}"))
}

fn encoding(input: &str) -> Result<u32, String> {
    u32::try_from(number(input)?)
        .map_err(|_| format!("instruction encoding exceeds 32 bits: {input}"))
}

fn cut(input: &str) -> Result<(u64, usize), String> {
    let (pc, visits) = input.split_once(':').ok_or("expected PC:VISITS")?;
    let pc = number(pc)?;
    let visits = visits.parse::<usize>().map_err(|err| err.to_string())?;
    if pc % 4 != 0 || visits == 0 {
        return Err("cut PC must be aligned and the visit count must be positive".into());
    }
    Ok((pc, visits))
}

fn choice(input: &str) -> Result<(u64, bool), String> {
    let (pc, taken) = input
        .split_once(':')
        .ok_or("expected PC:true or PC:false")?;
    let pc = number(pc)?;
    let taken = taken.parse::<bool>().map_err(|err| err.to_string())?;
    Ok((pc, taken))
}

pub(crate) fn lean_name(input: &str) -> Result<String, String> {
    if input.split('.').all(|component| {
        let mut chars = component.chars();
        chars
            .next()
            .is_some_and(|c| c.is_ascii_alphabetic() || c == '_')
            && chars.all(|c| c.is_ascii_alphanumeric() || c == '_' || c == '\'')
    }) {
        Ok(input.to_owned())
    } else {
        Err("expected a qualified Lean identifier".into())
    }
}

fn witness_module(input: &str) -> Result<(String, String), String> {
    let (module, namespace) = input.split_once(':').unwrap_or((input, input));
    if lean_name(module).is_err() || lean_name(namespace).is_err() {
        return Err("expected a Lean MODULE[:NAMESPACE] containing hand and hand_ok".into());
    }
    Ok((module.to_owned(), namespace.to_owned()))
}

/// The code a plan replays.
#[derive(Clone, Debug)]
pub enum PlanCode {
    /// A linked RV64 range `ELF:START:SIZE`.
    Image(String),
    /// Raw instruction words at an aligned base.
    Words { base: u64, words: Vec<u32> },
}

/// How a plan's derivation is searched for. Each choice is a proposal Lean re-checks.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct PlanOptions {
    /// Propose pruning Rust-constant branches.
    pub prune_constants: bool,
    /// Use the arithmetic decider for local branch checks.
    pub arithmetic: bool,
    /// Find path-specific branch witnesses (graph lookup, bounded SMT search).
    pub auto_witnesses: bool,
    /// Use the path-aware load resolver.
    pub resolve_loads: bool,
    /// An existing HandRefs table and its HandOk proof: `(MODULE, NAMESPACE)`.
    pub hand_witnesses: Option<(String, String)>,
}

/// One segment replay: the code, where it starts and stops, the facts it starts from, the
/// branch choices proposed, and the search options. The shared input of `dev segment` and
/// `cert replay` ([`generate_segment`]).
#[derive(Clone, Debug)]
pub struct ReplayPlan {
    /// The Lean namespace of the plan's definitions.
    pub namespace: String,
    pub code: PlanCode,
    /// The entry pc (default: the start of the range).
    pub entry: Option<u64>,
    /// Stop at a pc on the given arrival, counted after steps.
    pub cuts: Vec<(u64, usize)>,
    /// Segment-entry facts in the relational term syntax (a Lean premise).
    pub seeds: Vec<String>,
    /// Proposed branch directions at pcs (Lean proves each under its path).
    pub choices: Vec<(u64, bool)>,
    /// Maximum number of instructions on each path.
    pub fuel: usize,
    pub options: PlanOptions,
}

/// The command-line form of a plan's schedule and options (`dev segment`, one-plan
/// `cert replay`).
#[derive(Args, Clone, Debug)]
pub struct PlanArgs {
    /// Segment entry PC (defaults to the start of the range).
    #[arg(long, value_parser = number)]
    pub entry: Option<u64>,
    /// Stop at PC on the specified arrival, counted after steps. May be repeated.
    #[arg(long, value_parser = cut, value_name = "PC:VISITS")]
    pub cut: Vec<(u64, usize)>,
    /// Maximum number of instructions on each path.
    #[arg(long, default_value_t = DEFAULT_FUEL)]
    pub fuel: usize,
    /// Propose pruning Rust-constant branches. Lean must confirm each choice.
    #[arg(long)]
    pub prune_constants: bool,
    /// Propose a particular branch at a PC. Lean must prove the choice under the path.
    #[arg(long, value_parser = choice, value_name = "PC:BOOL")]
    pub choose: Vec<(u64, bool)>,
    /// Segment-entry fact in the existing relational term syntax. Soundness is a Lean premise.
    #[arg(long, value_name = "TERM")]
    pub seed: Vec<String>,
    /// Use the existing arithmetic decider for selected local branch checks.
    #[arg(long)]
    pub arithmetic: bool,
    /// Find path-specific branch witnesses via graph lookup and bounded SMT search.
    /// Each proposal is checked by Lean's arithmetic decider at the exact tree node.
    #[arg(long)]
    pub auto_witnesses: bool,
    /// Use the existing path-aware load resolver.
    #[arg(long)]
    pub resolve_loads: bool,
    /// Import an existing HandRefs table and its HandOk proof as MODULE[:NAMESPACE].
    #[arg(long, value_parser = witness_module, value_name = "MODULE[:NAMESPACE]")]
    pub hand_witnesses: Option<(String, String)>,
}

pub(crate) const DEFAULT_FUEL: usize = 32;

impl PlanArgs {
    /// Whether any schedule or option is given (all are per plan).
    pub(crate) fn is_set(&self) -> bool {
        self.entry.is_some()
            || !self.cut.is_empty()
            || self.fuel != DEFAULT_FUEL
            || !self.choose.is_empty()
            || !self.seed.is_empty()
            || self.options() != PlanOptions::default()
    }

    fn options(&self) -> PlanOptions {
        PlanOptions {
            prune_constants: self.prune_constants,
            arithmetic: self.arithmetic,
            auto_witnesses: self.auto_witnesses,
            resolve_loads: self.resolve_loads,
            hand_witnesses: self.hand_witnesses.clone(),
        }
    }

    pub(crate) fn plan(&self, namespace: String, code: PlanCode) -> ReplayPlan {
        ReplayPlan {
            namespace,
            code,
            entry: self.entry,
            cuts: self.cut.clone(),
            seeds: self.seed.clone(),
            choices: self.choose.clone(),
            fuel: self.fuel,
            options: self.options(),
        }
    }
}

/// One `[[plan]]` of a plans file (`cert replay --plans FILE.toml`).
#[derive(serde::Deserialize)]
#[serde(deny_unknown_fields)]
struct PlanEntry {
    name: String,
    /// `START:SIZE` in the bundle's ELF.
    range: String,
    entry: Option<String>,
    #[serde(default)]
    cuts: Vec<String>,
    fuel: Option<usize>,
    #[serde(default)]
    choose: Vec<String>,
    #[serde(default)]
    seeds: Vec<String>,
    #[serde(default)]
    prune_constants: bool,
    #[serde(default)]
    arithmetic: bool,
    #[serde(default)]
    auto_witnesses: bool,
    #[serde(default)]
    resolve_loads: bool,
    hand_witnesses: Option<String>,
}

/// A plans file: the plans in composition order, and an optional summary contract
/// `FILE:DECL` (relative to the plans file) for two plans.
#[derive(serde::Deserialize)]
#[serde(deny_unknown_fields)]
struct PlansFile {
    contract: Option<String>,
    plan: Vec<PlanEntry>,
}

/// The plans of a plans file over `image` (the bundle's ELF), with the contract reference.
pub(crate) fn read_plans(
    path: &std::path::Path,
    image: &str,
) -> Result<(Vec<ReplayPlan>, Option<String>), String> {
    let text = std::fs::read_to_string(path).map_err(|e| format!("{}: {e}", path.display()))?;
    let file: PlansFile = toml::from_str(&text).map_err(|e| format!("{}: {e}", path.display()))?;
    let contract = file.contract.map(|c| {
        let rel = std::path::Path::new(&c);
        match path.parent() {
            Some(dir) if rel.is_relative() => dir.join(rel).display().to_string(),
            _ => c,
        }
    });
    let plans = file
        .plan
        .into_iter()
        .map(|p| {
            let at = |e: String| format!("plan {}: {e}", p.name);
            Ok(ReplayPlan {
                code: PlanCode::Image(format!("{image}:{}", p.range)),
                entry: p.entry.as_deref().map(number).transpose().map_err(at)?,
                cuts: p
                    .cuts
                    .iter()
                    .map(|c| cut(c))
                    .collect::<Result<_, _>>()
                    .map_err(at)?,
                seeds: p.seeds,
                choices: p
                    .choose
                    .iter()
                    .map(|c| choice(c))
                    .collect::<Result<_, _>>()
                    .map_err(at)?,
                fuel: p.fuel.unwrap_or(DEFAULT_FUEL),
                options: PlanOptions {
                    prune_constants: p.prune_constants,
                    arithmetic: p.arithmetic,
                    auto_witnesses: p.auto_witnesses,
                    resolve_loads: p.resolve_loads,
                    hand_witnesses: p
                        .hand_witnesses
                        .as_deref()
                        .map(witness_module)
                        .transpose()
                        .map_err(at)?,
                },
                namespace: p.name,
            })
        })
        .collect::<Result<_, String>>()?;
    Ok((plans, contract))
}

/// `dev segment`: one plan as a standalone Lean module.
#[derive(Args)]
pub struct SegmentArgs {
    /// A linked RV64 function range as ELF:START:SIZE.
    #[arg(long, required_unless_present = "words", conflicts_with = "words")]
    image: Option<String>,
    /// Raw 32-bit instruction words, comma-separated.
    #[arg(long, value_delimiter = ',', value_parser = encoding, requires = "base")]
    words: Vec<u32>,
    /// Base address for --words.
    #[arg(long, value_parser = number, requires = "words")]
    base: Option<u64>,
    #[command(flatten)]
    plan: PlanArgs,
    /// Lean namespace for this plan, so independently exported plans can be imported together.
    #[arg(long, default_value = "ReplayArtifact", value_parser = lean_name)]
    namespace: String,
    /// Write a kernel-checkable Lean replay module to this file.
    #[arg(long)]
    emit_lean: PathBuf,
}

impl SegmentArgs {
    fn emit(&self) -> Result<(), String> {
        let code = match (&self.image, self.base) {
            (Some(image), _) => PlanCode::Image(image.clone()),
            (None, Some(base)) => PlanCode::Words {
                base,
                words: self.words.clone(),
            },
            (None, None) => return Err("raw words require --base".into()),
        };
        let lean = generate_segment(&self.plan.plan(self.namespace.clone(), code), false)?;
        std::fs::write(&self.emit_lean, lean)
            .map_err(|err| format!("{}: {err}", self.emit_lean.display()))
    }

    pub fn run(self) -> ExitCode {
        match self.emit() {
            Ok(()) => ExitCode::SUCCESS,
            Err(error) => {
                eprintln!("{error}");
                ExitCode::from(3)
            }
        }
    }
}

fn words_code(base: u64, words: &[u32]) -> Result<Code, String> {
    if base % 4 != 0 || words.is_empty() {
        return Err("expected nonempty words at an aligned base".into());
    }
    let hi = base
        .checked_add(4 * words.len() as u64)
        .ok_or("code range overflows")?;
    Ok(Code {
        base,
        words: words.to_vec(),
        lo: base,
        hi,
        extra: Vec::new(),
    })
}

/// The Lean module of one plan: the code, its domain, the replay tree the Rust search found,
/// and the `decide +kernel` check of it. With `shared_image`, the plan reads the bundle's
/// `ReplayImage` and gives `plan` and `certified` for `ReplayVerified`.
pub fn generate_segment(plan: &ReplayPlan, shared_image: bool) -> Result<String, String> {
    if !(1..=MAX_FUEL).contains(&plan.fuel) {
        return Err(format!("fuel must be between 1 and {MAX_FUEL}"));
    }
    let image = match &plan.code {
        PlanCode::Image(range) => Some(crate::cli::replay_image(range)?),
        PlanCode::Words { .. } => None,
    };
    let raw;
    let code = match (&image, &plan.code) {
        (Some((_, code, _)), _) => code,
        (None, PlanCode::Words { base, words }) => {
            raw = words_code(*base, words)?;
            &raw
        }
        (None, PlanCode::Image(_)) => unreachable!(),
    };
    let opts = &plan.options;
    let pc = plan.entry.unwrap_or(code.lo);
    let cuts: Visits = plan.cuts.iter().copied().collect();
    if cuts.len() != plan.cuts.len() {
        return Err("duplicate cut PC".into());
    }
    let choices: BTreeMap<_, _> = plan.choices.iter().copied().collect();
    if choices.len() != plan.choices.len() {
        return Err("duplicate branch choice PC".into());
    }
    let seed = plan
        .seeds
        .iter()
        .map(|text| {
            crate::certificate::parse_expr(
                text,
                &BTreeMap::new(),
                crate::certificate::Target::Riscv64,
            )
        })
        .collect::<Result<Vec<_>, _>>()?;
    let mut graph = Graph::default();
    let state = symbolic_entry(&mut graph, 0);
    let initial_facts = seed
        .iter()
        .filter_map(|t| seed_fact(&mut graph, &state.regs, t))
        .collect();
    let mut producer = Producer {
        code,
        cuts: &cuts,
        choices: &choices,
        ra: state.regs[1],
        graph,
        prune_constants: opts.prune_constants,
        nodes: 0,
        automatic: opts.auto_witnesses,
        queries: 0,
        witnesses: 0,
    };
    let started = std::time::Instant::now();
    let tree = producer.step(state, pc, plan.fuel, Visits::new(), initial_facts)?;
    let searched = started.elapsed();
    let exporting = std::time::Instant::now();
    let mut lean = String::from("import NoCompiler.ISA.RV64.Rel.Composition.Segment.Replay\n");
    if shared_image {
        lean.push_str(
            "import ReplayImage
import NoCompiler.ISA.RV64.Rel.Composition.Replay.Workflow
",
        );
    } else if image.is_some() {
        lean.push_str("import NoCompiler.ISA.RV64.Rel.Composition.Replay.Elf\n");
    }
    if let Some((module, _)) = &opts.hand_witnesses {
        writeln!(lean, "import {module}").unwrap();
    }
    writeln!(
        lean,
        "\nnamespace {}\nopen NoCompiler NoCompiler.ISA.RV64 NoCompiler.Rel NoCompiler.ISA.RV64.Rel\n",
        plan.namespace
    )
    .unwrap();
    write!(lean, "def code : Code := ⟨0x{:x}, #[", code.base).unwrap();
    for (index, word) in code.words.iter().enumerate() {
        if index != 0 {
            lean.push_str(", ");
        }
        write!(lean, "0x{word:08x}#32").unwrap();
    }
    writeln!(
        lean,
        "]⟩\ndef domain : Dom := [(0x{:x}, {})]",
        code.lo,
        code.hi - code.lo
    )
    .unwrap();
    if shared_image {
        lean.push_str(
            "noncomputable def imageRead := ReplayImage.read\ndef imageSize := ReplayImage.size\n",
        );
        lean.push_str("theorem imageBound : replayElfBound imageSize imageRead code = true := by\n  first | decide +kernel | fail \"ELF binding: selected bytes, width, or mapping disagree\"\n");
    } else if let Some((path, _, size)) = &image {
        let path = path
            .to_str()
            .ok_or("ELF path must be UTF-8 for Lean export")?;
        if path.chars().any(char::is_control) {
            return Err("ELF path contains a control character".into());
        }
        let path = serde_json::to_string(path).map_err(|e| e.to_string())?;
        let depth = size.div_ceil(8).next_power_of_two().ilog2();
        writeln!(lean, "open NoCompiler.Deployment.RV64.Elf\nnoncomputable def imageTree : PTree {depth} := file_tree {path} {depth}\ndef imageSize : Nat := file_size {path}\nnoncomputable def imageRead (i : Nat) : Option UInt8 := if i < imageSize then getP {depth} imageTree i else none\ntheorem imageBound : replayElfBound imageSize imageRead code = true := by decide +kernel\ntheorem imageFetch {{pc w}} (h : code.fetch pc = some w) : ∃ headers, NoCompiler.Deployment.parseElfHeaders NoCompiler.Deployment.linux4K 243 imageSize (NoCompiler.Deployment.readBytesLEFrom imageRead) = some headers ∧ replayElfFetch headers imageRead pc = some (.ordinary, w) := replayElfBound_fetch imageBound h").unwrap();
    }
    let entries = cuts.iter().map(|(pc, n)| format!("(0x{pc:x}, {n})"));
    writeln!(
        lean,
        "def cuts : List (Word × Nat) := [{}]",
        entries.collect::<Vec<_>>().join(", ")
    )
    .unwrap();
    writeln!(
        lean,
        "def entry : Word := 0x{pc:x}\ndef fuel : Nat := {}",
        plan.fuel
    )
    .unwrap();
    lean.push_str("def tree : Gen.Replay :=\n  ");
    tree.write_lean(&mut lean);
    writeln!(
        lean,
        "\ndef seed : Path := factsPath [{}]",
        seed.iter()
            .map(crate::certificate::lean)
            .collect::<Vec<_>>()
            .join(", ")
    )
    .unwrap();
    let check = if shared_image
        || opts.auto_witnesses
        || opts.arithmetic
        || opts.resolve_loads
        || opts.hand_witnesses.is_some()
    {
        let (base, base_sound) = if opts.auto_witnesses || opts.arithmetic {
            ("decArith", "decArith_sound")
        } else {
            ("Path.lookup", "lookup_sound")
        };
        if let Some((_, namespace)) = &opts.hand_witnesses {
            writeln!(
                lean,
                "def decision : Path → Tm → Option Bool := decHand {namespace}.hand {base}"
            )
            .unwrap();
            writeln!(lean,
                "theorem decision_sound : DecSound decision := decHand_sound {namespace}.hand_ok {base_sound}"
            ).unwrap();
        } else {
            writeln!(lean, "def decision : Path → Tm → Option Bool := {base}").unwrap();
            writeln!(
                lean,
                "theorem decision_sound : DecSound decision := {base_sound}"
            )
            .unwrap();
        }
        if opts.resolve_loads {
            lean.push_str("def loads := resolveP decision\n");
            lean.push_str("theorem loads_sound : LdSound loads := resolveP_ld decision_sound\n");
        } else {
            lean.push_str("def loads := (segmentCfg code domain cuts).ldf\n");
            lean.push_str("theorem loads_sound : LdSound loads := fun ρ _ op m a _ => nf_eval ρ (.ld op m a)\n");
        }
        "replaySegmentWith code domain cuts decision loads fuel entry seed tree"
    } else {
        "replaySegment code domain cuts fuel entry seed tree"
    };
    let proof = if opts.auto_witnesses {
        "by first | decide +kernel | fail \"unsupported replay: an automatic branch witness or local transition did not check\""
    } else {
        "by decide +kernel"
    };
    writeln!(lean,
        "def outcomes := ({check}).getD []\ntheorem accepted : ({check}).isSome = true := {proof}\ntheorem checked : {check} = some outcomes := Gen.replayOut_eq_some accepted\n",
    ).unwrap();
    if shared_image {
        lean.push_str("def plan : NoCompiler.ISA.RV64.Rel.Composition.ReplayWorkflow.Plan := ⟨code, domain, cuts, fuel, entry, seed, tree, decision, loads⟩\n");
    }
    if shared_image {
        lean.push_str("theorem certified : plan.CertifiedAt imageSize imageRead := ⟨imageBound, decision_sound, loads_sound, accepted⟩\n");
    } else if image.is_some() {
        writeln!(lean, "theorem certified : replayElfBound imageSize imageRead code = true ∧ {check} = some outcomes := ⟨imageBound, checked⟩").unwrap();
    }
    writeln!(lean, "\nend {}", plan.namespace).unwrap();
    eprintln!(
        "{} nodes, {} automatic witnesses, {} SMT queries, {} bytes, search {:.3} ms, export {:.3} ms (Lean check pending)",
        producer.nodes,
        producer.witnesses,
        producer.queries,
        lean.len(),
        searched.as_secs_f64() * 1000.0,
        exporting.elapsed().as_secs_f64() * 1000.0
    );
    Ok(lean)
}
