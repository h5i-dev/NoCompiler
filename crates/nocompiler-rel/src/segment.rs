//! Untrusted derivation production using the relational checker's RV64 symbolic step.

use crate::check::{
    Atom, Graph, Side, SymbolicStep, V, branch_cond, smt_equal_under, symbolic_entry, symbolic_step,
};
use crate::emu::Code;
use crate::relcert::T;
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
    /// Segment entry PC (defaults to the start of the range).
    #[arg(long, value_parser = number)]
    entry: Option<u64>,
    /// Stop at PC on the specified arrival, counted after steps. May be repeated.
    #[arg(long, value_parser = cut, value_name = "PC:VISITS")]
    cut: Vec<(u64, usize)>,
    /// Maximum number of instructions on each path.
    #[arg(long, default_value_t = 32)]
    fuel: usize,
    /// Propose pruning Rust-constant branches. Lean must confirm each choice.
    #[arg(long)]
    prune_constants: bool,
    /// Propose a particular branch at a PC. Lean must prove the choice under the path.
    #[arg(long, value_parser = choice, value_name = "PC:BOOL")]
    choose: Vec<(u64, bool)>,
    /// Segment-entry fact in the existing relational term syntax. Soundness is a Lean premise.
    #[arg(long, value_name = "TERM")]
    seed: Vec<String>,
    /// Use the existing arithmetic decider for selected local branch checks.
    #[arg(long)]
    arithmetic: bool,
    /// Find path-specific branch witnesses via graph lookup and bounded SMT search.
    /// Each proposal is checked by Lean's arithmetic decider at the exact tree node.
    #[arg(long)]
    auto_witnesses: bool,
    /// Use the existing path-aware load resolver.
    #[arg(long)]
    resolve_loads: bool,
    /// Import an existing HandRefs table and its HandOk proof as MODULE[:NAMESPACE].
    #[arg(long, value_parser = witness_module, value_name = "MODULE[:NAMESPACE]")]
    hand_witnesses: Option<(String, String)>,
    /// Lean namespace for this plan, so independently exported plans can be imported together.
    #[arg(long, default_value = "ReplayArtifact", value_parser = lean_name)]
    namespace: String,
    /// Write a kernel-checkable Lean replay module to this file.
    #[arg(long)]
    emit_lean: PathBuf,
}

impl SegmentArgs {
    fn code(&self) -> Result<Code, String> {
        let base = self.base.ok_or("raw words require --base")?;
        if base % 4 != 0 || self.words.is_empty() {
            return Err("expected nonempty words at an aligned base".into());
        }
        let hi = base
            .checked_add(4 * self.words.len() as u64)
            .ok_or("code range overflows")?;
        Ok(Code {
            base,
            words: self.words.clone(),
            lo: base,
            hi,
            extra: Vec::new(),
        })
    }

    fn emit(&self) -> Result<(), String> {
        let lean = self.render(false)?;
        std::fs::write(&self.emit_lean, lean)
            .map_err(|err| format!("{}: {err}", self.emit_lean.display()))
    }

    pub(crate) fn render(&self, shared_image: bool) -> Result<String, String> {
        if !(1..=MAX_FUEL).contains(&self.fuel) {
            return Err(format!("fuel must be between 1 and {MAX_FUEL}"));
        }
        let image = self
            .image
            .as_deref()
            .map(crate::cli::replay_image)
            .transpose()?;
        let raw;
        let code = if let Some((_, code, _)) = &image {
            code
        } else {
            raw = self.code()?;
            &raw
        };
        let pc = self.entry.unwrap_or(code.lo);
        let cuts: Visits = self.cut.iter().copied().collect();
        if cuts.len() != self.cut.len() {
            return Err("duplicate cut PC".into());
        }
        let choices: BTreeMap<_, _> = self.choose.iter().copied().collect();
        if choices.len() != self.choose.len() {
            return Err("duplicate branch choice PC".into());
        }
        let seed = self
            .seed
            .iter()
            .map(|text| crate::relcert::parse_expr(text, &BTreeMap::new()))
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
            prune_constants: self.prune_constants,
            nodes: 0,
            automatic: self.auto_witnesses,
            queries: 0,
            witnesses: 0,
        };
        let started = std::time::Instant::now();
        let tree = producer.step(state, pc, self.fuel, Visits::new(), initial_facts)?;
        let searched = started.elapsed();
        let exporting = std::time::Instant::now();
        let mut lean = String::from("import NoCompiler.Rel.Composition.SegmentReplay\n");
        if shared_image {
            lean.push_str(
                "import ReplayImage
import NoCompiler.Rel.Composition.ReplayWorkflow
",
            );
        } else if image.is_some() {
            lean.push_str("import NoCompiler.Rel.Composition.ReplayElf\n");
        }
        if let Some((module, _)) = &self.hand_witnesses {
            writeln!(lean, "import {module}").unwrap();
        }
        writeln!(
            lean,
            "\nnamespace {}\nopen NoCompiler NoCompiler.Rel\n",
            self.namespace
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
            lean.push_str("noncomputable def imageRead := ReplayImage.read\ndef imageSize := ReplayImage.size\n");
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
            writeln!(lean, "open NoCompiler.Rel.ReplaceMixedElf\nnoncomputable def imageTree : PTree {depth} := file_tree {path} {depth}\ndef imageSize : Nat := file_size {path}\nnoncomputable def imageRead (i : Nat) : Option UInt8 := if i < imageSize then getP {depth} imageTree i else none\ntheorem imageBound : replayElfBound imageSize imageRead code = true := by decide +kernel\ntheorem imageFetch {{pc w}} (h : code.fetch pc = some w) : ∃ headers, NoCompiler.Deployment.parseElfHeaders NoCompiler.Deployment.linux4K 243 imageSize (NoCompiler.Deployment.readBytesLEFrom imageRead) = some headers ∧ replayElfFetch headers imageRead pc = some (.ordinary, w) := replayElfBound_fetch imageBound h").unwrap();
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
            self.fuel
        )
        .unwrap();
        lean.push_str("def tree : Gen.Replay :=\n  ");
        tree.write_lean(&mut lean);
        writeln!(
            lean,
            "\ndef seed : Path := factsPath [{}]",
            seed.iter()
                .map(crate::relcert::lean)
                .collect::<Vec<_>>()
                .join(", ")
        )
        .unwrap();
        let check = if shared_image
            || self.auto_witnesses
            || self.arithmetic
            || self.resolve_loads
            || self.hand_witnesses.is_some()
        {
            let (base, base_sound) = if self.auto_witnesses || self.arithmetic {
                ("decArith", "decArith_sound")
            } else {
                ("Path.lookup", "lookup_sound")
            };
            if let Some((_, namespace)) = &self.hand_witnesses {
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
            if self.resolve_loads {
                lean.push_str("def loads := resolveP decision\n");
                lean.push_str(
                    "theorem loads_sound : LdSound loads := resolveP_ld decision_sound\n",
                );
            } else {
                lean.push_str("def loads := (segmentCfg code domain cuts).ldf\n");
                lean.push_str("theorem loads_sound : LdSound loads := fun ρ _ op m a _ => nf_eval ρ (.ld op m a)\n");
            }
            "replaySegmentWith code domain cuts decision loads fuel entry seed tree"
        } else {
            "replaySegment code domain cuts fuel entry seed tree"
        };
        let proof = if self.auto_witnesses {
            "by first | decide +kernel | fail \"unsupported replay: an automatic branch witness or local transition did not check\""
        } else {
            "by decide +kernel"
        };
        writeln!(lean,
            "def outcomes := ({check}).getD []\ntheorem accepted : ({check}).isSome = true := {proof}\ntheorem checked : {check} = some outcomes := Gen.replayOut_eq_some accepted\n",
        ).unwrap();
        if shared_image {
            lean.push_str("def plan : ReplayWorkflow.Plan := ⟨code, domain, cuts, fuel, entry, seed, tree, decision, loads⟩\n");
        }
        if shared_image {
            lean.push_str("theorem certified : plan.CertifiedAt imageSize imageRead := ⟨imageBound, decision_sound, loads_sound, accepted⟩\n");
        } else if image.is_some() {
            writeln!(lean, "theorem certified : replayElfBound imageSize imageRead code = true ∧ {check} = some outcomes := ⟨imageBound, checked⟩").unwrap();
        }
        writeln!(lean, "\nend {}", self.namespace).unwrap();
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
