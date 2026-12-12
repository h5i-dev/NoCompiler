//! `nocompiler equiv dev fn-mask`: the dead map of one function and its leaf callees, for a lockstep of
//! two runs of the same code from states that differ in some registers (Lean:
//! `Rel/Replacement/Composition/CongrRV64V`, the table checked by `Person/Conv/Fallback/Basic`).
//!
//! A forward walk from a seed pc with the registers that may differ, inside the given ranges:
//! each instruction drops the register it writes and must read none that may differ. Calls are
//! `auipc ra; jalr ra` pairs (the walk goes to the pair's target); a `ret` (`jalr zero, 0(ra)`)
//! at a listed exit ends the walk, any other `ret` goes to every call's return site (`jalr + 4`).
//! Nothing here is trusted: Lean checks the table step by step.

use std::collections::{BTreeMap, BTreeSet};
use std::path::PathBuf;
use std::process::ExitCode;

use clap::Args;
use nocompiler_rv::isa::{Instr, Reg, decode};

use super::rv64::upper;
use crate::deployment::elf::{Text, hex, parse_elf, parse_hex};

#[derive(Args)]
pub struct FnMaskArgs {
    /// The executable.
    elf: PathBuf,
    /// The seed `PC:R,R,…` (registers by number).
    #[arg(long)]
    seed: String,
    /// A range `LO:HI` of the walk (repeatable).
    #[arg(long = "range", required = true)]
    ranges: Vec<String>,
    /// The pc of a `ret` that leaves the function (repeatable).
    #[arg(long = "exit")]
    exits: Vec<String>,
    /// Registers that may differ after a callee returns (`R,R,…`), besides those already.
    #[arg(long, default_value = "")]
    clobber: String,
    /// The Lean namespace of the output.
    #[arg(long)]
    namespace: String,
    /// The Lean file to write.
    #[arg(long)]
    out: PathBuf,
}

/// The walk's result: the dead map, the call `jalr` pcs, the exits reached.
pub(crate) struct FnMask {
    pub(crate) dead: Vec<(u64, Vec<u8>)>,
    pub(crate) calls: Vec<u64>,
    pub(crate) exits: Vec<u64>,
}

fn word(text: &Text, pc: u64) -> Option<u32> {
    text.get(pc, 4).filter(|w| w & 3 == 3 && w & 0x1f != 0x1f)
}

/// The `auipc ra; jalr ra, off(ra)` pairs in `ranges`: the `jalr` pc and the target.
fn call_pairs(text: &Text, ranges: &[(u64, u64)]) -> BTreeMap<u64, u64> {
    let mut out = BTreeMap::new();
    for &(lo, hi) in ranges {
        for pc in (lo + 4..hi).step_by(4) {
            let (Some(w0), Some(w1)) = (word(text, pc - 4), word(text, pc)) else {
                continue;
            };
            if let (Some(Instr::Auipc(Reg(1), u)), Some(Instr::Jalr(Reg(1), Reg(1), o))) =
                (decode(w0), decode(w1))
            {
                let t = (pc - 4)
                    .wrapping_add(upper(u.value) as u64)
                    .wrapping_add(o.signed() as u64)
                    & !1;
                out.insert(pc, t);
            }
        }
    }
    out
}

pub(crate) fn fn_mask(
    text: &Text,
    seed: (u64, BTreeSet<u8>),
    ranges: &[(u64, u64)],
    exits: &[u64],
    clobber: &BTreeSet<u8>,
) -> Result<FnMask, String> {
    let calls = call_pairs(text, ranges);
    let rets: Vec<u64> = calls.keys().map(|c| c + 4).collect();
    let mut map: BTreeMap<u64, BTreeSet<u8>> = BTreeMap::new();
    let mut work = vec![seed.0];
    let mut seen_exits = BTreeSet::new();
    let mut visited = BTreeSet::from([seed.0]);
    map.insert(seed.0, seed.1);
    let mut fuel = 1_000_000;
    while let Some(pc) = work.pop() {
        fuel -= 1;
        if fuel == 0 {
            return Err("fn-mask: no fixpoint".into());
        }
        if !ranges.iter().any(|&(lo, hi)| lo <= pc && pc < hi) {
            return Err(format!("fn-mask: {} is outside the ranges", hex(pc)));
        }
        let k = map[&pc].clone();
        let w = word(text, pc)
            .ok_or_else(|| format!("fn-mask: {}: not a 4-byte instruction", hex(pc)))?;
        let i = decode(w).ok_or_else(|| format!("fn-mask: {}: undecoded {w:#010x}", hex(pc)))?;
        if let Some(r) = i.srcs().iter().find(|r| k.contains(&r.0)) {
            return Err(format!(
                "fn-mask: {} reads x{} that may differ",
                hex(pc),
                r.0
            ));
        }
        let mut k2 = k.clone();
        if let Some(rd) = i.dest() {
            k2.remove(&rd.0);
        }
        let succs: Vec<u64> = match i {
            Instr::Jal(_, o) => vec![pc.wrapping_add(o.signed() as u64)],
            Instr::Branch(_, _, _, o) => vec![pc + 4, pc.wrapping_add(o.signed() as u64)],
            Instr::Jalr(Reg(0), Reg(1), o) if o.signed() == 0 => {
                if exits.contains(&pc) {
                    seen_exits.insert(pc);
                    vec![]
                } else {
                    // a callee may be replaced by one that clobbers more: `clobber` may differ
                    k2.extend(clobber.iter().copied());
                    rets.clone()
                }
            }
            Instr::Jalr(Reg(1), Reg(1), _) => {
                vec![*calls.get(&pc).ok_or_else(|| {
                    format!("fn-mask: {}: a jalr ra without its auipc ra", hex(pc))
                })?]
            }
            Instr::Jalr(..) | Instr::Unimp | Instr::Ecall => {
                return Err(format!("fn-mask: {}: an unmodelled jump", hex(pc)));
            }
            _ => vec![pc + 4],
        };
        for q in succs {
            let e = map.entry(q).or_default();
            // every reached pc is walked once, and again when more registers may differ
            if visited.insert(q) || !k2.is_subset(e) {
                e.extend(k2.iter().copied());
                work.push(q);
            }
        }
    }
    Ok(FnMask {
        dead: map
            .into_iter()
            .filter(|(_, k)| !k.is_empty())
            .map(|(pc, k)| (pc, k.into_iter().collect()))
            .collect(),
        calls: calls.keys().copied().collect(),
        exits: seen_exits.into_iter().collect(),
    })
}

fn range(s: &str) -> Result<(u64, u64), String> {
    let (a, b) = s.split_once(':').ok_or("expected LO:HI")?;
    Ok((parse_hex(a)?, parse_hex(b)?))
}

impl FnMaskArgs {
    fn generate(&self) -> Result<String, String> {
        let bytes = std::fs::read(&self.elf).map_err(|e| format!("{}: {e}", self.elf.display()))?;
        let elf = parse_elf(bytes)?;
        let xs: Vec<_> = elf.segs.iter().filter(|s| s.flags & 1 != 0).collect();
        let [ts] = xs[..] else {
            return Err("expected exactly one executable LOAD segment".into());
        };
        let text = Text {
            bytes: &elf.bytes,
            base: ts.vaddr,
            off: ts.off,
            size: ts.filesz,
        };
        let (pc, regs) = self
            .seed
            .split_once(':')
            .ok_or("--seed: expected PC:R,R,…")?;
        let dead: BTreeSet<u8> = regs
            .split(',')
            .filter(|r| !r.is_empty())
            .map(|r| r.trim().parse::<u8>().map_err(|e| format!("--seed: {e}")))
            .collect::<Result<_, _>>()?;
        let ranges: Vec<(u64, u64)> = self
            .ranges
            .iter()
            .map(|r| range(r))
            .collect::<Result<_, _>>()?;
        let exits: Vec<u64> = self
            .exits
            .iter()
            .map(|e| parse_hex(e))
            .collect::<Result<_, _>>()?;
        let clobber: BTreeSet<u8> = self
            .clobber
            .split(',')
            .filter(|r| !r.is_empty())
            .map(|r| {
                r.trim()
                    .parse::<u8>()
                    .map_err(|e| format!("--clobber: {e}"))
            })
            .collect::<Result<_, _>>()?;
        let m = fn_mask(&text, (parse_hex(pc)?, dead), &ranges, &exits, &clobber)?;
        let words = |v: &[u64]| {
            v.iter()
                .map(|p| format!("{}#64", hex(*p)))
                .collect::<Vec<_>>()
                .join(", ")
        };
        let dead = m
            .dead
            .iter()
            .map(|(p, k)| {
                let k: Vec<String> = k.iter().map(u8::to_string).collect();
                format!("({}#64, [{}])", hex(*p), k.join(", "))
            })
            .collect::<Vec<_>>()
            .join(",\n  ");
        Ok(format!(
            "import NoCompiler.ISA.RV64.Machine\n\n/-! Generated by `nocompiler equiv dev fn-mask` (seed {}; ranges {}; exits {}; clobber {}): `K` the registers that\n    may differ at each pc (absent: none), `calls` the `jalr` pcs of the `auipc ra; jalr ra`\n    calls, `exits` the `ret`s reached that leave the function. Checked in Lean, not trusted. -/\n\nnamespace {ns}\nopen NoCompiler NoCompiler.ISA.RV64\n\ndef K : List (Word × List Reg) := [\n  {dead}]\n\ndef calls : List Word := [{}]\n\ndef exits : List Word := [{}]\n\nend {ns}\n",
            self.seed,
            self.ranges.join(", "),
            self.exits.join(", "),
            self.clobber,
            words(&m.calls),
            words(&m.exits),
            ns = self.namespace,
        ))
    }

    pub fn run(self) -> ExitCode {
        match self.generate() {
            Ok(s) => match std::fs::write(&self.out, s) {
                Ok(()) => ExitCode::SUCCESS,
                Err(e) => {
                    eprintln!("{}: {e}", self.out.display());
                    ExitCode::from(3)
                }
            },
            Err(e) => {
                eprintln!("{e}");
                ExitCode::from(3)
            }
        }
    }
}
