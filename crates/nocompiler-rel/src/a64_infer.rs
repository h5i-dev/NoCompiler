//! Bounded concrete samples for AArch64 certificate proposals.
//! The relational checker, not the trace interpreter, decides every obligation.

use nocompiler_arch::Flow;
use nocompiler_core::{Addr, AddrRange, Arch, MemoryMap, Perms, Segment};
use nocompiler_ir::{
    interp::{Machine, Step, step},
    lift::aarch64::{gpr_offset, lift, sp_offset},
    op::{IrOp, Op, Space},
};

use crate::{
    emu::Mark,
    infer::{Registers, Rng, Run, loop_candidates, loop_points},
    prove::Side,
    relcert::REGS_A64,
};

const ABI: Registers = Registers {
    names: &REGS_A64,
    first: 0,
    arg_start: 0,
    prefer_equal: true,
};
const SP: usize = 31;
const LINK: usize = 30;
const MAX_INSNS: u64 = 256;
const FUEL: u64 = 1024;
const STACK: u64 = 4096;
const BUFFER: u64 = 2048;

fn offset(r: usize) -> u64 {
    if r == SP {
        sp_offset()
    } else {
        gpr_offset(r as u8)
    }
}

struct Instruction {
    target: Option<u64>,
    ops: Vec<IrOp>,
}

struct Program {
    entry: u64,
    insns: Vec<Instruction>,
}

impl Program {
    fn new(side: &Side) -> Result<Self, String> {
        let n = side.size / 4;
        if !side.callees.is_empty() || n == 0 || n > MAX_INSNS || side.size % 4 != 0 {
            return Err("expected a leaf function of 1 to 256 instructions".into());
        }
        let start = side
            .entry
            .checked_sub(side.base)
            .filter(|n| n % 4 == 0)
            .ok_or("entry is outside the aligned code image")?
            / 4;
        let words = side
            .words
            .get(start as usize..(start + n) as usize)
            .ok_or("function is outside the code image")?;
        Self::from_words(side.entry, words)
    }

    fn from_words(entry: u64, words: &[u32]) -> Result<Self, String> {
        let end = entry
            .checked_add(4 * words.len() as u64)
            .ok_or("function address overflow")?;
        let mut insns = Vec::new();
        for (i, word) in words.iter().enumerate() {
            let pc = Addr(entry + 4 * i as u64);
            let insn = nocompiler_arch::decode(&Arch::AArch64, &word.to_le_bytes(), pc)
                .ok_or_else(|| format!("decode failed at {pc}"))?;
            let target = match insn.flow {
                Flow::Branch(t) | Flow::CondBranch(t) if (entry..end).contains(&t.get()) => {
                    Some(t.get())
                }
                Flow::Next | Flow::Return => None,
                _ => return Err(format!("unsupported control flow at {pc}")),
            };
            let lifted = lift(&insn);
            if !lifted.complete
                || lifted.ops.iter().any(|op| {
                    op.op == Op::Undefine
                        || op.out.iter().chain(op.inputs()).any(|v| {
                            v.space == Space::Register
                                && v.offset >= nocompiler_ir::lift::aarch64::vec_offset(0)
                        })
                })
            {
                return Err(format!("unsupported integer lift at {pc}"));
            }
            insns.push(Instruction {
                target,
                ops: lifted.ops,
            });
        }
        Ok(Self { entry, insns })
    }

    fn at(&self, pc: u64) -> Option<&Instruction> {
        let d = pc.checked_sub(self.entry)?;
        if d % 4 != 0 {
            return None;
        }
        self.insns.get((d / 4) as usize)
    }

    fn loops(&self) -> Vec<Vec<u64>> {
        loop_points(self.entry, self.entry + 4 * self.insns.len() as u64, |pc| {
            self.at(pc).and_then(|i| i.target)
        })
    }

    fn trace<'a>(
        &self,
        entry: &[u64; 32],
        memory: &'a MemoryMap,
        loops: &[Vec<u64>],
        zone: u64,
    ) -> Option<(Machine<'a>, Vec<Mark>)> {
        let mut m = Machine::over(memory);
        for (r, &value) in entry.iter().enumerate() {
            m.set_reg(offset(r), 8, value);
        }
        let mut marks = Vec::new();
        let mut pc = self.entry;
        let mut stack_bytes = 0;
        for _ in 0..FUEL {
            let insn = self.at(pc)?;
            if loops.iter().flatten().any(|&p| p == pc) {
                let stack: Vec<_> = m
                    .written()
                    .range(entry[SP] - zone..entry[SP])
                    .map(|(&a, &b)| (entry[SP] - a, b))
                    .collect();
                stack_bytes += stack.len();
                if stack_bytes > 16_384 {
                    return None;
                }
                marks.push(Mark {
                    pc,
                    regs: std::array::from_fn(|r| m.reg(offset(r), 8)),
                    outside: 0, // Only used for straight-line cut discovery.
                    stack,
                });
            }
            pc += 4;
            m.end_instruction();
            for op in &insn.ops {
                let action = step(&mut m, op);
                if !m.unknown_reads.is_empty() {
                    return None;
                }
                match action {
                    Step::Next => {}
                    Step::Jump(t) => {
                        pc = t.get();
                        break;
                    }
                    Step::Leave(t) if t.get() == entry[LINK] => return Some((m, marks)),
                    _ => return None,
                }
            }
        }
        None
    }
}

fn sample_input(rng: &mut Rng) -> ([u64; 32], MemoryMap) {
    let mut entry = std::array::from_fn(|_| rng.next());
    entry[SP] = 0x7000_0000 - 16 * rng.below(64);
    entry[LINK] = 0x4000_0000 + 4 * rng.below(1 << 20);
    let mut mem = MemoryMap::new();
    let mut seed = |start, len| {
        let bytes = (0..len)
            .step_by(8)
            .flat_map(|_| rng.next().to_le_bytes())
            .collect();
        let range = AddrRange::sized(Addr(start), len).unwrap();
        mem.add(Segment::new(range, Perms::new(true, true, false), "sample", 0, bytes).unwrap());
    };
    seed(entry[SP] - STACK, STACK);
    // Mix short counts with buffers at separate bases. Vary their alignment in
    // the seeded range so that the affine solver sees more than page-aligned pointers.
    for (r, value) in entry.iter_mut().enumerate().skip(ABI.arg_start).take(8) {
        if *value & 1 == 0 {
            *value = (*value >> 32) % 17;
        } else {
            let base = 0x1000_0000 + (r as u64) * 0x0100_0000 + ((*value >> 32) % 1024) * 4096;
            *value = base + 8 + (*value >> 16) % 64;
            seed(base, BUFFER);
        }
    }
    (entry, mem)
}

fn same_observation(
    l: &Machine<'_>,
    r: &Machine<'_>,
    outs: &[u8],
    sp: u64,
    zone: u64,
    mem: &MemoryMap,
) -> bool {
    let byte = |m: &Machine<'_>, a| {
        m.written()
            .get(&a)
            .copied()
            .or_else(|| mem.slice(Addr(a), 1).map(|b| b[0]))
    };
    outs.iter()
        .all(|&q| l.reg(offset(q as usize), 8) == r.reg(offset(q as usize), 8))
        && l.written()
            .keys()
            .chain(r.written().keys())
            .all(|&a| (sp - zone..sp).contains(&a) || byte(l, a) == byte(r, a))
}

pub(crate) fn propose(l: &Side, r: &Side, outs: &[u8], zone: u64) -> Result<Vec<String>, String> {
    let (l, r) = (Program::new(l)?, Program::new(r)?);
    let (ll, lr) = (l.loops(), r.loops());
    if ll.len() != lr.len() || zone > STACK {
        return Err("expected matching loop counts and a zone of at most 4096 bytes".into());
    }
    let mut rng = Rng(1);
    let mut runs = Vec::new();
    // Sampling only filters the data used to suggest invariants. In particular
    // a mismatch supplies neither a precondition nor a counterexample.
    let mut marks = 0;
    for _ in 0..128 {
        let (entry, memory) = sample_input(&mut rng);
        if let (Some((ml, left)), Some((mr, right))) = (
            l.trace(&entry, &memory, &ll, zone),
            r.trace(&entry, &memory, &lr, zone),
        ) && same_observation(&ml, &mr, outs, entry[SP], zone, &memory)
        {
            marks += left.len() + right.len();
            runs.push(Run {
                entry,
                log: vec![],
                left,
                right,
            });
            if marks >= 8192 {
                break;
            }
        }
    }
    if runs.len() < 3 {
        return Err("fewer than three comparable clean sample pairs".into());
    }
    let head = format!(
        "outs {}\nzone {zone}\n",
        outs.iter()
            .map(|&q| ABI.names[q as usize])
            .collect::<Vec<_>>()
            .join(" ")
    );
    if ll.is_empty() {
        return Ok(vec![head]);
    }
    let candidates = loop_candidates(&runs, &ll, &lr, &head, ABI);
    if candidates.is_empty() {
        return Err("no loop cut alignment found in the clean samples".into());
    }
    Ok(candidates)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn records_loop_visits_and_stack_writes() {
        let p = Program::from_words(
            0x1000,
            &[
                0xd10043ff, // sub sp, sp, #16
                0xf90003e0, // str x0, [sp]
                0xf94003e0, // ldr x0, [sp]
                0xf1000421, // subs x1, x1, #1
                0x54ffffc1, // b.ne back to the load
                0x910043ff, // add sp, sp, #16
                0xd65f03c0, // ret
            ],
        )
        .unwrap();
        let mut entry = [0; 32];
        entry[0] = 0x1234;
        entry[1] = 3;
        entry[LINK] = 0x2000;
        entry[SP] = 0x8000;
        let memory = MemoryMap::new();
        let loops = p.loops();
        assert_eq!(loops, vec![vec![0x1008]]);
        let (end, marks) = p.trace(&entry, &memory, &loops, 16).unwrap();
        assert_eq!(
            marks.iter().map(|m| m.regs[1]).collect::<Vec<_>>(),
            [3, 2, 1]
        );
        assert_eq!(marks[0].regs[SP], 0x7ff0);
        assert_eq!(marks[0].stack[..2], [(16, 0x34), (15, 0x12)]);
        assert_eq!(end.reg(offset(0), 8), entry[0]);
        assert_eq!(end.reg(offset(SP), 8), entry[SP]);
    }

    #[test]
    fn abandons_incomplete_traces() {
        let mut entry = [0; 32];
        entry[SP] = 0x8000;
        entry[LINK] = 0x2000;
        let memory = MemoryMap::new();
        for words in [
            &[0x14000000][..],         // b . (fuel exhaustion)
            &[0xd65f0000],             // ret x0 (wrong sentinel)
            &[0xf94003e0, 0xd65f03c0], // ldr x0, [sp]; ret (unseeded read)
        ] {
            let p = Program::from_words(0x1000, words).unwrap();
            assert!(p.trace(&entry, &memory, &p.loops(), 0).is_none());
        }
        assert!(Program::from_words(0x1000, &[0x1e602800]).is_err()); // fadd d0, d0, d0
    }
}
