//! The stack map (`Replacement/Mixed/DeadStackScan`, `stackOk`): the bytes below `sp` the
//! region's stack zone may have left different, followed from the return sites as `sp`-relative
//! windows until the original program overwrites them.
//!
//! The walk starts at each return site with the window `[-N, 0)` (the region's zone, `zoneW N`,
//! below the `sp` the region restores, H-retsp). At each instruction:
//! - `sp` moves by `addi sp, sp, imm` only (`spStep`); an instruction writing `sp` otherwise, or
//!   an unmodelled one, ends the walk without a map (`None`);
//! - a read through `sp` must miss the window (`rdOk`); a read through another register, or one
//!   through `sp` that meets the window, makes the pc an exception of `Xr` (H-deadstack, reads:
//!   `DeadStackReadHyp`);
//! - an integer store through `sp` of a register that is not dead there (and `sp` not dead)
//!   removes its bytes from the window, when they lie in one range of it (`cut`);
//! - the window after it, moved to the new `sp` (`shiftW`), joins each static successor's;
//!   a `ret` of a known function (its return sites) and the `jalr ra` of an `auipc ra` pair (the
//!   pair's target) make the pc an exception of `Xj` (H-deadstack, jumps: `DeadStackJumpHyp`);
//!   any other dynamic jump ends the walk without a map;
//! - an `ecall` passes the window to `pc + 4` (H-deadstack, system calls: `SysStackHyp`).
//!
//! An empty window ends the walk; a pc that fetches or decodes nothing has no step.

use std::collections::{BTreeMap, BTreeSet};

use nocompiler_rv::isa::{IOp, Instr, Reg, decode};

use super::continuations::IndirectCalls;
use super::rv64::{cjump, fetch};
use crate::deployment::elf::Text;

/// A window: sorted, disjoint, nonempty half-open `sp`-relative ranges `[s, e)`.
pub(crate) type Window = Vec<(i64, i64)>;

/// The stack map and its exceptions.
#[derive(Debug, Default, PartialEq)]
pub(crate) struct StackMapX {
    /// At each pc, the window (nonempty).
    pub map: Vec<(u64, Window)>,
    /// The pcs whose reads the obligation H-deadstack (reads) covers.
    pub xr: Vec<u64>,
    /// The dynamic jumps the obligation H-deadstack (jumps) covers.
    pub xj: Vec<u64>,
}

#[derive(Debug, PartialEq, Eq)]
pub(crate) enum StackWalkError {
    Limit,
    /// A window leaves `[-BOUND, BOUND]` at this pc.
    Bound(u64),
    Protected(u64),
    Unmodeled(u64),
    UnknownJump(u64),
    NoReturnSite {
        pc: u64,
        entry: u64,
    },
    /// An `sp`-relative read meets the window: H-deadstack (reads) would be false there.
    ReadInWindow {
        pc: u64,
        off: i64,
        len: u64,
    },
}

impl std::fmt::Display for StackWalkError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Limit => write!(
                f,
                "the stack-window walk did not converge within its limits"
            ),
            Self::Bound(pc) => write!(
                f,
                "the stack window at {pc:#x} leaves the walk's offset bound (the window follows `sp` up past the callers' frames)"
            ),
            Self::Protected(pc) => {
                write!(f, "a nonempty stack window reaches protected pc {pc:#x}")
            }
            Self::Unmodeled(pc) => write!(f, "unsupported instruction or stack change at {pc:#x}"),
            Self::UnknownJump(pc) => write!(f, "no stack-window successors are known at {pc:#x}"),
            Self::NoReturnSite { pc, entry } => write!(
                f,
                "nonempty stack window at return {pc:#x} in function {entry:#x}, but no continuation was found (indirect callers are not inferred)"
            ),
            Self::ReadInWindow { pc, off, len } => write!(
                f,
                "the read of {len} bytes at sp{off:+} at {pc:#x} meets the stack window (H-deadstack would be false there)"
            ),
        }
    }
}

/// Where an instruction goes.
#[derive(Debug, PartialEq)]
enum Succ {
    Next,
    Jump(i64),
    Branch(i64),
    /// `ret` (`jalr zero, 0(ra)` or `c.jr ra`).
    Ret,
    /// A word-width `jalr ra` or register tail jump (`jr rs`, `rs` not `ra`), with candidates
    /// supplied by the shared call resolver.
    Call,
    Ecall,
    /// Any other dynamic jump.
    Stop,
}

/// What the walk needs of one instruction (as `spStep`, `rdSp`, `wrSp`, `staticSuccs` read the
/// decoded operation).
#[derive(Debug, PartialEq)]
struct Op {
    /// `spStep`: the move of `sp` (`None`: written otherwise).
    d: Option<i64>,
    /// `rdSp`: the reads, `sp`-relative (`None`: a read through another register).
    reads: Option<Vec<(i64, u64)>>,
    /// `wrSp`: an integer store through `sp` (offset, width, value register).
    wr: Option<(i64, u64, u8)>,
    succ: Succ,
}

fn op(d: Option<i64>, reads: Option<Vec<(i64, u64)>>) -> Op {
    Op {
        d,
        reads,
        wr: None,
        succ: Succ::Next,
    }
}

/// `spStep` of an instruction writing `rd` (not `addi`): `sp` unchanged unless it is `rd`.
fn keeps(rd: u8) -> Option<i64> {
    if rd == 2 { None } else { Some(0) }
}

fn sext(v: u32, bits: u32) -> i64 {
    let v = v as i64;
    if v & (1 << (bits - 1)) != 0 {
        v - (1 << bits)
    } else {
        v
    }
}

/// A 4-byte instruction (`decodeFetched` of an ordinary word): `None` when it does not decode,
/// or is not one the walk follows (floating-point arithmetic, CSR accesses, `fence`: unmodelled,
/// `spStep` gives up on them).
fn op32(w: u32) -> Option<Option<Op>> {
    if let Some(i) = decode(w) {
        let d = match i {
            Instr::IOp(IOp::Addi, rd, rs1, imm) if rd.0 == 2 => {
                if rs1.0 == 2 {
                    Some(imm.signed())
                } else {
                    None
                }
            }
            _ => i.dest().map_or(Some(0), |r| keeps(r.0)),
        };
        let reads = match i {
            Instr::Load(o, _, rs1, imm) => (rs1.0 == 2).then(|| vec![(imm.signed(), o.width())]),
            _ => Some(vec![]),
        };
        let wr = match i {
            Instr::Store(o, rs1, rs2, imm) if rs1.0 == 2 => Some((imm.signed(), o.width(), rs2.0)),
            _ => None,
        };
        let succ = match i {
            Instr::Jal(_, o) => Succ::Jump(o.signed()),
            Instr::Branch(_, _, _, o) => Succ::Branch(o.signed()),
            Instr::Jalr(Reg(0), Reg(1), o) if o.signed() == 0 => Succ::Ret,
            Instr::Jalr(Reg(1), _, _) => Succ::Call,
            Instr::Jalr(Reg(0), rs, _) if rs != Reg(1) => Succ::Call,
            Instr::Jalr(..) | Instr::Unimp => Succ::Stop,
            Instr::Ecall => Succ::Ecall,
            _ => Succ::Next,
        };
        return Some(Some(Op { d, reads, wr, succ }));
    }
    let b = |lo: u32, n: u32| (w >> lo) & ((1 << n) - 1);
    let (rd, rs1, f3) = (b(7, 5) as u8, b(15, 5) as u8, b(12, 3));
    match w & 0x7f {
        // flw / fld
        0x07 if f3 == 2 || f3 == 3 => {
            let n = if f3 == 2 { 4 } else { 8 };
            Some(Some(op(
                Some(0),
                (rs1 == 2).then(|| vec![(sext(b(20, 12), 12), n)]),
            )))
        }
        // fsw / fsd
        0x27 if f3 == 2 || f3 == 3 => Some(Some(op(Some(0), Some(vec![])))),
        // lr / sc / amo
        0x2f if f3 == 2 || f3 == 3 => {
            let n = if f3 == 2 { 4 } else { 8 };
            let sc = b(27, 5) == 3;
            let reads = if sc {
                Some(vec![])
            } else {
                (rs1 == 2).then(|| vec![(0, n)])
            };
            Some(Some(op(keeps(rd), reads)))
        }
        // Anything else the walk does not follow.
        _ => None,
    }
}

/// A 2-byte instruction, as `decodeCompressed` expands it: `Some(None)` when it does not decode.
fn op16(h: u32) -> Option<Op> {
    let b = |lo: u32, n: u32| (h >> lo) & ((1 << n) - 1);
    let (f, rd, rs2, bit) = (b(13, 3), b(7, 5) as u8, b(2, 5) as u8, b(12, 1));
    let imm6 = sext(bit * 32 + b(2, 5), 6);
    let load_stack = (b(2, 3) * 64 + bit * 32 + b(5, 2) * 8) as i64;
    let word_stack = (b(2, 2) * 64 + bit * 32 + b(4, 3) * 4) as i64;
    let store_stack = (b(7, 3) * 64 + b(10, 3) * 8) as i64;
    let word_store_stack = (b(7, 2) * 64 + b(9, 4) * 4) as i64;
    let next = |d: Option<i64>, reads: Option<Vec<(i64, u64)>>| Some(op(d, reads));
    match (h & 3, f) {
        (0, 0) => {
            let off = b(7, 4) * 64 + b(11, 2) * 16 + b(5, 1) * 8 + b(6, 1) * 4;
            if off == 0 {
                None
            } else {
                next(Some(0), Some(vec![]))
            }
        }
        // c.fld, c.lw, c.ld: through `rs1'` (never `sp`).
        (0, 1..=3) => next(Some(0), None),
        // c.fsd, c.sw, c.sd: through `rs1'`.
        (0, 5..=7) => next(Some(0), Some(vec![])),
        (1, 0) => next(if rd == 2 { Some(imm6) } else { Some(0) }, Some(vec![])),
        (1, 1) if rd == 0 => None,
        (1, 1 | 2) => next(keeps(rd), Some(vec![])),
        (1, 3) => {
            let off = bit * 512 + b(3, 2) * 128 + b(5, 1) * 64 + b(2, 1) * 32 + b(6, 1) * 16;
            if rd == 2 && off != 0 {
                next(Some(sext(off, 10)), Some(vec![]))
            } else if rd != 0 && rd != 2 && bit * 32 + b(2, 5) != 0 {
                next(Some(0), Some(vec![]))
            } else {
                None
            }
        }
        (1, 4) => {
            if b(10, 2) == 3 && bit == 1 && b(5, 2) >= 2 {
                None
            } else {
                next(Some(0), Some(vec![]))
            }
        }
        (1, 5) => cjump(h, 0).map(|t| Op {
            d: Some(0),
            reads: Some(vec![]),
            wr: None,
            succ: Succ::Jump(t as i64),
        }),
        (1, 6 | 7) => cjump(h, 0).map(|t| Op {
            d: Some(0),
            reads: Some(vec![]),
            wr: None,
            succ: Succ::Branch(t as i64),
        }),
        (2, 0) => next(keeps(rd), Some(vec![])),
        (2, 1) => next(Some(0), Some(vec![(load_stack, 8)])),
        (2, 2 | 3) if rd == 0 => None,
        (2, 2) => next(keeps(rd), Some(vec![(word_stack, 4)])),
        (2, 3) => next(keeps(rd), Some(vec![(load_stack, 8)])),
        (2, 4) => {
            if rs2 == 0 {
                if rd == 0 {
                    None
                } else {
                    Some(Op {
                        d: Some(0),
                        reads: Some(vec![]),
                        wr: None,
                        succ: if bit == 0 && rd == 1 {
                            Succ::Ret
                        } else {
                            Succ::Stop
                        },
                    })
                }
            } else {
                next(keeps(rd), Some(vec![]))
            }
        }
        (2, 5) => next(Some(0), Some(vec![])),
        (2, 6) => Some(Op {
            wr: Some((word_store_stack, 4, rs2)),
            ..op(Some(0), Some(vec![]))
        }),
        (2, 7) => Some(Op {
            wr: Some((store_stack, 8, rs2)),
            ..op(Some(0), Some(vec![]))
        }),
        _ => None,
    }
}

/// The union of two windows.
fn join_w(a: &Window, b: &Window) -> Window {
    let mut v: Vec<(i64, i64)> = a.iter().chain(b).copied().filter(|(s, e)| s < e).collect();
    v.sort_unstable();
    let mut out: Window = Vec::new();
    for (s, e) in v {
        match out.last_mut() {
            Some(l) if s <= l.1 => l.1 = l.1.max(e),
            _ => out.push((s, e)),
        }
    }
    out
}

/// `cut`: the window without `[c, c + m)`, where it lies in one range.
fn cut(w: &Window, c: i64, m: i64) -> Window {
    w.iter()
        .flat_map(|&(s, e)| {
            if s <= c && c + m <= e {
                vec![(s, c), (c + m, e)]
            } else {
                vec![(s, e)]
            }
        })
        .filter(|(s, e)| s < e)
        .collect()
}

/// `rdOk`: `[o, o + m)` misses the window.
fn misses(w: &Window, o: i64, m: i64) -> bool {
    w.iter().all(|&(s, e)| o + m <= s || e <= o)
}

/// The stack map from the return sites `rets` with the zone of `n` bytes, the dead map `dead`
/// (pc, the registers that may differ), and the function symbols `funcs` (for `ret`).
/// Reports where a nonempty window cannot be propagated.
#[allow(clippy::too_many_arguments)]
pub(crate) fn stack_map(
    text: &Text,
    funcs: &[(u64, u64)],
    rets: &[u64],
    dead: &[(u64, Vec<u8>)],
    n: u64,
    lo: u64,
    hi: u64,
    calls: &IndirectCalls,
) -> Result<StackMapX, StackWalkError> {
    let w0: Window = vec![(-(n as i64), 0)];
    let seeds: Vec<(u64, Window)> = rets.iter().map(|&q| (q, w0.clone())).collect();
    stack_map_s(text, funcs, &seeds, dead, &[(lo, hi)], calls)
}

/// The window `w` (offsets from `sp` at `from`) carried through the straight-line instructions
/// `[from, to)`: their stores cut it, their `sp` adjustments shift it. `None` at an instruction
/// the walk does not model or a jump.
pub(crate) fn through(text: &Text, from: u64, to: u64, w: &Window) -> Option<Window> {
    let mut w = w.clone();
    let mut pc = from;
    while pc < to {
        let (len, o) = match fetch(text, pc)? {
            (4, x) => (4, op32(x)??),
            (_, h) => (2, op16(h)?),
        };
        if o.succ != Succ::Next {
            return None;
        }
        let d = o.d?;
        if let Some((c, m, _)) = o.wr {
            w = cut(&w, c, m as i64);
        }
        w = w.iter().map(|&(s, e)| (s - d, e - d)).collect();
        pc += len;
    }
    Some(w)
}

/// `stack_map` from seeds with their own windows, around several regions `[lo, hi)` (the walk
/// gives up inside one with the window nonempty).
pub(crate) fn stack_map_s(
    text: &Text,
    funcs: &[(u64, u64)],
    seeds: &[(u64, Window)],
    dead: &[(u64, Vec<u8>)],
    regions: &[(u64, u64)],
    calls: &IndirectCalls,
) -> Result<StackMapX, StackWalkError> {
    const BOUND: i64 = 1 << 40;
    let dead: BTreeMap<u64, &Vec<u8>> = dead.iter().map(|(pc, k)| (*pc, k)).collect();
    let mut map: BTreeMap<u64, Window> = BTreeMap::new();
    let (mut xr, mut xj) = (BTreeSet::new(), BTreeSet::new());
    let mut work: Vec<u64> = Vec::new();
    let join = |map: &mut BTreeMap<u64, Window>, work: &mut Vec<u64>, q: u64, w: &Window| {
        let e = map.entry(q).or_default();
        let j = join_w(e, w);
        if j != *e {
            *e = j;
            work.push(q);
        }
    };
    for (q, w) in seeds {
        join(&mut map, &mut work, *q, w);
    }
    let mut fuel = 100_000;
    while let Some(pc) = work.pop() {
        fuel -= 1;
        if fuel == 0 {
            return Err(StackWalkError::Limit);
        }
        if regions.iter().any(|&(lo, hi)| lo <= pc && pc < hi) {
            return Err(StackWalkError::Protected(pc));
        }
        let w = map[&pc].clone();
        if w.iter().any(|&(s, e)| s < -BOUND || e > BOUND) {
            return Err(StackWalkError::Bound(pc));
        }
        let Some(st) = step(text, funcs, &dead, calls, pc, &w)? else {
            continue;
        };
        if st.other_read {
            xr.insert(pc);
        }
        if st.dynamic {
            xj.insert(pc);
        }
        let (w2, succs) = (st.after, st.succs);
        for q in succs {
            join(&mut map, &mut work, q, &w2);
        }
    }
    Ok(StackMapX {
        map: map.into_iter().filter(|(_, w)| !w.is_empty()).collect(),
        xr: xr.into_iter().collect(),
        xj: xj.into_iter().collect(),
    })
}

/// One pc of the walk: the window after it (moved to the new `sp`) and where it goes.
struct Step {
    /// A read through another register (`Xr`).
    other_read: bool,
    /// A dynamic jump (`ret`, a register call or tail jump: `Xj`).
    dynamic: bool,
    after: Window,
    /// The successors; empty when `after` is.
    succs: Vec<u64>,
}

/// The step at `pc` with the window `w`. `None` at a pc that fetches or decodes nothing. An
/// `sp`-relative read meeting `w` is an error (`ReadInWindow`), as is a nonempty window at a
/// dynamic jump without known targets.
fn step(
    text: &Text,
    funcs: &[(u64, u64)],
    dead: &BTreeMap<u64, &Vec<u8>>,
    calls: &IndirectCalls,
    pc: u64,
    w: &Window,
) -> Result<Option<Step>, StackWalkError> {
    let (len, o) = match fetch(text, pc) {
        None => return Ok(None),
        Some((4, x)) => match op32(x).ok_or(StackWalkError::Unmodeled(pc))? {
            Some(o) => (4, o),
            None => return Ok(None),
        },
        Some((_, h)) => match op16(h) {
            Some(o) => (2, o),
            None => return Ok(None),
        },
    };
    if o.succ == Succ::Ecall {
        return Ok(Some(Step {
            other_read: false,
            dynamic: false,
            after: w.clone(),
            succs: vec![pc + 4],
        }));
    }
    let d = o.d.ok_or(StackWalkError::Unmodeled(pc))?;
    let other_read = match &o.reads {
        Some(l) => {
            if let Some(&(off, m)) = l.iter().find(|&&(c, m)| !misses(w, c, m as i64)) {
                return Err(StackWalkError::ReadInWindow { pc, off, len: m });
            }
            false
        }
        None => true,
    };
    let live = |r: u8| !dead.get(&pc).is_some_and(|k| k.contains(&r));
    let w1 = match o.wr {
        Some((c, m, r)) if live(r) && live(2) => cut(w, c, m as i64),
        _ => w.clone(),
    };
    let after: Window = w1.iter().map(|&(s, e)| (s - d, e - d)).collect();
    let dynamic = matches!(o.succ, Succ::Ret | Succ::Call);
    if after.is_empty() {
        return Ok(Some(Step {
            other_read,
            dynamic,
            after,
            succs: vec![],
        }));
    }
    let succs: Vec<u64> = match o.succ {
        Succ::Next => vec![pc + len],
        Succ::Jump(t) => vec![pc.wrapping_add(t as u64)],
        Succ::Branch(t) => vec![pc + len, pc.wrapping_add(t as u64)],
        Succ::Ret => {
            let &(entry, _) = funcs
                .iter()
                .find(|(s, n)| *s <= pc && pc < s + n)
                .ok_or(StackWalkError::UnknownJump(pc))?;
            calls
                .successors(text, funcs, pc)
                .ok_or(StackWalkError::NoReturnSite { pc, entry })?
                .into_iter()
                .collect()
        }
        Succ::Call => calls
            .targets(text, pc)
            .ok_or(StackWalkError::UnknownJump(pc))?
            .into_iter()
            .collect(),
        Succ::Ecall | Succ::Stop => return Err(StackWalkError::UnknownJump(pc)),
    };
    Ok(Some(Step {
        other_read,
        dynamic,
        after,
        succs,
    }))
}

/// `w` lies in `v` (`winLe`): each range of `w` inside one of `v`.
fn win_le(w: &Window, v: &Window) -> bool {
    w.iter()
        .all(|&(s, e)| s >= e || v.iter().any(|&(a, b)| a <= s && e <= b))
}

/// Why a stack map would make an H-deadstack hypothesis false (or is not closed).
#[derive(Debug, PartialEq, Eq)]
pub(crate) enum ScanViolation {
    /// The step at `pc` fails (an `sp`-relative read in the window, an unresolved `ret` or jump,
    /// an unmodelled instruction).
    Step(StackWalkError),
    /// The window after `pc`, moved to the new `sp`, is not covered at `to` (`dynamic`: a landing
    /// of a `ret` or register jump, H-deadstack (jumps) would be false; else `stackOk` fails).
    Uncovered { pc: u64, to: u64, dynamic: bool },
    /// A read through another register at `pc` that `Xr` does not list.
    MissingXr(u64),
    /// A dynamic jump at `pc` with a nonempty window that `Xj` does not list.
    MissingXj(u64),
}

impl std::fmt::Display for ScanViolation {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Step(e) => write!(f, "{e}"),
            Self::Uncovered {
                pc,
                to,
                dynamic: true,
            } => write!(
                f,
                "the window after the dynamic jump at {pc:#x} is not covered where it lands, {to:#x} (H-deadstack (jumps) would be false)"
            ),
            Self::Uncovered {
                pc,
                to,
                dynamic: false,
            } => write!(
                f,
                "the window after {pc:#x} is not covered at its successor {to:#x}"
            ),
            Self::MissingXr(pc) => {
                write!(f, "{pc:#x} reads through another register but is not in Xr")
            }
            Self::MissingXj(pc) => write!(f, "{pc:#x} is a dynamic jump but is not in Xj"),
        }
    }
}

/// Checks a stack map before it is emitted: at each pc of the map, the step succeeds (no
/// `sp`-relative read in the window, every `ret` and register jump with known landings), the
/// window after it is covered at every successor and landing (so the H-deadstack (jumps)
/// hypothesis can hold), and `Xr` / `Xj` list the exceptions. The landings are those the
/// scanner knows (static callers, `--indirect-call` candidates): the check rejects maps that are
/// wrong for them; it does not show that they are all.
pub(crate) fn check_map(
    text: &Text,
    funcs: &[(u64, u64)],
    dead: &[(u64, Vec<u8>)],
    calls: &IndirectCalls,
    s: &StackMapX,
) -> Vec<ScanViolation> {
    let dead: BTreeMap<u64, &Vec<u8>> = dead.iter().map(|(pc, k)| (*pc, k)).collect();
    let map: BTreeMap<u64, &Window> = s.map.iter().map(|(pc, w)| (*pc, w)).collect();
    let (xr, xj): (BTreeSet<u64>, BTreeSet<u64>) = (
        s.xr.iter().copied().collect(),
        s.xj.iter().copied().collect(),
    );
    let mut out = Vec::new();
    let empty = Window::new();
    for (&pc, &w) in &map {
        let st = match step(text, funcs, &dead, calls, pc, w) {
            Ok(Some(st)) => st,
            Ok(None) => continue,
            Err(e) => {
                out.push(ScanViolation::Step(e));
                continue;
            }
        };
        if st.other_read && !xr.contains(&pc) {
            out.push(ScanViolation::MissingXr(pc));
        }
        if st.dynamic && !st.after.is_empty() && !xj.contains(&pc) {
            out.push(ScanViolation::MissingXj(pc));
        }
        for to in st.succs {
            if !win_le(&st.after, map.get(&to).copied().unwrap_or(&empty)) {
                out.push(ScanViolation::Uncovered {
                    pc,
                    to,
                    dynamic: st.dynamic,
                });
            }
        }
    }
    out
}

/// `check_map` as an error: the first violations, one per line.
pub(crate) fn checked(
    text: &Text,
    funcs: &[(u64, u64)],
    dead: &[(u64, Vec<u8>)],
    calls: &IndirectCalls,
    s: StackMapX,
) -> Result<StackMapX, String> {
    let v = check_map(text, funcs, dead, calls, &s);
    if v.is_empty() {
        return Ok(s);
    }
    let shown: Vec<String> = v.iter().take(10).map(|x| format!("  {x}")).collect();
    Err(format!(
        "the stack map would make an H-deadstack hypothesis false ({} problems):\n{}",
        v.len(),
        shown.join("\n")
    ))
}

/// A window as Lean (`Win`): `(offset, length)` with the offset a 64-bit word.
pub(crate) fn lean_win(w: &Window) -> String {
    format!(
        "[{}]",
        w.iter()
            .map(|&(s, e)| format!("({:#x}, {})", s as u64, e - s))
            .collect::<Vec<_>>()
            .join(", ")
    )
}

/// The stack map as Lean (`StackMap`).
pub(crate) fn lean_map(s: &StackMapX) -> String {
    format!(
        "[{}]",
        s.map
            .iter()
            .map(|(pc, w)| format!("({pc:#x}, {})", lean_win(w)))
            .collect::<Vec<_>>()
            .join(", ")
    )
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn windows() {
        assert_eq!(join_w(&vec![(-16, -8)], &vec![(-8, 0)]), vec![(-16, 0)]);
        assert_eq!(
            join_w(&vec![(-16, -12)], &vec![(-8, 0)]),
            vec![(-16, -12), (-8, 0)]
        );
        assert_eq!(cut(&vec![(-16, 0)], -8, 8), vec![(-16, -8)]);
        assert_eq!(cut(&vec![(-16, 0)], -12, 4), vec![(-16, -12), (-8, 0)]);
        // Not inside one range: kept (as `cut1`).
        assert_eq!(cut(&vec![(-16, 0)], -4, 8), vec![(-16, 0)]);
        assert!(misses(&vec![(-16, 0)], 0, 8));
        assert!(!misses(&vec![(-16, 0)], -4, 8));
        assert_eq!(lean_win(&vec![(-16, 0)]), "[(0xfffffffffffffff0, 16)]");
    }

    #[test]
    fn compressed() {
        // c.addi16sp sp, -48 (0x7179)
        assert_eq!(op16(0x7179).unwrap().d, Some(-48));
        // c.sdsp ra, 40(sp) (0xf406)
        assert_eq!(op16(0xf406).unwrap().wr, Some((40, 8, 1)));
        // c.ldsp ra, 40(sp) (0x70a2)
        assert_eq!(op16(0x70a2).unwrap().reads, Some(vec![(40, 8)]));
        // c.jr ra (0x8082)
        assert_eq!(op16(0x8082).unwrap().succ, Succ::Ret);
        // c.addi sp, 16 is `addi sp, sp, 16` (0x0141)
        assert_eq!(op16(0x0141).unwrap().d, Some(16));
        // c.mv sp, s0 (0x8122) writes sp: give up
        assert_eq!(op16(0x8122).unwrap().d, None);
    }

    #[test]
    fn ordinary() {
        // addi sp, sp, -32
        assert_eq!(op32(0xfe010113).unwrap().unwrap().d, Some(-32));
        // sd ra, 24(sp)
        assert_eq!(op32(0x00113c23).unwrap().unwrap().wr, Some((24, 8, 1)));
        // ld a0, 0(a1): a read through another register
        assert_eq!(op32(0x0005b503).unwrap().unwrap().reads, None);
        // fld fa0, 8(sp)
        assert_eq!(op32(0x00813507).unwrap().unwrap().reads, Some(vec![(8, 8)]));
        // fadd.d: not followed
        assert!(op32(0x02b57553).is_none());
    }

    fn text(words: &[u32]) -> Vec<u8> {
        words.iter().flat_map(|w| w.to_le_bytes()).collect()
    }

    const PROG: [u32; 6] = [
        0xff010113, // addi sp, sp, -16
        0x00113423, // sd ra, 8(sp)
        0x00813023, // sd s0, 0(sp)
        0x01010113, // addi sp, sp, 16
        0x0005b503, // ld a0, 0(a1)
        0x00000073, // ecall
    ];

    #[test]
    fn return_with_window_requires_a_continuation() {
        // The call at 0x1000 is indirect, so it provides no inferred return edge for 0x1008.
        let bytes = text(&[0x000600e7, 0x00000013, 0x00008067]);
        let text = Text {
            bytes: &bytes,
            base: 0x1000,
            off: 0,
            size: bytes.len() as u64,
        };
        let result = stack_map(
            &text,
            &[(0x1008, 4)],
            &[0x1008],
            &[],
            16,
            0x2000,
            0x2004,
            &IndirectCalls::default(),
        );
        assert_eq!(
            result,
            Err(StackWalkError::NoReturnSite {
                pc: 0x1008,
                entry: 0x1008
            })
        );
    }

    #[test]
    fn through_displaced() {
        let b = text(&PROG);
        let t = Text {
            bytes: &b,
            base: 0x1000,
            off: 0,
            size: b.len() as u64,
        };
        // the window below the entry sp, after `addi sp, -16; sd ra, 8(sp)`
        assert_eq!(
            through(&t, 0x1000, 0x1008, &vec![(-16, 0)]),
            Some(vec![(0, 8)])
        );
        // a resume seed beside the return sites, two regions
        let s = stack_map_s(
            &t,
            &[],
            &[(0x1008, vec![(0, 8)])],
            &[],
            &[(0x8000, 0x8010), (0x9000, 0x9004)],
            &IndirectCalls::default(),
        )
        .unwrap();
        assert_eq!(s.map, vec![(0x1008, vec![(0, 8)])]);
    }

    #[test]
    fn walk_overwritten() {
        let b = text(&PROG);
        let t = Text {
            bytes: &b,
            base: 0x1000,
            off: 0,
            size: b.len() as u64,
        };
        let s = stack_map(
            &t,
            &[],
            &[0x1000],
            &[],
            16,
            0x8000,
            0x8010,
            &IndirectCalls::default(),
        )
        .unwrap();
        assert_eq!(
            s.map,
            vec![
                (0x1000, vec![(-16, 0)]),
                (0x1004, vec![(0, 16)]),
                (0x1008, vec![(0, 8)])
            ]
        );
        assert!(s.xr.is_empty() && s.xj.is_empty());
    }

    #[test]
    fn walk_left_and_read() {
        let b = text(&PROG);
        let t = Text {
            bytes: &b,
            base: 0x1000,
            off: 0,
            size: b.len() as u64,
        };
        let s = stack_map(
            &t,
            &[],
            &[0x1000],
            &[],
            32,
            0x8000,
            0x8010,
            &IndirectCalls::default(),
        )
        .unwrap();
        assert_eq!(s.map[3], (0x100c, vec![(-16, 0)]));
        assert_eq!(s.map[4], (0x1010, vec![(-32, -16)]));
        // The ecall passes the window on.
        assert_eq!(s.map.last(), Some(&(0x1018, vec![(-32, -16)])));
        assert_eq!(s.xr, vec![0x1010]);
        // A store of a dead register leaves its bytes in the window.
        let s = stack_map(
            &t,
            &[],
            &[0x1000],
            &[(0x1004, vec![1])],
            16,
            0x8000,
            0x8010,
            &IndirectCalls::default(),
        )
        .unwrap();
        assert_eq!(s.map[2], (0x1008, vec![(0, 16)]));
        assert_eq!(s.map[3], (0x100c, vec![(8, 16)]));
        // Entering the region gives up.
        assert!(
            stack_map(
                &t,
                &[],
                &[0x1000],
                &[],
                32,
                0x1008,
                0x100c,
                &IndirectCalls::default()
            )
            .is_err()
        );
    }

    /// A Lean literal of numbers, lists and tuples (the scans' `def`s).
    #[derive(Debug)]
    enum V {
        N(u64),
        L(Vec<V>),
    }

    fn parse(t: &[u8], i: &mut usize) -> V {
        while t[*i] == b' ' || t[*i] == b',' {
            *i += 1;
        }
        if t[*i] == b'[' || t[*i] == b'(' {
            let close = if t[*i] == b'[' { b']' } else { b')' };
            *i += 1;
            let mut out = Vec::new();
            loop {
                while t[*i] == b' ' || t[*i] == b',' {
                    *i += 1;
                }
                if t[*i] == close {
                    *i += 1;
                    return V::L(out);
                }
                out.push(parse(t, i));
            }
        }
        let start = *i;
        while t[*i].is_ascii_alphanumeric() {
            *i += 1;
        }
        let w = std::str::from_utf8(&t[start..*i]).unwrap();
        V::N(match w.strip_prefix("0x") {
            Some(h) => u64::from_str_radix(h, 16).unwrap(),
            None => w.parse().unwrap(),
        })
    }

    fn def(src: &str, name: &str) -> V {
        let line = src
            .lines()
            .find(|l| l.starts_with(&format!("def {name} ")))
            .unwrap();
        let rhs = &line[line.find(":= ").unwrap() + 3..];
        parse(rhs.as_bytes(), &mut 0)
    }

    fn list(v: V) -> Vec<V> {
        match v {
            V::L(x) => x,
            V::N(_) => panic!("expected a list"),
        }
    }

    fn num(v: &V) -> u64 {
        match v {
            V::N(x) => *x,
            V::L(_) => panic!("expected a number"),
        }
    }

    /// The person hot patch's scans as the old generator wrote them (before 8ce1c58c: it dropped
    /// the window at a `ret` without known callers) are rejected: `ConvEval`'s `ret` 0x8be48
    /// has no static callers (unresolved), and with the caller's edge its landing 0x89f44 has no
    /// window, so H-deadstack (jumps) would be false there.
    #[test]
    fn person_scans_rejected() {
        let root = concat!(env!("CARGO_MANIFEST_DIR"), "/../..");
        let bytes = std::fs::read(format!(
            "{root}/benchmarks/optimization/person/elf/person-orig.elf"
        ))
        .unwrap();
        let src = std::fs::read_to_string(format!(
            "{root}/tests/fixtures/deadstack/person-hotpatch-scans.lean"
        ))
        .unwrap();
        let elf = crate::deployment::elf::parse_elf(bytes.clone()).unwrap();
        let ts = elf.segs.iter().find(|s| s.flags & 1 != 0).unwrap();
        let text = Text {
            bytes: &bytes,
            base: ts.vaddr,
            off: ts.off,
            size: ts.filesz,
        };
        let funcs = crate::deployment::analysis::dead::functions(&bytes);
        let dead: Vec<(u64, Vec<u8>)> = list(def(&src, "K"))
            .into_iter()
            .map(|e| {
                let [pc, k] = <[V; 2]>::try_from(list(e)).unwrap();
                (num(&pc), list(k).iter().map(|r| num(r) as u8).collect())
            })
            .collect();
        let map: Vec<(u64, Window)> = list(def(&src, "S"))
            .into_iter()
            .map(|e| {
                let [pc, w] = <[V; 2]>::try_from(list(e)).unwrap();
                let w = list(w)
                    .into_iter()
                    .map(|p| {
                        let [a, n] = <[V; 2]>::try_from(list(p)).unwrap();
                        let a = num(&a) as i64;
                        (a, a + num(&n) as i64)
                    })
                    .collect();
                (num(&pc), w)
            })
            .collect();
        let words = |n| list(def(&src, n)).iter().map(num).collect::<Vec<_>>();
        let s = StackMapX {
            map,
            xr: words("Xr"),
            xj: words("Xj"),
        };
        assert!(s.xj.contains(&0x8be48));

        let none = IndirectCalls::new(&text, &funcs, &[]).unwrap();
        let v = check_map(&text, &funcs, &dead, &none, &s);
        assert!(
            v.contains(&ScanViolation::Step(StackWalkError::NoReturnSite {
                pc: 0x8be48,
                entry: 0x8b8f4
            })),
            "{v:?}"
        );

        let edge = IndirectCalls::new(&text, &funcs, &[(0x89f40, 0x8b8f4)]).unwrap();
        let v = check_map(&text, &funcs, &dead, &edge, &s);
        assert!(
            v.contains(&ScanViolation::Uncovered {
                pc: 0x8be48,
                to: 0x89f44,
                dynamic: true
            }),
            "{v:?}"
        );
        assert!(checked(&text, &funcs, &dead, &edge, s).is_err());
    }
}
