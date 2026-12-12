//! RV64 instruction fetch from linked text: widths, compressed jump targets, upper immediates.

use crate::deployment::elf::Text;
use nocompiler_rv::isa::{IOp, Instr, Reg, decode};

fn sext(v: u64, bits: u32) -> i64 {
    ((v << (64 - bits)) as i64) >> (64 - bits)
}

fn bit(x: u32, i: u32) -> u64 {
    ((x >> i) & 1) as u64
}

/// Fetch one RV64/RV64C instruction at `va`: its width (2 or 4) and raw bits.
pub(crate) fn fetch(t: &Text, va: u64) -> Option<(u64, u32)> {
    let h = t.get(va, 2)?;
    if h & 3 != 3 {
        Some((2, h))
    } else if h & 0x1f == 0x1f {
        None
    } else {
        Some((4, t.get(va, 4)?))
    }
}

/// The static jump target of a compressed `c.j`, `c.beqz`, `c.bnez`.
pub(crate) fn cjump(h: u32, pc: u64) -> Option<u64> {
    if h & 3 != 1 {
        return None;
    }
    let off = match h >> 13 {
        5 => sext(
            bit(h, 12) << 11
                | bit(h, 11) << 4
                | bit(h, 10) << 9
                | bit(h, 9) << 8
                | bit(h, 8) << 10
                | bit(h, 7) << 6
                | bit(h, 6) << 7
                | bit(h, 5) << 3
                | bit(h, 4) << 2
                | bit(h, 3) << 1
                | bit(h, 2) << 5,
            12,
        ),
        6 | 7 => sext(
            bit(h, 12) << 8
                | bit(h, 11) << 4
                | bit(h, 10) << 3
                | bit(h, 6) << 7
                | bit(h, 5) << 6
                | bit(h, 4) << 2
                | bit(h, 3) << 1
                | bit(h, 2) << 5,
            9,
        ),
        _ => return None,
    };
    Some(pc.wrapping_add(off as u64))
}

pub(crate) fn upper(imm: u32) -> i64 {
    ((imm << 12) as i32) as i64
}

/// `auipc`/`lui rd` (ordinary, or compressed `c.lui`): destination and value.
pub(crate) fn upper_of(t: &Text, pc: u64) -> Option<(u8, u64)> {
    let (w, x) = fetch(t, pc)?;
    if w == 4 {
        match decode(x)? {
            Instr::Auipc(Reg(r), i) => Some((r, pc.wrapping_add(upper(i.value) as u64))),
            Instr::Lui(Reg(r), i) => Some((r, upper(i.value) as u64)),
            _ => None,
        }
    } else {
        let r = ((x >> 7) & 31) as u8;
        if x & 3 == 1 && x >> 13 == 3 && r != 0 && r != 2 {
            let v = sext(bit(x, 12) << 17 | (((x >> 2) & 31) as u64) << 12, 18);
            Some((r, v as u64))
        } else {
            None
        }
    }
}

/// An instruction adding an immediate to a base register: base, immediate, destination, `jalr`.
pub(crate) fn low_of(t: &Text, pc: u64) -> Option<(u8, i64, u8, bool)> {
    let (w, x) = fetch(t, pc)?;
    if w == 4 {
        return match decode(x)? {
            Instr::IOp(IOp::Addi, Reg(d), Reg(b), i) => Some((b, i.signed(), d, false)),
            Instr::Addiw(Reg(d), Reg(b), i) => Some((b, i.signed(), d, false)),
            Instr::Jalr(Reg(d), Reg(b), i) => Some((b, i.signed(), d, true)),
            Instr::Load(_, Reg(d), Reg(b), i) => Some((b, i.signed(), d, false)),
            _ => None,
        };
    }
    let r = ((x >> 7) & 31) as u8;
    let imm6 = sext(bit(x, 12) << 5 | ((x >> 2) & 31) as u64, 6);
    match (x & 3, x >> 13) {
        (1, 0) if r != 0 => Some((r, imm6, r, false)),
        (1, 1) if r != 0 => Some((r, imm6, r, false)),
        (2, 4) if r != 0 && (x >> 2) & 31 == 0 => Some((r, 0, bit(x, 12) as u8, true)),
        _ => None,
    }
}
