//! Linked-ELF sides for `verify` / `prove --replacement` (ISA-independent).
//!
//! The original program and its patched copy are two linked ELFs that differ only inside one
//! function's address range. Here, independent of the ISA:
//!
//! * the range: a symbol of the original (`ELF:name`, its `st_size`) or `ELF:0xSTART+0xLEN`;
//! * the two files have the same length and every byte outside the range's file bytes is
//!   identical (headers, every other function, data, symbol tables);
//! * each side is that range alone (`Side.base` = start, `Side.words` = its words), read from
//!   the executable PT_LOAD that holds it, with the file's SHA-256.
//!
//! The ISA's relational checker then proves its theorem on the two ranges, and
//! `lean/NoCompiler/Rel/ElfSlice.lean` carries it to every image holding those words at those
//! addresses (`Code.Binds`), in particular the two ELFs' loaded text. The whole image is never
//! written as a Lean term. Calls out of the range (`bl` to another function) end a run there
//! (the domain is the range): they are listed in the verdict (`calls_out`).

use std::collections::BTreeMap;
use std::path::Path;

use nocompiler_rv::elf::{EM_RISCV, Elf, SHF_ALLOC, SHF_EXECINSTR, SHT_PROGBITS};
use serde_json::{Value, json};
use sha2::{Digest, Sha256};

use crate::prove::Side;

/// `\x7fELF` at the start of the file.
pub fn is_elf(path: &str) -> bool {
    std::fs::read(path)
        .ok()
        .is_some_and(|b| b.len() > 20 && b[..4] == *b"\x7fELF")
}

/// `FILE[:SEL]`: the file, and the selector after its last `:` if the file part names a file.
pub fn split_spec(spec: &str) -> (String, Option<String>) {
    if let Some((p, sel)) = spec.rsplit_once(':') {
        if Path::new(p).is_file() {
            return (p.to_string(), Some(sel.to_string()));
        }
    }
    (spec.to_string(), None)
}

fn num(t: &str) -> Result<u64, String> {
    let t = t.trim();
    match t.strip_prefix("0x").or(t.strip_prefix("0X")) {
        Some(h) => u64::from_str_radix(h, 16),
        None => t.parse(),
    }
    .map_err(|e| format!("{t}: {e}"))
}

/// A function's address range `[start, end)` and the name it goes by.
#[derive(Clone, Debug, PartialEq)]
pub struct Range {
    pub name: String,
    pub start: u64,
    pub end: u64,
}

/// The range a selector names in `elf`: `START+LEN`, `START-END`, or a defined symbol with a size.
pub fn range(elf: &Elf, sel: &str) -> Result<Range, String> {
    if let Some((a, n)) = sel.split_once('+') {
        let start = num(a)?;
        return Ok(Range {
            name: format!("0x{start:x}"),
            start,
            end: start
                .checked_add(num(n)?)
                .ok_or(format!("{sel}: range overflows"))?,
        });
    }
    if let Some((a, b)) = sel.split_once('-').filter(|(a, _)| a.starts_with("0x")) {
        let start = num(a)?;
        return Ok(Range {
            name: format!("0x{start:x}"),
            start,
            end: num(b)?,
        });
    }
    let mut found = elf
        .symbols
        .iter()
        .filter(|s| s.name == sel && s.shndx != 0 && s.size != 0);
    let s = found
        .next()
        .ok_or(format!("{sel}: no defined symbol with a size"))?;
    if found.any(|t| t.value != s.value || t.size != s.size) {
        return Err(format!("{sel}: more than one symbol by that name"));
    }
    Ok(Range {
        name: sel.to_string(),
        start: s.value,
        end: s.value + s.size,
    })
}

/// The file offset and bytes of `r`: one executable `SHT_PROGBITS` section, the same bytes as
/// its executable PT_LOAD (what the loader maps).
fn range_bytes<'a>(elf: &Elf<'a>, r: &Range) -> Result<(usize, &'a [u8]), String> {
    if r.end <= r.start || r.start % 4 != 0 || r.end % 4 != 0 {
        return Err(format!(
            "{}: expected a nonempty 4-byte-aligned range, not 0x{:x}..0x{:x}",
            r.name, r.start, r.end
        ));
    }
    let flags = SHF_ALLOC | SHF_EXECINSTR;
    let mut secs = elf.sections.iter().filter(|s| {
        s.flags & flags == flags
            && s.kind == SHT_PROGBITS
            && r.start >= s.addr
            && s.addr.checked_add(s.size).is_some_and(|e| r.end <= e)
    });
    let sec = secs
        .next()
        .ok_or(format!("{}: not inside one executable section", r.name))?;
    if secs.next().is_some() {
        return Err(format!("{}: in more than one executable section", r.name));
    }
    let off = (sec.offset + (r.start - sec.addr)) as usize;
    let len = (r.end - r.start) as usize;
    let bytes = elf
        .data
        .get(off..off + len)
        .ok_or(format!("{}: beyond the file", r.name))?;
    if elf.executable_load_bytes(r.start, len) != Some(bytes) {
        return Err(format!(
            "{}: not backed by one executable PT_LOAD with the section's bytes",
            r.name
        ));
    }
    Ok((off, bytes))
}

/// What the two files are, checked before any proof.
pub struct Pair {
    pub left: Side,
    pub right: Side,
    pub range: Range,
    /// The file bytes inside the range that differ.
    pub changed: usize,
    /// `bl` targets outside the range, per side (address, symbol if any).
    pub calls_out: [Vec<(u64, String)>; 2],
    pub machine: u16,
}

impl Pair {
    pub fn json(&self) -> Value {
        let calls = |c: &[(u64, String)]| -> Vec<Value> {
            c.iter()
                .map(|(a, n)| json!({"address": format!("0x{a:x}"), "symbol": n}))
                .collect()
        };
        json!({
            "range": {"symbol": self.range.name, "start": format!("0x{:x}", self.range.start),
                      "end": format!("0x{:x}", self.range.end)},
            "changed_bytes": self.changed,
            "outside_identical": true,
            "calls_out": {"original": calls(&self.calls_out[0]), "replacement": calls(&self.calls_out[1])},
        })
    }
}

/// AArch64 `bl` targets of `words` (at `base`) outside `[base, base + 4·len)`.
fn calls_out_a64(elf: &Elf, base: u64, words: &[u32]) -> Vec<(u64, String)> {
    let end = base + 4 * words.len() as u64;
    let mut out: Vec<(u64, String)> = Vec::new();
    for (k, &w) in words.iter().enumerate() {
        if w & 0xfc00_0000 != 0x9400_0000 {
            continue;
        }
        let imm = (w & 0x03ff_ffff) as i64;
        let off = if imm & 0x0200_0000 != 0 {
            imm - 0x0400_0000
        } else {
            imm
        } * 4;
        let t = (base + 4 * k as u64).wrapping_add(off as u64);
        if (base..end).contains(&t) || out.iter().any(|c| c.0 == t) {
            continue;
        }
        let name = elf
            .symbols
            .iter()
            .find(|s| {
                s.value == t && s.shndx != 0 && !s.name.is_empty() && !s.name.starts_with('$')
            })
            .map(|s| s.name.clone())
            .unwrap_or_default();
        out.push((t, name));
    }
    out
}

/// The LOAD program headers as `Deployment.Segment`s `⟨address, fileOffset, fileSize,
/// memorySize, flags⟩`, in file order (what `Deployment.Elf.segments` holds).
fn load_segments(bytes: &[u8]) -> Result<Vec<String>, String> {
    let u = |o: usize, n: usize| -> Result<u64, String> {
        let b = bytes.get(o..o + n).ok_or("truncated program headers")?;
        Ok(b.iter().rev().fold(0u64, |a, &x| (a << 8) | x as u64))
    };
    let (phoff, phent, phnum) = (u(32, 8)? as usize, u(54, 2)? as usize, u(56, 2)? as usize);
    let mut out = Vec::new();
    for k in 0..phnum {
        let h = phoff + k * phent;
        if u(h, 4)? == 1 {
            out.push(format!(
                "⟨{}, {}, {}, {}, {}⟩",
                u(h + 16, 8)?,
                u(h + 8, 8)?,
                u(h + 32, 8)?,
                u(h + 40, 8)?,
                u(h + 4, 4)?
            ));
        }
    }
    Ok(out)
}

/// The side's `Deployment.ElfView`: 4 KiB pages, the LOAD segments, the range's file bytes.
fn view(bytes: &[u8], off: usize, code: &[u8]) -> Result<String, String> {
    let bs: Vec<String> = code.iter().map(|b| format!("0x{b:02x}")).collect();
    Ok(format!(
        "⟨Deployment.linux4K, [{}], [({off}, ⟨#[{}]⟩)]⟩",
        load_segments(bytes)?.join(", "),
        bs.join(", ")
    ))
}

fn side(path: &str, elf: &Elf, bytes: &[u8], r: &Range) -> Result<Side, String> {
    let (off, code) = range_bytes(elf, r)?;
    let words: Vec<u32> = code
        .chunks_exact(4)
        .map(|c| u32::from_le_bytes([c[0], c[1], c[2], c[3]]))
        .collect();
    let mut labels = BTreeMap::new();
    for s in &elf.symbols {
        // not the mapping symbols ($x, $d) of AArch64 code
        if s.shndx != 0
            && !s.name.is_empty()
            && !s.name.starts_with('$')
            && (r.start..r.end).contains(&s.value)
        {
            labels.entry(s.name.clone()).or_insert(s.value);
        }
    }
    Ok(Side::of_range(
        path.to_string(),
        r.name.clone(),
        r.start,
        words,
        format!("{:x}", Sha256::digest(bytes)),
        labels,
        view(bytes, off, code)?,
    ))
}

/// Read both ELFs, check that they differ only inside the range, and make the two sides.
/// The range is the right spec's selector if it has one, else the left's.
pub fn pair(left: &str, right: &str) -> Result<Pair, String> {
    let (lp, lsel) = split_spec(left);
    let (rp, rsel) = split_spec(right);
    let sel = rsel
        .or(lsel)
        .ok_or("name the replaced function: ORIGINAL.elf:SYMBOL (or :0xSTART+0xLEN) PATCHED.elf")?;
    let lb = std::fs::read(&lp).map_err(|e| format!("{lp}: {e}"))?;
    let rb = std::fs::read(&rp).map_err(|e| format!("{rp}: {e}"))?;
    let le = Elf::parse(&lb).map_err(|e| format!("{lp}: {e}"))?;
    let re = Elf::parse(&rb).map_err(|e| format!("{rp}: {e}"))?;
    if le.machine != re.machine {
        return Err("the two ELFs are for different machines".into());
    }
    let r = range(&le, &sel)?;
    let (lo, _) = range_bytes(&le, &r)?;
    let (ro, _) = range_bytes(&re, &r)?;
    if lb.len() != rb.len() || lo != ro {
        return Err("the two ELFs differ in length or in where the range lies in the file".into());
    }
    let len = (r.end - r.start) as usize;
    if let Some(i) = (0..lb.len()).find(|&i| !(lo..lo + len).contains(&i) && lb[i] != rb[i]) {
        return Err(format!(
            "the ELFs differ outside {} (first at file offset 0x{i:x}); only the replaced range may change",
            r.name
        ));
    }
    let changed = (lo..lo + len).filter(|&i| lb[i] != rb[i]).count();
    let left = side(&lp, &le, &lb, &r)?;
    let right = side(&rp, &re, &rb, &r)?;
    let calls_out = if le.machine == crate::a64::EM_AARCH64 {
        [
            calls_out_a64(&le, r.start, &left.words),
            calls_out_a64(&re, r.start, &right.words),
        ]
    } else {
        [Vec::new(), Vec::new()]
    };
    if le.machine != crate::a64::EM_AARCH64 && le.machine != EM_RISCV {
        return Err("ELF replacement: RV64 or AArch64 executables".into());
    }
    Ok(Pair {
        left,
        right,
        range: r,
        changed,
        calls_out,
        machine: le.machine,
    })
}
