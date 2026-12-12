//! ISA-independent unused-text placement finder and hot-patch trampoline builder.
//!
//! When a replacement candidate is larger than its original slot (or `--place` is
//! requested), this module locates unused space inside the existing executable `PT_LOAD` segment
//! (dead library functions from `.symtab` or zero/NOP padding caves), verifies that the space is
//! statically unreachable and unreferenced (same tool-checked scan class as H-cfi / H-miss), and
//! encodes the entry jump and optional hot-patch fallback trampoline without altering the ELF's
//! program headers or `PT_LOAD` layout.

use std::collections::{BTreeSet, VecDeque};

use super::isa::L4Isa;
use super::{ElfFile, Text, hex};

/// A validated unused-space placement inside `.text` for an out-of-place or hot-patch candidate.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct Placement {
    /// Start virtual address `T` (4-byte aligned, inside `.text`).
    pub start: u64,
    /// Exclusive end virtual address `T + size` (4-byte aligned, inside `.text`).
    pub end: u64,
    /// Number of bytes patched at the original slot's entry `[slot_lo, slot_lo + jump_len)`.
    pub jump_len: u64,
    /// Name of the dead `.symtab` function providing the space, if any.
    pub source_symbol: Option<String>,
}

/// Entry-jump bytes + fallback trampoline bytes for a hot patch (a candidate with a fallback).
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct HotPatchTrampoline {
    /// Number of bytes displaced from `[slot_lo, slot_lo + displaced_len)`.
    pub displaced_len: u64,
    /// Patch bytes written at `[slot_lo, slot_lo + displaced_len)` (jump to `place_lo` + NOP pad).
    pub entry_patch: Vec<u8>,
    /// Fallback trampoline written at `trampoline_pc` (displaced prologue + jump to `slot_lo + k`).
    pub trampoline_bytes: Vec<u8>,
}

fn rd(b: &[u8], i: usize, n: usize) -> Option<u64> {
    let s = b.get(i..i + n)?;
    let mut v = 0u64;
    for (k, &x) in s.iter().enumerate() {
        v |= (x as u64) << (8 * k);
    }
    Some(v)
}

/// Enumerate `.symtab` `STT_FUNC` symbols inside `[text.base, text.base + text.size)` with non-zero
/// size, returning `(name, vaddr, size)`.
pub(crate) fn text_functions(bytes: &[u8], text: &Text) -> Vec<(String, u64, u64)> {
    let mut out = Vec::new();
    let Some(shoff) = rd(bytes, 40, 8) else {
        return out;
    };
    let Some(shnum) = rd(bytes, 60, 2) else {
        return out;
    };
    let text_end = text.base.saturating_add(text.size);
    for i in 0..shnum {
        let s = (shoff + 64 * i) as usize;
        if rd(bytes, s + 4, 4) != Some(2) {
            // SHT_SYMTAB = 2
            continue;
        }
        let (Some(off), Some(sz), Some(link), Some(es)) = (
            rd(bytes, s + 24, 8),
            rd(bytes, s + 32, 8),
            rd(bytes, s + 40, 4),
            rd(bytes, s + 56, 8),
        ) else {
            continue;
        };
        if es < 24 {
            continue;
        }
        let str_sh = (shoff + 64 * link) as usize;
        let (Some(so), Some(ss)) = (rd(bytes, str_sh + 24, 8), rd(bytes, str_sh + 32, 8)) else {
            continue;
        };
        let Some(strtab) = bytes.get(so as usize..(so + ss) as usize) else {
            continue;
        };
        for j in 0..(sz / es) {
            let e = (off + j * es) as usize;
            let (Some(ni), Some(info), Some(val), Some(fsz)) = (
                rd(bytes, e, 4),
                rd(bytes, e + 4, 1),
                rd(bytes, e + 8, 8),
                rd(bytes, e + 16, 8),
            ) else {
                continue;
            };
            // STT_FUNC = 2, or STT_NOTYPE = 0 (hand-written assembly labels with `.size`).
            let st_type = info & 0xf;
            if (st_type != 2 && st_type != 0) || fsz == 0 {
                continue;
            }
            if val < text.base || val.saturating_add(fsz) > text_end {
                continue;
            }
            let ni = ni as usize;
            let name = strtab
                .get(ni..)
                .and_then(|t| t.split(|&c| c == 0).next())
                .and_then(|t| std::str::from_utf8(t).ok())
                .unwrap_or("")
                .to_owned();
            if !name.is_empty() {
                out.push((name, val, fsz));
            }
        }
    }
    out
}

/// Compute statically reachable instruction PCs in `text` starting from `elf.entry`.
pub(crate) fn reachable_text(elf: &ElfFile, text: &Text, isa: &dyn L4Isa) -> BTreeSet<u64> {
    reachable_walk(elf, text, isa).0
}

/// The static walk from `elf.entry`: every 2-byte offset a reached instruction covers (so a cave
/// never splits one), and the reached instruction starts alone.
fn reachable_walk(elf: &ElfFile, text: &Text, isa: &dyn L4Isa) -> (BTreeSet<u64>, BTreeSet<u64>) {
    let text_end = text.base.saturating_add(text.size);
    let in_text = |pc: u64| text.base <= pc && pc < text_end;
    let mut starts = BTreeSet::new();
    let mut queue = VecDeque::new();
    if in_text(elf.entry) {
        starts.insert(elf.entry);
        queue.push_back(elf.entry);
    }
    let mut covered = starts.clone();
    while let Some(pc) = queue.pop_front() {
        let Some((w, succs)) = isa.static_succs(text, pc) else {
            continue;
        };
        let mut off = 2;
        while off < w {
            covered.insert(pc + off);
            off += 2;
        }
        for s in succs {
            if in_text(s) && starts.insert(s) {
                covered.insert(s);
                queue.push_back(s);
            }
        }
    }
    (covered, starts)
}

fn overlaps(a_lo: u64, a_hi: u64, b_lo: u64, b_hi: u64) -> bool {
    a_lo < b_hi && b_lo < a_hi
}

/// Virtual addresses in loaded bytes (outside `[place_lo, place_hi)`) holding `target` as a
/// 4-byte little-endian literal.
fn literal_sites(elf: &ElfFile, target: u64, place_lo: u64, place_hi: u64) -> Vec<u64> {
    let mut out = Vec::new();
    let Ok(target32) = u32::try_from(target) else {
        return out;
    };
    let needle = target32.to_le_bytes();
    for seg in &elf.segs {
        let end = seg.off.saturating_add(seg.filesz);
        if end > elf.bytes.len() as u64 {
            continue;
        }
        let slice = &elf.bytes[seg.off as usize..end as usize];
        for i in 0..slice.len().saturating_sub(3) {
            let vaddr = seg.vaddr.wrapping_add(i as u64);
            if place_lo <= vaddr && vaddr < place_hi {
                continue;
            }
            if slice[i..i + 4] == needle {
                out.push(vaddr);
            }
        }
    }
    out
}

/// Allocated sections `[addr, addr + size)` with their names, from the section headers.
fn alloc_sections(bytes: &[u8]) -> Vec<(String, u64, u64)> {
    let mut out = Vec::new();
    let (Some(shoff), Some(shnum), Some(shstrndx)) =
        (rd(bytes, 40, 8), rd(bytes, 60, 2), rd(bytes, 62, 2))
    else {
        return out;
    };
    let sh = |i: u64, at: usize, n: usize| rd(bytes, (shoff + 64 * i) as usize + at, n);
    let Some(stroff) = sh(shstrndx, 24, 8) else {
        return out;
    };
    for i in 0..shnum {
        let (Some(name), Some(flags), Some(addr), Some(size)) =
            (sh(i, 0, 4), sh(i, 8, 8), sh(i, 16, 8), sh(i, 32, 8))
        else {
            continue;
        };
        if flags & 2 == 0 || size == 0 {
            continue;
        }
        let name = bytes
            .get((stroff + name) as usize..)
            .and_then(|t| t.split(|&c| c == 0).next())
            .and_then(|t| std::str::from_utf8(t).ok())
            .unwrap_or("")
            .to_owned();
        out.push((name, addr, addr + size));
    }
    out
}

/// A literal of the placement is harmless when it lies in an ELF set section that nothing walks:
/// a section named as a C identifier whose `__start_`/`__stop_` symbols are absent from
/// `.symtab`. GNU ld defines those symbols only when an object references them, and a set (glibc's
/// `text_set_element`) is read only through them; its elements are local symbols. glibc's
/// `__libc_subfreeres` is such a set when the binary has no `__libc_freeres` to walk it. A
/// stripped file (no `.symtab`) gets no exception.
fn literal_unread(elf: &ElfFile, text: &Text, site: u64) -> Option<String> {
    let (name, lo, _) = alloc_sections(&elf.bytes)
        .into_iter()
        .find(|(_, lo, hi)| *lo <= site && site < *hi)?;
    if text.base <= lo && lo < text.base + text.size {
        return None;
    }
    let ident = !name.is_empty()
        && !name.starts_with(|c: char| c.is_ascii_digit())
        && name.chars().all(|c| c.is_ascii_alphanumeric() || c == '_');
    if !ident {
        return None;
    }
    let syms = symbol_names(&elf.bytes)?;
    let start = format!("__start_{name}");
    let stop = format!("__stop_{name}");
    (!syms.iter().any(|n| *n == start || *n == stop)).then_some(name)
}

/// Every symbol name of `.symtab`, or `None` for a file without one.
fn symbol_names(bytes: &[u8]) -> Option<Vec<String>> {
    let shoff = rd(bytes, 40, 8)?;
    let shnum = rd(bytes, 60, 2)?;
    let sh = |i: u64, at: usize, n: usize| rd(bytes, (shoff + 64 * i) as usize + at, n);
    let symtab = (0..shnum).find(|&i| sh(i, 4, 4) == Some(2))?;
    let (off, size, link) = (sh(symtab, 24, 8)?, sh(symtab, 32, 8)?, sh(symtab, 40, 4)?);
    let stroff = sh(link, 24, 8)? as usize;
    let mut out = Vec::new();
    for k in 0..size / 24 {
        let ni = rd(bytes, (off + 24 * k) as usize, 4)? as usize;
        let name = bytes
            .get(stroff + ni..)
            .and_then(|t| t.split(|&c| c == 0).next())
            .and_then(|t| std::str::from_utf8(t).ok())
            .unwrap_or("");
        out.push(name.to_owned());
    }
    Some(out)
}

/// The pcs outside `[place_lo, place_hi)` whose static successors (at every 2-aligned pc, as the
/// Lean scan decodes them) enter the placement, closed backwards under static successors: `X` of
/// `cfiHyp_of_scanX`. Each such pc is in the middle of an instruction or in dead code.
pub(crate) fn entering_closure(
    text: &Text,
    isa: &dyn L4Isa,
    place_lo: u64,
    place_hi: u64,
) -> BTreeSet<u64> {
    let inside = |x: u64| place_lo <= x && x < place_hi;
    let mut preds: std::collections::BTreeMap<u64, Vec<u64>> = Default::default();
    let mut work = Vec::new();
    for pc in (text.base..text.base + text.size).step_by(2) {
        if inside(pc) {
            continue;
        }
        for t in isa.scan_succs(text, pc) {
            if inside(t) {
                work.push(pc);
            } else {
                preds.entry(t).or_default().push(pc);
            }
        }
    }
    let mut x = BTreeSet::new();
    while let Some(pc) = work.pop() {
        if x.insert(pc) {
            work.extend(preds.get(&pc).into_iter().flatten().copied());
        }
    }
    x
}

/// Validate that `[place_lo, place_hi)` is a safe, dead, unreferenced placement inside `.text`
/// reachable by a single jump from `slot_lo`.
#[allow(clippy::too_many_arguments)]
pub(crate) fn check_placement_dead(
    elf: &ElfFile,
    text: &Text,
    isa: &dyn L4Isa,
    slot_lo: u64,
    slot_hi: u64,
    place_lo: u64,
    place_hi: u64,
    reserved: &[(u64, u64)],
    reachable: &BTreeSet<u64>,
) -> Result<(), String> {
    let text_end = text.base.saturating_add(text.size);
    if place_lo % 4 != 0 || place_hi % 4 != 0 || place_hi <= place_lo {
        return Err(format!(
            "placement [{}, {}) must be non-empty and 4-byte aligned",
            hex(place_lo),
            hex(place_hi)
        ));
    }
    if place_lo < text.base || place_hi > text_end {
        return Err(format!(
            "placement [{}, {}) lies outside executable .text [{}, {})",
            hex(place_lo),
            hex(place_hi),
            hex(text.base),
            hex(text_end)
        ));
    }
    if overlaps(slot_lo, slot_hi, place_lo, place_hi) {
        return Err(format!(
            "placement [{}, {}) overlaps replaced slot [{}, {})",
            hex(place_lo),
            hex(place_hi),
            hex(slot_lo),
            hex(slot_hi)
        ));
    }
    for &(r_lo, r_hi) in reserved {
        if overlaps(r_lo, r_hi, place_lo, place_hi) {
            return Err(format!(
                "placement [{}, {}) overlaps reserved region [{}, {})",
                hex(place_lo),
                hex(place_hi),
                hex(r_lo),
                hex(r_hi)
            ));
        }
    }
    // Check jump encodability (range and alignment).
    isa.encode_jump(slot_lo, place_lo)?;
    if reachable.range(place_lo..place_hi).next().is_some() {
        return Err(format!(
            "placement [{}, {}) contains code statically reachable from entry {}",
            hex(place_lo),
            hex(place_hi),
            hex(elf.entry)
        ));
    }
    // Static entries: only from pcs no run reaches (mid-instruction decodings, dead code).
    let x = entering_closure(text, isa, place_lo, place_hi);
    let starts = if x.is_empty() {
        BTreeSet::new()
    } else {
        reachable_walk(elf, text, isa).1
    };
    if let Some(pc) = x.iter().find(|pc| **pc == elf.entry || starts.contains(pc)) {
        return Err(format!(
            "placement [{}, {}) is entered statically from {} (reachable from entry {})",
            hex(place_lo),
            hex(place_hi),
            hex(*pc),
            hex(elf.entry)
        ));
    }
    let problems: Vec<String> = isa
        .precheck_placement(text, place_lo, place_hi)
        .into_iter()
        .filter(|p| !p.contains("static jump into") && !p.contains("falls through into"))
        .collect();
    if !problems.is_empty() {
        return Err(format!(
            "placement [{}, {}) is not isolated: {}",
            hex(place_lo),
            hex(place_hi),
            problems.join("; ")
        ));
    }
    // `X` holds no function start: H-dynX (no indirect jump lands in `X`) then speaks only of
    // pcs that are no symbol's entry.
    let funcs = text_functions(&elf.bytes, text);
    if let Some((name, v, _)) = funcs.iter().find(|f| x.contains(&f.1)) {
        return Err(format!(
            "placement [{}, {}) is entered statically from the start of `{name}` ({})",
            hex(place_lo),
            hex(place_hi),
            hex(*v)
        ));
    }
    // Address literals of the placement or of a function start inside it, each in a section
    // nothing locates.
    let targets = std::iter::once(place_lo).chain(
        funcs
            .iter()
            .map(|f| f.1)
            .filter(|v| place_lo < *v && *v < place_hi),
    );
    for t in targets {
        // The placement start at any offset, as before; function starts inside the placement as
        // stored pointers, 4-byte aligned: unaligned matches in read-only data (model weights)
        // are coincidences.
        for site in literal_sites(elf, t, place_lo, place_hi)
            .into_iter()
            .filter(|site| t == place_lo || site % 4 == 0)
        {
            if literal_unread(elf, text, site).is_none() {
                return Err(format!(
                    "placement address {} appears as a 4-byte literal at {} in loaded ELF bytes",
                    hex(t),
                    hex(site)
                ));
            }
        }
    }
    Ok(())
}

/// Find contiguous zero- or NOP-filled padding caves inside `text` of at least `need` bytes.
fn find_padding_caves(text: &Text, need: u64, reserved: &[(u64, u64)]) -> Vec<(u64, u64)> {
    let mut caves = Vec::new();
    let mut cur: Option<u64> = None;
    for pc in (text.base..text.base + text.size).step_by(4) {
        let is_pad = !reserved.iter().any(|&(a, b)| a <= pc && pc < b)
            && matches!(text.get(pc, 4), Some(0 | 0x0000_0013 | 0xd503_201f));
        match (cur, is_pad) {
            (None, true) => cur = Some(pc),
            (Some(start), false) => {
                if pc - start >= need {
                    caves.push((start, pc - start));
                }
                cur = None;
            }
            _ => {}
        }
    }
    if let Some(start) = cur {
        let end = text.base + (text.size & !3);
        if end > start && end - start >= need {
            caves.push((start, end - start));
        }
    }
    caves
}

/// Locate (or validate an explicit) unused placement `[T, T + need)` inside `.text`.
#[allow(clippy::too_many_arguments)]
pub(crate) fn find_free_space(
    elf: &ElfFile,
    text: &Text,
    isa: &dyn L4Isa,
    slot_lo: u64,
    slot_hi: u64,
    need: u64,
    reserved: &[(u64, u64)],
    explicit: Option<u64>,
) -> Result<Placement, String> {
    let need = need.div_ceil(4) * 4;
    if need == 0 {
        return Err("out-of-place candidate has zero size".into());
    }
    let reachable = reachable_text(elf, text, isa);
    if let Some(addr) = explicit {
        let end = addr.checked_add(need).ok_or("placement address overflow")?;
        check_placement_dead(
            elf, text, isa, slot_lo, slot_hi, addr, end, reserved, &reachable,
        )?;
        let jump_len = isa.encode_jump(slot_lo, addr)?.len() as u64;
        let source_symbol = text_functions(&elf.bytes, text)
            .into_iter()
            .find(|(_, v, sz)| *v <= addr && end <= v.saturating_add(*sz))
            .map(|(n, _, _)| n);
        return Ok(Placement {
            start: addr,
            end,
            jump_len,
            source_symbol,
        });
    }

    // Collect candidate dead functions from `.symtab` (best-fit: smallest sufficient dead function
    // first), followed by zero/NOP padding caves.
    let mut cands: Vec<(u64, u64, Option<String>)> = text_functions(&elf.bytes, text)
        .into_iter()
        .filter(|(_, v, sz)| {
            *v % 4 == 0
                && *sz >= need
                && !overlaps(slot_lo, slot_hi, *v, *v + need)
                && v.abs_diff(slot_lo) < isa.max_jump_range()
        })
        .map(|(name, v, sz)| (sz, v, Some(name)))
        .collect();
    for (v, sz) in find_padding_caves(text, need, reserved) {
        if !overlaps(slot_lo, slot_hi, v, v + need) && v.abs_diff(slot_lo) < isa.max_jump_range() {
            cands.push((sz, v, None));
        }
    }
    cands.sort_by_key(|&(sz, v, _)| (sz, v));

    for (_, addr, sym) in cands {
        let end = addr + need;
        if check_placement_dead(
            elf, text, isa, slot_lo, slot_hi, addr, end, reserved, &reachable,
        )
        .is_ok()
        {
            let jump_len = isa.encode_jump(slot_lo, addr)?.len() as u64;
            return Ok(Placement {
                start: addr,
                end,
                jump_len,
                source_symbol: sym,
            });
        }
    }

    Err(format!(
        "no unused text space of {need} bytes within jump range of {} (pass --place 0xADDR to choose one)",
        hex(slot_lo)
    ))
}

/// A new executable segment for a candidate no unused text holds: the program header of the
/// file's `PT_NOTE` becomes a `PT_LOAD` (R E) whose bytes are appended to the file. The phdr count
/// and table address (`AT_PHNUM`, `AT_PHDR`) stay as they are; only that entry's 56 bytes change.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct NewSegment {
    /// Index of the repurposed `PT_NOTE` program header.
    pub phdr_index: u64,
    /// File offset of the segment's bytes (the end of the file, congruent to `vaddr` mod page).
    pub offset: u64,
    /// Virtual address: the page after the highest segment's end, plus one guard page; or, with
    /// a lower bound, the pages just below the lowest segment (the program break is unchanged).
    pub vaddr: u64,
}

const PAGE: u64 = 0x1000;

/// Place `need` bytes in a new executable segment within jump range of `slot_lo`, the program
/// header of a `PT_NOTE` repurposed. With `low = Some(min)` the segment ends at the lowest
/// `PT_LOAD`'s first page and starts at or above `min` (the deployment's `vm.mmap_min_addr`):
/// Linux sets the break after the highest segment, so the candidate keeps the original's heap
/// addresses. Otherwise it goes above every `PT_LOAD` (and its bss) with a guard page, which
/// moves the break.
pub(crate) fn new_segment(
    elf: &ElfFile,
    isa: &dyn L4Isa,
    slot_lo: u64,
    need: u64,
    low: Option<u64>,
) -> Result<(Placement, NewSegment), String> {
    let need = need.div_ceil(4) * 4;
    let rd = |at: usize, n: usize| -> Result<u64, String> {
        let s = elf.bytes.get(at..at + n).ok_or("truncated ELF")?;
        Ok(s.iter().rev().fold(0u64, |a, &x| (a << 8) | x as u64))
    };
    let phoff = rd(32, 8)?;
    let phdr_index = (0..elf.phnum)
        .find(|i| rd((phoff + 56 * i) as usize, 4) == Ok(4))
        .ok_or("no unused text space and no PT_NOTE program header to turn into a new segment")?;
    let top = elf
        .segs
        .iter()
        .map(|s| s.vaddr + s.memsz)
        .max()
        .ok_or("no LOAD segment")?;
    let vaddr = match low {
        Some(min) => {
            let bottom = elf
                .segs
                .iter()
                .map(|s| s.vaddr / PAGE * PAGE)
                .min()
                .ok_or("no LOAD segment")?;
            let pages = need.div_ceil(PAGE) * PAGE;
            match bottom.checked_sub(pages) {
                Some(v) if v >= min => v,
                _ => {
                    return Err(format!(
                        "no room for {need} bytes below the lowest segment ({}) at or above {}",
                        hex(bottom),
                        hex(min)
                    ));
                }
            }
        }
        None => top.div_ceil(PAGE) * PAGE + PAGE,
    };
    let end = elf.bytes.len() as u64;
    let offset = end.div_ceil(PAGE) * PAGE + vaddr % PAGE;
    let jump_len = isa
        .encode_jump(slot_lo, vaddr)
        .map_err(|e| format!("new segment at {}: {e}", hex(vaddr)))?
        .len() as u64;
    Ok((
        Placement {
            start: vaddr,
            end: vaddr + need,
            jump_len,
            source_symbol: None,
        },
        NewSegment {
            phdr_index,
            offset,
            vaddr,
        },
    ))
}

/// The file with the new segment: `code` appended at `seg.offset` (zero padding before it) and the
/// `PT_NOTE` header turned into its `PT_LOAD` (R E, page-aligned).
pub(crate) fn write_new_segment(bytes: &mut Vec<u8>, seg: &NewSegment, code: &[u8]) {
    let phoff = u64::from_le_bytes(bytes[32..40].try_into().unwrap());
    bytes.resize(seg.offset as usize, 0);
    bytes.extend_from_slice(code);
    let p = (phoff + 56 * seg.phdr_index) as usize;
    bytes[p..p + 56].copy_from_slice(&new_segment_header(seg, code.len() as u64));
}

/// The new segment's program header: `PT_LOAD`, R E, `len` bytes at `seg.offset` / `seg.vaddr`.
pub(crate) fn new_segment_header(seg: &NewSegment, len: u64) -> Vec<u8> {
    let mut h = Vec::with_capacity(56);
    h.extend_from_slice(&1u32.to_le_bytes()); // PT_LOAD
    h.extend_from_slice(&5u32.to_le_bytes()); // R E
    for v in [seg.offset, seg.vaddr, seg.vaddr, len, len, PAGE] {
        h.extend_from_slice(&v.to_le_bytes());
    }
    h
}

/// Build the entry jump + fallback trampoline of a hot patch:
/// - `entry_patch` overwrites `[slot_lo, slot_lo + k)` with a jump to `place_lo` (+ NOP pad);
/// - `trampoline_bytes` lives at `trampoline_pc` and replays the `k` displaced prologue bytes
///   followed by a jump back to `slot_lo + k`.
pub(crate) fn build_hot_patch_trampoline(
    text: &Text,
    isa: &dyn L4Isa,
    slot_lo: u64,
    slot_hi: u64,
    place_lo: u64,
    trampoline_pc: u64,
) -> Result<HotPatchTrampoline, String> {
    let jump = isa.encode_jump(slot_lo, place_lo)?;
    let (k, displaced) = isa.displaced_prefix(text, slot_lo, slot_hi, jump.len() as u64)?;
    let mut entry_patch = jump;
    let pad = k - entry_patch.len() as u64;
    if pad > 0 {
        entry_patch.extend_from_slice(&isa.nop_pad(pad)?);
    }
    let back_jump = isa.encode_jump(trampoline_pc + k, slot_lo + k)?;
    let mut trampoline_bytes = displaced;
    trampoline_bytes.extend_from_slice(&back_jump);
    Ok(HotPatchTrampoline {
        displaced_len: k,
        entry_patch,
        trampoline_bytes,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::l4gen::a64::A64_ISA;
    use crate::l4gen::rv64::RV64_ISA;

    #[test]
    fn new_segment_repurposes_note() {
        let root = std::path::PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../..");
        let path = root.join("benchmarks/optimization/person/elf/person-orig.elf");
        let Ok(bytes) = std::fs::read(&path) else {
            return;
        };
        let elf = crate::l4gen::parse_elf(bytes).unwrap();
        let isa = crate::l4gen::isa::isa_for_machine(elf.machine).unwrap();
        let (pl, seg) = new_segment(&elf, isa, 0x8d3e8, 1562, None).unwrap();
        assert_eq!((pl.start, pl.end, seg.phdr_index), (0x10e000, 0x10e61c, 9));
        assert_eq!(seg.offset % PAGE, seg.vaddr % PAGE);
        let mut out = elf.bytes.clone();
        write_new_segment(&mut out, &seg, &[0x13, 0, 0, 0]);
        let e2 = crate::l4gen::parse_elf(out.clone()).unwrap();
        assert_eq!(e2.segs.len(), elf.segs.len() + 1);
        let s = e2.segs.iter().find(|s| s.vaddr == seg.vaddr).unwrap();
        assert_eq!((s.off, s.filesz, s.memsz, s.flags), (seg.offset, 4, 4, 5));
        // every byte but the repurposed header and the appended ones is unchanged
        let p = (64 + 56 * 9) as usize;
        assert!(
            elf.bytes
                .iter()
                .enumerate()
                .all(|(i, b)| (p..p + 56).contains(&i) || out[i] == *b)
        );
        // below the lowest segment: the break stays; refused under a higher minimum
        let (pl, seg) = new_segment(&elf, isa, 0x8d3e8, 1562, Some(0x1000)).unwrap();
        assert_eq!((pl.start, pl.end, seg.vaddr), (0xf000, 0xf61c, 0xf000));
        assert_eq!(seg.offset % PAGE, seg.vaddr % PAGE);
        assert!(new_segment(&elf, isa, 0x8d3e8, 1562, Some(0x10000)).is_err());
    }

    #[test]
    fn encode_jump_round_trips_rv64_and_a64() {
        // RV64 forward and backward jumps
        let fwd = RV64_ISA.encode_jump(0x100090, 0x100120).unwrap();
        assert_eq!(fwd.len(), 4);
        let bwd = RV64_ISA.encode_jump(0x100120, 0x100090).unwrap();
        assert_eq!(bwd.len(), 4);
        assert!(RV64_ISA.encode_jump(0x100000, 0x300000).is_err()); // > 1 MiB
        assert!(RV64_ISA.encode_jump(0x100000, 0x100001).is_err()); // unaligned

        // AArch64 forward and backward branches
        let fwd_a = A64_ISA.encode_jump(0x100090, 0x100200).unwrap();
        assert_eq!(fwd_a.len(), 4);
        let bwd_a = A64_ISA.encode_jump(0x100200, 0x100090).unwrap();
        assert_eq!(bwd_a.len(), 4);
        assert!(A64_ISA.encode_jump(0x100000, 0x100002).is_err()); // not 4-aligned
        assert!(A64_ISA.encode_jump(0x100000, 0x1000_0000).is_err()); // > 128 MiB
    }

    #[test]
    fn hot_patch_trampoline_replays_non_pc_rel_and_rejects_pc_rel() {
        // RV64: `addi sp, sp, -16` (0xff01_0113), `sd ra, 8(sp)` (0x0011_3423), `ret` (0x0000_8067)
        let mut bytes = Vec::new();
        for w in [0xff01_0113u32, 0x0011_3423, 0x0000_8067] {
            bytes.extend_from_slice(&w.to_le_bytes());
        }
        let text = Text {
            bytes: &bytes,
            base: 0x100000,
            off: 0,
            size: bytes.len() as u64,
        };
        let tr =
            build_hot_patch_trampoline(&text, &RV64_ISA, 0x100000, 0x10000c, 0x100100, 0x100140)
                .unwrap();
        assert_eq!(tr.displaced_len, 4);
        assert_eq!(tr.entry_patch.len(), 4);
        assert_eq!(tr.trampoline_bytes.len(), 8);
        assert_eq!(&tr.trampoline_bytes[..4], &0xff01_0113u32.to_le_bytes());

        // Reject PC-relative `auipc a0, 0` (0x0000_0517) at slot start
        let mut bad = Vec::new();
        for w in [0x0000_0517u32, 0x0000_8067] {
            bad.extend_from_slice(&w.to_le_bytes());
        }
        let bad_text = Text {
            bytes: &bad,
            base: 0x100000,
            off: 0,
            size: bad.len() as u64,
        };
        assert!(
            build_hot_patch_trampoline(
                &bad_text, &RV64_ISA, 0x100000, 0x100008, 0x100100, 0x100140
            )
            .is_err()
        );

        // AArch64: `add x0, x0, #1` (0x9100_0400), `ret` (0xd65f_03c0)
        let mut a64 = Vec::new();
        for w in [0x9100_0400u32, 0xd65f_03c0] {
            a64.extend_from_slice(&w.to_le_bytes());
        }
        let a64_text = Text {
            bytes: &a64,
            base: 0x100000,
            off: 0,
            size: a64.len() as u64,
        };
        let tr_a =
            build_hot_patch_trampoline(&a64_text, &A64_ISA, 0x100000, 0x100008, 0x100100, 0x100140)
                .unwrap();
        assert_eq!(tr_a.displaced_len, 4);
        assert_eq!(&tr_a.trampoline_bytes[..4], &0x9100_0400u32.to_le_bytes());

        // Reject PC-relative `adr x0, .+4` (0x1000_0020) at AArch64 slot start
        let mut bad_a = Vec::new();
        for w in [0x1000_0020u32, 0xd65f_03c0] {
            bad_a.extend_from_slice(&w.to_le_bytes());
        }
        let bad_a_text = Text {
            bytes: &bad_a,
            base: 0x100000,
            off: 0,
            size: bad_a.len() as u64,
        };
        assert!(
            build_hot_patch_trampoline(
                &bad_a_text,
                &A64_ISA,
                0x100000,
                0x100008,
                0x100100,
                0x100140,
            )
            .is_err()
        );
    }

    /// person's `__libc_freeres_fn` (no `__libc_freeres` walks its set) holds the 0x624-byte
    /// conv candidate: the two `jal`s into it (0xac13a, 0xac274) straddle real instructions and
    /// land in `enterX`, its only literal is in the `__libc_subfreeres` set, which has no
    /// `__start_`/`__stop_` symbol. The live requant at 0x8dbf4 stays rejected.
    #[test]
    fn person_freeres_placement_is_dead() {
        let root = std::path::PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../..");
        let elf = crate::l4gen::parse_elf(
            std::fs::read(root.join("benchmarks/optimization/person/elf/person-orig.elf")).unwrap(),
        )
        .unwrap();
        let isa = crate::l4gen::isa::isa_for_machine(elf.machine).unwrap();
        let ts = elf.segs.iter().find(|s| s.flags & 1 != 0).unwrap();
        let text = Text {
            bytes: &elf.bytes,
            base: ts.vaddr,
            off: ts.off,
            size: ts.filesz,
        };
        let (lo, hi) = (0x8d3e8, 0x8db84);
        let reserved = [(lo, hi)];
        let pl =
            find_free_space(&elf, &text, isa, lo, hi, 0x624, &reserved, Some(0xdc344)).unwrap();
        let x = entering_closure(&text, isa, pl.start, pl.end);
        assert!(x.contains(&0xac13a) && x.contains(&0xac274), "{x:x?}");
        assert_eq!(
            literal_unread(&elf, &text, 0xe4a88).as_deref(),
            Some("__libc_subfreeres")
        );
        assert!(
            find_free_space(&elf, &text, isa, lo, hi, 0x624, &reserved, Some(0x8dbf4)).is_err()
        );
    }

    #[test]
    fn find_free_space_discovers_dead_helper_and_rejects_live_in_real_elfs() {
        let root = std::path::PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../..");
        for rel_path in [
            "tests/fixtures/l4gen/caller_oop.elf",
            "tests/fixtures/l4gen/caller_oop_a64.elf",
        ] {
            let path = root.join(rel_path);
            if !path.exists() {
                continue;
            }
            let elf = crate::l4gen::parse_elf(std::fs::read(&path).unwrap()).unwrap();
            let isa = crate::l4gen::isa::isa_for_machine(elf.machine).unwrap();
            let ts = elf.segs.iter().find(|s| s.flags & 1 != 0).unwrap();
            let text = Text {
                bytes: &elf.bytes,
                base: ts.vaddr,
                off: ts.off,
                size: ts.filesz,
            };
            let (inc3_lo, inc3_sz) = crate::l4gen::find_symbol(&elf.bytes, "inc3").unwrap();
            let (mul5_lo, mul5_sz) = crate::l4gen::find_symbol(&elf.bytes, "mul5").unwrap();
            let (dead_lo, _) = crate::l4gen::find_symbol(&elf.bytes, "unused_helper").unwrap();
            let reserved = vec![(inc3_lo, inc3_lo + inc3_sz)];

            // Automatic discovery picks `unused_helper`.
            let pl = find_free_space(
                &elf,
                &text,
                isa,
                inc3_lo,
                inc3_lo + inc3_sz,
                20,
                &reserved,
                None,
            )
            .unwrap();
            assert_eq!(pl.start, dead_lo, "{rel_path}: expected unused_helper");
            assert_eq!(pl.source_symbol.as_deref(), Some("unused_helper"));

            // Negative: explicit placement over live `mul5` is rejected.
            let err_live = find_free_space(
                &elf,
                &text,
                isa,
                inc3_lo,
                inc3_lo + inc3_sz,
                12,
                &reserved,
                Some(mul5_lo),
            )
            .unwrap_err();
            assert!(
                err_live.contains("reachable") || err_live.contains("dead"),
                "{rel_path}: unexpected error {err_live}"
            );

            // Negative: reserving `unused_helper` leaves no space for a second 20B placement.
            let reserved2 = vec![
                (inc3_lo, inc3_lo + inc3_sz),
                (mul5_lo, mul5_lo + mul5_sz),
                (dead_lo, dead_lo + 64),
            ];
            let err_full = find_free_space(
                &elf,
                &text,
                isa,
                inc3_lo,
                inc3_lo + inc3_sz,
                20,
                &reserved2,
                None,
            )
            .unwrap_err();
            assert!(
                err_full.contains("no unused text space"),
                "{rel_path}: unexpected error {err_full}"
            );
        }
    }
}
