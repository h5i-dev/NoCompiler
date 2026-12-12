//! The hot-patched ELF (`Elf` module of a hot patch) and the variables of the new-segment template.

use super::*;

/// What the hot patch's `Elf` module (`ElfHotPatch.lean.in`) is made of.
pub(super) struct HotElf<'a> {
    pub(super) p: &'a str,
    pub(super) elf: &'a ElfFile,
    pub(super) elf_path: &'a Path,
    pub(super) dir: &'a Path,
    pub(super) name: &'a str,
    pub(super) cand: &'a str,
    pub(super) cand_elf: &'a [u8],
    pub(super) seg: &'a place::NewSegment,
    pub(super) code_len: u64,
    pub(super) entry_patch: &'a [u8],
    pub(super) tramp_len: u64,
    pub(super) k: u64,
    pub(super) lo: u64,
    pub(super) hi: u64,
    /// The callees' regions `[a, b)`: in the run domain, the same code in both images.
    pub(super) callees: &'a [(u64, u64)],
    pub(super) ts: &'a Seg,
    pub(super) isa: &'a dyn isa::L4Isa,
}

/// The hot patch's `Elf` module: the patched file and its image, the hot region and the
/// whole-program theorem (`refine_hotPatch`) with the fast path and the false branch named.
pub(super) fn hot_patch_elf(h: &HotElf) -> Result<String, String> {
    let lean = h.isa.lean();
    let plen = h.code_len + h.tramp_len;
    let seg_bytes = h
        .cand_elf
        .get(h.seg.offset as usize..(h.seg.offset + plen) as usize)
        .ok_or("the placed file has no new segment's bytes")?;
    let fsize = h.elf.bytes.len() as u64;
    let d = (0..64).find(|d| 8u64 << d >= fsize).unwrap_or(63);
    let seg = |s: &Seg| {
        format!(
            "⟨{}, {}, {}, {}, {}⟩",
            hex(s.vaddr),
            hex(s.off),
            hex(s.filesz),
            hex(s.memsz),
            s.flags
        )
    };
    let bytes = |b: &[u8]| {
        b.iter()
            .map(|x| format!("0x{x:02x}"))
            .collect::<Vec<_>>()
            .join(", ")
    };
    let (t0, tsz, base) = (h.ts.off, h.ts.filesz, h.ts.vaddr);
    let j_len = h.entry_patch.len() as u64;
    let himax = (h.lo + j_len).max((h.seg.vaddr + plen).div_ceil(0x1000) * 0x1000);
    let mut vars: Vec<(&str, String)> = vec![
        ("P", h.p.to_owned()),
        ("MULTI_ELF_IMPORTS", lean.multi_elf_imports.to_owned()),
        ("MULTI_ELF_OPENS", lean.multi_elf_opens.to_owned()),
        ("AGMINIT", lean.agm_init.to_owned()),
        ("EMACHINE", lean.emachine.to_string()),
        ("ISALABEL", lean.isa_label.to_owned()),
        ("PAGERULES", lean.page_rules.to_owned()),
        ("IMGTYPE", lean.image_type.to_owned()),
        ("CHOICETYPE", lean.choice_type.to_owned()),
        ("COUPLED", lean.coupled_pred.to_owned()),
        ("FPBINDER", lean.fp_binder.to_owned()),
        ("INITL", lean.init_l.to_owned()),
        ("INITR", lean.init_r.to_owned()),
        ("ELFPATH", relative(h.elf_path, h.dir)),
        ("ELFNAME", h.name.to_owned()),
        ("CAND", h.cand.to_owned()),
        ("SHA", sha256_hex(&h.elf.bytes)),
        ("D", d.to_string()),
        ("FS", fsize.to_string()),
        (
            "SEGS",
            format!(
                "[{}]",
                h.elf.segs.iter().map(seg).collect::<Vec<_>>().join(", ")
            ),
        ),
        ("TEXTSEG", seg(h.ts)),
        ("ENTRY", hex(h.elf.entry)),
        ("PHDR", hex(h.elf.phdr)),
        ("PHNUM", h.elf.phnum.to_string()),
        ("LO", hex(h.lo)),
        ("RESUME", hex(h.lo + h.k)),
        ("RESTLEN", hex(h.hi - h.lo - h.k)),
        (
            "CALLEEDOM",
            format!(
                "[{}]",
                h.callees
                    .iter()
                    .map(|(a, b)| format!("({}, {})", hex(*a), hex(b - a)))
                    .collect::<Vec<_>>()
                    .join(", ")
            ),
        ),
        ("BASE", hex(base)),
        ("T0", hex(t0)),
        ("TS", hex(tsz)),
        ("JUMPBYTES", bytes(h.entry_patch)),
        ("JUMPLEN", j_len.to_string()),
        ("JUMPHI", hex(h.lo + j_len)),
        ("FOJUMP", hex(t0 + h.lo - base)),
        ("PLACELEN", plen.to_string()),
        ("SEGBYTES", bytes(seg_bytes)),
        ("HIMAX", hex(himax)),
        (
            "DECIDE",
            nocompiler_proof::axioms::decide_tactic().to_owned(),
        ),
    ];
    vars.extend(new_seg_vars(
        h.elf,
        h.seg,
        plen,
        h.lo,
        j_len,
        base,
        h.isa,
        lean.init_l,
    ));
    let out = fill(&with_parts(include_str!("ElfHotPatch.lean.in")), &vars);
    // a variable left unfilled: `@NAME@`
    let left = out
        .split('@')
        .skip(1)
        .step_by(2)
        .find(|v| !v.is_empty() && v.chars().all(|c| c.is_ascii_uppercase() || c == '_'));
    if let Some(v) = left {
        return Err(format!("ElfHotPatch.lean.in: `@{v}@` is not filled"));
    }
    Ok(out)
}

/// The template variables of the new-segment binding (`ElfNewSeg.lean.in`, `MainNewSeg.lean.in`).
#[allow(clippy::too_many_arguments)]
pub(super) fn new_seg_vars(
    elf: &ElfFile,
    seg: &place::NewSegment,
    code_len: u64,
    lo: u64,
    len: u64,
    base: u64,
    isa: &dyn isa::L4Isa,
    init_l: &str,
) -> Vec<(&'static str, String)> {
    let phoff = u64::from_le_bytes(elf.bytes[32..40].try_into().unwrap()) + 56 * seg.phdr_index;
    // the header's address where a LOAD maps it (else nowhere: any address will do)
    let phlo = elf
        .segs
        .iter()
        .find(|s| s.off <= phoff && phoff + 56 <= s.off + s.filesz)
        .map_or(0, |s| s.vaddr + phoff - s.off);
    let hdr = place::new_segment_header(seg, code_len);
    let bytes = hdr
        .iter()
        .map(|b| format!("0x{b:02x}"))
        .collect::<Vec<_>>()
        .join(", ");
    let rs = [(lo, lo + len), (seg.vaddr, seg.vaddr + code_len)];
    let prevs: Vec<String> = rs
        .iter()
        .filter_map(|(start, _)| isa.straddle_prev(*start))
        .filter(|p| !rs.iter().any(|(a, b)| a <= p && p < b))
        .map(hex)
        .collect();
    let win = rs
        .iter()
        .map(|(a, b)| format!("({}, {})", hex(a - base), b - a))
        .collect::<Vec<_>>()
        .join(", ");
    let hfetch = format!(
        "    refine fetchG_eq_outside_list (ps := [{}]) (by decide) (by decide) (by decide)\n      (win := [{win}]) (by decide) (fun j hj => ?_) ?_ pc h\n    · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hj\n      apply getL_getT; omega\n    · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,\n        implies_true, and_true]\n      all_goals decide +kernel",
        prevs.join(", ")
    );
    vec![
        ("VADDR", hex(seg.vaddr)),
        ("VOFF", hex(seg.vaddr - base)),
        ("SOFF", hex(seg.offset)),
        (
            "SEGPAGEEND",
            hex((seg.vaddr + code_len).div_ceil(0x1000) * 0x1000),
        ),
        ("PHOFF", hex(phoff)),
        ("PHLO", hex(phlo)),
        ("PHDRBYTES", bytes),
        ("NEWSEG_HFETCH", hfetch),
        ("INITO", init_l.replace("elfL", "elfO")),
    ]
}
