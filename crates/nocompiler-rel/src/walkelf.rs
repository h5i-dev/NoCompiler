//! `walk-gen --elf`: the walker's tables and modules for two linked RV64 executables that differ
//! only inside one function (same layout, ρ = id), with the memory zone of `Rel/Walk.lean`
//! (`Tab.Z`, `Zret`, `Zin`) and the binding of the walker's image to the ELF bytes
//! (`Rel/WalkElf.lean`: one `codeCheck` per segment, by `decide`).
//!
//! Nothing here is trusted: the zone table is checked again by the kernel (`chunkOkZ`), and the
//! binding by `codeCheck`. `zcheck` mirrors `Walk.rowZ` so that a table the kernel would reject
//! is reported here first.

use std::collections::{BTreeMap, VecDeque};
use std::fmt::Write as _;

use nocompiler_rv::isa::{IOp, Instr, decode};

use crate::walkgen::{Cfg, Image, SegIn, Tables, d_seg};

/// A memory zone relative to sp: `len` bytes from `sp + lo` (`Walk.Tab.Z`).
pub type Zone = (i128, u64);

fn ofint(x: i128) -> u64 {
    x as i64 as u64
}

/// `AgreeZ.zcover b a`: `a` lies inside `b`.
fn zcover(b: Zone, a: Zone) -> bool {
    a.1 == 0 || (ofint(a.0).wrapping_sub(ofint(b.0)) as u128) + a.1 as u128 <= b.1 as u128
}

/// The smallest zone covering both.
fn zjoin(a: Zone, b: Zone) -> Zone {
    if a.1 == 0 {
        return b;
    }
    if b.1 == 0 {
        return a;
    }
    let lo = a.0.min(b.0);
    let hi = (a.0 + a.1 as i128).max(b.0 + b.1 as i128);
    (lo, (hi - lo) as u64)
}

fn sp_shift(i: &Instr) -> Option<i128> {
    match *i {
        Instr::IOp(IOp::Addi, rd, rs, imm) if rd.0 == 2 && rs.0 == 2 => Some(imm.signed() as i128),
        _ => None,
    }
}

fn z_after(z: Zone, i: &Instr) -> Zone {
    match sp_shift(i) {
        Some(imm) => (z.0 - imm, z.1),
        None => z,
    }
}

fn writes_sp(i: &Instr) -> bool {
    matches!(*i,
        Instr::Lui(rd, _) | Instr::Auipc(rd, _) | Instr::Jal(rd, _) | Instr::Jalr(rd, _, _)
        | Instr::Load(_, rd, _, _) | Instr::IOp(_, rd, _, _) | Instr::Addiw(rd, _, _)
        | Instr::Shift(_, rd, _, _) | Instr::ShiftW(_, rd, _, _) | Instr::ROp(_, rd, _, _)
        | Instr::RWOp(_, rd, _, _) | Instr::UOp(_, rd, _) if rd.0 == 2)
}

/// `Walk.zInstr`.
fn z_instr(z: Zone, i: &Instr) -> bool {
    if z.1 == 0 {
        return true;
    }
    let load_ok = match *i {
        Instr::Load(op, _, rs1, off) => {
            let a = (off.signed() as u64).wrapping_sub(ofint(z.0)) as u128;
            rs1.0 == 2 && z.1 as u128 <= a && a + op.width() as u128 <= 1u128 << 64
        }
        _ => true,
    };
    load_ok && (!writes_sp(i) || sp_shift(i).is_some())
}

fn exit_known(k: &[(u8, u64)]) -> bool {
    k.iter().any(|x| x.0 == 17 && (x.1 == 93 || x.1 == 94))
}

fn succs(cfg: &Cfg, p: u64, i: &Instr) -> Vec<u64> {
    match *i {
        Instr::Jal(_, off) => vec![p.wrapping_add(off.signed() as u64)],
        Instr::Jalr(..) => cfg.jt.get(&p).cloned().unwrap_or_default(),
        Instr::Branch(_, _, _, off) => vec![p.wrapping_add(4), p.wrapping_add(off.signed() as u64)],
        _ => vec![p.wrapping_add(4)],
    }
}

fn in_d(cfg: &Cfg, q: u64) -> bool {
    q.wrapping_sub(cfg.d_base) < cfg.d_len
}

/// The zone of every covered row: a return site of a call of the changed function starts with
/// the `zret` bytes below sp; zones flow along the successors (moved by `addi sp, sp, imm`) and
/// are joined where paths meet. Then `zcheck` (the kernel's `rowZ`).
pub fn infer_z(
    img: &Image,
    cfg: &Cfg,
    t: &Tables,
    zret: u64,
    zin: u64,
) -> Result<BTreeMap<u64, Zone>, String> {
    let words: BTreeMap<u64, u32> = img
        .segs
        .iter()
        .filter(|s| s.ctx)
        .flat_map(|s| {
            s.words
                .iter()
                .enumerate()
                .map(move |(j, w)| (s.base + 4 * j as u64, *w))
        })
        .collect();
    let mut z: BTreeMap<u64, Zone> = words.keys().map(|p| (*p, (0, 0))).collect();
    let mut work: VecDeque<u64> = VecDeque::new();
    if zret > 0 {
        for (&p, &w) in &words {
            if let Some(i) = decode(w) {
                if succs(cfg, p, &i).iter().any(|q| in_d(cfg, *q)) {
                    let r = p.wrapping_add(4);
                    let e = z.entry(r).or_insert((0, 0));
                    *e = zjoin(*e, (-(zret as i128), zret));
                    work.push_back(r);
                }
            }
        }
    }
    let mut steps = 0usize;
    while let Some(p) = work.pop_front() {
        steps += 1;
        if steps > 64 * words.len() + 64 {
            return Err("zone propagation does not settle (sp moves in a loop?)".into());
        }
        let Some(&w) = words.get(&p) else { continue };
        let Some(i) = decode(w) else { continue };
        let zp = z[&p];
        if i == Instr::Ecall || zp.1 == 0 {
            continue;
        }
        let za = z_after(zp, &i);
        for q in succs(cfg, p, &i) {
            if in_d(cfg, q) || !z.contains_key(&q) {
                continue;
            }
            let nz = zjoin(z[&q], za);
            if nz != z[&q] {
                z.insert(q, nz);
                work.push_back(q);
            }
        }
    }
    zcheck(&words, cfg, t, &z, zret, zin)?;
    Ok(z)
}

/// `Walk.rowZ` on every covered row.
fn zcheck(
    words: &BTreeMap<u64, u32>,
    cfg: &Cfg,
    t: &Tables,
    z: &BTreeMap<u64, Zone>,
    zret: u64,
    zin: u64,
) -> Result<(), String> {
    let zq = |q: u64| z.get(&q).copied().unwrap_or((0, 0));
    for (&p, &w) in words {
        let Some(i) = decode(w) else { continue };
        let zp = zq(p);
        if i == Instr::Ecall {
            if zp.1 != 0 && !exit_known(t.k.get(&p).map(|k| k.as_slice()).unwrap_or(&[])) {
                return Err(format!(
                    "{p:#x}: a system call (not exit) while the zone {zp:?} differs"
                ));
            }
            continue;
        }
        if !z_instr(zp, &i) {
            return Err(format!(
                "{p:#x}: {i:?} reads or moves memory in the zone {zp:?}"
            ));
        }
        let za = z_after(zp, &i);
        for q in succs(cfg, p, &i) {
            let ok = if in_d(cfg, q) {
                zcover((-(zin as i128), zin), za)
                    && zcover(zq(p.wrapping_add(4)), (-(zret as i128), zret))
            } else {
                zcover(zq(q), za)
            };
            if !ok {
                return Err(format!("{p:#x}: zone {za:?} not covered at {q:#x}"));
            }
        }
    }
    Ok(())
}

/// Two linked executables of the same layout that differ only in `[region.0, region.0 + region.1)`.
pub struct ElfPair {
    pub segs: Vec<SegIn>,
    pub cand_words: Vec<u32>,
    pub entry: u64,
}

fn text(bytes: &[u8]) -> Result<(u64, Vec<u8>, u64), String> {
    let elf = nocompiler_rv::elf::Elf::parse(bytes).map_err(|e| e.0)?;
    if elf.machine != 243 {
        return Err(format!("machine {} is not RISC-V", elf.machine));
    }
    let s = elf.section(".text").ok_or("no .text section")?;
    let b = elf
        .executable_load_bytes(s.addr, s.size as usize)
        .ok_or(".text is not in an executable PT_LOAD")?;
    Ok((s.addr, b.to_vec(), elf.entry))
}

fn words(addr: u64, b: &[u8]) -> Result<Vec<u32>, String> {
    if b.len() % 4 != 0 || addr % 4 != 0 {
        return Err(format!("code at {addr:#x} is not whole 32-bit words"));
    }
    let ws: Vec<u32> = b
        .chunks(4)
        .map(|c| u32::from_le_bytes([c[0], c[1], c[2], c[3]]))
        .collect();
    if let Some(k) = ws.iter().position(|w| w & 3 != 3) {
        return Err(format!(
            "compressed instruction at {:#x}: the walker steps on 32-bit words (RVC needs the mixed machine)",
            addr + 4 * k as u64
        ));
    }
    Ok(ws)
}

/// Read both ELFs and split the original's `.text` into context segments around the region.
pub fn read_pair(orig: &[u8], cand: &[u8], region: (u64, u64)) -> Result<ElfPair, String> {
    let (ta, tb, entry) = text(orig)?;
    let (ca, cb, centry) = text(cand)?;
    if ta != ca || tb.len() != cb.len() || entry != centry {
        return Err(
            "the two .text sections (or entries) differ in place or size: not ρ = id".into(),
        );
    }
    let (r0, rn) = region;
    if r0 < ta || r0 + rn > ta + tb.len() as u64 || rn == 0 || r0 % 4 != 0 || rn % 4 != 0 {
        return Err(format!(
            "region {r0:#x}+{rn} is not inside .text in whole words"
        ));
    }
    let (o0, o1) = ((r0 - ta) as usize, (r0 - ta + rn) as usize);
    if tb[..o0] != cb[..o0] || tb[o1..] != cb[o1..] {
        return Err("the executables differ outside the region".into());
    }
    let mut segs = vec![];
    if o0 > 0 {
        segs.push(SegIn {
            base: ta,
            words: words(ta, &tb[..o0])?,
            ctx: true,
            lean_words: None,
        });
    }
    let bw = words(r0, &tb[o0..o1])?;
    let lw = format!(
        "#[{}]",
        bw.iter()
            .map(|w| format!("{w:#010x}#32"))
            .collect::<Vec<_>>()
            .join(", ")
    );
    segs.push(SegIn {
        base: r0,
        words: bw,
        ctx: false,
        lean_words: Some(lw),
    });
    if o1 < tb.len() {
        segs.push(SegIn {
            base: r0 + rn,
            words: words(r0 + rn, &tb[o1..])?,
            ctx: true,
            lean_words: None,
        });
    }
    Ok(ElfPair {
        segs,
        cand_words: words(r0, &cb[o0..o1])?,
        entry,
    })
}

/// The zone table as a list of `(first pc, last pc + 4, zone)` runs, and the `Tab` that adds it.
pub fn emit_ztab(z: &BTreeMap<u64, Zone>, zret: u64, zin: u64) -> String {
    let mut runs: Vec<(u64, u64, Zone)> = vec![];
    for (&p, &zp) in z {
        if zp.1 == 0 {
            continue;
        }
        match runs.last_mut() {
            Some(last) if last.1 == p && last.2 == zp => last.1 = p + 4,
            _ => runs.push((p, p + 4, zp)),
        }
    }
    let rs: Vec<String> = runs
        .iter()
        .map(|(a, b, zz)| format!("({a:#x}#64, {b:#x}#64, ({}, {}))", zz.0, zz.1))
        .collect();
    format!(
        "\n/-- The memory zone, as runs `[a, b)` of pcs (`Walk.Tab.Z`). -/\n\
         def zruns : List (Word × Word × (Int × Nat)) := [{}]\n\
         def Zt (q : Word) : Int × Nat :=\n  match zruns.find? (fun r => decide (r.1 ≤ q ∧ q < r.2.1)) with\n  | some r => r.2.2\n  | none => (0, 0)\n\
         /-- The walker's table: `TM` with the zone. -/\n\
         abbrev TZ : Tab := {{ T with Z := Zt, Zret := {zret}, Zin := {zin} }}\n",
        rs.join(", ")
    )
}

/// The ELF binding module: the original image is what `orig` loads.
pub fn emit_bind(img: &Image, ns: &str, bytes_mod: &str, orig: &str) -> (String, String) {
    let base = img.segs[0].base;
    let n = img.segs.len();
    let oks: Vec<String> = (0..n).map(|j| format!("ok{j}")).collect();
    let mut f = format!(
        "-- Generated by `nocompiler-rel walk-gen --elf`. Do not edit.\nimport {ns}.Tab\nimport {bytes_mod}\nimport NoCompiler.Rel.WalkElf\n\
         namespace {ns}.Bind\nopen NoCompiler NoCompiler.Deployment NoCompiler.Rel.Walk {ns}\n\n"
    );
    for j in 0..n {
        let _ = writeln!(
            f,
            "theorem ok{j} : codeCheck {orig} seg{j}.code = true := by decide +kernel"
        );
    }
    let _ = write!(
        f,
        "\ntheorem segs_ok : AllP (fun s => codeCheck {orig} s.code = true) segs := by\n  dsimp only [segs, AllP]; exact ⟨{}, trivial⟩\n\n\
         /-- **The original image is the ELF's code** (loaded and executable). -/\n\
         theorem orig_image (other : Word → Byte) :\n    W.Loaded ({orig}.overlay other) ∧\n      \
         ∀ pc w, W.fetch pc = some w → ∀ j < 4, {orig}.execByte (pc + BitVec.ofNat 64 j) = true :=\n  \
         image_of_elf (b := {base:#x}#64) (room := 2 ^ 64 - 1) (by decide) (by decide +kernel)\n    \
         (by dsimp only [segs, AllP]; exact ⟨{}, trivial⟩) segs_ok other\n\nend {ns}.Bind\n#print axioms {ns}.Bind.orig_image\n",
        oks.join(", "),
        (0..n)
            .map(|_| "rfl".to_string())
            .collect::<Vec<_>>()
            .join(", ")
    );
    (format!("{ns}.Bind"), f)
}

/// Names the connection module needs (a candidate in the `CandZ` form of
/// `RelTests/WalkZoneToy/Box.lean`, and a typed module in the form of `RelTests/WalkZoneToy/Typed.lean`).
pub struct ConnNames<'a> {
    pub ns: &'a str,
    pub cand: &'a str,
    pub typed: &'a str,
    pub bytes_mod: &'a str,
    pub orig: &'a str,
    pub cand_elf: &'a str,
    pub ez: u64,
}

/// The connection of one candidate: `e2e_total` for the candidate image, together with the binding of
/// both images to their ELF bytes.
pub fn emit_conn_elf(img: &Image, cfg: &Cfg, n: &ConnNames, name: &str) -> (String, String) {
    let ConnNames {
        ns,
        cand,
        typed,
        bytes_mod,
        orig,
        cand_elf,
        ez,
    } = *n;
    let base = img.segs[0].base;
    let ds = d_seg(img);
    let k = img.segs.len();
    let listed: Vec<String> = (0..k)
        .map(|j| {
            if j == ds {
                format!("{cand}.seg'")
            } else {
                format!("{ns}.seg{j}")
            }
        })
        .collect();
    let checks: Vec<String> = (0..k).map(|j| format!("c{j}")).collect();
    let modname = format!("{ns}.{name}");
    let mut f = format!(
        r#"-- Generated by `nocompiler-rel walk-gen --elf`. Do not edit.
import {ns}.Ctx
import {ns}.Bind
import {cand}
import {typed}
/-! Candidate `{cand}` in the program `{ns}`, both bound to ELF bytes. -/
namespace {modname}
open NoCompiler NoCompiler.Deployment NoCompiler.Rel NoCompiler.Rel.Agree NoCompiler.Rel.Walk

/-- The candidate's whole program: the original with the changed function replaced. -/
def W' : Code := image {base:#x}#64 ({ns}.segs.set {ds} {cand}.seg')

theorem set_eq : {ns}.segs.set {ds} {cand}.seg' = [{}] := rfl
"#,
        listed.join(", ")
    );
    for (j, s) in listed.iter().enumerate() {
        let _ = writeln!(
            f,
            "theorem c{j} : codeCheck {cand_elf} ({s}).code = true := by decide +kernel"
        );
    }
    let _ = write!(
        f,
        r#"
/-- **The candidate image is the candidate ELF's code** (loaded and executable). -/
theorem cand_image (other : Word → Byte) :
    W'.Loaded ({cand_elf}.overlay other) ∧
      ∀ pc w, W'.fetch pc = some w → ∀ j < 4, {cand_elf}.execByte (pc + BitVec.ofNat 64 j) = true := by
  unfold W'
  rw [set_eq]
  exact image_of_elf (b := {base:#x}#64) (room := 2 ^ 64 - 1) (by decide) (by decide +kernel)
    (by dsimp only [AllP]; exact ⟨{}, trivial⟩) (by dsimp only [AllP]; exact ⟨{}, trivial⟩) other

/-- **Whole program from the two ELFs**: `W` is the code `{orig}` loads and `W'` the code
    `{cand_elf}` loads; from an admitted start of `main`, if the original finishes, the candidate
    finishes alike (same exit and trace), in every common environment. -/
theorem elf_e2e_total (Env : Walk.Env) (TE : Typed.TokEnv) {{s0 : State}} {{a : Typed.Val × Typed.TokFp}}
    (he : Entry {typed}.Dmain {typed}.fn_main.entry s0) (hpre : ({typed}.sig_main.spec TE).pre a s0)
    (other : Word → Byte) {{l : State}} (runL : Core.Run (StepE Env {ns}.W Perm.top) Live s0 l) :
    ({ns}.W.Loaded ({orig}.overlay other) ∧ W'.Loaded ({cand_elf}.overlay other)) ∧
      ∃ r, Core.Run (StepE Env W' Perm.top) Live s0 r ∧ l.exit = r.exit ∧ l.trace = r.trace :=
  ⟨⟨({ns}.Bind.orig_image other).1, (cand_image other).1⟩,
    walk_total_set (s' := {cand}.seg') {ns}.ok rfl rfl {cand}.seg_sz {cand}.seg_noEc he.pc
      ({typed}.indirect TE he hpre Env)
      ({cand}.cand.box {cand}.seg_code rfl rfl rfl {ns}.ein_eq {ns}.eret_eq rfl (by decide) (by decide)
        (by decide) TE ({typed}.callPre TE he hpre Env))
      ({cand}.cand.boxT {cand}.seg_code rfl rfl {ns}.ein_eq rfl TE ({typed}.callPre TE he hpre Env)) runL⟩

end {modname}
#print axioms {modname}.elf_e2e_total
"#,
        (0..k)
            .map(|_| "rfl".to_string())
            .collect::<Vec<_>>()
            .join(", "),
        checks.join(", "),
    );
    let _ = (bytes_mod, ez, cfg);
    (modname, f)
}
