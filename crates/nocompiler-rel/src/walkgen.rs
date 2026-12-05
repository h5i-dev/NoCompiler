//! Tables for `lean/NoCompiler/Rel/Walk.lean` (`Tab`, `rowCore`) and the chunked Lean file of
//! `lean/NoCompiler/Rel/WalkChunks.lean`.
//!
//! The registers known equal at each pc (`V`) are a forward must-analysis; the left constants
//! (`K`) are tracked for `a7` only (the exit check). Nothing here is trusted: every row is
//! checked again by the Lean kernel (`chunkOk`, one `decide` per segment). `recheck` mirrors
//! `rowCore` so that a table the kernel would reject is reported here first.

use std::collections::{BTreeMap, VecDeque};
use std::fmt::Write as _;

use nocompiler_rv::isa::{IOp, Instr, decode};

pub const ALL: u32 = u32::MAX;
const A7: u8 = 17;

/// One segment of an image.
#[derive(Clone, Debug)]
pub struct SegIn {
    pub base: u64,
    pub words: Vec<u32>,
    /// Unchanged code (gets rows); `false` for the changed region.
    pub ctx: bool,
    /// For a non-context segment: the Lean term of its words (e.g. `codeL.words`).
    pub lean_words: Option<String>,
}

#[derive(Clone, Debug)]
pub struct Cfg {
    /// Changed region `[d_base, d_base + d_len)` (bytes).
    pub d_base: u64,
    pub d_len: u64,
    /// The only entry of the changed region.
    pub entry: u64,
    pub ein: u32,
    pub eret: u32,
    pub start: u64,
    /// Targets of each indirect jump of the unchanged code (`Tab.J`).
    pub jt: BTreeMap<u64, Vec<u64>>,
}

pub type Konst = Vec<(u8, u64)>;

#[derive(Clone, Debug)]
pub struct Tables {
    pub v: BTreeMap<u64, u32>,
    pub k: BTreeMap<u64, Konst>,
    /// Indirect-jump targets per row (`Row.j`).
    pub j: BTreeMap<u64, Vec<u64>>,
}

fn bit(r: u8) -> u32 {
    1u32 << r
}

fn reads(i: &Instr) -> Vec<u8> {
    i.srcs().into_iter().map(|r| r.0).collect()
}

/// `Agree.dest` (x0 included, unlike `Instr::dest`).
fn dest(i: &Instr) -> Option<u8> {
    match *i {
        Instr::Lui(rd, _) | Instr::Auipc(rd, _) | Instr::Jal(rd, _) | Instr::Jalr(rd, _, _) => {
            Some(rd.0)
        }
        Instr::Load(_, rd, _, _)
        | Instr::IOp(_, rd, _, _)
        | Instr::Addiw(rd, _, _)
        | Instr::Shift(_, rd, _, _)
        | Instr::ShiftW(_, rd, _, _)
        | Instr::ROp(_, rd, _, _)
        | Instr::RWOp(_, rd, _, _)
        | Instr::UOp(_, rd, _) => Some(rd.0),
        _ => None,
    }
}

fn after(v: u32, i: &Instr) -> u32 {
    match dest(i) {
        Some(rd) => v | bit(rd),
        None => v,
    }
}

/// `kAfter`, restricted to `a7` facts.
fn k_after(k: &Konst, i: &Instr) -> Konst {
    let mut base: Konst = match dest(i) {
        Some(rd) => k.iter().copied().filter(|x| x.0 != rd).collect(),
        None => k.clone(),
    };
    if let Instr::IOp(IOp::Addi, rd, rs, imm) = *i {
        if rs.0 == 0 && rd.0 != 0 && rd.0 == A7 {
            base.insert(0, (rd.0, imm.signed() as u64));
        }
    }
    base
}

fn ksub(a: &Konst, b: &Konst) -> bool {
    a.iter().all(|x| b.contains(x))
}

fn kmeet(a: &Konst, b: &Konst) -> Konst {
    a.iter().copied().filter(|x| b.contains(x)).collect()
}

fn exit_known(k: &Konst) -> bool {
    k.iter().any(|x| x.0 == A7 && (x.1 == 93 || x.1 == 94))
}

fn succs(pc: u64, i: &Instr) -> Option<Vec<u64>> {
    match *i {
        Instr::Jal(_, off) => Some(vec![pc.wrapping_add(off.signed() as u64)]),
        Instr::Jalr(..) => None,
        Instr::Branch(_, _, _, off) => Some(vec![
            pc.wrapping_add(4),
            pc.wrapping_add(off.signed() as u64),
        ]),
        _ => Some(vec![pc.wrapping_add(4)]),
    }
}

const PRESERVED: [u8; 15] = [2, 3, 4, 8, 9, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27];

pub struct Image {
    pub segs: Vec<SegIn>,
    words: BTreeMap<u64, u32>,
}

impl Image {
    pub fn new(segs: Vec<SegIn>) -> Self {
        let mut words = BTreeMap::new();
        for s in segs.iter().filter(|s| s.ctx) {
            for (j, w) in s.words.iter().enumerate() {
                words.insert(s.base.wrapping_add(4 * j as u64), *w);
            }
        }
        Image { segs, words }
    }
    pub fn cov(&self, q: u64) -> bool {
        self.words.contains_key(&q)
    }
}

fn in_d(cfg: &Cfg, q: u64) -> bool {
    q.wrapping_sub(cfg.d_base) < cfg.d_len
}

/// Successors of row `p`: direct ones, or the indirect-jump targets `cfg.jt` (`Tab.J`).
fn row_succs(cfg: &Cfg, p: u64, i: &Instr) -> Vec<u64> {
    match succs(p, i) {
        Some(qs) => qs,
        None => cfg.jt.get(&p).cloned().unwrap_or_default(),
    }
}

/// The forward analysis. `Err` names the first row that no table can pass.
pub fn infer(img: &Image, cfg: &Cfg) -> Result<Tables, String> {
    let pcs: Vec<u64> = img.words.keys().copied().collect();
    let mut v: BTreeMap<u64, u32> = pcs.iter().map(|p| (*p, ALL)).collect();
    // `None` = not yet constrained (top)
    let mut k: BTreeMap<u64, Option<Konst>> = pcs.iter().map(|p| (*p, None)).collect();
    if !img.cov(cfg.start) {
        return Err(format!("start {:#x} not covered", cfg.start));
    }
    k.insert(cfg.start, Some(vec![]));
    let mut j: BTreeMap<u64, Vec<u64>> = BTreeMap::new();
    for p in &pcs {
        if let Some(Instr::Jalr(..)) = decode(img.words[p]) {
            match cfg.jt.get(p) {
                Some(qs) => {
                    j.insert(*p, qs.clone());
                }
                None => return Err(format!("{p:#x}: indirect jump without targets")),
            }
        }
    }
    let mut work: VecDeque<u64> = pcs.iter().copied().collect();
    let mut queued: BTreeMap<u64, bool> = pcs.iter().map(|p| (*p, true)).collect();
    loop {
        while let Some(p) = work.pop_front() {
            queued.insert(p, false);
            let Some(kp) = k[&p].clone() else { continue };
            let vp = v[&p];
            let Some(i) = decode(img.words[&p]) else {
                continue;
            };
            let mut out: Vec<(u64, u32, Konst)> = vec![];
            if i == Instr::Ecall {
                if vp & bit(10) == 0 || vp & bit(17) == 0 {
                    return Err(format!("{p:#x}: ecall with a0/a7 not agreeing"));
                }
                if exit_known(&kp) {
                    continue;
                }
                let sys = bit(10) | bit(11) | bit(12) | bit(17);
                if vp & sys != sys {
                    return Err(format!("{p:#x}: syscall arguments not agreeing"));
                }
                let kk: Konst = kp.iter().copied().filter(|x| x.0 != 10).collect();
                out.push((p.wrapping_add(4), vp | bit(10), kk));
            } else {
                if reads(&i).iter().any(|r| vp & bit(*r) == 0) {
                    return Err(format!("{p:#x}: {i:?} reads a register not known equal"));
                }
                let a = after(vp, &i);
                let ka = k_after(&kp, &i);
                for q in row_succs(cfg, p, &i) {
                    if in_d(cfg, q) {
                        let call = matches!(i, Instr::Jal(rd, _) if rd.0 == 1);
                        let r = p.wrapping_add(4);
                        if q != cfg.entry || !call {
                            return Err(format!("{p:#x}: enters the changed region"));
                        }
                        if cfg.ein & !a != 0 {
                            return Err(format!("{p:#x}: call arguments not agreeing"));
                        }
                        if !img.cov(r) || in_d(cfg, r) || r % 4 != 0 {
                            return Err(format!("{p:#x}: bad return site"));
                        }
                        let kr: Konst = ka
                            .iter()
                            .copied()
                            .filter(|x| PRESERVED.contains(&x.0))
                            .collect();
                        out.push((r, cfg.eret, kr));
                    } else {
                        if !img.cov(q) {
                            return Err(format!("{p:#x}: successor {q:#x} not covered"));
                        }
                        out.push((q, a, ka.clone()));
                    }
                }
            }
            for (q, vq, kq) in out {
                let nv = v[&q] & vq;
                let nk = match &k[&q] {
                    Some(old) => kmeet(old, &kq),
                    None => kq,
                };
                if nv != v[&q] || k[&q].as_ref() != Some(&nk) {
                    v.insert(q, nv);
                    k.insert(q, Some(nk));
                    if !queued[&q] {
                        queued.insert(q, true);
                        work.push_back(q);
                    }
                }
            }
        }
        // a row not reached from the start: constants unknown there (one root per round)
        match pcs.iter().find(|p| k[*p].is_none()) {
            Some(p) => {
                k.insert(*p, Some(vec![]));
                queued.insert(*p, true);
                work.push_back(*p);
            }
            None => break,
        }
    }
    let k: BTreeMap<u64, Konst> = k.into_iter().map(|(p, x)| (p, x.unwrap())).collect();
    let t = Tables { v, k, j };
    recheck(img, cfg, &t)?;
    Ok(t)
}

/// `Walk.rowCore` on every covered row (as the kernel will evaluate it).
pub fn recheck(img: &Image, cfg: &Cfg, t: &Tables) -> Result<(), String> {
    let vq = |q: u64| t.v.get(&q).copied().unwrap_or(ALL);
    let kq = |q: u64| t.k.get(&q).cloned().unwrap_or_default();
    let sub = |a: u32, b: u32| a & !b == 0;
    for (&p, &w) in &img.words {
        let vp = vq(p);
        let kp = kq(p);
        let fail = |m: &str| Err(format!("recheck {p:#x}: {m}"));
        let Some(i) = decode(w) else { continue };
        let succ_ok = |a: u32, ka: &Konst, q: u64| -> bool {
            if in_d(cfg, q) {
                let r = p.wrapping_add(4);
                q == cfg.entry
                    && matches!(i, Instr::Jal(rd, _) if rd.0 == 1)
                    && sub(cfg.ein, a)
                    && sub(vq(r), cfg.eret)
                    && img.cov(r)
                    && r % 4 == 0
                    && kq(r)
                        .iter()
                        .all(|x| PRESERVED.contains(&x.0) && ka.contains(x))
            } else {
                img.cov(q) && sub(vq(q), a) && ksub(&kq(q), ka)
            }
        };
        if i == Instr::Ecall {
            let ok = vp & bit(10) != 0
                && vp & bit(17) != 0
                && (exit_known(&kp) || {
                    let sys = bit(10) | bit(11) | bit(12) | bit(17);
                    let kk: Konst = kp.iter().copied().filter(|x| x.0 != 10).collect();
                    vp & sys == sys && succ_ok(vp | bit(10), &kk, p.wrapping_add(4))
                });
            if !ok {
                return fail("ecall");
            }
            continue;
        }
        if reads(&i).iter().any(|r| vp & bit(*r) == 0) {
            return fail("reads");
        }
        let a = after(vp, &i);
        // the kernel's kAfter tracks every `li`; ours only a7: a subset, so `ksub` into it holds
        let ka_full = k_after_full(&kp, &i);
        // the kernel takes `J p` for an indirect jump
        let qs = match succs(p, &i) {
            Some(qs) => qs,
            None => t.j.get(&p).cloned().unwrap_or_default(),
        };
        if !qs.into_iter().all(|q| succ_ok(a, &ka_full, q)) {
            return fail("successor");
        }
    }
    Ok(())
}

/// `Walk.kAfter` exactly (every `addi rd, x0, imm`).
fn k_after_full(k: &Konst, i: &Instr) -> Konst {
    let mut base: Konst = match dest(i) {
        Some(rd) => k.iter().copied().filter(|x| x.0 != rd).collect(),
        None => k.clone(),
    };
    if let Instr::IOp(IOp::Addi, rd, rs, imm) = *i {
        if rs.0 == 0 && rd.0 != 0 {
            base.insert(0, (rd.0, imm.signed() as u64));
        }
    }
    base
}

/// `RTree` literal: even indices left, odd right, recursively (`RTree.get`).
fn rtree(rows: &[String]) -> String {
    match rows.len() {
        0 => ".nil".into(),
        1 => format!("(.leaf {})", rows[0]),
        _ => {
            let ev: Vec<String> = rows.iter().step_by(2).cloned().collect();
            let od: Vec<String> = rows.iter().skip(1).step_by(2).cloned().collect();
            format!("(.node {} {})", rtree(&ev), rtree(&od))
        }
    }
}

/// `STree` literal over segment indices sorted by base (a balanced search tree).
fn stree(ix: &[usize]) -> String {
    if ix.is_empty() {
        return ".leaf".into();
    }
    let m = ix.len() / 2;
    format!(
        "(.node seg{} {} {})",
        ix[m],
        stree(&ix[..m]),
        stree(&ix[m + 1..])
    )
}

fn konst_lean(k: &Konst) -> String {
    let xs: Vec<String> = k.iter().map(|(r, v)| format!("({r}, {v:#x}#64)")).collect();
    format!("[{}]", xs.join(", "))
}

/// Split every context segment into chunks of at most `chunk` words.
pub fn rechunk(segs: Vec<SegIn>, chunk: usize) -> Vec<SegIn> {
    let mut out = vec![];
    for s in segs {
        if !s.ctx || s.words.len() <= chunk {
            out.push(s);
            continue;
        }
        for (j, ws) in s.words.chunks(chunk).enumerate() {
            out.push(SegIn {
                base: s.base.wrapping_add(4 * (j * chunk) as u64),
                words: ws.to_vec(),
                ctx: true,
                lean_words: None,
            });
        }
    }
    out
}

/// What the generated modules prove.
pub struct Emit<'a> {
    pub namespace: &'a str,
    pub imports: &'a [&'a str],
    pub opens: &'a str,
    /// Lean terms of the Tab fields fixed by the box.
    pub d: &'a str,
    pub e: &'a str,
    pub ein: &'a str,
    pub eret: &'a str,
    /// The memory zone: (Lean text defining `Zt`, `Zret`, `Zin`); `None`: no zone (`rowsZ_zero`).
    pub zone: Option<(String, u64, u64)>,
}

/// The generated Lean text of the one-time check of the unchanged code, in pieces: one
/// definition per context segment, the tables, one kernel check per chunk, and the assembly
/// `ok : CtxOk …` (`Rel/WalkReuse.lean`). Nothing in it mentions a candidate.
pub struct Parts {
    pub header: String,
    /// (segment index, definition) for the context segments.
    pub segs: Vec<(usize, String)>,
    pub tab: String,
    /// (segment index, theorems `ok{j}`, `nj{j}`).
    pub oks: Vec<(usize, String)>,
    pub ctx: String,
}

fn words_lean(ws: &[u64]) -> String {
    let xs: Vec<String> = ws.iter().map(|q| format!("{q:#x}#64")).collect();
    format!("[{}]", xs.join(", "))
}

/// Index of the changed-region segment.
pub fn d_seg(img: &Image) -> usize {
    img.segs.iter().position(|s| !s.ctx).unwrap_or(0)
}

pub fn emit_parts(img: &Image, cfg: &Cfg, t: &Tables, e: &Emit) -> Parts {
    let mut header = String::new();
    let _ = writeln!(
        header,
        "-- Generated by `nocompiler-rel walk-gen`. Do not edit."
    );
    let _ = writeln!(header, "set_option maxRecDepth 100000");
    let _ = writeln!(header, "namespace {}", e.namespace);
    let _ = writeln!(header, "{}\n", e.opens);
    let base = img.segs[0].base;
    let nseg = img.segs.len();
    let has_jalr = !t.j.is_empty();
    let mut segs = vec![];
    let mut tab = String::new();
    for (j, s) in img.segs.iter().enumerate() {
        if s.ctx {
            let ws: Vec<String> = s.words.iter().map(|w| format!("{w:#010x}#32")).collect();
            let rows: Vec<String> = (0..s.words.len())
                .map(|x| {
                    let p = s.base.wrapping_add(4 * x as u64);
                    let jt = t.j.get(&p).map(|v| words_lean(v)).unwrap_or("[]".into());
                    format!("⟨{:#x}, {}, {jt}⟩", t.v[&p], konst_lean(&t.k[&p]))
                })
                .collect();
            segs.push((
                j,
                format!(
                    "def seg{j} : Seg :=\n  {{ base := {:#x}#64, n := {},\n    words := #[{}],\n    rows := {} }}\n",
                    s.base,
                    s.words.len(),
                    ws.join(", "),
                    rtree(&rows)
                ),
            ));
        } else {
            let _ = writeln!(
                tab,
                "/-- The changed function as in the original program. -/\ndef seg{j} : Seg := {{ base := {:#x}#64, n := {}, words := {}, ctx := false }}",
                s.base,
                s.words.len(),
                s.lean_words.as_deref().unwrap_or("#[]")
            );
        }
    }
    let names = (0..nseg)
        .map(|j| format!("seg{j}"))
        .collect::<Vec<_>>()
        .join(", ");
    let _ = writeln!(tab, "\ndef segs : List Seg := [{names}]");
    let _ = writeln!(
        tab,
        "/-- The original program. -/\ndef W : Code := image {base:#x}#64 segs\n"
    );
    let ctx_idx: Vec<usize> = (0..nseg).filter(|j| img.segs[*j].ctx).collect();
    let _ = writeln!(tab, "def segTree : STree := {}", stree(&ctx_idx));
    let _ = writeln!(
        tab,
        "theorem hTree : segTree.toList = segs.filter (·.ctx) := rfl\n"
    );
    let tdef = match &e.zone {
        None => "\nabbrev T : Tab := TM.tab".to_string(),
        Some((zt, zr, zi)) => format!(
            "\nabbrev T0 : Tab := TM.tab\n{zt}\n/-- The walker's table: `TM` with the memory zone. -/\nabbrev T : Tab := {{ T0 with Z := Zt, Zret := {zr}, Zin := {zi} }}"
        ),
    };
    let _ = writeln!(
        tab,
        "def TM : TabM :=\n  {{ D := {}, e := {}, V := VofM segTree.find {ALL:#x}, K := Kof segTree.find, Ein := {:#x}, Eret := {:#x},\n    cov := fun q => (segTree.find q).isSome, J := Jof segTree.find }}{}\n\ntheorem ein_eq : T.Ein = {} := by funext r; revert r; decide\ntheorem eret_eq : T.Eret = {} := by funext r; revert r; decide",
        e.d, e.e, cfg.ein, cfg.eret, tdef, e.ein, e.eret
    );
    // one kernel check per chunk
    let oks: Vec<(usize, String)> = ctx_idx
        .iter()
        .map(|j| {
            let mut s = if e.zone.is_some() {
                format!(
                    "theorem ok{j} : chunkOk T seg{j} = true := by\n  rw [chunkOk_withZ]; exact chunkOkM_sound (by decide +kernel : chunkOkM TM seg{j} = true)\ntheorem okz{j} : chunkOkZ T seg{j} = true := by decide +kernel\n"
                )
            } else {
                format!(
                    "theorem ok{j} : chunkOk T seg{j} = true :=\n  chunkOkM_sound (by decide +kernel : chunkOkM TM seg{j} = true)\n"
                )
            };
            if !has_jalr {
                let _ = writeln!(
                    s,
                    "theorem nj{j} : noJalrSeg seg{j} = true := by decide +kernel"
                );
            }
            (*j, s)
        })
        .collect();
    let per = |ctx: &dyn Fn(usize) -> String, other: &str| -> String {
        (0..nseg)
            .map(|j| {
                if img.segs[j].ctx {
                    ctx(j)
                } else {
                    other.to_string()
                }
            })
            .collect::<Vec<_>>()
            .join(", ")
    };
    let absurd = "fun h => absurd h (by decide)";
    let ds = d_seg(img);
    let mut ctx = String::new();
    let zrows = if e.zone.is_some() {
        format!(
            "rowsZ_of_segs (findOk_tree hTree) rfl lay sz\n    (by dsimp only [segs, AllP]; exact ⟨{}, trivial⟩)",
            per(&|j| format!("fun _ => okz{j}"), absurd)
        )
    } else {
        "rowsZ_zero (fun _ => rfl) rfl".to_string()
    };
    let _ = writeln!(
        ctx,
        "theorem lay : laid {base:#x}#64 (2 ^ 64 - 1) segs = true := by decide +kernel\n\
         theorem sz : AllP (fun s => s.words.size = s.n) segs := by\n  dsimp only [segs, AllP]; exact ⟨{}, trivial⟩\n\
         theorem rowsL : RowsOkL W T :=\n  rowsOkL_of_segs (findOk_tree hTree) rfl lay sz\n    (by dsimp only [segs, AllP]; exact ⟨{}, trivial⟩)\n\
         theorem covD : ∀ q, T.cov q = true → ¬ T.D.mem q :=\n  covD_of_points (a := {:#x}#64) (len := {}) (by decide) (by decide +kernel)",
        per(&|j| format!("chunkOk_size ok{j}"), "(by decide)"),
        per(&|j| format!("fun _ => ok{j}"), absurd),
        cfg.d_base,
        cfg.d_len,
    );
    if !has_jalr {
        let _ = writeln!(
            ctx,
            "theorem noJalr : AllP (fun s => s.ctx = true → noJalrSeg s = true) segs := by\n  dsimp only [segs, AllP]; exact ⟨{}, trivial⟩\n\n\
             /-- No indirect jumps in the unchanged code: the walker's `indirect` premise. -/\n\
             theorem indirect (E : Walk.Env) (s0 : State) : ∀ u u' rd rs off, Reach E W s0 u → T.cov u.pc = true →\n    \
             W.instr u.pc = some (.jalr rd rs off) → StepE E W Perm.top u u' → u'.pc ∈ T.J u.pc :=\n  \
             indirect_of_noJalr (rowsOk_of_left (WR := W) rowsL fun _ _ => rfl)\n    \
             (noJalr_of_segs (findOk_tree hTree) rfl lay sz noJalr)",
            per(&|j| format!("fun _ => nj{j}"), absurd),
        );
    }
    let _ = writeln!(
        ctx,
        "\n/-- **The one-time facts about the original program.** -/\ntheorem ok :\n    CtxOk {base:#x}#64 segs {ds} seg{ds} T segTree.find {:#x}#64 where\n  \
         hfind := findOk_tree hTree\n  hcov := rfl\n  lay := lay\n  sz := sz\n  rows := rowsL\n  \
         zrows := {}\n  hk := rfl\n  hc := rfl\n  hD := by decide\n  covD := covD\n  \
         h0 := by decide +kernel\n  k0 := by decide +kernel\n",
        cfg.start, zrows
    );
    let _ = writeln!(ctx, "end {}", e.namespace);
    let _ = writeln!(ctx, "#print axioms {}.ok", e.namespace);
    Parts {
        header,
        segs,
        tab,
        oks,
        ctx,
    }
}

/// One Lean file (the one-time check).
pub fn emit(img: &Image, cfg: &Cfg, t: &Tables, e: &Emit) -> String {
    let p = emit_parts(img, cfg, t, e);
    let mut f = String::new();
    for i in e.imports {
        let _ = writeln!(f, "import {i}");
    }
    f.push_str(&p.header);
    for (_, s) in &p.segs {
        f.push_str(s);
    }
    f.push_str(&p.tab);
    f.push('\n');
    for (_, s) in &p.oks {
        f.push_str(s);
    }
    f.push_str(&p.ctx);
    f
}

/// Modules `{ns}.Seg{g}` (segment definitions), `{ns}.Tab`, `{ns}.Ok{g}` (kernel checks),
/// `{ns}.Ctx` (`ok : CtxOk …`), `group` chunks per module: each is elaborated by its own process
/// and imports the others as `.olean` files. Returns (module name, text) in dependency order.
/// No module mentions a candidate (see `emit_conn`).
pub fn emit_split(
    img: &Image,
    cfg: &Cfg,
    t: &Tables,
    e: &Emit,
    group: usize,
) -> Vec<(String, String)> {
    let p = emit_parts(img, cfg, t, e);
    let ns = e.namespace;
    let close = format!("end {ns}\n");
    let mut out = vec![];
    let mut seg_mods = vec![];
    for (g, ch) in p.segs.chunks(group.max(1)).enumerate() {
        let name = format!("{ns}.Seg{g}");
        let mut f = String::new();
        for i in e.imports {
            let _ = writeln!(f, "import {i}");
        }
        f.push_str(&p.header);
        for (_, s) in ch {
            f.push_str(s);
        }
        f.push_str(&close);
        seg_mods.push(name.clone());
        out.push((name, f));
    }
    let mut f = String::new();
    for i in e.imports {
        let _ = writeln!(f, "import {i}");
    }
    for m in &seg_mods {
        let _ = writeln!(f, "import {m}");
    }
    f.push_str(&p.header);
    f.push_str(&p.tab);
    f.push('\n');
    f.push_str(&close);
    out.push((format!("{ns}.Tab"), f));
    let mut ok_mods = vec![];
    for (g, ch) in p.oks.chunks(group.max(1)).enumerate() {
        let name = format!("{ns}.Ok{g}");
        let mut f = format!("import {ns}.Tab\n");
        f.push_str(&p.header);
        for (_, s) in ch {
            f.push_str(s);
        }
        f.push_str(&close);
        ok_mods.push(name.clone());
        out.push((name, f));
    }
    let mut f = String::new();
    for m in &ok_mods {
        let _ = writeln!(f, "import {m}");
    }
    f.push_str(&p.header);
    f.push_str(&p.ctx);
    out.push((format!("{ns}.Ctx"), f));
    out
}

/// The connection of one candidate (`cand`: a module in the form of `RelTests/WalkToy/Cand*.lean`,
/// i.e. `seg'`, `seg_sz`, `seg_code`, `seg_noEc`, `cand : Cand …` for `sum`) to the one-time
/// `{ns}.Ctx`: whole-program `e2e` / `e2e_total` for `image base (segs.set d seg')`. The only
/// premise about the original program is `callPre`, stated on `W` (no candidate in it).
pub fn emit_conn(
    img: &Image,
    cfg: &Cfg,
    t: &Tables,
    ns: &str,
    cand: &str,
    name: &str,
) -> (String, String) {
    let base = img.segs[0].base;
    // with indirect jumps, their targets are a premise (stated on the original program)
    let (ind_hyp, ind_arg) = if t.j.is_empty() {
        (String::new(), format!("({ns}.indirect Env s0)"))
    } else {
        (
            format!(
                "\n    (indirect : ∀ u u' rd rs off, Reach Env {ns}.W s0 u → {ns}.T.cov u.pc = true →\n      {ns}.W.instr u.pc = some (.jalr rd rs off) → StepE Env {ns}.W Perm.top u u' → u'.pc ∈ {ns}.T.J u.pc)"
            ),
            "indirect".to_string(),
        )
    };
    let ds = d_seg(img);
    let start = cfg.start;
    let modname = format!("{ns}.{name}");
    let text = format!(
        r#"-- Generated by `nocompiler-rel walk-gen`. Do not edit.
import {ns}.Ctx
import {cand}
/-! Candidate `{cand}` in the program `{ns}`: only this file and the candidate's modules are
elaborated per candidate; `{ns}.Ctx` (the unchanged code) is imported as `.olean`. -/
namespace {modname}
open NoCompiler NoCompiler.Rel NoCompiler.Rel.Agree NoCompiler.Rel.Walk

/-- The candidate's whole program: the original with the changed function replaced. -/
def W' : Code := image {base:#x}#64 ({ns}.segs.set {ds} {cand}.seg')

/-- **Whole program, partial**: finished runs of the original and the candidate from the start
    end alike, in every common environment, if every call of the function meets its
    precondition in the original program. -/
theorem e2e (Env : Walk.Env) (TE : NoCompiler.Typed.TokEnv) {{s0 : State}} (hs0 : s0.pc = {start:#x}#64){ind_hyp}
    (callPre : ∀ uE, CallIn Env {ns}.W s0 uE → uE.pc = RelTests.WalkToy.eB →
      RelTests.WalkToy.Typed.G TE uE)
    {{l r : State}} (runL : Core.Run (StepE Env {ns}.W Perm.top) Live s0 l)
    (runR : Core.Run (StepE Env W' Perm.top) Live s0 r) : l.exit = r.exit ∧ l.trace = r.trace :=
  walk_set (s' := {cand}.seg') {ns}.ok rfl rfl {cand}.seg_sz hs0 {ind_arg}
    ({cand}.cand.box {cand}.seg_code rfl rfl rfl {ns}.ein_eq {ns}.eret_eq (by decide) (by decide) rfl TE callPre) runL runR

/-- **Whole program: the original finishes ⇒ the candidate finishes alike.** -/
theorem e2e_total (Env : Walk.Env) (TE : NoCompiler.Typed.TokEnv) {{s0 : State}} (hs0 : s0.pc = {start:#x}#64){ind_hyp}
    (callPre : ∀ uE, CallIn Env {ns}.W s0 uE → uE.pc = RelTests.WalkToy.eB →
      RelTests.WalkToy.Typed.G TE uE)
    {{l : State}} (runL : Core.Run (StepE Env {ns}.W Perm.top) Live s0 l) :
    ∃ r, Core.Run (StepE Env W' Perm.top) Live s0 r ∧ l.exit = r.exit ∧ l.trace = r.trace :=
  walk_total_set (s' := {cand}.seg') {ns}.ok rfl rfl {cand}.seg_sz {cand}.seg_noEc hs0 {ind_arg}
    ({cand}.cand.box {cand}.seg_code rfl rfl rfl {ns}.ein_eq {ns}.eret_eq (by decide) (by decide) rfl TE callPre)
    ({cand}.cand.boxT {cand}.seg_code rfl rfl rfl {ns}.ein_eq rfl TE callPre) runL

end {modname}
#print axioms {modname}.e2e
#print axioms {modname}.e2e_total
"#
    );
    (modname, text)
}

/// A synthetic unchanged region of `n` words around the `RelTests/WalkToy` program: the toy context
/// at 0x11100, `sum` at 0x11120, then `n` filler words from 0x11144 that start the program,
/// call B every `call_every` words (while `jal` reaches it) and end with `li a7, 93; ecall`.
/// Filler reads only registers that always agree (callee-saved, sp, a0, x0); it writes
/// temporaries, so after a call the table shrinks to `Eret` until they are rewritten.
pub fn synth(n: usize, call_every: usize, seed: u64) -> (Vec<SegIn>, Cfg) {
    let mut st = seed
        .wrapping_mul(6364136223846793005)
        .wrapping_add(1442695040888963407);
    let mut rnd = move |m: u64| -> u64 {
        st = st
            .wrapping_mul(6364136223846793005)
            .wrapping_add(1442695040888963407);
        (st >> 33) % m
    };
    let ctx = vec![
        0x00050493, 0x00058913, 0x018000ef, 0x00048513, 0x00090593, 0x00c000ef, 0x05d00893,
        0x00000073,
    ];
    let b_base = 0x11120u64;
    let start = 0x11144u64;
    let safe: [u32; 8] = [0, 2, 8, 9, 10, 18, 19, 20];
    let dst: [u32; 12] = [5, 6, 7, 28, 29, 30, 31, 12, 13, 14, 15, 16];
    let r_ty = |f7: u32, rs2: u32, rs1: u32, f3: u32, rd: u32| -> u32 {
        f7 << 25 | rs2 << 20 | rs1 << 15 | f3 << 12 | rd << 7 | 0x33
    };
    let i_ty = |imm: u32, rs1: u32, f3: u32, rd: u32, op: u32| -> u32 {
        (imm & 0xfff) << 20 | rs1 << 15 | f3 << 12 | rd << 7 | op
    };
    let jal = |rd: u32, off: i64| -> u32 {
        let o = off as u32;
        (o >> 20 & 1) << 31
            | (o >> 1 & 0x3ff) << 21
            | (o >> 11 & 1) << 20
            | (o >> 12 & 0xff) << 12
            | rd << 7
            | 0x6f
    };
    let branch = |f3: u32, rs1: u32, rs2: u32, off: i64| -> u32 {
        let o = off as u32;
        (o >> 12 & 1) << 31
            | (o >> 5 & 0x3f) << 25
            | rs2 << 20
            | rs1 << 15
            | f3 << 12
            | (o >> 1 & 0xf) << 8
            | (o >> 11 & 1) << 7
            | 0x63
    };
    let mut w: Vec<u32> = Vec::with_capacity(n + 2);
    let mut seqs: Vec<usize> = vec![];
    let mut jumps: Vec<(usize, i64)> = vec![];
    let body = n.saturating_sub(2);
    while w.len() < body {
        let pc = start + 4 * w.len() as u64;
        let room = body - w.len();
        let s1 = safe[rnd(8) as usize];
        let s2 = safe[rnd(8) as usize];
        let rd = dst[rnd(12) as usize];
        let back = (pc + 12) as i64 - 4 - b_base as i64;
        if call_every > 0 && w.len() % call_every == call_every - 1 && room >= 3 && back < (1 << 20)
        {
            seqs.push(w.len());
            w.push(i_ty(0, 9, 0, 10, 0x13)); // mv a0, s1
            w.push(i_ty(0, 18, 0, 11, 0x13)); // mv a1, s2
            let here = start + 4 * w.len() as u64;
            w.push(jal(1, b_base as i64 - here as i64));
            continue;
        }
        match rnd(10) {
            0 => w.push(r_ty(0, s2, s1, 0, rd)),                   // add
            1 => w.push(r_ty(0x20, s2, s1, 0, rd)),                // sub
            2 => w.push(r_ty(0, s2, s1, 4, rd)),                   // xor
            3 => w.push(r_ty(1, s2, s1, 0, rd)),                   // mul
            4 => w.push(i_ty(rnd(4096) as u32, s1, 0, rd, 0x13)),  // addi
            5 => w.push(i_ty(rnd(64) as u32, s1, 1, rd, 0x13)),    // slli
            6 => w.push(i_ty(8 * rnd(16) as u32, 2, 3, rd, 0x03)), // ld rd, off(sp)
            7 => {
                // sd s1, off(sp)
                let off = 8 * rnd(16) as u32;
                w.push((off >> 5) << 25 | s1 << 20 | 2 << 15 | 3 << 12 | (off & 0x1f) << 7 | 0x23)
            }
            8 if room > 20 => {
                let k = 2 + rnd(16) as i64;
                jumps.push((w.len(), k));
                w.push(branch(rnd(2) as u32, s1, s2, 4 * k)); // beq/bne forward
            }
            _ if room > 20 => {
                let k = 2 + rnd(16) as i64;
                jumps.push((w.len(), k));
                w.push(jal(0, 4 * k)); // j forward
            }
            _ => w.push(i_ty(0, 0, 0, 0, 0x13)),
        }
    }
    // no jump into the middle of a call sequence (it would skip the argument moves)
    for (j, k) in jumps {
        let t = j as i64 + k;
        if let Some(s) = seqs.iter().find(|s| t > **s as i64 && t <= **s as i64 + 2) {
            let k2 = *s as i64 - j as i64;
            w[j] = if w[j] & 0x7f == 0x63 {
                branch(w[j] >> 12 & 7, w[j] >> 15 & 31, w[j] >> 20 & 31, 4 * k2)
            } else {
                jal(0, 4 * k2)
            };
        }
    }
    w.push(i_ty(93, 0, 0, 17, 0x13)); // li a7, 93
    w.push(0x00000073); // ecall
    let segs = vec![
        SegIn {
            base: 0x11100,
            words: ctx,
            ctx: true,
            lean_words: None,
        },
        SegIn {
            base: b_base,
            words: vec![0; 9],
            ctx: false,
            lean_words: Some("RelTests.WalkToy.sumW".into()),
        },
        SegIn {
            base: start,
            words: w,
            ctx: true,
            lean_words: None,
        },
    ];
    let saved: u32 = [0u8, 2, 3, 4, 8, 9, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27]
        .iter()
        .fold(0, |m, r| m | bit(*r));
    let cfg = Cfg {
        d_base: b_base,
        d_len: 36,
        entry: b_base,
        ein: saved | bit(1) | bit(10) | bit(11),
        eret: saved | bit(10),
        start,
        jt: BTreeMap::new(),
    };
    (segs, cfg)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn synth_tables_pass_recheck() {
        let (segs, cfg) = synth(2000, 97, 1);
        let img = Image::new(rechunk(segs, 256));
        let t = infer(&img, &cfg).expect("tables");
        // after a call only Eret agrees at the return site
        assert!(t.v.values().any(|m| *m == cfg.eret));
        recheck(&img, &cfg, &t).unwrap();
    }

    #[test]
    fn dead_register_read_is_rejected() {
        let (mut segs, cfg) = synth(200, 50, 2);
        // right after the first call (return site), read a1: not known equal
        let ret = segs[2]
            .words
            .iter()
            .position(|w| *w & 0xfff == 0x0ef)
            .unwrap();
        segs[2].words[ret + 1] = 0x00058293; // mv t0, a1
        let img = Image::new(segs);
        assert!(infer(&img, &cfg).is_err());
    }

    #[test]
    fn indirect_jump_needs_targets() {
        let (mut segs, mut cfg) = synth(200, 0, 3);
        // `jr s1` (jalr x0, 0(s1)) in the filler; s1 always agrees
        let at = 40;
        segs[2].words[at] = 0x00048067;
        let p = segs[2].base + 4 * at as u64;
        let img = Image::new(segs);
        assert!(infer(&img, &cfg).is_err());
        cfg.jt.insert(p, vec![p + 4, p + 8]);
        let t = infer(&img, &cfg).expect("tables");
        assert_eq!(t.j.get(&p), Some(&vec![p + 4, p + 8]));
        // a target inside the changed function (not a call): rejected
        cfg.jt.insert(p, vec![cfg.entry]);
        assert!(infer(&img, &cfg).is_err());
    }
}
