import NoCompiler.Rel.WalkChunks

/-
One check of the unchanged code, many candidates.

`CtxOk` collects everything the walker needs about the original program `image b segs` (the
changed function `B` is segment `k`): the rows of `C` (`RowsOkL`, per-segment kernel checks), the
layout, `covD`, the start. It mentions no candidate. A candidate `B′` is a
segment `s'` with `B`'s base and size; its image is `image b (segs.set k s')`.

`walk_set` / `walk_total_set` give the whole-program results for that image from `CtxOk` and the
candidate's own facts only (`box`/`boxT`: `B` vs `B′`; no ECALL in `B′`). The targets of the original program's indirect jumps (`indirect`, stated on the original image only) are a premise: from `indirect_of_noJalr` when it has none, from the type checker (`Rel.indirect_of_obs`) otherwise. What is evaluated per
candidate is `s'`'s size and words (ECALL-free); `segs[k]? = some sB` is a field of `CtxOk`.
-/
namespace NoCompiler.Rel.Walk
open NoCompiler NoCompiler.Rel NoCompiler.Rel.Agree

/-- The one-time facts about the original program. -/
structure CtxOk (b : Word) (segs : List Seg) (k : Nat) (sB : Seg) (T : Tab)
    (find : Word → Option (Seg × Nat)) (start : Word) : Prop where
  hfind : FindOk segs find
  hcov : T.cov = fun q => (find q).isSome
  lay : laid b (2 ^ 64 - 1) segs = true
  sz : AllP (fun s => s.words.size = s.n) segs
  rows : RowsOkL (image b segs) T
  zrows : RowsZ (image b segs) T
  hk : segs[k]? = some sB
  hc : sB.ctx = false
  hD : T.D = [(sB.base, 4 * sB.n)]
  covD : ∀ q, T.cov q = true → ¬ T.D.mem q
  h0 : T.cov start = true
  k0 : T.K start = []

section
variable {b : Word} {segs : List Seg} {k : Nat} {sB : Seg} {T : Tab}
  {find : Word → Option (Seg × Nat)} {start : Word}

theorem CtxOk.aL (C : CtxOk b segs k sB T find start) :
    ∀ pc, T.D.mem pc → (image b segs).instr pc = sB.code.instr pc := by
  rw [C.hD]; exact instr_of_seg C.lay C.sz C.hk

theorem CtxOk.aR (C : CtxOk b segs k sB T find start) {s' : Seg} (hb : s'.base = sB.base)
    (hn : s'.n = sB.n) (hsz : s'.words.size = s'.n) :
    ∀ pc, T.D.mem pc → (image b (segs.set k s')).instr pc = s'.code.instr pc := by
  rw [C.hD, ← hb, ← hn]; exact instr_of_set C.lay C.sz C.hk hb hn hsz

theorem CtxOk.rowsR (C : CtxOk b segs k sB T find start) {s' : Seg} (hb : s'.base = sB.base)
    (hn : s'.n = sB.n) (hsz : s'.words.size = s'.n) :
    RowsOk (image b segs) (image b (segs.set k s')) T :=
  rowsOk_of_left C.rows fun p cv =>
    fetch_set C.hfind C.lay C.sz C.hk C.hc hb hn hsz p (by rw [C.hcov] at cv; exact cv)

/-- **Partial equivalence for a candidate**, from the one-time `CtxOk` and the box of `B` vs `B′`. -/
theorem walk_set (C : CtxOk b segs k sB T find start) {s' : Seg} (hb : s'.base = sB.base)
    (hn : s'.n = sB.n) (hsz : s'.words.size = s'.n) {E : Env} {s0 : State} (hs0 : s0.pc = start)
    (indirect : ∀ u u' rd rs off, Reach E (image b segs) s0 u → T.cov u.pc = true →
      (image b segs).instr u.pc = some (.jalr rd rs off) → StepE E (image b segs) Perm.top u u' →
      u'.pc ∈ T.J u.pc)
    (box : ∀ uE t m mR, CallIn E (image b segs) s0 uE → uE.pc = T.e → uE.exit = none →
      AgreeZ T.Ein ⟨uE.reg 2 - BitVec.ofNat 64 T.Zin, T.Zin⟩ uE t → ¬ T.D.mem (uE.reg Reg.ra) → aligned (uE.reg Reg.ra) 4 →
      Rel.Run sB.code T.D uE m → Rel.Run s'.code T.D t mR →
      m.exit = mR.exit ∧ m.trace = mR.trace ∧
        (m.exit = none → AgreeZ T.Eret ⟨uE.reg 2 - BitVec.ofNat 64 T.Zret, T.Zret⟩ m mR ∧ m.pc = uE.reg Reg.ra ∧ Preserved uE m))
    {l r : State} (runL : Core.Run (StepE E (image b segs) Perm.top) Live s0 l)
    (runR : Core.Run (StepE E (image b (segs.set k s')) Perm.top) Live s0 r) :
    l.exit = r.exit ∧ l.trace = r.trace :=
  walk (C.rowsR hb hn hsz) C.zrows C.covD C.aL (C.aR hb hn hsz) indirect box
    (by rw [hs0]; exact C.h0) (by rw [hs0, C.k0]; intro x hx; cases hx) runL runR

/-- **Left finishes ⇒ the candidate finishes alike**, from `CtxOk` and the candidate's facts. -/
theorem walk_total_set (C : CtxOk b segs k sB T find start) {s' : Seg} (hb : s'.base = sB.base)
    (hn : s'.n = sB.n) (hsz : s'.words.size = s'.n)
    (noEc : s'.words.toList.all (fun w => decode w != some .ecall) = true)
    {E : Env} {s0 : State} (hs0 : s0.pc = start)
    (indirect : ∀ u u' rd rs off, Reach E (image b segs) s0 u → T.cov u.pc = true →
      (image b segs).instr u.pc = some (.jalr rd rs off) → StepE E (image b segs) Perm.top u u' →
      u'.pc ∈ T.J u.pc)
    (box : ∀ uE t m mR, CallIn E (image b segs) s0 uE → uE.pc = T.e → uE.exit = none →
      AgreeZ T.Ein ⟨uE.reg 2 - BitVec.ofNat 64 T.Zin, T.Zin⟩ uE t → ¬ T.D.mem (uE.reg Reg.ra) → aligned (uE.reg Reg.ra) 4 →
      Rel.Run sB.code T.D uE m → Rel.Run s'.code T.D t mR →
      m.exit = mR.exit ∧ m.trace = mR.trace ∧
        (m.exit = none → AgreeZ T.Eret ⟨uE.reg 2 - BitVec.ofNat 64 T.Zret, T.Zret⟩ m mR ∧ m.pc = uE.reg Reg.ra ∧ Preserved uE m))
    (boxT : ∀ uE t m, CallIn E (image b segs) s0 uE → uE.pc = T.e → uE.exit = none →
      AgreeZ T.Ein ⟨uE.reg 2 - BitVec.ofNat 64 T.Zin, T.Zin⟩ uE t → ¬ T.D.mem (uE.reg Reg.ra) → aligned (uE.reg Reg.ra) 4 →
      Rel.Run sB.code T.D uE m → ∃ mR, Rel.Run s'.code T.D t mR)
    {l : State} (runL : Core.Run (StepE E (image b segs) Perm.top) Live s0 l) :
    ∃ r, Core.Run (StepE E (image b (segs.set k s')) Perm.top) Live s0 r ∧
      l.exit = r.exit ∧ l.trace = r.trace := by
  have noEcR : ∀ pc, T.D.mem pc → (image b (segs.set k s')).instr pc ≠ some .ecall := by
    rw [C.hD, ← hb, ← hn]; exact noEcall_of_set C.lay C.sz C.hk hb hn hsz noEc
  exact walk_total (C.rowsR hb hn hsz) C.zrows C.covD C.aL (C.aR hb hn hsz) noEcR indirect box
    boxT (by rw [hs0]; exact C.h0) (by rw [hs0, C.k0]; intro x hx; cases hx) runL

end

end NoCompiler.Rel.Walk
