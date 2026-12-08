import NoCompiler.Rel.Reorder.Cert

/-!
# A prelude before a nest's first head visit

The first head visit of a nest may need code before it to set up what the head invariant says,
with loops of its own: on the candidate side of person's ConvPerChannel, the first row pair's
packed weights (the head's buffer invariant). A prelude is a `Spec` explored once (with the same
sum and map jumps) from a prelude cut to the nest's head: its `exit` is the head, its exit cut the
head cut with the facts `rank = 0` and `0 < N` (`Spec.headC0`), its exit buffers the head's.
`prelude_head`: from the prelude cut, the run reaches the head with the head invariant at rank 0,
memory unchanged outside the prelude's zone, and the run's rest.
-/

namespace NoCompiler.Rel.Reorder
open NoCompiler NoCompiler.Rel NoCompiler.Rel.Gen

/-- The cut with facts added (over the start's registers). -/
def Spec.withFacts (S : Spec) (fs : List Tm) : Cut := { S.C with facts := S.C.facts ++ fs }

/-- The head cut with the facts `rank = 0` and `0 < N` (over the head's registers). -/
def Spec.headC0 (S : Spec) : Cut :=
  S.withFacts [eqT (S.rank.toTm S.start .var) (.lit 0), .br .bltu (.lit 0) (S.N.toTm S.start .var)]

/-- A prelude's start cut: `rank = 0` and `N = 1`. -/
def Spec.preC (S : Spec) : Cut :=
  S.withFacts [eqT (S.rank.toTm S.start .var) (.lit 0), eqT (S.N.toTm S.start .var) (.lit 1)]

section
variable {Img DomT : Type} {M : Mach Img DomT} {I : Isa Img DomT} {dec : Path → Tm → Option Bool}

/-- The cut with added facts: the cut, and the facts on the start's registers. -/
theorem Spec.of_withFacts {S : Spec} {fs : List Tm} (hwf : (S.withFacts fs).wf = true)
    (hpc : S.C.pcLo = some S.h) {ρ : Env} {u : M.S}
    (hch : CutHolds (M := M) I.ra (S.withFacts fs) ρ (ρ.w I.ra) u u) :
    CutHolds (M := M) I.ra S.C ρ (ρ.w I.ra) u u ∧
      (∀ f ∈ fs, f.B (startEnv (M := M) ρ u u) = true) ∧
      ∀ a : AExp, a.regsOk true = true →
        (a.toTm S.start .var).W (startEnv (M := M) ρ u u) = a.eval (M.reg u) (M.mem u) ρ.w := by
  have hcS : CutHolds (M := M) I.ra S.C ρ (ρ.w I.ra) u u :=
    ⟨hch.1, hch.2.1, hch.2.2.1, hch.2.2.2.1, hch.2.2.2.2.1, hch.2.2.2.2.2.1, hch.2.2.2.2.2.2.1,
      hch.2.2.2.2.2.2.2.1, hch.2.2.2.2.2.2.2.2.1, hch.2.2.2.2.2.2.2.2.2.1,
      fun f hf => hch.2.2.2.2.2.2.2.2.2.2 f (List.mem_append_left _ hf)⟩
  have hwfS : S.C.wf = true := by
    simp only [Spec.withFacts, Cut.wf, List.all_append, Bool.and_eq_true] at hwf ⊢
    exact ⟨⟨⟨⟨⟨⟨⟨hwf.1.1.1.1.1.1.1, hwf.1.1.1.1.1.1.2⟩, hwf.1.1.1.1.1.2⟩, hwf.1.1.1.1.2.1⟩,
      hwf.1.1.1.2⟩, hwf.1.1.2⟩, hwf.1.2⟩, hwf.2⟩
  have hrep : Rep M I.ra (startEnv (M := M) ρ u u) S.start u := by
    have := (cutSide_rep (M := M) hwfS hcS rfl).1
    rw [hpc] at this; exact this
  refine ⟨hcS, fun f hf => ?_, fun a ha => by rw [regs_of_rep hrep .var a ha]; rfl⟩
  have hn : noHv f = true := by
    simp only [Cut.wf, Bool.and_eq_true, List.all_eq_true] at hwf
    exact hwf.1.1.1.1.2 f (List.mem_append_right _ hf)
  have := hch.2.2.2.2.2.2.2.2.2.2 f (List.mem_append_right _ hf)
  show (f.eval (startEnv (M := M) ρ u u)).B = true
  rw [show startEnv (M := M) ρ u u =
    { ρ with h := fun side r => if side then Gen.regN (M := M) u r else Gen.regN (M := M) u r }
    from rfl, noHv_eval _ f hn]
  exact this

/-- The head cut at rank 0: the head invariant at rank 0. -/
theorem Spec.inv_of_headC0 {S : Spec} (hwf : S.headC0.wf = true) (hpc : S.C.pcLo = some S.h)
    (hrk : S.rank.regsOk true = true) (hNk : S.N.regsOk true = true) {w0 : Nat → Word}
    {ρ : Env} {u : M.S} (hch : CutHolds (M := M) I.ra S.headC0 ρ (ρ.w I.ra) u u)
    (hret : M.retOk (ρ.w I.ra)) (huf : ρ.u = M.uf) (hw : ∀ i, i < 32 → ρ.w i = w0 i)
    (hb : ∀ B ∈ S.bufs, B.Holds S.C.mem ρ) : ∃ N, 0 < N ∧ S.Inv M I w0 N 0 u := by
  obtain ⟨hcS, fact, ev⟩ := Spec.of_withFacts hwf hpc hch
  have f1 := fact _ (List.mem_cons_self ..)
  have f2 := fact _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  rw [eqT_B, beq_iff_eq, ev _ hrk] at f1
  have f2' : BitVec.ult 0 (S.N.eval (M.reg u) (M.mem u) ρ.w) = true := by
    have := f2
    show BitVec.ult 0 _ = true
    rw [← ev _ hNk]; exact this
  refine ⟨(S.N.eval (M.reg u) (M.mem u) ρ.w).toNat, by simpa [BitVec.ult] using f2', ρ, hcS, hret,
    huf, hw, ?_, rfl, hb⟩
  show (S.rank.eval (M.reg u) (M.mem u) ρ.w).toNat = 0
  rw [show S.rank.eval (M.reg u) (M.mem u) ρ.w = 0 from f1]; rfl

/-- A prelude's start cut: its invariant at rank 0 of 1. -/
theorem Spec.inv_of_preC {S : Spec} (hwf : S.preC.wf = true) (hpc : S.C.pcLo = some S.h)
    (hrk : S.rank.regsOk true = true) (hNk : S.N.regsOk true = true) {w0 : Nat → Word}
    {ρ : Env} {u : M.S} (hch : CutHolds (M := M) I.ra S.preC ρ (ρ.w I.ra) u u)
    (hret : M.retOk (ρ.w I.ra)) (huf : ρ.u = M.uf) (hw : ∀ i, i < 32 → ρ.w i = w0 i)
    (hb : ∀ B ∈ S.bufs, B.Holds S.C.mem ρ) : S.Inv M I w0 1 0 u := by
  obtain ⟨hcS, fact, ev⟩ := Spec.of_withFacts hwf hpc hch
  have f1 := fact _ (List.mem_cons_self ..)
  have f2 := fact _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  rw [eqT_B, beq_iff_eq, ev _ hrk] at f1
  rw [eqT_B, beq_iff_eq, ev _ hNk] at f2
  refine ⟨ρ, hcS, hret, huf, hw, ?_, ?_, hb⟩
  · show (S.rank.eval (M.reg u) (M.mem u) ρ.w).toNat = 0
    rw [show S.rank.eval (M.reg u) (M.mem u) ρ.w = 0 from f1]; rfl
  · show (S.N.eval (M.reg u) (M.mem u) ρ.w).toNat = 1
    rw [show S.N.eval (M.reg u) (M.mem u) ρ.w = 1 from f2]; rfl

/-- **The prelude, sound**: from the prelude cut, the run reaches the nest's head with the head
    invariant at rank 0 (and some `N > 0`), writing only the prelude's zone. -/
theorem prelude_head (hI : Sym M I) (hdec : DecSound dec) {P S : Spec} {c : Img} {D : DomT}
    (hck : P.check I dec c D = true) (hC : P.exitC = some S.headC0) (hB : P.exitBufs = S.bufs)
    (hcells : P.cells = []) (hwf : S.headC0.wf = true) (hpc : S.C.pcLo = some S.h)
    (hrk : S.rank.regsOk true = true) (hNk : S.N.regsOk true = true)
    (w0 : Nat → Word) {u sf : M.S} {n : Nat} (hinv : P.Inv M I w0 1 0 u)
    (hrun : Core.Run.N (M.step c) (M.inD D) n u sf) :
    ∃ u' m NS, m < n ∧ Core.Run.N (M.step c) (M.inD D) m u' sf ∧
      Core.Steps (M.step c) (M.inD D) u u' ∧ (∀ x, ¬ P.Z I w0 x → M.mem u' x = M.mem u x) ∧
      0 < NS ∧ S.Inv M I w0 NS 0 u' := by
  obtain ⟨u', m, hm, hrun', hst, hwr, -, -, hex⟩ :=
    spec_seg hI hdec hck w0 1 0 u n sf hinv (by decide) hrun
  obtain ⟨-, -, hX⟩ := hex rfl
  obtain ⟨ρ, hch, huf, hw, hbufs⟩ := hX _ hC
  have hret : M.retOk (ρ.w I.ra) := by
    obtain ⟨ρp, -, hr, -, hwp, -⟩ := hinv
    rw [hw _ hI.ra_lt, ← hwp _ hI.ra_lt]; exact hr
  obtain ⟨NS, hNS, hi⟩ := Spec.inv_of_headC0 hwf hpc hrk hNk hch hret huf hw
    (fun B hBm => hbufs B (hB ▸ hBm))
  exact ⟨u', m, NS, hm, hrun', hst, fun x hz => hwr x (by simp [Spec.addrs, hcells]) hz, hNS, hi⟩

/-! ### Preludes on both sides, then the nest pair -/

/-- A side's optional prelude, fit for the nest `S` and within the zone `(z, zh)`. -/
def Spec.PreOk (I : Isa Img DomT) (dec : Path → Tm → Option Bool) (S : Spec) (z zh : Nat) (c : Img)
    (D : DomT) : Option Spec → Prop
  | none => True
  | some P => P.check I dec c D = true ∧ P.exitC = some S.headC0 ∧ P.exitBufs = S.bufs ∧
      P.cells = [] ∧ S.headC0.wf = true ∧ S.C.pcLo = some S.h ∧ S.rank.regsOk true = true ∧
      S.N.regsOk true = true ∧ P.zone ≤ z ∧ P.zoneHi ≤ zh ∧ z + zh < 2 ^ 64

/-- Where a side starts: at the prelude cut, or (none) at the nest's first head visit. -/
def Spec.Start (M : Mach Img DomT) (I : Isa Img DomT) (S : Spec) (w0 : Nat → Word) (u : M.S) :
    Option Spec → Prop
  | none => ∃ N, 0 < N ∧ S.Inv M I w0 N 0 u
  | some P => P.Inv M I w0 1 0 u

theorem zoneR_mono {sp x : Word} {z zh z' zh' : Nat} (h1 : z' ≤ z) (h2 : zh' ≤ zh)
    (h3 : z + zh < 2 ^ 64) (hx : (zoneR sp z' zh').mem x) : (zoneR sp z zh).mem x := by
  unfold zoneR Shared.Region.mem at *
  simp only at *
  have e : x - (sp - BitVec.ofNat 64 z) = (x - (sp - BitVec.ofNat 64 z')) + BitVec.ofNat 64 (z - z') := by
    have : BitVec.ofNat 64 z = BitVec.ofNat 64 z' + BitVec.ofNat 64 (z - z') := by
      rw [← BitVec.ofNat_add]; congr 1; omega
    rw [this]; bv_omega
  rw [e, BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (a := z - z') (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

/-- From a side's start, the run reaches the nest's first head visit, writing only inside the
    zone. -/
theorem Spec.start_head (hI : Sym M I) (hdec : DecSound dec) {S : Spec} {pre : Option Spec}
    {z zh : Nat} {c : Img} {D : DomT} (hp : S.PreOk I dec z zh c D pre) (w0 : Nat → Word)
    {u sf : M.S} {n : Nat} (hs : S.Start M I w0 u pre)
    (hrun : Core.Run.N (M.step c) (M.inD D) n u sf) :
    ∃ u' m N, m ≤ n ∧ Core.Run.N (M.step c) (M.inD D) m u' sf ∧
      Core.Steps (M.step c) (M.inD D) u u' ∧
      (∀ x, ¬ (zoneR (w0 I.sp) z zh).mem x → M.mem u' x = M.mem u x) ∧
      0 < N ∧ S.Inv M I w0 N 0 u' := by
  cases pre with
  | none =>
    obtain ⟨N, hN, hi⟩ := hs
    exact ⟨u, n, N, Nat.le_refl _, hrun, .refl _, fun _ _ => rfl, hN, hi⟩
  | some P =>
    obtain ⟨hck, hC, hB, hcl, hwf, hpc, hrk, hNk, hz, hzh, hzz⟩ := hp
    obtain ⟨u', m, NS, hm, hrun', hst, hwr, hN, hi⟩ :=
      prelude_head hI hdec hck hC hB hcl hwf hpc hrk hNk w0 hs hrun
    exact ⟨u', m, NS, Nat.le_of_lt hm, hrun', hst,
      fun x hx => hwr x fun hz' => hx (zoneR_mono hz hzh hzz hz'), hN, hi⟩

/-- **The certificate with preludes, sound**: two sides started at their prelude cuts (or first
    head visits) on memories equal outside the zone reach the nests' exits with memories equal
    outside the zone. -/
theorem ReorderCert.soundPre (hI : Sym M I) (hdec : DecSound dec) {R : ReorderCert}
    {cL cR : Img} {DL DR : DomT} (hck : R.check I dec cL DL cR DR = true) (hlk : R.LinksOk I)
    {pL pR : Option Spec}
    (hpL : R.left.PreOk I dec R.left.zone R.left.zoneHi cL DL pL)
    (hpR : R.right.PreOk I dec R.left.zone R.left.zoneHi cR DR pR)
    (w0 : Nat → Word) {u0 v0 sfL sfR : M.S} {nL nR : Nat}
    (hsL : R.left.Start M I w0 u0 pL) (hsR : R.right.Start M I w0 v0 pR)
    (runL : Core.Run.N (M.step cL) (M.inD DL) nL u0 sfL)
    (runR : Core.Run.N (M.step cR) (M.inD DR) nR v0 sfR)
    (h0 : ∀ x, ¬ R.left.Z I w0 x → M.mem u0 x = M.mem v0 x) :
    ∃ uE vE, R.left.Exit M I w0 uE ∧ R.right.Exit M I w0 vE ∧
      Core.Steps (M.step cL) (M.inD DL) u0 uE ∧ Core.Steps (M.step cR) (M.inD DR) v0 vE ∧
      (∀ x, ¬ R.left.Z I w0 x → M.mem uE x = M.mem vE x) ∧
      (∃ m, m ≤ nL ∧ Core.Run.N (M.step cL) (M.inD DL) m uE sfL) ∧
      (∃ m, m ≤ nR ∧ Core.Run.N (M.step cR) (M.inD DR) m vE sfR) := by
  obtain ⟨u1, mL, NL, hmL, runL', stL, wrL, hNL, hiL⟩ := Spec.start_head hI hdec hpL w0 hsL runL
  obtain ⟨v1, mR, NR, hmR, runR', stR, wrR, hNR, hiR⟩ := Spec.start_head hI hdec hpR w0 hsR runR
  obtain ⟨uE, vE, hEL, hER, sL, sR, hmem, ⟨kL, hkL, rL⟩, ⟨kR, hkR, rR⟩⟩ :=
    ReorderCert.sound hI hdec hck hlk w0 hNL hNR hiL hiR runL' runR'
      (fun x hx => by rw [wrL x hx, wrR x hx]; exact h0 x hx)
  exact ⟨uE, vE, hEL, hER, stL.trans sL, stR.trans sR, hmem, ⟨kL, by omega, rL⟩,
    ⟨kR, by omega, rR⟩⟩

end

end NoCompiler.Rel.Reorder
