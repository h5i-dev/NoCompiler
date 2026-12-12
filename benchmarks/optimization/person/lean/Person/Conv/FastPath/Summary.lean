import Person.Conv.Compose
import NoCompiler.Rel.Reorder.Prelude
import NoCompiler.ISA.RV64.Rel.LoweredU
open NoCompiler.ISA.RV64
open NoCompiler.ISA.RV64.Rel

/-!
# The loop nest by per-side summaries, over `NoCompiler.ISA.RV64.Rel.Lowered.machU uq`

The machine reads requant's value as the function `uq` (`uf`), as call contracts need; `NoCompiler.ISA.RV64.Rel.Lowered.mach`
is definitionally `NoCompiler.ISA.RV64.Rel.Lowered.machU NoCompiler.ISA.RV64.Rel.Lowered.mach.uf`.

Each side's nest is summarized on its own (`SideSum`: from the head at rank 0 every finished run
passes the exit, leaves memory alone outside the output and its write zone, and writes output byte
`i` as `F w0 i`); a comparison of the two closed forms (`FL = FR` under the head invariant) then
gives `NestSem`: what `same_of_reorder` took from `ReorderCert.sound`. `same_of_nestSem` is
`same_of_reorder` with `NestSem` in place of the certificate check.
-/

namespace Person.Conv.FastPath.Summary
open NoCompiler NoCompiler.Machine NoCompiler.Rel NoCompiler.Rel.Replacement NoCompiler.Deployment.RV64
open NoCompiler.ISA.RV64.Rel.Replacement.Context (stepOf)
open NoCompiler.Rel.Reorder
open Person.Conv.Compose

variable (uq : Nat → Word → Word → Word → Word)

section
variable (R : ReorderCert)

/-- Output byte `x` of the nest (the certificate's output range). -/
def InOut (w0 : Nat → Word) (x : Word) : Prop :=
  (x - R.out.W (env0 w0)).toNat < (R.len.W (env0 w0)).toNat

/-- **A side's summary**: from the head at rank 0, a finished run passes the exit (`uE`, before the
    end), memory outside the output and the side's write zone unchanged, output byte `i` is
    `F w0 m i` over the entry memory `m`. -/
def SideSum (S : Spec) (c : Code) (D : Dom) (F : (Nat → Word) → (Word → NoCompiler.Byte) → Nat → NoCompiler.Byte) : Prop :=
  ∀ w0 N u0 sf, 0 < N → S.Inv (M := (NoCompiler.ISA.RV64.Rel.Lowered.machU uq)) NoCompiler.ISA.RV64.Rel.Lowered.isa w0 N 0 u0 →
    Core.Run (stepOf c) (inDom D) u0 sf →
    ∃ uE, Core.Steps (stepOf c) (inDom D) u0 uE ∧ Core.Run (stepOf c) (inDom D) uE sf ∧
      S.Exit (M := (NoCompiler.ISA.RV64.Rel.Lowered.machU uq)) NoCompiler.ISA.RV64.Rel.Lowered.isa w0 uE ∧
      (∀ x, ¬ InOut R w0 x → ¬ S.WZ NoCompiler.ISA.RV64.Rel.Lowered.isa w0 x → uE.mem x = u0.mem x) ∧
      ∀ i, i < (R.len.W (env0 w0)).toNat →
        uE.mem (R.out.W (env0 w0) + BitVec.ofNat 64 i) = F w0 u0.mem i

/-- **The nest's meaning** (what `ReorderCert.sound` gives): from both heads at rank 0 over one
    valuation, memories equal outside the zone, both runs pass their exits, memories equal outside
    the zone there. -/
def NestSem (cL cR : Code) (D : Dom) : Prop :=
  ∀ w0 NL NR u0 v0 sfL sfR, 0 < NL → 0 < NR → R.left.Inv (M := (NoCompiler.ISA.RV64.Rel.Lowered.machU uq)) NoCompiler.ISA.RV64.Rel.Lowered.isa w0 NL 0 u0 →
    R.right.Inv (M := (NoCompiler.ISA.RV64.Rel.Lowered.machU uq)) NoCompiler.ISA.RV64.Rel.Lowered.isa w0 NR 0 v0 →
    (∀ x, ¬ R.left.Z NoCompiler.ISA.RV64.Rel.Lowered.isa w0 x → u0.mem x = v0.mem x) →
    Core.Run (stepOf cL) (inDom D) u0 sfL → Core.Run (stepOf cR) (inDom D) v0 sfR →
    ∃ uE vE, Core.Steps (stepOf cL) (inDom D) u0 uE ∧ Core.Steps (stepOf cR) (inDom D) v0 vE ∧
      Core.Run (stepOf cL) (inDom D) uE sfL ∧ Core.Run (stepOf cR) (inDom D) vE sfR ∧
      R.left.Exit (M := (NoCompiler.ISA.RV64.Rel.Lowered.machU uq)) NoCompiler.ISA.RV64.Rel.Lowered.isa w0 uE ∧
      R.right.Exit (M := (NoCompiler.ISA.RV64.Rel.Lowered.machU uq)) NoCompiler.ISA.RV64.Rel.Lowered.isa w0 vE ∧
      (∀ x, ¬ R.left.Z NoCompiler.ISA.RV64.Rel.Lowered.isa w0 x → uE.mem x = vE.mem x) ∧
      (∀ x, ¬ InOut R w0 x → ¬ R.left.WZ NoCompiler.ISA.RV64.Rel.Lowered.isa w0 x → uE.mem x = u0.mem x) ∧
      (∀ x, ¬ InOut R w0 x → ¬ R.right.WZ NoCompiler.ISA.RV64.Rel.Lowered.isa w0 x → vE.mem x = v0.mem x)

/-- **The two summaries and the comparison give the nest's meaning.** The write zones lie in the
    zone (`hwL`, `hwR`); the closed forms agree under the head invariant (`cmp`). -/
theorem nest_of_sums {cL cR : Code} {D : Dom} {FL FR : (Nat → Word) → (Word → NoCompiler.Byte) → Nat → NoCompiler.Byte}
    (sumL : SideSum uq R R.left cL D FL) (sumR : SideSum uq R R.right cR D FR)
    (cmp : ∀ w0 N u0 (v0 : State), R.left.Inv (M := (NoCompiler.ISA.RV64.Rel.Lowered.machU uq)) NoCompiler.ISA.RV64.Rel.Lowered.isa w0 N 0 u0 →
      (∀ x, ¬ R.left.Z NoCompiler.ISA.RV64.Rel.Lowered.isa w0 x → u0.mem x = v0.mem x) →
      ∀ i, i < (R.len.W (env0 w0)).toNat → FL w0 u0.mem i = FR w0 v0.mem i)
    (hwL : ∀ w0 x, R.left.WZ NoCompiler.ISA.RV64.Rel.Lowered.isa w0 x → R.left.Z NoCompiler.ISA.RV64.Rel.Lowered.isa w0 x)
    (hwR : ∀ w0 x, R.right.WZ NoCompiler.ISA.RV64.Rel.Lowered.isa w0 x → R.left.Z NoCompiler.ISA.RV64.Rel.Lowered.isa w0 x) :
    NestSem uq R cL cR D := by
  intro w0 NL NR u0 v0 sfL sfR pL pR hiL hiR h0 rL rR
  obtain ⟨uE, suE, ruE, heL, frL, outL⟩ := sumL w0 NL u0 sfL pL hiL rL
  obtain ⟨vE, svE, rvE, heR, frR, outR⟩ := sumR w0 NR v0 sfR pR hiR rR
  refine ⟨uE, vE, suE, svE, ruE, rvE, heL, heR, fun x hx => ?_, frL, frR⟩
  by_cases ho : InOut R w0 x
  · have hx' : x = R.out.W (env0 w0) + BitVec.ofNat 64 (x - R.out.W (env0 w0)).toNat := by
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]; bv_omega
    rw [hx', outL _ ho, outR _ ho, cmp w0 NL u0 v0 hiL h0 _ ho]
  · rw [frL x ho (fun h => hx (hwL w0 x h)), frR x ho (fun h => hx (hwR w0 x h)), h0 x hx]

end

/-! ## The heads from the preludes

Each side reaches its block start by its entry segment (`hs`: from the region's entry, writing only
in the zone), then its head from there (`Spec.start_head`, through its prelude if any). The block
valuation `w0` comes with the runs (the block's fresh variables are the values the entry segments
leave), one for both sides, related to the entry state by `W`. -/

theorem heads_of_preludes {cL cR : Code} {D : Dom} {R : ReorderCert} {dec : Path → Tm → Option Bool}
    {preL preR : Option Spec} (Q : State → Prop) (W : State → (Nat → Word) → Prop)
    (KL KR : State → State → Prop) (hdec : DecSound dec)
    (hpL : R.left.PreOk NoCompiler.ISA.RV64.Rel.Lowered.isa dec R.left.zone R.left.zoneHi cL D preL)
    (hpR : R.right.PreOk NoCompiler.ISA.RV64.Rel.Lowered.isa dec R.left.zone R.left.zoneHi cR D preR)
    (hpccL : ∀ P, preL = some P → Gen.CallsOk (NoCompiler.ISA.RV64.Rel.Lowered.machU uq) NoCompiler.ISA.RV64.Rel.Lowered.isa.ra (P.cfg NoCompiler.ISA.RV64.Rel.Lowered.isa cL D))
    (hpccR : ∀ P, preR = some P → Gen.CallsOk (NoCompiler.ISA.RV64.Rel.Lowered.machU uq) NoCompiler.ISA.RV64.Rel.Lowered.isa.ra (P.cfg NoCompiler.ISA.RV64.Rel.Lowered.isa cR D))
    (hs : ∀ s, Q s → ∀ s' r', Core.Run (stepOf cL) (inDom D) s s' → Core.Run (stepOf cR) (inDom D) s r' →
      ∃ w0 u v, W s w0 ∧
        Core.Steps (stepOf cL) (inDom D) s u ∧ Core.Run (stepOf cL) (inDom D) u s' ∧
        R.left.Start (NoCompiler.ISA.RV64.Rel.Lowered.machU uq) NoCompiler.ISA.RV64.Rel.Lowered.isa w0 u preL ∧ KL s u ∧
        (∀ x, ¬ R.left.Z NoCompiler.ISA.RV64.Rel.Lowered.isa w0 x → u.mem x = s.mem x) ∧
        Core.Steps (stepOf cR) (inDom D) s v ∧ Core.Run (stepOf cR) (inDom D) v r' ∧
        R.right.Start (NoCompiler.ISA.RV64.Rel.Lowered.machU uq) NoCompiler.ISA.RV64.Rel.Lowered.isa w0 v preR ∧ KR s v ∧
        ∀ x, ¬ R.left.Z NoCompiler.ISA.RV64.Rel.Lowered.isa w0 x → v.mem x = s.mem x)
    (hKL : ∀ s w0 a b, W s w0 → KL s a → (∀ x, ¬ R.left.WZ NoCompiler.ISA.RV64.Rel.Lowered.isa w0 x → b.mem x = a.mem x) → KL s b)
    (hKR : ∀ s w0 a b, W s w0 → KR s a → (∀ x, ¬ R.right.WZ NoCompiler.ISA.RV64.Rel.Lowered.isa w0 x → b.mem x = a.mem x) → KR s b) :
    ∀ s, Q s → ∀ s' r', Core.Run (stepOf cL) (inDom D) s s' → Core.Run (stepOf cR) (inDom D) s r' →
      ∃ w0 NL NR u0 v0, W s w0 ∧
        Core.Steps (stepOf cL) (inDom D) s u0 ∧ Core.Steps (stepOf cR) (inDom D) s v0 ∧
        Core.Run (stepOf cL) (inDom D) u0 s' ∧ Core.Run (stepOf cR) (inDom D) v0 r' ∧
        0 < NL ∧ 0 < NR ∧ R.left.Inv (M := (NoCompiler.ISA.RV64.Rel.Lowered.machU uq)) NoCompiler.ISA.RV64.Rel.Lowered.isa w0 NL 0 u0 ∧
        R.right.Inv (M := (NoCompiler.ISA.RV64.Rel.Lowered.machU uq)) NoCompiler.ISA.RV64.Rel.Lowered.isa w0 NR 0 v0 ∧
        (∀ x, ¬ R.left.Z NoCompiler.ISA.RV64.Rel.Lowered.isa w0 x → u0.mem x = v0.mem x) ∧ KL s u0 ∧ KR s v0 := by
  intro s hq s' r' runL runR
  obtain ⟨w0, u, v, hw, su, ru, hsu, kLu, fru, sv, rv, hsv, kRv, frv⟩ := hs s hq s' r' runL runR
  obtain ⟨nL, rL⟩ := ru.toN
  obtain ⟨u0, mL, NL, -, rL', suL, frL, wzL, pL, hiL⟩ :=
    Spec.start_head (M := (NoCompiler.ISA.RV64.Rel.Lowered.machU uq)) (NoCompiler.ISA.RV64.Rel.Lowered.symU uq) hdec hpL hpccL w0 hsu rL
  obtain ⟨nR, rR⟩ := rv.toN
  obtain ⟨v0, mR, NR, -, rR', svR, frR, wzR, pR, hiR⟩ :=
    Spec.start_head (M := (NoCompiler.ISA.RV64.Rel.Lowered.machU uq)) (NoCompiler.ISA.RV64.Rel.Lowered.symU uq) hdec hpR hpccR w0 hsv rR
  refine ⟨w0, NL, NR, u0, v0, hw, su.trans suL, sv.trans svR, Core.Run.ofN rL', Core.Run.ofN rR',
    pL, pR, hiL, hiR, fun x hx => ?_, hKL s w0 u u0 hw kLu wzL, hKR s w0 v v0 hw kRv wzR⟩
  show (NoCompiler.ISA.RV64.Rel.Lowered.machU uq).mem u0 x = (NoCompiler.ISA.RV64.Rel.Lowered.machU uq).mem v0 x
  rw [frL x hx, frR x hx]
  exact (fru x hx).trans (frv x hx).symm

/-- **An entry segment into a prelude**: a checked spec `P0` from its start cut (rank 0 of 1) whose
    exit cut is the prelude `Pr`'s start cut takes a run to `Pr`'s start (`Pr.Inv` at rank 0 of 1),
    writing only in `P0`'s write zone (`prelude_head` with `inv_of_preC` for `inv_of_headC0`). -/
theorem seg_to_pre {dec : Path → Tm → Option Bool} (hdec : DecSound dec) {P0 Pr : Spec} {c : Code}
    {D : Dom} (hck : P0.check NoCompiler.ISA.RV64.Rel.Lowered.isa dec c D = true) (hcc : Gen.CallsOk (NoCompiler.ISA.RV64.Rel.Lowered.machU uq) NoCompiler.ISA.RV64.Rel.Lowered.isa.ra (P0.cfg NoCompiler.ISA.RV64.Rel.Lowered.isa c D))
    (hC : P0.exitC = some Pr.preC)
    (hB : P0.exitBufs = Pr.bufs) (hcells : P0.cells = []) (hwf : Pr.preC.wf = true) (hpc : Pr.C.pcLo = some Pr.h)
    (hrk : Pr.rank.regsOk true = true) (hNk : Pr.N.regsOk true = true)
    (w0 : Nat → Word) {u sf : State} {n : Nat}
    (hinv : P0.Inv (M := (NoCompiler.ISA.RV64.Rel.Lowered.machU uq)) NoCompiler.ISA.RV64.Rel.Lowered.isa w0 1 0 u)
    (hrun : Core.Run.N (stepOf c) (inDom D) n u sf) :
    ∃ u' m, m < n ∧ Core.Run.N (stepOf c) (inDom D) m u' sf ∧
      Core.Steps (stepOf c) (inDom D) u u' ∧
      (∀ x, ¬ P0.WZ NoCompiler.ISA.RV64.Rel.Lowered.isa w0 x → u'.mem x = u.mem x) ∧
      Pr.Inv (M := (NoCompiler.ISA.RV64.Rel.Lowered.machU uq)) NoCompiler.ISA.RV64.Rel.Lowered.isa w0 1 0 u' := by
  obtain ⟨u', m, hm, hrun', hst, hwr, -, -, hex⟩ :=
    spec_seg (M := (NoCompiler.ISA.RV64.Rel.Lowered.machU uq)) (NoCompiler.ISA.RV64.Rel.Lowered.symU uq) hdec hck hcc w0 1 0 u n sf hinv (by decide) hrun
  obtain ⟨-, -, hX⟩ := hex rfl
  obtain ⟨ρ, hch, huf, hw, hbufs⟩ := hX _ hC
  have hret : (NoCompiler.ISA.RV64.Rel.Lowered.machU uq).retOk (ρ.w NoCompiler.ISA.RV64.Rel.Lowered.isa.ra) := by
    obtain ⟨ρp, -, hr, -, hwp, -⟩ := hinv
    rw [hw _ (NoCompiler.ISA.RV64.Rel.Lowered.symU uq).ra_lt, ← hwp _ (NoCompiler.ISA.RV64.Rel.Lowered.symU uq).ra_lt]; exact hr
  exact ⟨u', m, hm, hrun', hst, fun x hx => hwr x (by simp [Spec.addrs, hcells]) hx,
    Spec.inv_of_preC hwf hpc hrk hNk hch hret huf hw (by rw [← hB]; exact hbufs)⟩

/-- **Composition at the heads, by the nest's meaning**: `same_of_reorder` with `NestSem` in
    place of the reorder certificate's check, the heads reached from the runs (`hheads`), the
    valuation the start state's registers. -/
theorem same_of_nestSem {cL cR : Code} {D : Dom} {R : ReorderCert}
    (hN : NestSem uq R cL cR D)
    (Q : State → Prop) (W : State → (Nat → Word) → Prop) (KL KR : State → State → Prop)
    (F : (Nat → Word) → Prop)
    (hF : ∀ w0 N u, R.left.Inv (M := (NoCompiler.ISA.RV64.Rel.Lowered.machU uq)) NoCompiler.ISA.RV64.Rel.Lowered.isa w0 N 0 u → F w0)
    (Obs : State → State → State → Prop)
    (hexR : ∀ s, Q s → Core.Exec (stepOf cR) (inDom D) (fun _ => True) s)
    (hheads : ∀ s, Q s → ∀ s' r', Core.Run (stepOf cL) (inDom D) s s' →
      Core.Run (stepOf cR) (inDom D) s r' →
      ∃ w0 NL NR u0 v0, W s w0 ∧
        Core.Steps (stepOf cL) (inDom D) s u0 ∧ Core.Steps (stepOf cR) (inDom D) s v0 ∧
        Core.Run (stepOf cL) (inDom D) u0 s' ∧ Core.Run (stepOf cR) (inDom D) v0 r' ∧
        0 < NL ∧ 0 < NR ∧ R.left.Inv (M := (NoCompiler.ISA.RV64.Rel.Lowered.machU uq)) NoCompiler.ISA.RV64.Rel.Lowered.isa w0 NL 0 u0 ∧
        R.right.Inv (M := (NoCompiler.ISA.RV64.Rel.Lowered.machU uq)) NoCompiler.ISA.RV64.Rel.Lowered.isa w0 NR 0 v0 ∧
        (∀ x, ¬ R.left.Z NoCompiler.ISA.RV64.Rel.Lowered.isa w0 x → u0.mem x = v0.mem x) ∧ KL s u0 ∧ KR s v0)
    (hKL : ∀ s w0 a b, W s w0 → F w0 → KL s a →
      (∀ x, ¬ InOut R w0 x → ¬ R.left.WZ NoCompiler.ISA.RV64.Rel.Lowered.isa w0 x → b.mem x = a.mem x) → KL s b)
    (hKR : ∀ s w0 a b, W s w0 → F w0 → KR s a →
      (∀ x, ¬ InOut R w0 x → ¬ R.right.WZ NoCompiler.ISA.RV64.Rel.Lowered.isa w0 x → b.mem x = a.mem x) → KR s b)
    (hepi : ∀ s w0 uE vE, Q s → W s w0 →
      R.left.Exit (M := (NoCompiler.ISA.RV64.Rel.Lowered.machU uq)) NoCompiler.ISA.RV64.Rel.Lowered.isa w0 uE →
      R.right.Exit (M := (NoCompiler.ISA.RV64.Rel.Lowered.machU uq)) NoCompiler.ISA.RV64.Rel.Lowered.isa w0 vE →
      (∀ x, ¬ R.left.Z NoCompiler.ISA.RV64.Rel.Lowered.isa w0 x → uE.mem x = vE.mem x) → KL s uE → KR s vE →
      Core.Steps (stepOf cL) (inDom D) s uE → Core.Steps (stepOf cR) (inDom D) s vE →
      ∀ l' r', Core.Run (stepOf cL) (inDom D) uE l' → Core.Run (stepOf cR) (inDom D) vE r' →
        Obs s l' r') :
    ∀ s, Q s → ∀ s', Core.Run (stepOf cL) (inDom D) s s' →
      ∃ r', Core.Run (stepOf cR) (inDom D) s r' ∧ Obs s s' r' := by
  intro s hq s' runL
  obtain ⟨rr, runR, -⟩ := Core.Exec.run (hexR s hq)
  obtain ⟨w0, NL, NR, u0, v0, hw, su0, sv0, rL, rR, pL, pR, hiL, hiR, h0, k0L, k0R⟩ :=
    hheads s hq s' rr runL runR
  obtain ⟨uE, vE, suE, svE, ruE, rvE, heL, heR, hm, fL, fR⟩ :=
    hN w0 NL NR u0 v0 s' rr pL pR hiL hiR h0 rL rR
  exact ⟨rr, runR, hepi s w0 uE vE hq hw heL heR hm (hKL s w0 u0 uE hw (hF w0 NL u0 hiL) k0L fL)
    (hKR s w0 v0 vE hw (hF w0 NL u0 hiL) k0R fR) (su0.trans suE) (sv0.trans svE) s' rr ruE rvE⟩

end Person.Conv.FastPath.Summary
