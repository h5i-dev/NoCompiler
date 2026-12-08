import Person.ConvCompose
import NoCompiler.Rel.Reorder.Pre

/-!
# The loop nest by per-side summaries (the new route for `hck`)

Each side's nest is summarized on its own (`SideSum`: from the head at rank 0 every finished run
passes the exit, leaves memory alone outside the output and its write zone, and writes output byte
`i` as `F w0 i`); a comparison of the two closed forms (`FL = FR` under the head invariant) then
gives `NestSem`: what `same_of_reorder` took from `ReorderCert.sound`. `same_of_nestSem` is
`same_of_reorder` with `NestSem` in place of the certificate check.
-/

namespace Person.ConvSummary
open NoCompiler NoCompiler.Shared NoCompiler.Rel NoCompiler.Rel.Replace NoCompiler.Rel.ReplaceMixed
open NoCompiler.Rel.ReplaceCtxRV64 (stepOf)
open NoCompiler.Rel.Reorder
open Person.ConvCompose

section
variable (R : ReorderCert)

/-- Output byte `x` of the nest (the certificate's output range). -/
def InOut (w0 : Nat → Word) (x : Word) : Prop :=
  (x - R.out.W (env0 w0)).toNat < (R.len.W (env0 w0)).toNat

/-- **A side's summary**: from the head at rank 0, a finished run passes the exit (`uE`, before the
    end), memory outside the output and the side's write zone unchanged, output byte `i` is
    `F w0 i`. -/
def SideSum (S : Spec) (c : Code) (D : Dom) (F : (Nat → Word) → Nat → NoCompiler.Byte) : Prop :=
  ∀ w0 N u0 sf, S.Inv (M := Lowered.mach) Lowered.isa w0 N 0 u0 →
    Core.Run (stepOf c) (inDom D) u0 sf →
    ∃ uE, Core.Steps (stepOf c) (inDom D) u0 uE ∧ Core.Run (stepOf c) (inDom D) uE sf ∧
      S.Exit (M := Lowered.mach) Lowered.isa w0 uE ∧
      (∀ x, ¬ InOut R w0 x → ¬ S.WZ Lowered.isa w0 x → uE.mem x = u0.mem x) ∧
      ∀ i, i < (R.len.W (env0 w0)).toNat →
        uE.mem (R.out.W (env0 w0) + BitVec.ofNat 64 i) = F w0 i

/-- **The nest's meaning** (what `ReorderCert.sound` gives): from both heads at rank 0 over one
    valuation, memories equal outside the zone, both runs pass their exits, memories equal outside
    the zone there. -/
def NestSem (cL cR : Code) (D : Dom) : Prop :=
  ∀ w0 NL NR u0 v0 sfL sfR, R.left.Inv (M := Lowered.mach) Lowered.isa w0 NL 0 u0 →
    R.right.Inv (M := Lowered.mach) Lowered.isa w0 NR 0 v0 →
    (∀ x, ¬ R.left.Z Lowered.isa w0 x → u0.mem x = v0.mem x) →
    Core.Run (stepOf cL) (inDom D) u0 sfL → Core.Run (stepOf cR) (inDom D) v0 sfR →
    ∃ uE vE, Core.Steps (stepOf cL) (inDom D) u0 uE ∧ Core.Steps (stepOf cR) (inDom D) v0 vE ∧
      Core.Run (stepOf cL) (inDom D) uE sfL ∧ Core.Run (stepOf cR) (inDom D) vE sfR ∧
      R.left.Exit (M := Lowered.mach) Lowered.isa w0 uE ∧
      R.right.Exit (M := Lowered.mach) Lowered.isa w0 vE ∧
      (∀ x, ¬ R.left.Z Lowered.isa w0 x → uE.mem x = vE.mem x) ∧
      (∀ x, ¬ InOut R w0 x → ¬ R.left.WZ Lowered.isa w0 x → uE.mem x = u0.mem x) ∧
      (∀ x, ¬ InOut R w0 x → ¬ R.right.WZ Lowered.isa w0 x → vE.mem x = v0.mem x)

/-- **The two summaries and the comparison give the nest's meaning.** The write zones lie in the
    zone (`hwL`, `hwR`); the closed forms agree under the head invariant (`cmp`). -/
theorem nest_of_sums {cL cR : Code} {D : Dom} {FL FR : (Nat → Word) → Nat → NoCompiler.Byte}
    (sumL : SideSum R R.left cL D FL) (sumR : SideSum R R.right cR D FR)
    (cmp : ∀ w0 N u0, R.left.Inv (M := Lowered.mach) Lowered.isa w0 N 0 u0 →
      ∀ i, i < (R.len.W (env0 w0)).toNat → FL w0 i = FR w0 i)
    (hwL : ∀ w0 x, R.left.WZ Lowered.isa w0 x → R.left.Z Lowered.isa w0 x)
    (hwR : ∀ w0 x, R.right.WZ Lowered.isa w0 x → R.left.Z Lowered.isa w0 x) :
    NestSem R cL cR D := by
  intro w0 NL NR u0 v0 sfL sfR hiL hiR h0 rL rR
  obtain ⟨uE, suE, ruE, heL, frL, outL⟩ := sumL w0 NL u0 sfL hiL rL
  obtain ⟨vE, svE, rvE, heR, frR, outR⟩ := sumR w0 NR v0 sfR hiR rR
  refine ⟨uE, vE, suE, svE, ruE, rvE, heL, heR, fun x hx => ?_, frL, frR⟩
  by_cases ho : InOut R w0 x
  · have hx' : x = R.out.W (env0 w0) + BitVec.ofNat 64 (x - R.out.W (env0 w0)).toNat := by
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]; bv_omega
    rw [hx', outL _ ho, outR _ ho, cmp w0 NL u0 hiL _ ho]
  · rw [frL x ho (fun h => hx (hwL w0 x h)), frR x ho (fun h => hx (hwR w0 x h)), h0 x hx]

end

/-! ## The heads from the preludes

Each side reaches its head from its start (`Spec.start_head`): L's prelude starts at the region's
entry (`hsL`, the entry link), R's after its entry segment (`hsR`: the wrapper, the guard true and
`nc_conv_body`'s prologue, writing only in the zone). The valuation is the entry state's
valuation `wOf s` of the start state (the block's `bind` over its registers), the same on both
sides. -/


theorem heads_of_preludes {cL cR : Code} {D : Dom} {R : ReorderCert} {dec : Path → Tm → Option Bool}
    {preL preR : Option Spec} (Q : State → Prop) (wOf : State → Nat → Word)
    (KL KR : State → State → Prop) (hdec : DecSound dec)
    (hpL : R.left.PreOk Lowered.isa dec R.left.zone R.left.zoneHi cL D preL)
    (hpR : R.right.PreOk Lowered.isa dec R.left.zone R.left.zoneHi cR D preR)
    (hsL : ∀ s, Q s → ∀ s', Core.Run (stepOf cL) (inDom D) s s' →
      ∃ u, Core.Steps (stepOf cL) (inDom D) s u ∧ Core.Run (stepOf cL) (inDom D) u s' ∧
        R.left.Start Lowered.mach Lowered.isa (wOf s) u preL ∧ KL s u ∧
        ∀ x, ¬ R.left.Z Lowered.isa (wOf s) x → u.mem x = s.mem x)
    (hsR : ∀ s, Q s → ∀ r', Core.Run (stepOf cR) (inDom D) s r' →
      ∃ v, Core.Steps (stepOf cR) (inDom D) s v ∧ Core.Run (stepOf cR) (inDom D) v r' ∧
        R.right.Start Lowered.mach Lowered.isa (wOf s) v preR ∧ KR s v ∧
        ∀ x, ¬ R.left.Z Lowered.isa (wOf s) x → v.mem x = s.mem x)
    (hKL : ∀ s a b, KL s a → (∀ x, ¬ R.left.WZ Lowered.isa (wOf s) x → b.mem x = a.mem x) → KL s b)
    (hKR : ∀ s a b, KR s a → (∀ x, ¬ R.right.WZ Lowered.isa (wOf s) x → b.mem x = a.mem x) → KR s b) :
    ∀ s, Q s → ∀ s' r', Core.Run (stepOf cL) (inDom D) s s' → Core.Run (stepOf cR) (inDom D) s r' →
      ∃ NL NR u0 v0, Core.Steps (stepOf cL) (inDom D) s u0 ∧ Core.Steps (stepOf cR) (inDom D) s v0 ∧
        Core.Run (stepOf cL) (inDom D) u0 s' ∧ Core.Run (stepOf cR) (inDom D) v0 r' ∧
        R.left.Inv (M := Lowered.mach) Lowered.isa (wOf s) NL 0 u0 ∧
        R.right.Inv (M := Lowered.mach) Lowered.isa (wOf s) NR 0 v0 ∧
        (∀ x, ¬ R.left.Z Lowered.isa (wOf s) x → u0.mem x = v0.mem x) ∧ KL s u0 ∧ KR s v0 := by
  intro s hq s' r' runL runR
  obtain ⟨u, su, ru, hsu, kLu, fru⟩ := hsL s hq s' runL
  obtain ⟨nL, rL⟩ := ru.toN
  obtain ⟨u0, mL, NL, -, rL', suL, frL, wzL, -, hiL⟩ :=
    Spec.start_head (M := Lowered.mach) Lowered.sym hdec hpL (wOf s) hsu rL
  obtain ⟨v, sv, rv, hsv, kRv, frv⟩ := hsR s hq r' runR
  obtain ⟨nR, rR⟩ := rv.toN
  obtain ⟨v0, mR, NR, -, rR', svR, frR, wzR, -, hiR⟩ :=
    Spec.start_head (M := Lowered.mach) Lowered.sym hdec hpR (wOf s) hsv rR
  refine ⟨NL, NR, u0, v0, su.trans suL, sv.trans svR, Core.Run.ofN rL', Core.Run.ofN rR', hiL, hiR,
    fun x hx => ?_, hKL s u u0 kLu wzL, hKR s v v0 kRv wzR⟩
  show Lowered.mach.mem u0 x = Lowered.mach.mem v0 x
  rw [frL x hx, frR x hx]
  exact (fru x hx).trans (frv x hx).symm

/-- **An entry segment into a prelude**: a checked spec `P0` from its start cut (rank 0 of 1) whose
    exit cut is the prelude `Pr`'s start cut takes a run to `Pr`'s start (`Pr.Inv` at rank 0 of 1),
    writing only in `P0`'s write zone (`prelude_head` with `inv_of_preC` for `inv_of_headC0`). -/
theorem seg_to_pre {dec : Path → Tm → Option Bool} (hdec : DecSound dec) {P0 Pr : Spec} {c : Code}
    {D : Dom} (hck : P0.check Lowered.isa dec c D = true) (hC : P0.exitC = some Pr.preC)
    (hB : P0.exitBufs = Pr.bufs) (hcells : P0.cells = []) (hwf : Pr.preC.wf = true) (hpc : Pr.C.pcLo = some Pr.h)
    (hrk : Pr.rank.regsOk true = true) (hNk : Pr.N.regsOk true = true)
    (w0 : Nat → Word) {u sf : State} {n : Nat}
    (hinv : P0.Inv (M := Lowered.mach) Lowered.isa w0 1 0 u)
    (hrun : Core.Run.N (stepOf c) (inDom D) n u sf) :
    ∃ u' m, m < n ∧ Core.Run.N (stepOf c) (inDom D) m u' sf ∧
      Core.Steps (stepOf c) (inDom D) u u' ∧
      (∀ x, ¬ P0.WZ Lowered.isa w0 x → u'.mem x = u.mem x) ∧
      Pr.Inv (M := Lowered.mach) Lowered.isa w0 1 0 u' := by
  obtain ⟨u', m, hm, hrun', hst, hwr, -, -, hex⟩ :=
    spec_seg (M := Lowered.mach) Lowered.sym hdec hck w0 1 0 u n sf hinv (by decide) hrun
  obtain ⟨-, -, hX⟩ := hex rfl
  obtain ⟨ρ, hch, huf, hw, hbufs⟩ := hX _ hC
  have hret : Lowered.mach.retOk (ρ.w Lowered.isa.ra) := by
    obtain ⟨ρp, -, hr, -, hwp, -⟩ := hinv
    rw [hw _ Lowered.sym.ra_lt, ← hwp _ Lowered.sym.ra_lt]; exact hr
  exact ⟨u', m, hm, hrun', hst, fun x hx => hwr x (by simp [Spec.addrs, hcells]) hx,
    Spec.inv_of_preC hwf hpc hrk hNk hch hret huf hw (by rw [← hB]; exact hbufs)⟩

/-- **Composition at the heads, by the nest's meaning**: `same_of_reorder` with `NestSem` in
    place of the reorder certificate's check, the heads reached from the runs (`hheads`), the
    valuation the start state's registers. -/
theorem same_of_nestSem {cL cR : Code} {D : Dom} {R : ReorderCert}
    (hN : NestSem R cL cR D)
    (Q : State → Prop) (wOf : State → Nat → Word) (KL KR : State → State → Prop)
    (Obs : State → State → State → Prop)
    (hexR : ∀ s, Q s → Core.Exec (stepOf cR) (inDom D) (fun _ => True) s)
    (hheads : ∀ s, Q s → ∀ s' r', Core.Run (stepOf cL) (inDom D) s s' →
      Core.Run (stepOf cR) (inDom D) s r' →
      ∃ NL NR u0 v0, Core.Steps (stepOf cL) (inDom D) s u0 ∧ Core.Steps (stepOf cR) (inDom D) s v0 ∧
        Core.Run (stepOf cL) (inDom D) u0 s' ∧ Core.Run (stepOf cR) (inDom D) v0 r' ∧
        R.left.Inv (M := Lowered.mach) Lowered.isa (wOf s) NL 0 u0 ∧
        R.right.Inv (M := Lowered.mach) Lowered.isa (wOf s) NR 0 v0 ∧
        (∀ x, ¬ R.left.Z Lowered.isa (wOf s) x → u0.mem x = v0.mem x) ∧ KL s u0 ∧ KR s v0)
    (hKL : ∀ s a b, KL s a →
      (∀ x, ¬ InOut R (wOf s) x → ¬ R.left.WZ Lowered.isa (wOf s) x → b.mem x = a.mem x) → KL s b)
    (hKR : ∀ s a b, KR s a →
      (∀ x, ¬ InOut R (wOf s) x → ¬ R.right.WZ Lowered.isa (wOf s) x → b.mem x = a.mem x) → KR s b)
    (hepi : ∀ s uE vE, Q s →
      R.left.Exit (M := Lowered.mach) Lowered.isa (wOf s) uE →
      R.right.Exit (M := Lowered.mach) Lowered.isa (wOf s) vE →
      (∀ x, ¬ R.left.Z Lowered.isa (wOf s) x → uE.mem x = vE.mem x) → KL s uE → KR s vE →
      Core.Steps (stepOf cL) (inDom D) s uE → Core.Steps (stepOf cR) (inDom D) s vE →
      ∀ l' r', Core.Run (stepOf cL) (inDom D) uE l' → Core.Run (stepOf cR) (inDom D) vE r' →
        Obs s l' r') :
    ∀ s, Q s → ∀ s', Core.Run (stepOf cL) (inDom D) s s' →
      ∃ r', Core.Run (stepOf cR) (inDom D) s r' ∧ Obs s s' r' := by
  intro s hq s' runL
  obtain ⟨rr, runR, -⟩ := Core.Exec.run (hexR s hq)
  obtain ⟨NL, NR, u0, v0, su0, sv0, rL, rR, hiL, hiR, h0, k0L, k0R⟩ := hheads s hq s' rr runL runR
  obtain ⟨uE, vE, suE, svE, ruE, rvE, heL, heR, hm, fL, fR⟩ :=
    hN (wOf s) NL NR u0 v0 s' rr hiL hiR h0 rL rR
  exact ⟨rr, runR, hepi s uE vE hq heL heR hm (hKL s u0 uE k0L fL) (hKR s v0 vE k0R fR)
    (su0.trans suE) (sv0.trans svE) s' rr ruE rvE⟩

end Person.ConvSummary
