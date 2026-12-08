import Person.ConvCompose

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
      ∀ x, ¬ R.left.Z Lowered.isa w0 x → uE.mem x = vE.mem x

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
  refine ⟨uE, vE, suE, svE, ruE, rvE, heL, heR, fun x hx => ?_⟩
  by_cases ho : InOut R w0 x
  · have hx' : x = R.out.W (env0 w0) + BitVec.ofNat 64 (x - R.out.W (env0 w0)).toNat := by
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]; bv_omega
    rw [hx', outL _ ho, outR _ ho, cmp w0 NL u0 hiL _ ho]
  · rw [frL x ho (fun h => hx (hwL w0 x h)), frR x ho (fun h => hx (hwR w0 x h)), h0 x hx]

end

/-- **Composition at the heads, by the nest's meaning**: `same_of_reorder` with `NestSem` in
    place of the reorder certificate's check. -/
theorem same_of_nestSem {cL cR : Code} {D : Dom} {R : ReorderCert}
    (hN : NestSem R cL cR D)
    (hneL : ∀ u, inDom D u → cL.instr u.pc ≠ some .ecall)
    (hneR : ∀ u, inDom D u → cR.instr u.pc ≠ some .ecall)
    (Q : State → Prop) (W : State → (Nat → Word) → Prop) (Obs : State → State → State → Prop)
    (hexR : ∀ s, Q s → Core.Exec (stepOf cR) (inDom D) (fun _ => True) s)
    (hheads : ∀ s, Q s → ∃ w0 NL NR u0 v0, W s w0 ∧ 0 < NL ∧ 0 < NR ∧
      Core.Steps (stepOf cL) (inDom D) s u0 ∧ Core.Steps (stepOf cR) (inDom D) s v0 ∧
      R.left.Inv (M := Lowered.mach) Lowered.isa w0 NL 0 u0 ∧
      R.right.Inv (M := Lowered.mach) Lowered.isa w0 NR 0 v0 ∧
      ∀ x, ¬ R.left.Z Lowered.isa w0 x → u0.mem x = v0.mem x)
    (hepi : ∀ s w0 uE vE, Q s → W s w0 →
      R.left.Exit (M := Lowered.mach) Lowered.isa w0 uE →
      R.right.Exit (M := Lowered.mach) Lowered.isa w0 vE →
      (∀ x, ¬ R.left.Z Lowered.isa w0 x → uE.mem x = vE.mem x) →
      ∀ l' r', Core.Run (stepOf cL) (inDom D) uE l' → Core.Run (stepOf cR) (inDom D) vE r' →
        Obs s l' r') :
    ∀ s, Q s → ∀ s', Core.Run (stepOf cL) (inDom D) s s' →
      ∃ r', Core.Run (stepOf cR) (inDom D) s r' ∧ Obs s s' r' := by
  intro s hq s' runL
  obtain ⟨rr, runR, -⟩ := Core.Exec.run (hexR s hq)
  obtain ⟨w0, NL, NR, u0, v0, hw, -, -, su, sv, hiL, hiR, h0⟩ := hheads s hq
  have rL := run_suffix (det_stepOf hneL) su runL
  have rR := run_suffix (det_stepOf hneR) sv runR
  obtain ⟨uE, vE, -, -, ruE, rvE, heL, heR, hm⟩ := hN w0 NL NR u0 v0 s' rr hiL hiR h0 rL rR
  exact ⟨rr, runR, hepi s w0 uE vE hq hw heL heR hm s' rr ruE rvE⟩

end Person.ConvSummary
