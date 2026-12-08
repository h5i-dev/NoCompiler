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

/-! ## The heads from the preludes

Each side reaches its head from its start (`Spec.start_head`): L's prelude starts at the region's
entry (`hsL`, the entry link), R's after its entry segment (`hsR`: the wrapper, the guard true and
`nc_conv_body`'s prologue, writing only in the zone). The valuation is the entry state's
registers (`wOf`), the same on both sides. -/

/-- The block valuation of a start state: its registers. -/
def wOf (s : State) : Nat → Word := fun i => Lowered.mach.reg s i

theorem heads_of_preludes {cL cR : Code} {D : Dom} {R : ReorderCert} {dec : Path → Tm → Option Bool}
    {preL preR : Option Spec} (Q : State → Prop) (hdec : DecSound dec)
    (hpL : R.left.PreOk Lowered.isa dec R.left.zone R.left.zoneHi cL D preL)
    (hpR : R.right.PreOk Lowered.isa dec R.left.zone R.left.zoneHi cR D preR)
    (hsL : ∀ s, Q s → R.left.Start Lowered.mach Lowered.isa (wOf s) s preL)
    (hsR : ∀ s, Q s → ∀ r', Core.Run (stepOf cR) (inDom D) s r' →
      ∃ v, Core.Steps (stepOf cR) (inDom D) s v ∧ Core.Run (stepOf cR) (inDom D) v r' ∧
        R.right.Start Lowered.mach Lowered.isa (wOf s) v preR ∧
        ∀ x, ¬ R.left.Z Lowered.isa (wOf s) x → v.mem x = s.mem x) :
    ∀ s, Q s → ∀ s' r', Core.Run (stepOf cL) (inDom D) s s' → Core.Run (stepOf cR) (inDom D) s r' →
      ∃ NL NR u0 v0, Core.Steps (stepOf cL) (inDom D) s u0 ∧ Core.Steps (stepOf cR) (inDom D) s v0 ∧
        Core.Run (stepOf cL) (inDom D) u0 s' ∧ Core.Run (stepOf cR) (inDom D) v0 r' ∧
        R.left.Inv (M := Lowered.mach) Lowered.isa (wOf s) NL 0 u0 ∧
        R.right.Inv (M := Lowered.mach) Lowered.isa (wOf s) NR 0 v0 ∧
        ∀ x, ¬ R.left.Z Lowered.isa (wOf s) x → u0.mem x = v0.mem x := by
  intro s hq s' r' runL runR
  obtain ⟨nL, rL⟩ := runL.toN
  obtain ⟨u0, mL, NL, -, rL', suL, frL, -, -, hiL⟩ :=
    Spec.start_head (M := Lowered.mach) Lowered.sym hdec hpL (wOf s) (hsL s hq) rL
  obtain ⟨v, sv, rv, hsv, frv⟩ := hsR s hq r' runR
  obtain ⟨nR, rR⟩ := rv.toN
  obtain ⟨v0, mR, NR, -, rR', svR, frR, -, -, hiR⟩ :=
    Spec.start_head (M := Lowered.mach) Lowered.sym hdec hpR (wOf s) hsv rR
  refine ⟨NL, NR, u0, v0, suL, sv.trans svR, Core.Run.ofN rL', Core.Run.ofN rR', hiL, hiR,
    fun x hx => ?_⟩
  show Lowered.mach.mem u0 x = Lowered.mach.mem v0 x
  rw [frL x hx, frR x hx]
  exact (frv x hx).symm

/-- **Composition at the heads, by the nest's meaning**: `same_of_reorder` with `NestSem` in
    place of the reorder certificate's check, the heads reached from the runs (`hheads`), the
    valuation the start state's registers. -/
theorem same_of_nestSem {cL cR : Code} {D : Dom} {R : ReorderCert}
    (hN : NestSem R cL cR D)
    (Q : State → Prop) (Obs : State → State → State → Prop)
    (hexR : ∀ s, Q s → Core.Exec (stepOf cR) (inDom D) (fun _ => True) s)
    (hheads : ∀ s, Q s → ∀ s' r', Core.Run (stepOf cL) (inDom D) s s' →
      Core.Run (stepOf cR) (inDom D) s r' →
      ∃ NL NR u0 v0, Core.Steps (stepOf cL) (inDom D) s u0 ∧ Core.Steps (stepOf cR) (inDom D) s v0 ∧
        Core.Run (stepOf cL) (inDom D) u0 s' ∧ Core.Run (stepOf cR) (inDom D) v0 r' ∧
        R.left.Inv (M := Lowered.mach) Lowered.isa (wOf s) NL 0 u0 ∧
        R.right.Inv (M := Lowered.mach) Lowered.isa (wOf s) NR 0 v0 ∧
        ∀ x, ¬ R.left.Z Lowered.isa (wOf s) x → u0.mem x = v0.mem x)
    (hepi : ∀ s uE vE, Q s →
      R.left.Exit (M := Lowered.mach) Lowered.isa (wOf s) uE →
      R.right.Exit (M := Lowered.mach) Lowered.isa (wOf s) vE →
      (∀ x, ¬ R.left.Z Lowered.isa (wOf s) x → uE.mem x = vE.mem x) →
      ∀ l' r', Core.Run (stepOf cL) (inDom D) uE l' → Core.Run (stepOf cR) (inDom D) vE r' →
        Obs s l' r') :
    ∀ s, Q s → ∀ s', Core.Run (stepOf cL) (inDom D) s s' →
      ∃ r', Core.Run (stepOf cR) (inDom D) s r' ∧ Obs s s' r' := by
  intro s hq s' runL
  obtain ⟨rr, runR, -⟩ := Core.Exec.run (hexR s hq)
  obtain ⟨NL, NR, u0, v0, -, -, rL, rR, hiL, hiR, h0⟩ := hheads s hq s' rr runL runR
  obtain ⟨uE, vE, -, -, ruE, rvE, heL, heR, hm⟩ := hN (wOf s) NL NR u0 v0 s' rr hiL hiR h0 rL rR
  exact ⟨rr, runR, hepi s uE vE hq heL heR hm s' rr ruE rvE⟩

end Person.ConvSummary
