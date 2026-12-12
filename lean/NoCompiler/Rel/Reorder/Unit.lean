import NoCompiler.Rel.Checker.Gen.Sound
import NoCompiler.Rel.Symbolic.LemmaSound

/-!
The writes side of the reorder rule, checked on one explored unit: every store at a path end is in
the stack zone or, byte by byte, at one of the unit's cell addresses (decided under the path by the
certificate's `dec`, with its `sep` facts and nonlinear hints). Then the memory after the unit is
the start memory outside the zone and the cells (`unitWrites_sound`).
-/
namespace NoCompiler.Rel.Reorder
open NoCompiler NoCompiler.Rel NoCompiler.ISA.RV64.Rel.Gen

/-- `a = b` as a condition. -/
def eqT (a b : Tm) : Tm := .br .beq a b

/-- The zone: `z` bytes below `sp` and `zh` bytes from `sp` up (a frame's slots). -/
def zoneR (sp : Word) (z zh : Nat) : Machine.Region 64 := ⟨sp - BitVec.ofNat 64 z, z + zh⟩

/-- The `w` bytes at `a` are in the zone: below `sp` (`Gen.inZone`) or in `[sp, sp + zh)`. -/
def inZoneH {Img DomT : Type} (I : Isa Img DomT) (z zh : Nat) (a : Tm) (w : Nat) : Bool :=
  Gen.inZone I z a w ||
    match ((lin a).sub (lin (.var I.sp))).const? with
    | some k => decide (k.toNat + w ≤ zh ∧ z + zh < 2 ^ 64)
    | none => false

theorem zoneR_mono {sp x : Word} {z zh z' zh' : Nat} (h1 : z' ≤ z) (h2 : zh' ≤ zh)
    (h3 : z + zh < 2 ^ 64) (hx : (zoneR sp z' zh').mem x) : (zoneR sp z zh).mem x := by
  unfold zoneR Machine.Region.mem at *
  simp only at *
  have e : x - (sp - BitVec.ofNat 64 z) = (x - (sp - BitVec.ofNat 64 z')) + BitVec.ofNat 64 (z - z') := by
    have : BitVec.ofNat 64 z = BitVec.ofNat 64 z' + BitVec.ofNat 64 (z - z') := by
      rw [← BitVec.ofNat_add]; congr 1; omega
    rw [this]; bv_omega
  rw [e, BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (a := z - z') (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

theorem inZoneH_sound {Img DomT : Type} (I : Isa Img DomT) (ρ : Env) {z zh : Nat} {a : Tm} {w : Nat}
    (h : inZoneH I z zh a w = true) {x : Word} (hx : (x - a.W ρ).toNat < w) :
    (zoneR (ρ.w I.sp) z zh).mem x := by
  unfold inZoneH at h
  rcases Bool.or_eq_true_iff.1 h with h | h
  · have := Gen.inZone_sound I ρ h hx
    unfold zoneRegion Machine.Region.mem at this
    unfold zoneR Machine.Region.mem
    simp only at this ⊢
    omega
  · split at h
    · rename_i k hk
      have hk' := LinW.const?_eval ρ hk
      simp only [LinW.eval_sub, lin_eval, Tm.W_var] at hk'
      simp only [decide_eq_true_eq] at h
      obtain ⟨h1, h2⟩ := h
      unfold zoneR Machine.Region.mem
      simp only
      have ea : a.W ρ = ρ.w I.sp + k := by bv_omega
      rw [ea] at hx
      have hz : (BitVec.ofNat 64 z).toNat = z := by simp; omega
      bv_omega
    · cases h

/-- The `w` bytes stored at `a` are in the zone, or each is one of the cells. -/
def storeOk {Img DomT : Type} (I : Isa Img DomT) (dec : Path → Tm → Option Bool) (z zh : Nat)
    (cells : List Tm) (P : Path) (a : Tm) (w : Nat) : Bool :=
  inZoneH I z zh a w ||
    (List.range w).all fun i =>
      cells.any fun c => dec P (eqT (.rop .add a (.lit (BitVec.ofNat 64 i))) c) == some true

/-- Every path end of the unit: memory the start memory `Mv` plus stores that are `storeOk`. -/
def unitWrites {Img DomT : Type} (I : Isa Img DomT) (dec : Path → Tm → Option Bool) (z zh : Nat)
    (cells : List Tm) (Mv : Tm) (ends : List (Side × Path)) : Bool :=
  ends.all fun o => base o.1.mem == Mv &&
    (stores o.1.mem).all fun p => storeOk I dec z zh cells o.2 p.1 p.2

theorem eqT_B (ρ : Env) (a b : Tm) : (eqT a b).B ρ = (a.W ρ == b.W ρ) := by
  show evalBr .beq (a.W ρ) (b.W ρ) = _
  simp [evalBr]

/-- **Writes, sound.** At an end whose path holds, a byte outside the zone and at no cell holds
    what the start memory holds. -/
theorem unitWrites_sound {Img DomT : Type} (I : Isa Img DomT) {dec : Path → Tm → Option Bool}
    (hdec : DecSound dec) {z zh : Nat} {cells : List Tm} {Mv : Tm} {ends : List (Side × Path)}
    (hu : unitWrites I dec z zh cells Mv ends = true) {o : Side × Path} (ho : o ∈ ends) {ρ : Env}
    (hP : o.2.Holds ρ) (x : Word) (hz : ¬ (zoneR (ρ.w I.sp) z zh).mem x)
    (hc : ∀ c ∈ cells, c.W ρ ≠ x) : o.1.mem.M ρ x = Mv.M ρ x := by
  have h := List.all_eq_true.1 hu o ho
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨hb, hs⟩ := h
  rw [M_of_not_stores ρ x _ ?_, hb]
  intro p hp
  have hok := List.all_eq_true.1 hs p hp
  refine Nat.le_of_not_lt fun hlt => ?_
  unfold storeOk at hok
  rcases Bool.or_eq_true_iff.1 hok with hzn | hall
  · exact hz (inZoneH_sound I ρ hzn hlt)
  · have hi := List.all_eq_true.1 hall _ (List.mem_range.2 hlt)
    obtain ⟨c, hcm, hd⟩ := List.any_eq_true.1 hi
    have hb := hdec ρ o.2 _ true (by simpa using hd) hP
    rw [eqT_B] at hb
    have hcx : c.W ρ = x := by
      have e := (beq_iff_eq.1 hb).symm
      rw [e]
      show evalR .add (p.1.W ρ) (BitVec.ofNat 64 (x - p.1.W ρ).toNat) = x
      simp only [evalR, BitVec.ofNat_toNat, BitVec.setWidth_eq]
      bv_omega
    exact hc c hcm hcx

/-- The decision procedure on the normal form of the query. -/
def decN (dec : Path → Tm → Option Bool) : Path → Tm → Option Bool := fun P t => dec P (norm t)

theorem decN_sound {dec : Path → Tm → Option Bool} (h : DecSound dec) : DecSound (decN dec) := by
  intro ρ P t b hd hP
  rw [← norm_B]; exact h ρ P _ b hd hP

end NoCompiler.Rel.Reorder
