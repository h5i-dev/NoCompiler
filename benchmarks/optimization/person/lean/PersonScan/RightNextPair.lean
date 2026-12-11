import PersonScan.RightNestRank
import Person.Fast.RightCellFilter

namespace PersonScan.LinuxFinal

open NoCompiler NoCompiler.Rel NoCompiler.Rel.Reorder
open Person.Fast

def nextPairEnv (ρ : Env) (u : State) : Env :=
  {ρ with w := fun i => if i = 39 then ρ.w 39 + 1 else if i = 40 then 0 else ρ.w i,
    m := fun _ => u.mem}

private def remainsPixel : Tm := .br .bltu (.var 40) (.var 41)
private def pairFits : Tm := .br .bltu (.var 39) (.lit 128)
private def laneFits : Tm := .br .bltu
  (.rop .add (.rop .mul (.lit 2) (.var 39)) (.lit 1)) (.var 30)

private theorem checkedFacts :
    rightNestFacts.all (fun f => (f == remainsPixel || f == pairFits || f == laneFits) ||
      (f.pure' && !f.occ 39 && !f.occ 40)) = true := by decide +kernel

theorem next_pair_facts {ρ : Env} {u : State}
    (old : ∀ f ∈ rightNestFacts, f.B ρ = true)
    (pixels : 0 < (ρ.w 41).toNat) (pair : (ρ.w 39 + 1#64).toNat < 128)
    (lane : (2#64 * (ρ.w 39 + 1#64) + 1#64).toNat < (ρ.w 30).toNat) :
    ∀ f ∈ rightNestFacts, f.B (nextPairEnv ρ u) = true := by
  intro f member
  have pins := List.all_eq_true.mp checkedFacts f member
  simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at pins
  rcases pins with ((rfl | rfl) | rfl) | ⟨⟨pure, p⟩, i⟩
  · change decide (0 < (ρ.w 41).toNat) = true
    exact decide_eq_true pixels
  · change decide ((ρ.w 39 + 1#64).toNat < 128) = true
    exact decide_eq_true pair
  · change decide ((2#64 * (ρ.w 39 + 1#64) + 1#64).toNat < (ρ.w 30).toNat) = true
    exact decide_eq_true lane
  · have h := Tm.eval_congr_pure (ρ := nextPairEnv ρ u) (ρ' := ρ) f pure (by
      intro j occurs
      have noPair : j ≠ 39 := by
        intro eq
        subst j
        rw [p] at occurs
        exact Bool.noConfusion occurs
      have noPixel : j ≠ 40 := by
        intro eq
        subst j
        rw [i] at occurs
        exact Bool.noConfusion occurs
      change (if j = 39 then ρ.w 39 + 1 else if j = 40 then 0 else ρ.w j) = ρ.w j
      rw [ite_eq_right noPair, ite_eq_right noPixel])
    exact (congrArg V.B h).trans (old f member)

/-- Resetting the pixel countdown at the next pair preserves the already
advanced global rank. No additional visit is counted during packing. -/
theorem next_pair_rank {ρ : Env} {k : Nat} {s u : State}
    (atEnd : s.reg 20 = 0#64) (reset : u.reg 20 = ρ.w 41)
    (rank : (rightNestSpec.rank.eval (Rel.regN s) s.mem ρ.w).toNat = k + 1) :
    (rightNestSpec.rank.eval (Rel.regN u) u.mem (nextPairEnv ρ u).w).toNat = k + 1 := by
  change (ρ.w 39 * ρ.w 41 + ρ.w 41 + 0xffffffffffffffff#64 * s.reg 20).toNat = _ at rank
  change ((ρ.w 39 + 1#64) * ρ.w 41 + ρ.w 41 + 0xffffffffffffffff#64 * u.reg 20).toNat = _
  rw [atEnd, BitVec.mul_zero, BitVec.add_zero] at rank
  rw [reset, BitVec.add_mul, BitVec.one_mul]
  have minus : 0xffffffffffffffff#64 * ρ.w 41 = -ρ.w 41 := by
    rw [show 0xffffffffffffffff#64 = -(1#64) by decide, BitVec.neg_mul, BitVec.one_mul]
  rw [minus]
  generalize ρ.w 39 * ρ.w 41 = product at rank ⊢
  rw [show product + ρ.w 41 + ρ.w 41 + -ρ.w 41 = product + ρ.w 41 by bv_omega]
  exact rank

/-- If the original filter is below the scratch frame, the typed filter
frame and the advancing pair bound supply the existing MapSpec bounds
for the next two filter rows. -/
theorem next_pair_filter_bounds {ρ : Env}
    (below : ρ.w 16 ≤ ρ.w 2)
    (frame : ∀ a, (RightCellFilter.filterRegion ρ).mem a →
      ¬ (zoneR (ρ.w 2) 0 2384).mem a)
    (channels : (ρ.w 30).toNat ≤ 256) (depth : (ρ.w 31).toNat ≤ 256)
    (pair : (ρ.w 39).toNat < 128)
    (lane : 2 * ((ρ.w 39).toNat + 1) + 1 < (ρ.w 30).toNat) :
    let base := ρ.w 16 + 2#64 * (ρ.w 39 + 1#64) * ρ.w 31
    base + 2#64 * ρ.w 31 ≤ ρ.w 2 ∧ base ≤ base + 2#64 * ρ.w 31 := by
  intro base
  have space : (ρ.w 30 * ρ.w 31).toNat ≤ (ρ.w 2 - ρ.w 16).toNat := by
    apply Nat.le_of_not_gt
    intro overlap
    have mem : (RightCellFilter.filterRegion ρ).mem (ρ.w 2) := overlap
    apply frame (ρ.w 2) mem
    change (ρ.w 2 - (ρ.w 2 - (0 : Word))).toNat < 2384
    have zero : ρ.w 2 - (ρ.w 2 - (0 : Word)) = 0#64 := by bv_omega
    rw [zero]
    decide
  have gap : (ρ.w 2 - ρ.w 16).toNat = (ρ.w 2).toNat - (ρ.w 16).toNat := by
    have start := BitVec.le_def.mp below
    rw [BitVec.toNat_sub]
    have small : (ρ.w 2).toNat - (ρ.w 16).toNat < 2 ^ 64 := by omega
    rw [show 2 ^ 64 - (ρ.w 16).toNat + (ρ.w 2).toNat =
      2 ^ 64 + ((ρ.w 2).toNat - (ρ.w 16).toNat) by omega,
      Nat.add_mod, Nat.mod_self, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt small]
  have full := Nat.mul_le_mul channels depth
  rw [BitVec.toNat_mul, Nat.mod_eq_of_lt (by omega), gap] at space
  have prefix := Nat.mul_le_mul_right (ρ.w 31).toNat (by
    omega : 2 * ((ρ.w 39).toNat + 1) + 2 ≤ (ρ.w 30).toNat)
  rw [Nat.add_mul] at prefix
  have baseNat : base.toNat = (ρ.w 16).toNat +
      2 * ((ρ.w 39).toNat + 1) * (ρ.w 31).toNat := by
    unfold base
    simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
    change ((ρ.w 16).toNat + (((2 * (((ρ.w 39).toNat + 1) % 2^64)) % 2^64) *
      (ρ.w 31).toNat) % 2^64) % 2^64 = _
    rw [Nat.mod_eq_of_lt (by omega : (ρ.w 39).toNat + 1 < 2^64),
      Nat.mod_eq_of_lt (by omega : 2 * ((ρ.w 39).toNat + 1) < 2^64),
      Nat.mod_eq_of_lt (by omega : 2 * ((ρ.w 39).toNat + 1) * (ρ.w 31).toNat < 2^64),
      Nat.mod_eq_of_lt (by omega)]
  have endNat : (base + 2#64 * ρ.w 31).toNat =
      base.toNat + 2 * (ρ.w 31).toNat := by
    rw [BitVec.toNat_add, BitVec.toNat_mul]
    change (base.toNat + (2 * (ρ.w 31).toNat) % 2^64) % 2^64 = _
    rw [Nat.mod_eq_of_lt (by omega : 2 * (ρ.w 31).toNat < 2^64)]
    exact Nat.mod_eq_of_lt (by rw [baseNat]; omega)
  constructor <;> apply BitVec.le_def.mpr <;> rw [endNat] <;> omega

/-- Rebuild the recurrent cut after packing the next pair. The saved
register and slot equations refer to the checked post-pack endpoint. -/
theorem next_pair_inv_of_slots {ρ p : Env} {w : Nat → Word} {N k : Nat}
    {s u t v : State}
    (atCut : RightCutAt ρ N k s) (shared : ∀ i, i < 32 → ρ.w i = w i)
    (visit : RightCellReplay.PairFinished s u) (exhausted : u.reg 20 = 0#64)
    (entry : PersonInitialMap.MapEntry p t) (head : PersonInitialMap.RepackedHead p t v)
    (sp : ρ.w 2 = t.reg 2) (countdown : loadVal .ld t.mem (t.reg 2 + 16) = ρ.w 41)
    (filter : ρ.w 16 + 2#64 * (ρ.w 39 + 1#64) * ρ.w 31 = p.w 34)
    (depth : ρ.w 31 = p.w 35)
    (pixels : 0 < (ρ.w 41).toNat) (pair : (ρ.w 39 + 1#64).toNat < 128)
    (lane : (2#64 * (ρ.w 39 + 1#64) + 1#64).toNat < (ρ.w 30).toNat)
    (regs : ∀ q ∈ rightNestSpec.C.regsL, Rel.regN v q.1.val = q.2.W (nextPairEnv ρ v))
    (slots : ∀ q ∈ rightNestSpec.C.slotsL, q.2.1 = 8 ∧
      loadVal .ld v.mem (q.1.W (nextPairEnv ρ v)) = q.2.2.W (nextPairEnv ρ v)) :
    rightNestSpec.Inv PairCellReorder.mach Lowered.isa w N (k + 1) v := by
  let next := nextPairEnv ρ v
  have memory := RightRankZero.cutMem_of_reads (r := next) (m := v.mem)
    (mv := rightNestSpec.C.mem) rfl slots
  have facts := next_pair_facts (ρ := ρ) (u := v)
    atCut.cut.2.2.2.2.2.2.2.2.2.2 pixels pair lane
  have cut : Gen.CutHolds (M := PairCellReorder.mach) Lowered.isa.ra
      rightNestSpec.C next (next.w Lowered.isa.ra) v v :=
    ⟨head.pc, head.pc, head.live, head.live, trivial, trivial, regs, regs,
      memory.symm, memory.symm, facts⟩
  have rank : (rightNestSpec.rank.eval (Rel.regN v) v.mem next.w).toNat = k + 1 :=
    next_pair_rank (ρ := ρ) (s := u) (u := v) exhausted (head.remainingPixels.trans countdown)
      (right_same_pair_rank_at (ρ := ρ) (s := s) (u := u) atCut.cut atCut.rank visit)
  have oldRegs := atCut.cut.2.2.2.2.2.2.1
  have oldSP : s.reg 2 = ρ.w 2 := oldRegs (2, .var 2) (by decide +kernel)
  have oldMem : s.mem = rightNestSpec.C.memL.M ρ := atCut.cut.2.2.2.2.2.2.2.2.1
  let channelSlot : Tm :=
    .ld .ld rightNestSpec.C.memL (.rop .add (.var 2) (.lit 128))
  have normal : norm channelSlot = .var 30 := by decide +kernel
  have oldChannels : loadVal .ld s.mem (s.reg 2 + 128#64) = ρ.w 30 := by
    rw [oldSP, oldMem]
    change channelSlot.W ρ = _
    rw [← norm_W ρ channelSlot, normal]
    rfl
  have newChannels : loadVal .ld v.mem (v.reg 2 + 128#64) = ρ.w 30 := by
    have slot := (slots (.rop .add (.var 2) (.lit 128), 8, .var 30) (by decide +kernel)).2
    change loadVal .ld v.mem (ρ.w 2 + 128#64) = ρ.w 30 at slot
    rw [head.sp, ← sp]
    exact slot
  have needed := atCut.count
  change (evalRW .srlw (loadVal .ld s.mem (s.reg 2 + 128#64)) 1#64 * ρ.w 41).toNat = N at needed
  have bound : (rightNestSpec.N.eval (Rel.regN v) v.mem next.w).toNat = N := by
    change (evalRW .srlw (loadVal .ld v.mem (v.reg 2 + 128#64)) 1#64 * ρ.w 41).toNat = N
    rw [newChannels]
    simpa only [oldChannels] using needed
  refine ⟨next, cut, atCut.link, atCut.uf, ?_, rank, bound, ?_⟩
  · intro i hi
    change (if i = 39 then ρ.w 39 + 1 else if i = 40 then 0 else ρ.w i) = w i
    rw [ite_eq_right (by omega : i ≠ 39), ite_eq_right (by omega : i ≠ 40)]
    exact shared i hi
  · exact RightRankZero.buffers_of_repack (p := p) (r := next) (t := t) (v := v)
      entry head sp filter depth rfl

end PersonScan.LinuxFinal
