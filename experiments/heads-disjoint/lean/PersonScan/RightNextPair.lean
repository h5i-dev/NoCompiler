import PersonScan.RightNestRank
import Person.Fast.RightCellFilter
open NoCompiler.ISA.RV64

namespace Person.Program.Linux

open NoCompiler NoCompiler.Rel NoCompiler.Rel.Reorder
open Person.Fast

def nextPairEnv (ρ : Env) (u : State) : Env :=
  ⟨fun i => if i = 39 then ρ.w 39 + 1#64 else if i = 40 then 0#64 else ρ.w i, ρ.h,
    fun _ => u.mem, ρ.u⟩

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

/-- Rebuild the recurrent cut after packing the next pair. The saved
register and slot equations refer to the checked post-pack endpoint. -/
theorem next_pair_inv_of_slots {ρ p : Env} {w : Nat → Word} {N k : Nat}
    {s u t v : State}
    (atCut : RightCutAt ρ N k s) (shared : ∀ i, i < 32 → ρ.w i = w i)
    (visit : RightCellReplay.PairFinished s u) (exhausted : u.reg 20 = 0#64)
    (entry : Person.Conv.FastPath.Prelude.InitialMap.MapEntry p t) (head : Person.Conv.FastPath.Prelude.InitialMap.RepackedHead p t v)
    (sp : ρ.w 2 = t.reg 2) (countdown : loadVal .ld t.mem (t.reg 2 + 16) = ρ.w 41)
    (filter : ρ.w 16 + 2#64 * (ρ.w 39 + 1#64) * ρ.w 31 = p.w 34)
    (depth : ρ.w 31 = p.w 35)
    (pixels : 0 < (ρ.w 41).toNat) (pair : (ρ.w 39 + 1#64).toNat < 128)
    (lane : (2#64 * (ρ.w 39 + 1#64) + 1#64).toNat < (ρ.w 30).toNat)
    (regs : ∀ q ∈ rightNestSpec.C.regsL, Rel.regN v q.1.val = q.2.W (nextPairEnv ρ v))
    (slots : ∀ q ∈ rightNestSpec.C.slotsL, q.2.1 = 8 ∧
      loadVal .ld v.mem (q.1.W (nextPairEnv ρ v)) = q.2.2.W (nextPairEnv ρ v)) :
    rightNestSpec.Inv PairCellReorder.mach NoCompiler.ISA.RV64.Rel.Lowered.isa w N (k + 1) v := by
  let next := nextPairEnv ρ v
  have memory := RightRankZero.cutMem_of_reads (r := next) (m := v.mem)
    (mv := rightNestSpec.C.mem) rfl slots
  have facts := next_pair_facts (ρ := ρ) (u := v)
    atCut.cut.2.2.2.2.2.2.2.2.2.2 pixels pair lane
  have cut : Gen.CutHolds (M := PairCellReorder.mach) NoCompiler.ISA.RV64.Rel.Lowered.isa.ra
      rightNestSpec.C next (next.w NoCompiler.ISA.RV64.Rel.Lowered.isa.ra) v v :=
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
    change (if i = 39 then ρ.w 39 + 1#64 else if i = 40 then 0#64 else ρ.w i) = w i
    rw [ite_eq_right (by omega : i ≠ 39), ite_eq_right (by omega : i ≠ 40)]
    exact shared i hi
  · exact RightRankZero.buffers_of_repack (p := p) (r := next) (t := t) (v := v)
      entry head sp filter depth rfl

end Person.Program.Linux
