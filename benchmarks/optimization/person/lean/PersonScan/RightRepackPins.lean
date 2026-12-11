import PersonScan.RightNextPair
import Person.Fast.RightRepackMap
import PersonScan.RightVisitFrame
import NoCompiler.Rel.Symbolic.DagNMath

namespace PersonScan.LinuxFinal

open NoCompiler NoCompiler.Rel NoCompiler.Rel.Reorder
open Person.Fast

/-- Saved input words at the actual entry to the repeated map. The
next pair's channel and output slots have already advanced. -/
structure RepackSaved (ρ : Env) (t : State) : Prop where
  stack : t.reg 2 = ρ.w 2
  pixels₁ : loadVal .ld t.mem (t.reg 2 + 16) = ρ.w 41
  depth : loadVal .ld t.mem (t.reg 2 + 24) = ρ.w 31
  multiplier : loadVal .ld t.mem (t.reg 2 + 32) = ρ.w 11
  shift : loadVal .ld t.mem (t.reg 2 + 40) = ρ.w 12
  input : loadVal .ld t.mem (t.reg 2 + 48) = ρ.w 14
  twoDepth : loadVal .ld t.mem (t.reg 2 + 56) = 2#64 * ρ.w 31
  pixels₂ : loadVal .ld t.mem (t.reg 2 + 64) = ρ.w 41
  output : loadVal .ld t.mem (t.reg 2 + 80) = ρ.w 29 + 2#64 * (ρ.w 39 + 1#64) + 1#64
  channel : loadVal .ld t.mem (t.reg 2 + 88) = 2#64 * (ρ.w 39 + 1#64)
  chunks : loadVal .ld t.mem (t.reg 2 + 112) = ρ.w 42
  channels : loadVal .ld t.mem (t.reg 2 + 128) = ρ.w 30
  bias : t.reg 24 = ρ.w 17
  firstParam : t.reg 25 = ρ.w 13
  secondParam : t.reg 27 = ρ.w 15
  thirdParam : t.reg 9 = ρ.w 10

private theorem pair_offset (p : Word) :
    4#64 * (2#64 * p) = 8#64 * p := by
  rw [← BitVec.mul_assoc]
  rfl

private theorem odd_offset (p : Word) :
    4#64 ||| (4#64 * (2#64 * p)) = 8#64 * p + 4#64 := by
  rw [pair_offset]
  have lower : (4#64).toNat < 2 ^ 3 := by decide
  have higher : (8#64 * p).toNat % 2 ^ 3 = 0 := by
    rw [BitVec.toNat_mul]
    change ((8 * p.toNat) % 2 ^ 64) % 8 = 0
    omega
  rw [or_eq_add _ _ lower higher, BitVec.add_comm]

/-- Project the concrete post-pack register values onto the recurrent
cut at the first pixel of the new pair. -/
theorem regs_of_repack {ρ p : Env} {t v : State} (saved : RepackSaved ρ t)
    (head : PersonInitialMap.RepackedHead p t v) (depth : p.w 35 = ρ.w 31) :
    ∀ q ∈ rightNestSpec.C.regsL, Rel.regN v q.1.val = q.2.W (nextPairEnv ρ v) := by
  have bias := (head.keptArgs (24, 44) (by decide)).trans saved.bias
  have param1 := (head.keptArgs (25, 45) (by decide)).trans saved.firstParam
  have param2 := (head.keptArgs (27, 46) (by decide)).trans saved.secondParam
  have param3 := (head.keptArgs (9, 37) (by decide)).trans saved.thirdParam
  intro q member
  change q ∈
    [(20, .rop .sub (.var 41) (.var 40)),
     (21, .rop .add (.var 14) (.rop .mul (.var 40) (.var 31))),
     (23, .rop .add (.rop .add (.rop .add (.var 29) (.rop .mul (.var 40) (.var 30)))
       (.rop .mul (.lit 2) (.var 39))) (.lit 1)),
     (26, .var 31),
     (18, .rop .add (.var 12) (.rop .mul (.lit 8) (.var 39))),
     (19, .rop .add (.rop .add (.var 12) (.rop .mul (.lit 8) (.var 39))) (.lit 4)),
     (22, .rop .add (.rop .add (.var 11) (.rop .mul (.lit 8) (.var 39))) (.lit 4)),
     (24, .var 17), (25, .var 13), (27, .var 15), (9, .var 10), (2, .var 2)] at member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp (config := { decide := true }) only [Tm.W_var, Tm.W_rop, Tm.W_lit, evalR,
      nextPairEnv, Rel.regN, dite_true, if_true, if_false, BitVec.zero_mul,
      BitVec.add_zero, BitVec.sub_zero]
  · exact head.remainingPixels.trans saved.pixels₁
  · exact head.input.trans saved.input
  · exact head.oddOutput.trans saved.output
  · exact head.depth.trans depth
  · rw [head.evenShift, saved.shift, saved.channel, pair_offset]
  · rw [head.oddShift, saved.shift, saved.channel, odd_offset, BitVec.add_assoc]
  · rw [head.oddMultiplier, saved.multiplier, saved.channel, odd_offset, BitVec.add_assoc]
  · exact bias
  · exact param1
  · exact param2
  · exact param3
  · exact head.sp.trans saved.stack

private def atSP (off : Word) : Tm := .rop .add (.var 2) (.lit off)
private def indexed (r : Nat) : Tm := .rop .add (.var r) (.rop .mul (.lit 8) (.var 39))

/-- Translate the suffix's exact slot effects to the terms used by the
nonoverlapping recurrent cut. -/
theorem slots_of_repack {ρ p : Env} {t v : State} (saved : RepackSaved ρ t)
    (head : PersonInitialMap.RepackedHead p t v)
    (filter : ρ.w 16 + 2#64 * (ρ.w 39 + 1#64) * ρ.w 31 = p.w 34) :
    ∀ q ∈ rightNestSpec.C.slotsL, q.2.1 = 8 ∧
      loadVal .ld v.mem (q.1.W (nextPairEnv ρ v)) = q.2.2.W (nextPairEnv ρ v) := by
  have stack := head.sp.trans saved.stack
  have bias := (head.keptArgs (24, 44) (by decide)).trans saved.bias
  intro q member
  change q ∈
    [(atSP 16, 8, .var 41), (atSP 24, 8, .var 31),
     (atSP 32, 8, .var 11), (atSP 40, 8, .var 12), (atSP 48, 8, .var 14),
     (atSP 56, 8, .rop .mul (.lit 2) (.var 31)), (atSP 64, 8, .var 41),
     (atSP 72, 8, .rop .add (.var 16) (.rop .mul (.rop .mul (.lit 2) (.var 39)) (.var 31))),
     (atSP 80, 8, .rop .add (.rop .add (.var 29) (.rop .mul (.lit 2) (.var 39))) (.lit 1)),
     (atSP 88, 8, .rop .mul (.lit 2) (.var 39)),
     (atSP 96, 8, .rop .add (indexed 17) (.lit 4)), (atSP 104, 8, indexed 17),
     (atSP 112, 8, .var 42), (atSP 120, 8, indexed 11), (atSP 128, 8, .var 30)] at member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl
  all_goals
    refine ⟨rfl, ?_⟩
    simp (config := { decide := true }) only [atSP, indexed, Tm.W_rop, Tm.W_var,
      Tm.W_lit, nextPairEnv, if_true, if_false, evalR, ← stack]
  · exact (head.copied 16 (by decide)).trans saved.pixels₁
  · exact (head.copied 24 (by decide)).trans saved.depth
  · exact (head.copied 32 (by decide)).trans saved.multiplier
  · exact (head.copied 40 (by decide)).trans saved.shift
  · exact (head.copied 48 (by decide)).trans saved.input
  · exact (head.copied 56 (by decide)).trans saved.twoDepth
  · exact (head.copied 64 (by decide)).trans saved.pixels₂
  · exact head.filterSlot.trans filter.symm
  · exact (head.copied 80 (by decide)).trans saved.output
  · exact (head.copied 88 (by decide)).trans saved.channel
  · rw [head.oddBiasSlot, bias, saved.channel, odd_offset, BitVec.add_assoc]
  · rw [head.evenBiasSlot, bias, saved.channel, pair_offset]
  · exact (head.copied 112 (by decide)).trans saved.chunks
  · rw [head.evenMultiplierSlot, saved.multiplier, saved.channel, pair_offset]
  · exact (head.copied 128 (by decide)).trans saved.channels

private def wordSlot (off : Word) : Tm :=
  .ld .ld rightNestSpec.C.memL (.rop .add (.var 2) (.lit off))

private def preservedSlots : List (Word × Tm) :=
  [(16, .var 41), (24, .var 31), (32, .var 11), (40, .var 12), (48, .var 14),
   (56, .rop .mul (.lit 2) (.var 31)), (64, .var 41), (112, .var 42), (128, .var 30)]

private def oldSlots : List (Word × Tm) := preservedSlots ++
  [(72, .rop .add (.var 16) (.rop .mul (.rop .mul (.lit 2) (.var 39)) (.var 31))),
   (80, .rop .add (.rop .add (.var 29) (.rop .mul (.lit 2) (.var 39))) (.lit 1)),
   (88, .rop .mul (.lit 2) (.var 39))]

private theorem oldSlotChecks : oldSlots.all (fun sl =>
    (norm (wordSlot sl.1) == norm sl.2) && decide (sl.1.toNat + 8 ≤ 136)) = true :=
  by decide +kernel

private theorem preservedSlotChecks : preservedSlots.all (fun sl =>
    decide (sl.1.toNat + 8 ≤ 80 ∨ 96 ≤ sl.1.toNat)) = true := by decide

/-- Read a selected slot at the actual end of the two output stores.
Its cut value survives because the output misses the stack. -/
theorem pair_saved_word {ρ : Env} {N k : Nat} {s u : State}
    (atCut : RightCutAt ρ N k s) (visit : RightCellReplay.PairFinished s u)
    (regs : RightCellReplay.Advance.Registers s u)
    (cells : 2384 ≤ (Person.ConvNest.c0R.W ρ - ρ.w 2).toNat ∧
      2384 ≤ (Person.ConvNest.c1R.W ρ - ρ.w 2).toNat)
    {q : Word × Tm} (member : q ∈ oldSlots) :
    loadVal .ld u.mem (u.reg 2 + q.1) = q.2.W ρ := by
  have oldRegs := atCut.cut.2.2.2.2.2.2.1
  have sp : s.reg 2 = ρ.w 2 := oldRegs (2, .var 2) (by decide +kernel)
  have keptSP : u.reg 2 = s.reg 2 := regs.1 2 (by decide)
  have odd : s.reg 23 = Person.ConvNest.c1R.W ρ :=
    oldRegs (23, Person.ConvNest.c1R) (by decide +kernel)
  have even : s.reg 23 - 1#64 = Person.ConvNest.c0R.W ρ := by
    rw [odd]
    simp only [Person.ConvNest.c0R, Person.ConvNest.c1R, Tm.W_rop, Tm.W_lit, evalR]
    bv_omega
  have pins := List.all_eq_true.mp oldSlotChecks q member
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at pins
  have wordEq : loadVal .ld u.mem (u.reg 2 + q.1) =
      loadVal .ld s.mem (s.reg 2 + q.1) := by
    rw [keptSP]
    apply NoCompiler.Rel.loadVal_congr .ld
    apply Shared.readLE_congr
    intro i hi
    change i < 8 at hi
    apply right_visit_scratch (s := s) (u := u) visit
      (by rw [even, sp]; exact cells.1) (by rw [odd, sp]; exact cells.2)
    change ((s.reg 2 + q.1 + BitVec.ofNat 64 i) - (s.reg 2 - 0#64)).toNat < 2384
    have address : s.reg 2 + q.1 + BitVec.ofNat 64 i - (s.reg 2 - 0#64) =
        q.1 + BitVec.ofNat 64 i := by bv_omega
    rw [address, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2 ^ 64)]
    omega
  have oldMem : s.mem = rightNestSpec.C.memL.M ρ := atCut.cut.2.2.2.2.2.2.2.2.1
  rw [wordEq, sp, oldMem]
  change (wordSlot q.1).W ρ = q.2.W ρ
  rw [← norm_W ρ (wordSlot q.1), pins.1, norm_W]

private theorem unchanged_slot_at_pack {u t : State}
    (args : RightCellReplay.NextPair.PackArguments u t) (off : Word)
    (outside : off.toNat + 8 ≤ 80 ∨ 96 ≤ off.toNat)
    (small : off.toNat + 8 ≤ 136) :
    loadVal .ld t.mem (t.reg 2 + off) = loadVal .ld u.mem (u.reg 2 + off) := by
  rw [args.stack, args.memory]
  apply NoCompiler.Rel.loadVal_congr .ld
  apply Shared.readLE_congr
  intro i hi
  change i < 8 at hi
  have index : (BitVec.ofNat 64 i).toNat = i := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rw [Shared.writeLE_other, Shared.writeLE_other]
  · change 8 ≤ (u.reg 2 + off + BitVec.ofNat 64 i - (u.reg 2 + 80#64)).toNat
    bv_omega
  · change 8 ≤ (u.reg 2 + off + BitVec.ofNat 64 i - (u.reg 2 + 88#64)).toNat
    bv_omega

end PersonScan.LinuxFinal
