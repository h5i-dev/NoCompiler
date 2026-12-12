import Person.Fast.PackEntryInputs
open NoCompiler.ISA.RV64
open NoCompiler.ISA.RV64.Rel

/-! Read the values saved by the checked body prefix. The pixel countdown
uses the actual `maxu pixels 1` store and simplifies to the saved pixel
count only on the nonzero-height path. -/
namespace Person.Fast.PackSlots
open NoCompiler NoCompiler.Rel NoCompiler.Rel.Gen NoCompiler.ISA.RV64.Rel.Gen NoCompiler.Rel.Reorder

private def atSP (off : Word) : Tm := .rop .add (.var 2) (.lit off)
private def saved (o : Rel.Side) (off : Word) : Tm := nf (.ld .ld o.mem (atSP off))

private def hitsCountdown (o : Rel.Side) : Bool :=
  match saved o 16 with
  | .ld .ld (.st 8 _ a (.ite c yes no)) b =>
    (a == atSP 16) && (b == atSP 16) && (c == .br .beq no (.lit 0)) &&
      (yes == Tm.lit 1) && (no == saved o 64)
  | _ => false

private theorem savedPins : Person.Conv.FastPath.Prelude.InitialMap.bodyOuts.all (fun o =>
    if o.1.pc == some 0x10e3f0 then
      (get o.1 2 == .var 2) && (saved o.1 24 == get o.1 11) &&
      (saved o.1 32 == .var 11) && (saved o.1 40 == .var 12) &&
      (saved o.1 48 == .var 14) &&
      (saved o.1 56 == nf (.rop .mul (.lit 2) (get o.1 26))) &&
      (saved o.1 80 == .rop .add (.ld .ld (.mvar 0) (atSP 2304)) (.lit 1)) &&
      (saved o.1 128 == .ld .lw (.mvar 0) (.rop .add (.var 15) (.lit 4))) &&
      hitsCountdown o.1
    else true) = true := by decide +kernel

def parameterOffsets : List (Nat × Word) := [(9, 44), (25, 28), (27, 40)]

private def parameterSource (o : Rel.Side) (r : Nat) (off : Word) : Bool :=
  match get o r with
  | .ld .lw m a => (stackSt 136 m == some 0) && (a == .rop .add (.var 10) (.lit off))
  | _ => false

private theorem parameterPins : Person.Conv.FastPath.Prelude.InitialMap.bodyOuts.all (fun o =>
    if o.1.pc == some 0x10e3f0 then
      (get o.1 24 == .ld .ld (.mvar 0) (atSP 2288)) &&
      parameterOffsets.all (fun q => parameterSource o.1 q.1 q.2)
    else true) = true := by decide +kernel

structure Values (s t : State) : Prop where
  depth : loadVal .ld t.mem (t.reg 2 + 24) = t.reg 11
  multiplier : loadVal .ld t.mem (t.reg 2 + 32) = s.reg 11
  shift : loadVal .ld t.mem (t.reg 2 + 40) = s.reg 12
  input : loadVal .ld t.mem (t.reg 2 + 48) = s.reg 14
  twoDepth : loadVal .ld t.mem (t.reg 2 + 56) = 2 * t.reg 26
  pixels : loadVal .ld t.mem (t.reg 2 + 16) = loadVal .ld t.mem (t.reg 2 + 64)
  oddOutput : loadVal .ld t.mem (t.reg 2 + 80) = loadVal .ld s.mem (s.reg 2 + 2304) + 1
  channels : loadVal .ld t.mem (t.reg 2 + 128) = loadVal .lw s.mem (s.reg 15 + 4)
  bias : t.reg 24 = loadVal .ld s.mem (s.reg 2 + 2288)
  parameters : (s.reg 2).toNat + 136 < 2 ^ 64 →
    (∀ q ∈ parameterOffsets, ∀ i < 4, let x := s.reg 10 + q.2 + BitVec.ofNat 64 i
      x.toNat < (s.reg 2).toNat ∨ (s.reg 2).toNat + 136 ≤ x.toNat) →
    ∀ q ∈ parameterOffsets, Rel.regN t q.1 = loadVal .lw s.mem (s.reg 10 + q.2)
  scalars : s.reg 2 < 0x1000000000000000 →
    (∀ off ∈ [8#64, 12#64, 16#64], ∀ i < 4,
      let x := s.reg 13 + off + BitVec.ofNat 64 i
      x.toNat < (s.reg 2).toNat ∨ (s.reg 2).toNat + 136 ≤ x.toNat) →
    t.reg 16 = s.reg 16 ∧ t.reg 26 = loadVal .lw s.mem (s.reg 13 + 16) ∧
      loadVal .ld t.mem (t.reg 2 + 112) =
        (PackEntryInputs.chunkTerm (.lit (loadVal .lwu s.mem (s.reg 13 + 16)))).W (entryEnv s) ∧
      loadVal .ld t.mem (t.reg 2 + 64) =
        evalRW .mulw (loadVal .lw s.mem (s.reg 13 + 12)) (loadVal .lw s.mem (s.reg 13 + 8))

set_option maxHeartbeats 700000 in
/-- The checked RBody endpoint supplies the exact save operands later
consumed by the MapSpec and the first repeated cell. -/
theorem of_replay {s t : State} {o : Rel.Side × Path}
    (member : o ∈ Person.Conv.FastPath.Prelude.InitialMap.bodyOuts) (pc : o.1.pc = some 0x10e3f0)
    (rep : Rep Person.Conv.FastPath.Prelude.InitialMap.IM 1 (Gen.entryEnv (M := Person.Conv.FastPath.Prelude.InitialMap.IM) s) o.1 t)
    (height : Person.Conv.FastPath.Prelude.InitialMap.HasHeight (t.reg 2) t.mem) : Values s t := by
  let ρ := Gen.entryEnv (M := Person.Conv.FastPath.Prelude.InitialMap.IM) s
  have pins := List.all_eq_true.mp savedPins o member
  simp only [pc, beq_self_eq_true, ite_true, Bool.and_eq_true, beq_iff_eq] at pins
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨sp, depth⟩, mul⟩, shift⟩, input⟩, double⟩, out⟩, channels⟩, countdown⟩ := pins
  have st : t.reg 2 = s.reg 2 := by
    have h := rep.2.2.1 2 (by decide)
    rw [sp] at h
    exact h
  have memory : t.mem = o.1.mem.M ρ := rep.2.2.2.2.1
  have evalSaved (off : Word) : loadVal .ld t.mem (t.reg 2 + off) = (saved o.1 off).W ρ := by
    rw [memory, st, saved, nf_W]
    rfl
  have parms := List.all_eq_true.mp parameterPins o member
  simp only [pc, beq_self_eq_true, ite_true, Bool.and_eq_true, beq_iff_eq] at parms
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [evalSaved, depth]
    exact (rep.2.2.1 11 (by decide)).symm
  · rw [evalSaved, mul]
    rfl
  · rw [evalSaved, shift]
    rfl
  · rw [evalSaved, input]
    rfl
  · rw [evalSaved, double, nf_W]
    change 2#64 * (get o.1 26).W ρ = _
    rw [← rep.2.2.1 26 (by decide)]
    rfl
  · unfold hitsCountdown at countdown
    split at countdown
    · rename_i m a cond yes no b read
      simp only [Bool.and_eq_true, beq_iff_eq] at countdown
      obtain ⟨⟨⟨⟨aEq, bEq⟩, cEq⟩, yEq⟩, noEq⟩ := countdown
      have value : (saved o.1 64).W ρ ≠ 0#64 := by
        rw [← evalSaved]
        exact height
      rw [evalSaved, evalSaved, read, aEq, bEq, cEq, yEq, noEq]
      let pixel := (saved o.1 64).W ρ
      have word : (Tm.ite (.br .beq (saved o.1 64) (.lit 0)) (.lit 1) (saved o.1 64)).W ρ = pixel := by
        have test : ((saved o.1 64).W ρ == 0#64) = false := beq_eq_false_iff_ne.mpr value
        change (if ((saved o.1 64).W ρ == 0#64) = true then V.w 1 else
          (saved o.1 64).eval ρ).W = pixel
        rw [test]
        rfl
      change loadVal .ld
        (Machine.writeLE (m.M ρ) (s.reg 2 + 16#64)
          ((Tm.ite (.br .beq (saved o.1 64) (.lit 0)) (.lit 1) (saved o.1 64)).W ρ).toNat 8)
        (s.reg 2 + 16#64) = pixel
      rw [word]
      change BitVec.ofNat 64 (readLE (writeLE (m.M ρ) (s.reg 2 + 16#64) pixel.toNat 8)
        (s.reg 2 + 16#64) 8) = pixel
      rw [readLE_writeLE_same _ _ _ (by decide)]
      change BitVec.ofNat 64 (pixel.toNat % 2 ^ 64) = pixel
      rw [Nat.mod_eq_of_lt pixel.isLt, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    · cases countdown
  · rw [evalSaved, out]
    rfl
  · rw [evalSaved, channels]
    rfl

  · have r := rep.2.2.1 24 (by decide)
    rw [parms.1] at r
    exact r
  · intro nowrap outside q hq
    have source := List.all_eq_true.mp parms.2 q hq
    unfold parameterSource at source
    split at source
    · rename_i m a pin
      simp only [Bool.and_eq_true, beq_iff_eq] at source
      have small : q.1 < 32 := by
        have check : parameterOffsets.all (fun p => p.1 < 32) = true := by decide
        exact of_decide_eq_true (List.all_eq_true.mp check q hq)
      have reg := rep.2.2.1 q.1 small
      rw [pin, source.2] at reg
      refine reg.trans ?_
      change loadVal .lw (m.M ρ) (s.reg 10 + q.2) = _
      apply NoCompiler.Rel.loadVal_congr .lw
      apply Machine.readLE_congr
      intro i hi
      exact stackSt_M_outside (ρ := ρ) (outside q hq i hi) nowrap source.1
    · cases source
  · intro sp inputFields
    exact (PackEntryInputs.body_scalar_values sp inputFields member pc rep).2

/-- The zero-index map cut reads its count and filter from the same
registers used by the recorded body prelude. -/
theorem map_entry_arguments {p : Env} {t : State} (entry : Person.Conv.FastPath.Prelude.InitialMap.MapEntry p t) :
    t.reg 11 = p.w 35 ∧ t.reg 26 = p.w 35 ∧ t.reg 16 = p.w 34 := by
  obtain ⟨r, cut, _, _, _, zero, pin, _⟩ := entry.inv
  have regs := cut.2.2.2.2.2.2.1
  have count := regs (11, .rop .sub (.var 35) (.var 32)) (by decide)
  have depth := regs (26, .var 35) (by decide)
  have filter := regs (16, .var 34) (by decide)
  change t.reg 11 = r.w 35 - r.w 32 at count
  change t.reg 26 = r.w 35 at depth
  change t.reg 16 = r.w 34 at filter
  change r.w 32 = 0#64 + 0#64 at zero
  rw [zero, BitVec.add_zero, BitVec.sub_zero] at count
  exact ⟨count.trans (pin 35 (by decide)), depth.trans (pin 35 (by decide)),
    filter.trans (pin 34 (by decide))⟩

theorem ready_arguments {p : Env} {t : State} (ready : Person.Conv.FastPath.Prelude.InitialMap.Ready p t) :
    t.reg 11 = p.w 35 ∧ t.reg 26 = p.w 35 ∧ t.reg 16 = p.w 34 :=
  map_entry_arguments ready.toMapEntry

#print axioms ready_arguments
#print axioms of_replay
end Person.Fast.PackSlots
