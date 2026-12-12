import Person.Conv.FastPath.Prelude.FirstCellLayout
open NoCompiler.ISA.RV64

/-! Interpret the first-cell cut using the shared block variables and
the concrete values saved by the two candidate preludes. -/
namespace Person.Fast.FirstCellEnv
open NoCompiler NoCompiler.Rel NoCompiler.Rel.Gen NoCompiler.ISA.RV64.Rel.Gen NoCompiler.Rel.Reorder
open Person.Conv.FastPath.Prelude.InitialMap (Ready RankZero)
open FirstCellLayout (cut machine)

def headEnv (w : Nat → Word) (v : State) : Env where
  w i :=
    if i < 32 then w i
    else if i = 41 then v.reg 20
    else if i = 42 then loadVal .ld v.mem (v.reg 2 + 112)
    else 0#64
  h _ _ := 0
  m _ := v.mem
  u := machine.uf

theorem shared {w : Nat → Word} {v : State} {i : Nat} (small : i < 32) :
    (headEnv w v).w i = w i := by simp [headEnv, small]

/-- The shared words carried from the checked entry to the pack cut.
The suffix supplies the derived even/odd pointers independently. -/
structure EntryValues (w : Nat → Word) (t v : State) (p : Env) : Prop where
  stack : w 2 = v.reg 2
  input : loadVal .ld t.mem (t.reg 2 + 48) = w 14
  output : loadVal .ld t.mem (t.reg 2 + 80) = w 29 + 1
  shift : loadVal .ld t.mem (t.reg 2 + 40) = w 12
  multiplier : loadVal .ld t.mem (t.reg 2 + 32) = w 11
  bias : v.reg 24 = w 17
  parameter1 : v.reg 25 = w 13
  parameter2 : v.reg 27 = w 15
  parameter3 : v.reg 9 = w 10
  depth : p.w 35 = w 31
  depthSlot : loadVal .ld t.mem (t.reg 2 + 24) = w 31
  twoDepth : loadVal .ld t.mem (t.reg 2 + 56) = 2 * w 31
  pixels : loadVal .ld t.mem (t.reg 2 + 64) = v.reg 20
  channels : loadVal .ld t.mem (t.reg 2 + 128) = w 30
  filter : p.w 34 = w 16

theorem regs_of_entry {w : Nat → Word} {p : Env} {t v : State}
    (rank : RankZero p t v) (pins : EntryValues w t v p) :
    ∀ q ∈ cut.regsL, Rel.regN v q.1.val = q.2.W (headEnv w v) := by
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
      headEnv, Rel.regN, dite_true, Nat.reduceLT, if_true, if_false, BitVec.mul_zero, BitVec.zero_mul,
      BitVec.add_zero, BitVec.sub_zero, pins.stack]
  · exact rank.input.trans pins.input
  · exact rank.oddOutput.trans pins.output
  · exact rank.depth.trans pins.depth
  · exact rank.evenShift.trans pins.shift
  · exact rank.oddShift.trans (congrArg (· + 4) pins.shift)
  · exact rank.oddMultiplier.trans (congrArg (· + 4) pins.multiplier)
  · exact pins.bias
  · exact pins.parameter1
  · exact pins.parameter2
  · exact pins.parameter3

private def atSP (off : Word) : Tm := .rop .add (.var 2) (.lit off)
private def indexed (r : Nat) : Tm := .rop .add (.var r) (.rop .mul (.lit 8) (.var 39))

theorem slots_of_entry {w : Nat → Word} {p : Env} {t v : State}
    (ready : Ready p t) (rank : RankZero p t v) (pins : EntryValues w t v p) :
    ∀ q ∈ cut.slotsL, q.2.1 = 8 ∧ loadVal .ld v.mem (q.1.W (headEnv w v)) = q.2.2.W (headEnv w v) := by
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
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    refine ⟨rfl, ?_⟩
    simp (config := { decide := true }) only [atSP, indexed, Tm.W_var, Tm.W_rop, Tm.W_lit,
      evalR, headEnv, Nat.reduceLT, if_true, if_false, BitVec.mul_zero, BitVec.zero_mul,
      BitVec.add_zero, pins.stack]
  · exact (rank.copied 16 (by decide)).trans rank.remainingPixels.symm
  · exact (rank.copied 24 (by decide)).trans pins.depthSlot
  · exact (rank.copied 32 (by decide)).trans pins.multiplier
  · exact (rank.copied 40 (by decide)).trans pins.shift
  · exact (rank.copied 48 (by decide)).trans pins.input
  · exact (rank.copied 56 (by decide)).trans pins.twoDepth
  · exact (rank.copied 64 (by decide)).trans pins.pixels
  · exact rank.filterSlot.trans pins.filter
  · exact (rank.copied 80 (by decide)).trans pins.output
  · exact (rank.copied 88 (by decide)).trans ready.pairZero
  · exact rank.oddBiasSlot.trans (congrArg (· + 4) pins.bias)
  · exact rank.evenBiasSlot.trans pins.bias
  · exact rank.evenMultiplierSlot.trans pins.multiplier
  · exact (rank.copied 128 (by decide)).trans pins.channels

theorem initial_inv {w : Nat → Word} {p : Env} {t v : State}
    (ready : Ready p t) (rank : RankZero p t v) (pins : EntryValues w t v p)
    (facts : ∀ f ∈ cut.facts, f.B (headEnv w v) = true)
    (link : aligned (w 1) 4) :
    ∃ N, 0 < N ∧ FirstCellLayout.spec.Inv machine NoCompiler.ISA.RV64.Rel.Lowered.isa w N 0 v :=
  FirstCellLayout.initial_inv ready rank rfl (regs_of_entry rank pins)
    (slots_of_entry ready rank pins) facts link rfl (fun _ hi => shared hi)

#print axioms initial_inv
end Person.Fast.FirstCellEnv
