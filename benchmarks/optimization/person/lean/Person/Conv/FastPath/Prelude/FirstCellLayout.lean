import Person.Conv.FastPath.Right.OutputZoneRows
import Person.Conv.FastPath.Prelude.RightRankZero
import Person.Conv.FastPath.Epilogue
open NoCompiler.ISA.RV64

/-! Output placement for the candidate cut. The placement facts refer to
the actual byte spans of the output and of the block's stack allocation. -/
namespace Person.Conv.FastPath.Prelude.FirstCellLayout
open Person.Fast
open NoCompiler NoCompiler.Rel NoCompiler.Rel.Gen NoCompiler.ISA.RV64.Rel.Gen NoCompiler.Rel.Reorder
open Person.ConvNest

def orderedOutput : Tm :=
  .bnot (.br .bltu (.var 2) (.rop .add oT lT))

def strictOutputEnd : Tm := .bnot (.br .bltu (.rop .add oT lT) oT)

def outputNoWrap : Tm := orT (NLemma.leT oT (.rop .add oT lT))
  (eqT (.rop .add oT lT) (.lit 0))

def cutFacts : List Tm :=
  PairCellRightFrame.cutFacts.filter (fun f => f != orderedOutput && f != strictOutputEnd) ++
    outputNoWrap :: Person.Conv.FastPath.Right.OutputZoneRows.gapFacts

def cut : Cut := { Person.Generated.Replay.Right.replaySpec.C with facts := cutFacts }

theorem old_order_removed : orderedOutput ∉ cut.facts := by decide +kernel

theorem strict_output_end_removed : strictOutputEnd ∉ cut.facts := by decide +kernel

/-- The output can end exactly at the address limit. The two modular
distances still characterize the output/frame nonoverlap at that boundary. -/
theorem layout_of_disjoint {ρ : Env}
    (outNoWrap : (ρ.w 29).toNat + (lT.W ρ).toNat ≤ 2 ^ 64)
    (nonempty : 0 < (lT.W ρ).toNat)
    (disjoint : ∀ x, (⟨ρ.w 29, (lT.W ρ).toNat⟩ : Region).mem x →
      ¬ (⟨ρ.w 2, 2384⟩ : Region).mem x) :
    ∀ f ∈ outputNoWrap :: Person.Conv.FastPath.Right.OutputZoneRows.gapFacts, f.B ρ = true := by
  have ⟨room, size⟩ := Person.Conv.Arithmetic.OutputGaps.gaps_of_disjoint nonempty disjoint
  intro f hf
  simp only [Person.Conv.FastPath.Right.OutputZoneRows.gapFacts, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl
  · rw [outputNoWrap, orT_B, Bool.or_eq_true]
    by_cases below : (ρ.w 29).toNat + (lT.W ρ).toNat < 2 ^ 64
    · left
      rw [NLemma.leT_B]
      apply decide_eq_true
      change (ρ.w 29).toNat ≤ (ρ.w 29 + lT.W ρ).toNat
      rw [BitVec.toNat_add, Nat.mod_eq_of_lt below]
      omega
    · right
      rw [eqT_B]
      apply beq_iff_eq.mpr
      change ρ.w 29 + lT.W ρ = 0#64
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, show (ρ.w 29).toNat + (lT.W ρ).toNat = 2 ^ 64 by omega]
      decide
  · rw [NLemma.leT_B]
    exact decide_eq_true room
  · rw [NLemma.leT_B]
    exact decide_eq_true size

theorem coordinates_of_cut {ρ : Env} (facts : ∀ f ∈ cut.facts, f.B ρ = true) :
    (factsPath Person.Conv.FastPath.Right.OutputZoneRows.coordinateFacts).Holds ρ := by
  have all : (factsPath cut.facts).Holds ρ := factsPath_holds facts
  have subset : (factsPath Person.Conv.FastPath.Right.OutputZoneRows.coordinateFacts).all
      (fun f => (factsPath cut.facts).contains f) = true := by decide +kernel
  intro f hf
  exact all f (List.contains_iff_mem.mp (List.all_eq_true.mp subset f hf))

theorem cut_cells_outside {ρ : Env} (facts : ∀ f ∈ cut.facts, f.B ρ = true) :
    2384 ≤ (c0R.W ρ - ρ.w 2).toNat ∧ 2384 ≤ (c1R.W ρ - ρ.w 2).toNat := by
  apply Person.Conv.FastPath.Right.OutputZoneRows.cells_outside_of_gaps (coordinates_of_cut facts)
  apply factsPath_holds
  exact fun f hf => facts f (List.mem_append_right _ (List.mem_cons_of_mem _ hf))

/-- Layout facts mention only shared block words, so changing the
iteration counters and the backing memory preserves them. -/
theorem placement_stable {a b : Env} (fixed : ∀ i, i < 32 → a.w i = b.w i)
    (atHead : ∀ f ∈ outputNoWrap :: Person.Conv.FastPath.Right.OutputZoneRows.gapFacts, f.B a = true) :
    ∀ f ∈ outputNoWrap :: Person.Conv.FastPath.Right.OutputZoneRows.gapFacts, f.B b = true := by
  have static : (outputNoWrap :: Person.Conv.FastPath.Right.OutputZoneRows.gapFacts).all (Tm.pure 32) = true := by
    decide +kernel
  intro f member
  unfold Tm.B
  rw [← pure_eval fixed f (List.all_eq_true.mp static f member)]
  exact atHead f member

/-- Every packed byte lies inside the block frame and beyond the
ordinary scratch. The two output cells need only miss that frame. -/
theorem packed_byte_separated_of_cells {ρ : Env}
    (outside : 2384 ≤ (Person.ConvNest.c0R.W ρ - ρ.w 2).toNat ∧
      2384 ≤ (Person.ConvNest.c1R.W ρ - ρ.w 2).toNat)
    {i : Word} (bound : i.toNat < 256) {j : Nat} (byte : j < 8) :
    let x := ρ.w 2 + 136#64 + 8#64 * i + BitVec.ofNat 64 j
    ¬ (zoneR (ρ.w NoCompiler.ISA.RV64.Rel.Lowered.isa.sp) 0 136).mem x ∧
      (∀ c ∈ [c0R, c1R], c.W ρ ≠ x) := by
  let x := ρ.w 2 + 136#64 + 8#64 * i + BitVec.ofNat 64 j
  change ¬ (zoneR (ρ.w NoCompiler.ISA.RV64.Rel.Lowered.isa.sp) 0 136).mem x ∧ ∀ c ∈ [c0R, c1R], c.W ρ ≠ x
  have offset : (136#64 + 8#64 * i + BitVec.ofNat 64 j).toNat = 136 + 8 * i.toNat + j := by
    simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
    change ((136 + (8 * i.toNat) % 2 ^ 64) % 2 ^ 64 + j % 2 ^ 64) % 2 ^ 64 = _
    rw [Nat.mod_eq_of_lt (by omega : 8 * i.toNat < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : 136 + 8 * i.toNat < 2 ^ 64),
      Nat.mod_eq_of_lt (a := j) (by omega), Nat.mod_eq_of_lt (by omega)]
  have relative : x - ρ.w 2 = 136#64 + 8#64 * i + BitVec.ofNat 64 j := by
    change (ρ.w 2 + 136#64 + 8#64 * i + BitVec.ofNat 64 j) - ρ.w 2 = _
    rw [BitVec.add_assoc (ρ.w 2) 136#64 (8#64 * i),
      BitVec.add_assoc (ρ.w 2), BitVec.add_comm (ρ.w 2), BitVec.add_sub_cancel]
  refine ⟨?_, ?_⟩
  · change ¬ (x - (ρ.w 2 - 0#64)).toNat < 136
    rw [BitVec.sub_zero, relative, offset]
    omega
  · intro c member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    have inside : (x - ρ.w 2).toNat < 2384 := by
      rw [relative, offset]
      omega
    rcases member with rfl | rfl
    · intro eq
      apply Nat.not_lt_of_ge outside.1
      simpa only [eq] using inside
    · intro eq
      apply Nat.not_lt_of_ge outside.2
      simpa only [eq] using inside

abbrev machine := Person.Conv.FastPath.Prelude.RightRankZero.mach

def spec : Spec := Person.Conv.FastPath.Prelude.RightRankZero.withFacts cutFacts

/-- Initialize the disjoint-layout cut from the replay's saved words
and the MapSpec postcondition. The repeated-cell rank is the same
expression as in the original certificate. -/
theorem initial_inv {w : Nat → Word} {p r : Env} {t v : State}
    (ready : Person.Conv.FastPath.Prelude.InitialMap.Ready p t) (rank : Person.Conv.FastPath.Prelude.InitialMap.RankZero p t v)
    (mem : r.m cut.mem = v.mem)
    (regs : ∀ q ∈ cut.regsL, Rel.regN v q.1.val = q.2.W r)
    (slots : ∀ q ∈ cut.slotsL, q.2.1 = 8 ∧ loadVal .ld v.mem (q.1.W r) = q.2.2.W r)
    (facts : ∀ f ∈ cut.facts, f.B r = true)
    (link : aligned (r.w 1) 4) (uf : r.u = machine.uf)
    (shared : ∀ i, i < 32 → r.w i = w i) :
    ∃ N, 0 < N ∧ spec.Inv machine NoCompiler.ISA.RV64.Rel.Lowered.isa w N 0 v := by
  apply Person.Conv.FastPath.Prelude.RightRankZero.inv_of_first_map_cell_with_facts ready rank mem regs slots facts _ link uf shared
  have subset : Person.Conv.FastPath.Prelude.RightRankZero.firstCellFacts.all (fun f => cut.facts.contains f) = true := by
    decide +kernel
  intro f hf
  exact facts f (List.contains_iff_mem.mp (List.all_eq_true.mp subset f hf))

/-- Populate the replacement facts from the actual byte intervals and
retain the generated arithmetic and operand facts at the replay cut. -/
theorem facts_of_ranges {ρ : Env}
    (other : ∀ f ∈ PairCellRightFrame.cutFacts, f ≠ orderedOutput → f ≠ strictOutputEnd → f.B ρ = true)
    (outNoWrap : (ρ.w 29).toNat + (lT.W ρ).toNat ≤ 2 ^ 64)
    (nonempty : 0 < (lT.W ρ).toNat)
    (disjoint : ∀ x, (⟨ρ.w 29, (lT.W ρ).toNat⟩ : Region).mem x →
      ¬ (⟨ρ.w 2, 2384⟩ : Region).mem x) :
    ∀ f ∈ cut.facts, f.B ρ = true := by
  intro f hf
  rcases List.mem_append.mp hf with kept | layout
  · have h := List.mem_filter.mp kept
    have flags := h.2
    simp only [Bool.and_eq_true] at flags
    exact other f h.1 (fun eq => by simp [eq] at flags) (fun eq => by simp [eq] at flags)
  · exact layout_of_disjoint outNoWrap nonempty disjoint f layout

#print axioms facts_of_ranges
#print axioms initial_inv
#print axioms layout_of_disjoint
#print axioms cut_cells_outside
end Person.Conv.FastPath.Prelude.FirstCellLayout

namespace Person.Conv.FastPath.Prelude.FirstCellLayout
open Person.Fast
open NoCompiler NoCompiler.Rel
open NoCompiler.ISA.RV64.Rel.Replacement.Congr (AgZ)

/-- The block SP and return link are shared by the original state and the
candidate data view because both are ordinary register observations. -/
theorem common_binding {l r : State} {Z : Word → Prop} {w : Nat → Word}
    (data : AgZ Z l r) (left : Person.ConvReorder.WB l w) :
    Person.ConvReorder.WB r w := by
  have sp : l.reg Reg.sp = r.reg Reg.sp := data.reg (some Reg.sp) rfl
  have link : l.reg Reg.ra = r.reg Reg.ra := data.reg (some Reg.ra) rfl
  change w 2 = r.reg 2 - 2384#64 ∧ w 1 = r.reg 1
  change w 2 = l.reg 2 - 2384#64 ∧ w 1 = l.reg 1 at left
  exact ⟨left.1.trans (congrArg (· - 2384#64) sp), left.2.trans link⟩

#print axioms common_binding
end Person.Conv.FastPath.Prelude.FirstCellLayout
