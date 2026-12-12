import PersonScan.LeftNestCheck
import PersonScan.DisjointNestRule
open NoCompiler.ISA.RV64

/-! `visitsL` of `disjoint_nest_of_visits`: every original visit at rank `k < N` of the disjoint
cut reaches the next cut (or the exit), with the checked segment ends as the model. -/

namespace Person.Program.Linux
open NoCompiler NoCompiler.Rel NoCompiler.Rel.Reorder
open Person.Fast
open Person.Conv.FinalImage (cLc)
open Person.ConvHot (Drc)

/-- The left segment model: the checked segment ends of `leftNestReplay`. -/
abbrev leftModel (w : Nat → Word) : State → State → Prop :=
  leftNestReplay.SegEnd PairCellReorder.mach NoCompiler.ISA.RV64.Rel.Lowered.isa DisjointLeftVisit.segmentDec cLc Drc w

theorem visits_left (w : Nat → Word) (N : Nat) :
    Visits DisjointLeftVisit.spec cLc w N (leftModel w) := by
  intro k u n sf inv bound run
  obtain ⟨u', m, less, tail, steps, frame, seg, next, exit⟩ :=
    left_nest_visit_of_check left_nest_check inv bound run
  exact ⟨u', m, less, tail, steps, ⟨steps, frame, seg⟩, next, exit⟩

#print axioms visits_left

end Person.Program.Linux
