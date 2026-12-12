import PersonScan.BodyEntryPins
import Person.Fast.FirstCellEnv
import Person.Conv.FastPath.Prelude.OutputCapability
import Person.Fast.FirstCellScalars
import Person.Fast.OperandGapFacts
import Person.Conv.FastPath.Right.DisjointVisit
import Person.Fast.DisjointLeftVisit
open NoCompiler.ISA.RV64
open NoCompiler.ISA.RV64.Rel

/-! Initialize the repeated-cell rule from the packed endpoint of the
candidate's Linux path. The two alternate map cuts are excluded by the
first-cell PC. -/
namespace Person.Program.Linux
open NoCompiler NoCompiler.Rel NoCompiler.Rel.Reorder NoCompiler.Deployment.Linux
open Person.Fast.PairCellRightSegment (spec)

theorem candidate_inv_from_head {v : State} {ρ : Env} {w : Nat → Word}
    (head : CandidateHead v) (pc : v.pc = 0x10e4a4#64)
    (mem : ρ.m spec.C.mem = v.mem)
    (regs : ∀ q ∈ spec.C.regsL, Rel.regN v q.1.val = q.2.W ρ)
    (slots : ∀ q ∈ spec.C.slotsL, q.2.1 = 8 ∧
      loadVal .ld v.mem (q.1.W ρ) = q.2.2.W ρ)
    (facts : ∀ f ∈ spec.C.facts, f.B ρ = true)
    (link : aligned (ρ.w 1) 4)
    (uf : ρ.u = Person.Conv.FastPath.Reorder.PairCell.mach.uf)
    (bind : ∀ i, i < 32 → ρ.w i = w i) :
    ∃ N, 0 < N ∧ spec.Inv Person.Conv.FastPath.Reorder.PairCell.mach NoCompiler.ISA.RV64.Rel.Lowered.isa w N 0 v := by
  rcases head with ⟨p, t, ready, rank⟩ | alternate
  · exact Person.Conv.FastPath.Prelude.RightRankZero.inv_of_first_map_cell ready rank mem regs slots facts link uf bind
  · rcases alternate with ended | skipped
    · rw [pc] at ended
      contradiction
    · rw [pc] at skipped
      contradiction

open Person.Conv.FastPath.Prelude.FirstCellLayout (cut orderedOutput strictOutputEnd)

theorem candidate_disjoint_inv_from_head {v : State} {ρ : Env} {w : Nat → Word}
    (head : CandidateHead v) (pc : v.pc = 0x10e4a4#64)
    (mem : ρ.m cut.mem = v.mem)
    (regs : ∀ q ∈ cut.regsL, Rel.regN v q.1.val = q.2.W ρ)
    (slots : ∀ q ∈ cut.slotsL, q.2.1 = 8 ∧ loadVal .ld v.mem (q.1.W ρ) = q.2.2.W ρ)
    (facts : ∀ f ∈ Person.Fast.PairCellRightFrame.cutFacts,
      f ≠ orderedOutput → f ≠ strictOutputEnd → f.B ρ = true)
    (outNoWrap : (ρ.w 29).toNat + (Person.ConvNest.lT.W ρ).toNat ≤ 2 ^ 64)
    (nonempty : 0 < (Person.ConvNest.lT.W ρ).toNat)
    (disjoint : ∀ x, (⟨ρ.w 29, (Person.ConvNest.lT.W ρ).toNat⟩ : Region).mem x →
      ¬ (⟨ρ.w 2, 2384⟩ : Region).mem x)
    (link : aligned (ρ.w 1) 4) (uf : ρ.u = Person.Conv.FastPath.Reorder.PairCell.mach.uf)
    (bind : ∀ i, i < 32 → ρ.w i = w i) :
    ∃ N, 0 < N ∧ Person.Conv.FastPath.Prelude.FirstCellLayout.spec.Inv
      Person.Conv.FastPath.Reorder.PairCell.mach NoCompiler.ISA.RV64.Rel.Lowered.isa w N 0 v := by
  rcases head with ⟨p, t, ready, rank⟩ | alternate
  · exact Person.Conv.FastPath.Prelude.FirstCellLayout.initial_inv ready rank mem regs slots
      (Person.Conv.FastPath.Prelude.FirstCellLayout.facts_of_ranges facts outNoWrap nonempty disjoint)
      link uf bind
  · rcases alternate with ended | skipped
    · rw [pc] at ended
      contradiction
    · rw [pc] at skipped
      contradiction

/-- Once the prelude identifies the cut coordinates, the typed call's
output capability supplies every output/stack geometry fact needed to
initialize the right invariant. -/
private theorem candidate_disjoint_inv_at_typed_cut {s v t : State} {p : Env} {w : Nat → Word}
    {T : Typed.TokEnv} {ι : Typed.Val} {F : Typed.TokFp}
    (ready : Person.Conv.FastPath.Prelude.InitialMap.Ready p t) (rank : Person.Conv.FastPath.Prelude.InitialMap.RankZero p t v)
    (pre : Person.Conv.FastPath.CandidatePre.σL.Pre T ι F s)
    (layout : ∀ c ∈ Person.Conv.FastPath.CandidatePre.σL.entryCaps, ∀ x, c.fp ι F x →
      ¬ (NoCompiler.ISA.RV64.Spec.stackRegion s 2384).mem x)
    (output : w 29 = Person.ConvGuard.outP s) (block : Person.ConvReorder.WB s w)
    (count : (w 3 * w 4 * w 30).toNat = Person.ConvGuard.H s *
      Person.ConvGuard.W s * Person.ConvGuard.OD s)
    (pins : Person.Fast.FirstCellEnv.EntryValues w t v p)
    (facts : ∀ f ∈ Person.Fast.PairCellRightFrame.cutFacts,
      f ≠ orderedOutput → f ≠ strictOutputEnd → f.B (Person.Fast.FirstCellEnv.headEnv w v) = true)
    (link : aligned (w 1) 4) :
    ∃ N, 0 < N ∧ Person.Conv.FastPath.Prelude.FirstCellLayout.spec.Inv
      Person.Conv.FastPath.Reorder.PairCell.mach NoCompiler.ISA.RV64.Rel.Lowered.isa w N 0 v := by
  let ρ := Person.Fast.FirstCellEnv.headEnv w v
  have outputPin : ρ.w 29 = Person.ConvGuard.outP s :=
    (Person.Fast.FirstCellEnv.shared (by decide)).trans output
  have stackPin : ρ.w 2 = s.reg 2 - 2384#64 :=
    (Person.Fast.FirstCellEnv.shared (by decide)).trans block.1
  have countPin : (Person.ConvNest.lT.W ρ).toNat =
      Person.ConvGuard.H s * Person.ConvGuard.W s * Person.ConvGuard.OD s := by
    rw [Person.ConvNest.lT_eq]
    change (ρ.w 3 * ρ.w 4 * ρ.w 30).toNat = _
    rw [show ρ.w 3 = w 3 from Person.Fast.FirstCellEnv.shared (by decide),
      show ρ.w 4 = w 4 from Person.Fast.FirstCellEnv.shared (by decide),
      show ρ.w 30 = w 30 from Person.Fast.FirstCellEnv.shared (by decide)]
    exact count
  obtain ⟨positive, noWrap, disjoint⟩ :=
    Person.Conv.FastPath.Prelude.OutputCapability.output_range_at_cut pre layout outputPin stackPin countPin
  exact Person.Fast.FirstCellEnv.initial_inv ready rank pins
    (Person.Conv.FastPath.Prelude.FirstCellLayout.facts_of_ranges facts noWrap positive disjoint) link

/-- Once the prelude identifies the cut coordinates, the typed call's
output capability supplies every output/stack geometry fact needed to
initialize the right invariant. -/
theorem candidate_disjoint_inv_from_typed_layout {s v : State} {w : Nat → Word}
    {T : Typed.TokEnv} {ι : Typed.Val} {F : Typed.TokFp}
    (head : CandidateHead v) (pc : v.pc = 0x10e4a4#64)
    (pre : Person.Conv.FastPath.CandidatePre.σL.Pre T ι F s)
    (layout : ∀ c ∈ Person.Conv.FastPath.CandidatePre.σL.entryCaps, ∀ x, c.fp ι F x →
      ¬ (NoCompiler.ISA.RV64.Spec.stackRegion s 2384).mem x)
    (output : w 29 = Person.ConvGuard.outP s) (block : Person.ConvReorder.WB s w)
    (count : (w 3 * w 4 * w 30).toNat = Person.ConvGuard.H s *
      Person.ConvGuard.W s * Person.ConvGuard.OD s)
    (pins : ∀ p t, Person.Conv.FastPath.Prelude.InitialMap.Ready p t → Person.Conv.FastPath.Prelude.InitialMap.RankZero p t v →
      Person.Fast.FirstCellEnv.EntryValues w t v p)
    (facts : ∀ f ∈ Person.Fast.PairCellRightFrame.cutFacts,
      f ≠ orderedOutput → f ≠ strictOutputEnd → f.B (Person.Fast.FirstCellEnv.headEnv w v) = true)
    (link : aligned (w 1) 4) :
    ∃ N, 0 < N ∧ Person.Conv.FastPath.Prelude.FirstCellLayout.spec.Inv
      Person.Conv.FastPath.Reorder.PairCell.mach NoCompiler.ISA.RV64.Rel.Lowered.isa w N 0 v := by
  rcases head with ⟨p, t, ready, rank⟩ | alternate
  · exact candidate_disjoint_inv_at_typed_cut ready rank pre layout output block count
      (pins p t ready rank) facts link
  · rcases alternate with ended | skipped
    · rw [pc] at ended
      contradiction
    · rw [pc] at skipped
      contradiction

/-- The right first-cell invariant uses the original block words: the
checked entry footprint provides their equality in the candidate view. -/
theorem candidate_disjoint_inv_from_agreed_entry {l r v : State} {Z : Word → Prop}
    {T : Typed.TokEnv} {ι : Typed.Val} {F : Typed.TokFp}
    (head : CandidateHead v) (pc : v.pc = 0x10e4a4#64)
    (entry : Entry Person.ConvHot.Drc Person.ConvHot.ec l)
    (pre : Person.Conv.FastPath.CandidatePre.σL.Pre T ι F l) (guard : Person.ConvGuard.Guard l)
    (data : NoCompiler.ISA.RV64.Rel.Replacement.Congr.AgZ Z l r)
    (reads : ∀ x, ((Person.Conv.FastPath.CandidatePre.σL.spec T).perm (ι, F) l).readable x → ¬ Z x)
    (layout : ∀ c ∈ Person.Conv.FastPath.CandidatePre.σL.entryCaps, ∀ x, c.fp ι F x →
      ¬ (NoCompiler.ISA.RV64.Spec.stackRegion l 2384).mem x)
    (pins : ∀ p t, Person.Conv.FastPath.Prelude.InitialMap.Ready p t → Person.Conv.FastPath.Prelude.InitialMap.RankZero p t v →
      Person.Fast.FirstCellEnv.EntryValues (Person.Fast.FirstCellInputs.blockWords r) t v p)
    (facts : ∀ f ∈ Person.Fast.PairCellRightFrame.cutFacts,
      f ≠ orderedOutput → f ≠ strictOutputEnd →
      f.B (Person.Fast.FirstCellEnv.headEnv (Person.Fast.FirstCellInputs.blockWords r) v) = true) :
    ∃ N, 0 < N ∧ Person.Conv.FastPath.Prelude.FirstCellLayout.spec.Inv Person.Conv.FastPath.Reorder.PairCell.mach
      NoCompiler.ISA.RV64.Rel.Lowered.isa (Person.Fast.FirstCellInputs.blockWords l) N 0 v := by
  have same := Person.Fast.FirstCellInputs.agree pre data reads
  rw [← same] at pins facts
  apply candidate_disjoint_inv_from_typed_layout head pc pre layout
    (Person.Fast.FirstCellInputs.output l) (Person.Fast.FirstCellInputs.bound l)
    (Person.Fast.FirstCellInputs.count guard) pins facts
  exact entry.retAligned

/-- Use the checked candidate body origin to instantiate the shared
registers and slots of the disjoint cut in the original ELF's valuation. -/
theorem candidate_disjoint_inv_from_origin {l r body v : State} {Z : Word → Prop}
    {T : Typed.TokEnv} {ι : Typed.Val} {F : Typed.TokFp}
    (origin : CandidateBodyOrigin body v) (pc : v.pc = 0x10e4a4#64)
    (entry : Entry Person.ConvHot.Drc Person.ConvHot.ec l)
    (patch : Person.ConvGuard.EndFacts r body)
    (pre : Person.Conv.FastPath.CandidatePre.σL.Pre T ι F l)
    (guardL : Person.ConvGuard.Guard l) (guardR : Person.ConvGuard.Guard r)
    (data : NoCompiler.ISA.RV64.Rel.Replacement.Congr.AgZ Z l r)
    (reads : ∀ x, ((Person.Conv.FastPath.CandidatePre.σL.spec T).perm (ι, F) l).readable x → ¬ Z x)
    (layout : ∀ c ∈ Person.Conv.FastPath.CandidatePre.σL.entryCaps, ∀ x, c.fp ι F x →
      ¬ (NoCompiler.ISA.RV64.Spec.stackRegion l 2384).mem x)
    (stackLo : 2384 ≤ (l.reg 2).toNat)
    (stackHi : (l.reg 2).toNat ≤ 0x1000000000000000)
    (facts : ∀ f ∈ Person.Fast.PairCellRightFrame.cutFacts.drop 18,
      f ≠ strictOutputEnd →
      f.B (Person.Fast.FirstCellEnv.headEnv (Person.Fast.FirstCellInputs.blockWords l) v) = true) :
    ∃ N, 0 < N ∧ Person.Conv.FastPath.Prelude.FirstCellLayout.spec.Inv Person.Conv.FastPath.Reorder.PairCell.mach
      NoCompiler.ISA.RV64.Rel.Lowered.isa (Person.Fast.FirstCellInputs.blockWords l) N 0 v := by
  have sp : l.reg 2 = r.reg 2 := by simpa [NoCompiler.ISA.RV64.Lowering.view] using data.reg (some 2) rfl
  have preR := Person.Conv.FastPath.CandidatePre.pre_agz T pre
    (fun c hc x hx => reads x (Person.Conv.FastPath.CandidatePre.fp_readable _ T hc hx)) data
  have layoutR : ∀ c ∈ Person.Conv.FastPath.CandidatePre.σL.entryCaps, ∀ x, c.fp ι F x →
      ¬ (NoCompiler.ISA.RV64.Spec.stackRegion r 2384).mem x := by
    simpa only [NoCompiler.ISA.RV64.Spec.stackRegion, ← sp] using layout
  obtain ⟨p, t, ready, rank, pins, pixels, chunks⟩ := candidate_entry_values origin pc patch preR guardR
    layoutR (sp ▸ stackLo) (sp ▸ stackHi)
  have same := Person.Fast.FirstCellInputs.agree pre data reads
  have arithmetic := Person.Fast.FirstCellScalars.arithmetic_rows guardR pixels chunks
    (sp ▸ stackLo) (sp ▸ stackHi)
  rw [← same] at pins arithmetic
  have allFacts : ∀ f ∈ Person.Fast.PairCellRightFrame.cutFacts,
      f ≠ orderedOutput → f ≠ strictOutputEnd →
      f.B (Person.Fast.FirstCellEnv.headEnv (Person.Fast.FirstCellInputs.blockWords l) v) = true := by
    intro f hf hOrd hEnd
    have member := hf
    rw [← List.take_append_drop 18 Person.Fast.PairCellRightFrame.cutFacts] at member
    rcases List.mem_append.mp member with h | h
    · exact arithmetic f (List.mem_filter.mpr ⟨h, bne_iff_ne.mpr hOrd⟩)
    · exact facts f h hEnd
  exact candidate_disjoint_inv_at_typed_cut ready rank pre layout
    (Person.Fast.FirstCellInputs.output l) (Person.Fast.FirstCellInputs.bound l)
    (Person.Fast.FirstCellInputs.count guardL) pins allFacts entry.retAligned

/-- The viewed left prelude and the physical right prelude start with the
same bytes. Their two actual write frames lie inside the comparison zone. -/
theorem heads_agree_in_candidate_data {entry patchState left right : State}
    (patch : Person.ConvGuard.EndFacts entry patchState)
    (frameL : ∀ x, ¬ (NoCompiler.ISA.RV64.Spec.stackRegion entry 352).mem x → left.mem x = entry.mem x)
    (frameR : NoCompiler.Machine.MemoryFrame [NoCompiler.ISA.RV64.Spec.stackRegion patchState 2288] patchState.mem right.mem) :
    ∀ x, ¬ Person.Conv.FastPath.Reorder.PairCell.originalCert.left.Z NoCompiler.ISA.RV64.Rel.Lowered.isa
      (Person.Fast.FirstCellInputs.blockWords entry) x → left.mem x = right.mem x := by
  have zone : ∀ x, Person.Conv.FastPath.Reorder.PairCell.originalCert.left.Z NoCompiler.ISA.RV64.Rel.Lowered.isa
      (Person.Fast.FirstCellInputs.blockWords entry) x ↔ (NoCompiler.ISA.RV64.Spec.stackRegion entry 2384).mem x := by
    intro x
    have same : Person.Conv.FastPath.Reorder.PairCell.originalCert.left.zone = 0 ∧
        Person.Conv.FastPath.Reorder.PairCell.originalCert.left.zoneHi = 2384 ∧ NoCompiler.ISA.RV64.Rel.Lowered.isa.sp = 2 := by
      decide +kernel
    rw [Reorder.Spec.Z, same.1, same.2.1, same.2.2]
    change (zoneR (Person.Fast.FirstCellInputs.blockWords entry 2) 0 2384).mem x ↔ _
    change ((x - (entry.reg 2 - 2384#64 - 0#64)).toNat < 2384) ↔
      (x - (entry.reg 2 - 2384#64)).toNat < 2384
    rw [BitVec.sub_zero]
  have inclusion : ∀ x, (NoCompiler.ISA.RV64.Spec.stackRegion entry 352).mem x → (NoCompiler.ISA.RV64.Spec.stackRegion entry 2384).mem x := by
    intro x hit
    change (x - (entry.reg 2 - 352#64)).toNat < 352 at hit
    change (x - (entry.reg 2 - 2384#64)).toNat < 2384
    have delta : x - (entry.reg 2 - 2384#64) = (x - (entry.reg 2 - 352#64)) + 2032#64 := by
      bv_omega
    rw [delta, BitVec.toNat_add]
    change ((x - (entry.reg 2 - 352#64)).toNat + 2032) % 2 ^ 64 < 2384
    omega
  intro x hx
  have outside : ¬ (NoCompiler.ISA.RV64.Spec.stackRegion entry 2384).mem x := fun h => hx ((zone x).mpr h)
  exact (frameL x (fun h => outside (inclusion x h))).trans
    ((candidate_frame_from_patch patch frameR x outside).symm)

/-- The existing kept-slot tables locate every saved read in the
allocation. Output separation follows from the actual byte ranges. -/
theorem kept_out_of_disjoint {ks : List (Tm × Tm)} {s : State} {w : Nat → Word}
    (shape : Person.ConvE2E.keptShape ks = true)
    (disjoint : ∀ x, Person.Conv.FastPath.Summary.InOut Person.Conv.FastPath.Reorder.PairCell.originalCert w x →
      ¬ (NoCompiler.ISA.RV64.Spec.stackRegion s 2384).mem x) :
    ∀ k ∈ ks, ∀ x, (x - k.1.W (Gen.entryEnv (M := NoCompiler.ISA.RV64.Rel.Lowered.mach) s)).toNat < 8 →
      ¬ Person.Conv.FastPath.Summary.InOut Person.Conv.FastPath.Reorder.PairCell.originalCert w x := by
  intro k hk x inSlot out
  have h := List.all_eq_true.mp shape k hk
  split at h
  · rename_i c heq
    rw [heq] at inSlot
    change (x - (s.reg 2 - c)).toNat < 8 at inSlot
    have bound : 8 ≤ c.toNat ∧ c.toNat ≤ 208 := of_decide_eq_true h
    apply disjoint x out
    change (x - (s.reg 2 - 2384#64)).toNat < 2384
    have eq : x - (s.reg 2 - 2384#64) = (x - (s.reg 2 - c)) + (2384#64 - c) := by
      bv_omega
    have le : c ≤ 2384#64 := BitVec.le_def.mpr (by change c.toNat ≤ 2384; omega)
    have d := BitVec.toNat_sub_of_le le
    rw [eq, BitVec.toNat_add, d]
    change ((x - (s.reg 2 - c)).toNat + (2384 - c.toNat)) % 2 ^ 64 < 2384
    omega
  · cases h

#print axioms kept_out_of_disjoint

#print axioms heads_agree_in_candidate_data

/-- The repeated right cut's arithmetic and actual memory separation. -/
def rightNestFacts : List Tm :=
  (Person.Fast.PairCellRightFrame.cutFacts.take 18).filter (· != orderedOutput) ++
    (Person.Conv.FastPath.Prelude.FirstCellLayout.outputNoWrap :: Person.Conv.FastPath.Right.OutputZoneRows.gapFacts) ++
    Person.Fast.OperandGapFacts.facts

def rightNestSpec : Spec := Person.Conv.FastPath.Prelude.RightRankZero.withFacts rightNestFacts

theorem right_nest_visit :
    rightNestSpec.visitOk NoCompiler.ISA.RV64.Rel.Lowered.isa Person.Conv.FastPath.Right.DisjointVisit.dec
      Person.Conv.FastPath.Reorder.PairCell.originalCert.out Person.Conv.FastPath.Reorder.PairCell.originalCert.len
      Person.Conv.FastPath.Reorder.PairCell.originalCert.lim = true := by
  decide +kernel

/-- The actual candidate prelude supplies a rank-zero right invariant with
the same entry words as the original and with byte separation for all
the arrays and the stack. -/
theorem right_nest_head {l r body v : State} {Z : Word → Prop}
    {T : Typed.TokEnv} {ι : Typed.Val} {F : Typed.TokFp}
    (origin : CandidateBodyOrigin body v) (pc : v.pc = 0x10e4a4#64)
    (entry : Entry Person.ConvHot.Drc Person.ConvHot.ec l)
    (patch : Person.ConvGuard.EndFacts r body)
    (pre : Person.Conv.FastPath.CandidatePre.σL.Pre T ι F l)
    (guardR : Person.ConvGuard.Guard r)
    (data : NoCompiler.ISA.RV64.Rel.Replacement.Congr.AgZ Z l r)
    (reads : ∀ x, ((Person.Conv.FastPath.CandidatePre.σL.spec T).perm (ι, F) l).readable x → ¬ Z x)
    (layout : ∀ c ∈ Person.Conv.FastPath.CandidatePre.σL.entryCaps, ∀ x, c.fp ι F x →
      ¬ (NoCompiler.ISA.RV64.Spec.stackRegion l 2384).mem x)
    (stackLo : 2384 ≤ (l.reg 2).toNat)
    (stackHi : (l.reg 2).toNat ≤ 0x1000000000000000) :
    ∃ N, 0 < N ∧ rightNestSpec.Inv Person.Conv.FastPath.Reorder.PairCell.mach NoCompiler.ISA.RV64.Rel.Lowered.isa
      (Person.Fast.FirstCellInputs.blockWords l) N 0 v := by
  have sp : l.reg 2 = r.reg 2 := by simpa [NoCompiler.ISA.RV64.Lowering.view] using data.reg (some 2) rfl
  have preR := Person.Conv.FastPath.CandidatePre.pre_agz T pre
    (fun c hc x hx => reads x (Person.Conv.FastPath.CandidatePre.fp_readable _ T hc hx)) data
  have layoutR : ∀ c ∈ Person.Conv.FastPath.CandidatePre.σL.entryCaps, ∀ x, c.fp ι F x →
      ¬ (NoCompiler.ISA.RV64.Spec.stackRegion r 2384).mem x := by
    simpa only [NoCompiler.ISA.RV64.Spec.stackRegion, ← sp] using layout
  obtain ⟨p, t, ready, rank, pins, pixels, chunks⟩ := candidate_entry_values origin pc patch preR guardR
    layoutR (sp ▸ stackLo) (sp ▸ stackHi)
  let w := Person.Fast.FirstCellInputs.blockWords r
  let ρ := Person.Fast.FirstCellEnv.headEnv w v
  have arithmetic := Person.Fast.FirstCellScalars.arithmetic_rows guardR pixels chunks
    (sp ▸ stackLo) (sp ▸ stackHi)
  have arrays := Person.Fast.OperandGapFacts.of_entry (v := v) preR guardR
  have lens : (Person.ConvNest.lT.W ρ).toNat =
      Person.ConvGuard.H r * Person.ConvGuard.W r * Person.ConvGuard.OD r := by
    rw [Person.ConvNest.lT_eq]
    exact Person.Fast.FirstCellInputs.count guardR
  obtain ⟨positive, noWrap, disjoint⟩ := Person.Conv.FastPath.Prelude.OutputCapability.output_range_at_cut
    preR layoutR (show ρ.w 29 = Person.ConvGuard.outP r from rfl)
    (show ρ.w 2 = r.reg 2 - 2384#64 from rfl) lens
  have geometry := Person.Conv.FastPath.Prelude.FirstCellLayout.layout_of_disjoint noWrap positive disjoint
  have facts : ∀ f ∈ rightNestFacts, f.B ρ = true := by
    intro f hf
    rcases List.mem_append.mp hf with h | h
    · rcases List.mem_append.mp h with m | m
      · exact arithmetic f m
      · exact geometry f m
    · exact arrays f h
  have arith : ∀ f ∈ Person.Conv.FastPath.Prelude.RightRankZero.firstCellFacts, f.B ρ = true := by
    have sub : Person.Conv.FastPath.Prelude.RightRankZero.firstCellFacts.all (rightNestFacts.contains ·) = true := by
      decide +kernel
    intro f hf
    exact facts f (List.contains_iff_mem.mp (List.all_eq_true.mp sub f hf))
  have same := Person.Fast.FirstCellInputs.agree pre data reads
  exact Person.Conv.FastPath.Prelude.RightRankZero.inv_of_first_map_cell_with_facts ready rank rfl
    (Person.Fast.FirstCellEnv.regs_of_entry rank pins)
    (Person.Fast.FirstCellEnv.slots_of_entry ready rank pins) facts arith
    (by rw [← same]; exact entry.retAligned) rfl
    (fun i hi => (Person.Fast.FirstCellEnv.shared hi).trans ((congrFun same i).symm))

#print axioms right_nest_visit
#print axioms right_nest_head

private def leftHeadEnv (s v : State) : Env where
  w i := if i < 32 then Person.Fast.FirstCellInputs.blockWords s i
    else if i = 36 ∨ i = 37 ∨ i = 38 then Person.Fast.LeftSharedSlots.pointerWord s i else 0
  h _ _ := 0
  m _ := v.mem
  u := Person.Conv.FastPath.Reorder.PairCell.mach.uf

open Person.Fast.LeftGuardReplay in
private theorem left_head_regs {s v : State}
    (pointers : Person.Fast.LeftSharedSlots.Holds s v)
    (shape : InputShapeRegisters s v) (remaining : RemainingPins s v) :
    ∀ q ∈ Person.Fast.DisjointLeftVisit.spec.C.regsL, Rel.regN v q.1.val = q.2.W (leftHeadEnv s v) := by
  intro q h
  change q ∈ [(2, .rop .add (.var 2) (.lit 2032)), (9, .var 35), (28, .var 35),
    (8, .var 33), (20, .var 34), (22, .var 31), (26, .lit 128), (19, .lit 1),
    (24, .var 3), (25, .var 4), (7, .var 32), (15, .var 36)] at h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change v.reg 2 = (s.reg 2 - 2384#64) + 2032#64
    rw [pointers.sp]
    bv_omega
  · exact remaining.2.2 (9, 0) (by simp)
  · exact remaining.2.2 (28, 0) (by simp)
  · exact remaining.2.2 (8, 0) (by simp)
  · exact remaining.2.2 (20, 0) (by simp)
  · exact shape.2.2
  · exact remaining.2.2 (26, 128) (by simp)
  · exact remaining.2.2 (19, 1) (by simp)
  · exact shape.1
  · exact shape.2.1
  · exact remaining.2.2 (7, 0) (by simp)
  · exact remaining.2.2 (15, s.reg 15) (by simp)

def leftSlot (off : Nat) : Tm := .rop .add (.var 2) (.lit (BitVec.ofNat 64 (2032 + off)))

open Person.Fast.LeftGuardReplay in
private theorem left_head_slots {s v : State}
    (pointers : Person.Fast.LeftSharedSlots.Holds s v) (parameters : SavedParameters s v)
    (shape : SavedShape s v) (remaining : RemainingPins s v) :
    ∀ q ∈ Person.Fast.DisjointLeftVisit.spec.C.slotsL, q.2.1 = 8 ∧
      loadVal .ld v.mem (q.1.W (leftHeadEnv s v)) = q.2.2.W (leftHeadEnv s v) := by
  have addr (off : Nat) : (leftSlot off).W (leftHeadEnv s v) = v.reg 2 + BitVec.ofNat 64 off := by
    change (s.reg 2 - 2384#64) + BitVec.ofNat 64 (2032 + off) = _
    rw [pointers.sp, BitVec.ofNat_add]
    bv_omega
  intro q h
  change q ∈ [(leftSlot 8, 8, .lit 1), (leftSlot 16, 8, .lit 0), (leftSlot 24, 8, .lit 0),
    (leftSlot 32, 8, .lit 1), (leftSlot 40, 8, .var 3), (leftSlot 48, 8, .lit 0),
    (leftSlot 56, 8, .lit 1), (leftSlot 64, 8, .var 4), (leftSlot 72, 8, .var 30),
    (leftSlot 80, 8, .var 36), (leftSlot 88, 8, .var 14), (leftSlot 96, 8, .var 16),
    (leftSlot 104, 8, .var 37), (leftSlot 112, 8, .var 32), (leftSlot 120, 8, .var 29),
    (leftSlot 128, 8, .var 30), (leftSlot 136, 8, .var 38), (leftSlot 144, 8, .var 33),
    (leftSlot 152, 8, .var 34), (leftSlot 160, 8, .var 11), (leftSlot 168, 8, .var 12),
    (leftSlot 176, 8, .var 17), (leftSlot 184, 8, .var 13), (leftSlot 208, 8, .var 10),
    (leftSlot 216, 8, .var 15), (leftSlot 224, 8, .var 34), (leftSlot 240, 8, .lit 1)] at h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    refine ⟨rfl, ?_⟩
    simp only [addr]
  · exact shape.1
  · exact remaining.2.1 (16, 0) (by decide)
  · exact remaining.2.1 (24, 0) (by decide)
  · exact remaining.2.1 (32, 1) (by decide)
  · exact shape.2.1
  · exact remaining.2.1 (48, 0) (by decide)
  · exact remaining.2.1 (56, 1) (by decide)
  · exact shape.2.2.1
  · exact shape.2.2.2.1
  · exact pointers.saved (80, 36) (by decide)
  · exact pointers.saved (88, 14) (by decide)
  · exact pointers.saved (96, 16) (by decide)
  · exact pointers.saved (104, 37) (by decide)
  · exact remaining.2.1 (112, 0) (by decide)
  · exact pointers.saved (120, 29) (by decide)
  · exact shape.2.2.2.2.1
  · exact pointers.saved (136, 38) (by decide)
  · exact remaining.2.1 (144, 0) (by decide)
  · exact remaining.2.1 (152, 0) (by decide)
  · exact pointers.saved (160, 11) (by decide)
  · exact pointers.saved (168, 12) (by decide)
  · exact pointers.saved (176, 17) (by decide)
  · exact parameters (184, 28) (by decide)
  · exact parameters (208, 44) (by decide)
  · exact parameters (216, 40) (by decide)
  · exact remaining.2.1 (224, 0) (by decide)
  · exact shape.2.2.2.2.2

/-- The original loop's trip count uses the actual saved dimensions at
its first cell. This count is the output length in the common valuation. -/
theorem left_nest_count {s u : State}
    (guard : Person.ConvGuard.Guard s)
    (shape : Person.Fast.LeftGuardReplay.SavedShape s u) :
    let w := Person.Fast.FirstCellInputs.blockWords s
    let N := (Person.Conv.FastPath.Reorder.PairCell.originalCert.left.N.eval (Rel.regN u) u.mem w).toNat
    0 < N ∧ N = Person.ConvGuard.H s * Person.ConvGuard.W s * Person.ConvGuard.OD s := by
  obtain ⟨_, h, width, _, channels, _⟩ := shape
  obtain ⟨h0, _, w0, _, _, _, _, od0, _, _⟩ := (Person.ConvGuard.spec_of_guard s guard).bounds
  let w := Person.Fast.FirstCellInputs.blockWords s
  change 0 < (loadVal .ld u.mem (u.reg 2 + 40#64) *
    loadVal .ld u.mem (u.reg 2 + 64#64) * loadVal .ld u.mem (u.reg 2 + 128#64)).toNat ∧ _
  have count := Person.Fast.FirstCellInputs.count guard
  constructor
  · rw [h, width, channels, count]
    exact Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
  · change (loadVal .ld u.mem (u.reg 2 + 40#64) *
      loadVal .ld u.mem (u.reg 2 + 64#64) * loadVal .ld u.mem (u.reg 2 + 128#64)).toNat = _
    rw [h, width, channels, count]

#print axioms left_nest_count

open Person.Fast.LeftGuardReplay in
/-- Assemble the original cut from the bounds and the actual saved
registers and slots of the guarded ELF replay. -/
theorem left_nest_head_of_facts {s v : State}
    (entry : Entry Person.ConvHot.Drc Person.ConvHot.ec s) (guard : Person.ConvGuard.Guard s)
    (pc : v.pc = 0x8d69c)
    (zero : ∀ w : Nat → Word, Person.Generated.Replay.Certificate.replayCert.R.left.rank.eval (Rel.regN v) v.mem w = 0)
    (pointers : Person.Fast.LeftSharedSlots.Holds s v)
    (parameters : SavedParameters s v) (inputs : InputShapeRegisters s v)
    (shape : SavedShape s v) (remaining : RemainingPins s v)
    (facts : ∀ f ∈ Person.Fast.DisjointLeftVisit.spec.C.facts, f.B (leftHeadEnv s v) = true) :
    ∃ N, 0 < N ∧ Person.Fast.DisjointLeftVisit.spec.Inv Person.Conv.FastPath.Reorder.PairCell.mach
      NoCompiler.ISA.RV64.Rel.Lowered.isa (Person.Fast.FirstCellInputs.blockWords s) N 0 v := by
  let S := Person.Fast.DisjointLeftVisit.spec
  let ρ := leftHeadEnv s v
  have regs := left_head_regs pointers inputs remaining
  have slots := left_head_slots pointers parameters shape remaining
  have memory := Person.Conv.FastPath.Prelude.RightRankZero.cutMem_of_reads
    (r := ρ) (mv := S.C.mem) (m := v.mem) rfl slots
  have cut : Gen.CutHolds (M := Person.Conv.FastPath.Reorder.PairCell.mach) NoCompiler.ISA.RV64.Rel.Lowered.isa.ra S.C ρ
      (ρ.w NoCompiler.ISA.RV64.Rel.Lowered.isa.ra) v v :=
    ⟨pc, pc, remaining.1, remaining.1, trivial, trivial,
      regs, regs, memory.symm, memory.symm, facts⟩
  have rank : (S.rank.eval (Rel.regN v) v.mem ρ.w).toNat = 0 := by
    change (Person.Generated.Replay.Certificate.replayCert.R.left.rank.eval (Rel.regN v) v.mem ρ.w).toNat = 0
    rw [zero]
    rfl
  have count := (left_nest_count guard shape).1
  have positive : 0 < (S.N.eval (Rel.regN v) v.mem ρ.w).toNat := count
  refine ⟨_, positive, ρ, cut, entry.retAligned, rfl, ?_, rank, rfl, ?_⟩
  · intro i hi
    change (if i < 32 then Person.Fast.FirstCellInputs.blockWords s i else _) = _
    exact if_pos hi
  · intro b hb
    change b ∈ [] at hb
    cases hb

#print axioms left_nest_head_of_facts

set_option maxHeartbeats 750000 in
private theorem left_value_facts {s v : State} {T : Typed.TokEnv} {ι : Typed.Val} {F : Typed.TokFp}
    (pre : Person.Conv.FastPath.CandidatePre.σL.Pre T ι F s) (guard : Person.ConvGuard.Guard s)
    (frame : ∀ x, ¬ (NoCompiler.ISA.RV64.Spec.stackRegion s 352).mem x → v.mem x = s.mem x)
    (stackLo : 2384 ≤ (s.reg 2).toNat) (stackHi : (s.reg 2).toNat ≤ 0x1000000000000000) :
    ∀ f ∈ Person.Fast.DisjointLeftVisit.valueFacts, f.B (leftHeadEnv s v) = true := by
  let ρ := leftHeadEnv s v
  let w := Person.Fast.FirstCellInputs.blockWords s
  let H := Person.ConvGuard.H s
  let W := Person.ConvGuard.W s
  let D := Person.ConvGuard.D s
  let OD := Person.ConvGuard.OD s
  have guardFacts := Person.ConvGuard.spec_of_guard s guard
  obtain ⟨h0, h1, w0, w1, d0, d1, d8, od0, od1, od2⟩ := guardFacts.bounds
  change 1 ≤ H at h0
  change H ≤ 128 at h1
  change 1 ≤ W at w0
  change W ≤ 128 at w1
  change 1 ≤ D at d0
  change D ≤ 256 at d1
  change D % 8 = 0 at d8
  change 1 ≤ OD at od0
  change OD ≤ 256 at od1
  change OD % 2 = 0 at od2
  have sameRead {a : Word} (outside : ∀ i < 4, ¬ (NoCompiler.ISA.RV64.Spec.stackRegion s 352).mem (a + BitVec.ofNat 64 i)) :
      loadVal .lw v.mem a = loadVal .lw s.mem a := by
    apply NoCompiler.Rel.loadVal_congr .lw
    exact Machine.readLE_congr (fun i hi => frame _ (outside i hi))
  have inRead (off : Nat) (fits : off + 4 ≤ 24) :
      loadVal .lw v.mem (s.reg 13 + BitVec.ofNat 64 off) = loadVal .lw s.mem (s.reg 13 + BitVec.ofNat 64 off) :=
    sameRead (fun i hi => (Person.Fast.LeftTypedHead.shape_bytes_outside pre off i (by omega)).2.1)
  have filterRead (off : Nat) (fits : off + 4 ≤ 24) :
      loadVal .lw v.mem (s.reg 15 + BitVec.ofNat 64 off) = loadVal .lw s.mem (s.reg 15 + BitVec.ofNat 64 off) :=
    sameRead (fun i hi => (Person.Fast.LeftTypedHead.shape_bytes_outside pre off i (by omega)).2.2)
  have outRead (off : Nat) (fits : off + 4 ≤ 24) :
      loadVal .lw v.mem (Person.ConvGuard.oshP s + BitVec.ofNat 64 off) =
        loadVal .lw s.mem (Person.ConvGuard.oshP s + BitVec.ofNat 64 off) :=
    sameRead (fun i hi => (Person.Fast.LeftTypedHead.shape_bytes_outside pre off i (by omega)).1)
  obtain ⟨_, filter8, filter12, filter16, _, out8, out12, out16⟩ := guardFacts.shapes
  have smallWord (x : BitVec 32) (small : x.toNat ≤ 256) :
      x.signExtend 64 = BitVec.ofNat 64 x.toNat := by
    have msb : x.msb = false := BitVec.msb_eq_false_iff_two_mul_lt.mpr (by omega)
    rw [BitVec.signExtend_eq_setWidth_of_msb_false msb]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  have in8 : loadVal .lw v.mem (s.reg 13 + 8#64) = w 3 := by
    have rd := inRead 8 (by decide)
    rw [rd, Person.ConvGuard.lw_eq]
    exact smallWord _ (by change H ≤ 256; omega)
  have in12 : loadVal .lw v.mem (s.reg 13 + 12#64) = w 4 := by
    have rd := inRead 12 (by decide)
    rw [rd, Person.ConvGuard.lw_eq]
    exact smallWord _ (by change W ≤ 256; omega)
  have in16 : loadVal .lw v.mem (s.reg 13 + 16#64) = w 31 := by
    have rd := inRead 16 (by decide)
    rw [rd, Person.ConvGuard.lw_eq]
    exact smallWord _ d1
  have f8 : loadVal .lw v.mem (s.reg 15 + 8#64) = 1 := by
    have rd := filterRead 8 (by decide)
    change Person.ConvGuard.r32 s.mem (s.reg 15 + 8#64) = 1 at filter8
    rw [rd, Person.ConvGuard.lw_eq, filter8]
    rfl
  have f12 : loadVal .lw v.mem (s.reg 15 + 12#64) = 1 := by
    have rd := filterRead 12 (by decide)
    change Person.ConvGuard.r32 s.mem (s.reg 15 + 12#64) = 1 at filter12
    rw [rd, Person.ConvGuard.lw_eq, filter12]
    rfl
  have f16 : loadVal .lw v.mem (s.reg 15 + 16#64) = w 31 := by
    have rd := filterRead 16 (by decide)
    change Person.ConvGuard.r32 s.mem (s.reg 15 + 16#64) =
      Person.ConvGuard.r32 s.mem (s.reg 13 + 16#64) at filter16
    rw [rd, Person.ConvGuard.lw_eq, filter16]
    exact smallWord _ d1
  have o8 : loadVal .lw v.mem (Person.ConvGuard.oshP s + 8#64) = w 3 := by
    have rd := outRead 8 (by decide)
    rw [rd, Person.ConvGuard.lw_eq, out8]
    exact smallWord _ (by change H ≤ 256; omega)
  have o12 : loadVal .lw v.mem (Person.ConvGuard.oshP s + 12#64) = w 4 := by
    have rd := outRead 12 (by decide)
    rw [rd, Person.ConvGuard.lw_eq, out12]
    exact smallWord _ (by change W ≤ 256; omega)
  have o16 : loadVal .lw v.mem (Person.ConvGuard.oshP s + 16#64) = w 30 := by
    have rd := outRead 16 (by decide)
    rw [rd, Person.ConvGuard.lw_eq, out16]
    exact smallWord _ od1
  have dEven : w 31 &&& 7#64 = 0 := by
    apply BitVec.eq_of_toNat_eq
    change (BitVec.ofNat 64 D &&& 7#64).toNat = 0
    rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : D < 2^64)]
    change D &&& (2^3 - 1) = 0
    rw [Nat.and_two_pow_sub_one_eq_mod]
    exact d8
  have oEven : w 30 &&& 1#64 = 0 := by
    apply BitVec.eq_of_toNat_eq
    change (BitVec.ofNat 64 OD &&& 1#64).toNat = 0
    rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : OD < 2^64)]
    change OD &&& (2^1 - 1) = 0
    rw [Nat.and_two_pow_sub_one_eq_mod]
    exact od2
  have stack : (s.reg 2 - 2384#64).toNat < 0x1000000000000000 := by
    have fit : 2384#64 ≤ s.reg 2 := BitVec.le_def.mpr (by exact stackLo)
    rw [BitVec.toNat_sub_of_le fit]
    change (s.reg 2).toNat - 2384 < 0x1000000000000000
    omega
  let shapeWord := fun base off => Tm.ld .lw (.mvar 1) (.rop .add (.var base) (.lit off))
  intro f member
  change f ∈ [.br .beq (.var 32) (.lit 0), .br .bltu (.var 33) (.var 3), .br .bltu (.var 34) (.var 4),
    .br .bltu (.var 35) (.var 30), .br .beq (shapeWord 37 8) (.var 3), .br .beq (shapeWord 37 12) (.var 4),
    .br .beq (shapeWord 37 16) (.var 31), .br .beq (shapeWord 36 8) (.lit 1),
    .br .beq (shapeWord 36 12) (.lit 1), .br .beq (shapeWord 36 16) (.var 31),
    .br .beq (shapeWord 38 8) (.var 3), .br .beq (shapeWord 38 12) (.var 4),
    .br .beq (shapeWord 38 16) (.var 30),
    .bnot (.br .bltu (.var 3) (.lit 1)), .bnot (.br .bltu (.lit 128) (.var 3)),
    .bnot (.br .bltu (.var 4) (.lit 1)), .bnot (.br .bltu (.lit 128) (.var 4)),
    .bnot (.br .bltu (.var 30) (.lit 2)), .bnot (.br .bltu (.lit 256) (.var 30)),
    .bnot (.br .bltu (.var 31) (.lit 8)), .bnot (.br .bltu (.lit 256) (.var 31)),
    .br .beq (.rop .and (.var 31) (.lit 7)) (.lit 0),
    .br .beq (.rop .and (.var 30) (.lit 1)) (.lit 0),
    Person.Fast.DisjointLeftVisit.spSmall] at member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rfl
  · apply decide_eq_true
    change 0 < (BitVec.ofNat 64 H).toNat
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega
  · apply decide_eq_true
    change 0 < (BitVec.ofNat 64 W).toNat
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega
  · apply decide_eq_true
    change 0 < (BitVec.ofNat 64 OD).toNat
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega
  · exact beq_iff_eq.mpr in8
  · exact beq_iff_eq.mpr in12
  · exact beq_iff_eq.mpr in16
  · exact beq_iff_eq.mpr f8
  · exact beq_iff_eq.mpr f12
  · exact beq_iff_eq.mpr f16
  · exact beq_iff_eq.mpr o8
  · exact beq_iff_eq.mpr o12
  · exact beq_iff_eq.mpr o16
  · simp only [Tm.B_bnot, Tm.B_br, evalBr, BitVec.ult, Bool.not_eq_true']
    apply decide_eq_false
    change ¬ (BitVec.ofNat 64 H).toNat < 1
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega
  · simp only [Tm.B_bnot, Tm.B_br, evalBr, BitVec.ult, Bool.not_eq_true']
    apply decide_eq_false
    change ¬ 128 < (BitVec.ofNat 64 H).toNat
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega
  · simp only [Tm.B_bnot, Tm.B_br, evalBr, BitVec.ult, Bool.not_eq_true']
    apply decide_eq_false
    change ¬ (BitVec.ofNat 64 W).toNat < 1
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega
  · simp only [Tm.B_bnot, Tm.B_br, evalBr, BitVec.ult, Bool.not_eq_true']
    apply decide_eq_false
    change ¬ 128 < (BitVec.ofNat 64 W).toNat
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega
  · simp only [Tm.B_bnot, Tm.B_br, evalBr, BitVec.ult, Bool.not_eq_true']
    apply decide_eq_false
    change ¬ (BitVec.ofNat 64 OD).toNat < 2
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega
  · simp only [Tm.B_bnot, Tm.B_br, evalBr, BitVec.ult, Bool.not_eq_true']
    apply decide_eq_false
    change ¬ 256 < (BitVec.ofNat 64 OD).toNat
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega
  · simp only [Tm.B_bnot, Tm.B_br, evalBr, BitVec.ult, Bool.not_eq_true']
    apply decide_eq_false
    change ¬ (BitVec.ofNat 64 D).toNat < 8
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega
  · simp only [Tm.B_bnot, Tm.B_br, evalBr, BitVec.ult, Bool.not_eq_true']
    apply decide_eq_false
    change ¬ 256 < (BitVec.ofNat 64 D).toNat
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega
  · exact beq_iff_eq.mpr dEven
  · exact beq_iff_eq.mpr oEven
  · exact decide_eq_true stack

open Person.Fast.LeftGuardReplay in
/-- The original guarded prelude initializes the disjoint left cut.
This uses the typed frame for the loaded shapes and the existing
convolution contract for each source and the output. -/
theorem left_nest_head {s v : State} {T : Typed.TokEnv} {ι : Typed.Val} {F : Typed.TokFp}
    (entry : Entry Person.ConvHot.Drc Person.ConvHot.ec s)
    (pre : Person.Conv.FastPath.CandidatePre.σL.Pre T ι F s) (guard : Person.ConvGuard.Guard s)
    (pc : v.pc = 0x8d69c)
    (zero : ∀ w : Nat → Word, Person.Generated.Replay.Certificate.replayCert.R.left.rank.eval (Rel.regN v) v.mem w = 0)
    (frame : ∀ x, ¬ (NoCompiler.ISA.RV64.Spec.stackRegion s 352).mem x → v.mem x = s.mem x)
    (pointers : Person.Fast.LeftSharedSlots.Holds s v)
    (parameters : SavedParameters s v) (inputs : InputShapeRegisters s v)
    (shape : SavedShape s v) (remaining : RemainingPins s v)
    (layout : ∀ c ∈ Person.Conv.FastPath.CandidatePre.σL.entryCaps, ∀ x, c.fp ι F x →
      ¬ (NoCompiler.ISA.RV64.Spec.stackRegion s 2384).mem x)
    (stackLo : 2384 ≤ (s.reg 2).toNat) (stackHi : (s.reg 2).toNat ≤ 0x1000000000000000) :
    ∃ N, 0 < N ∧ Person.Fast.DisjointLeftVisit.spec.Inv Person.Conv.FastPath.Reorder.PairCell.mach
      NoCompiler.ISA.RV64.Rel.Lowered.isa (Person.Fast.FirstCellInputs.blockWords s) N 0 v := by
  let ρ := leftHeadEnv s v
  have length : (Person.ConvNest.lT.W ρ).toNat =
      Person.ConvGuard.H s * Person.ConvGuard.W s * Person.ConvGuard.OD s := by
    rw [Person.ConvNest.lT_eq]
    exact Person.Fast.FirstCellInputs.count guard
  obtain ⟨positive, noWrap, disjoint⟩ := Person.Conv.FastPath.Prelude.OutputCapability.output_range_at_cut
    pre layout (show ρ.w 29 = Person.ConvGuard.outP s from rfl)
    (show ρ.w 2 = s.reg 2 - 2384#64 from rfl) length
  have geometry := Person.Conv.FastPath.Prelude.FirstCellLayout.layout_of_disjoint noWrap positive disjoint
  have source := Person.Fast.OperandGapFacts.stable
    (a := Person.Fast.FirstCellEnv.headEnv (Person.Fast.FirstCellInputs.blockWords s) v)
    (b := ρ) (fun i small => by
      rw [Person.Fast.FirstCellEnv.shared small]
      change _ = (if i < 32 then Person.Fast.FirstCellInputs.blockWords s i else _)
      rw [if_pos small]) (Person.Fast.OperandGapFacts.of_entry pre guard)
  have stackNat : (ρ.w 2).toNat = (s.reg 2).toNat - 2384 :=
    BitVec.toNat_sub_of_le (BitVec.le_def.mpr stackLo)
  have descriptors (f : Tm) (member : f ∈ Person.Fast.DisjointLeftVisit.descriptorFacts) :
      f.B ρ = true := by
    obtain ⟨base, hb, hfact⟩ := List.mem_flatMap.mp member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hfact hb
    rcases hfact with rfl | rfl
    · have shapeBound := Person.Fast.LeftTypedHead.shape_no_wrap pre
      have shapeLayout := Person.Fast.LeftTypedHead.shape_separated pre
      apply Person.Fast.DisjointLeftVisit.descriptorFact_of_separation (by rw [stackNat]; omega)
      · rcases hb with rfl | rfl | rfl
        · exact shapeBound.2.2
        · exact shapeBound.2.1
        · exact shapeBound.1
      · rw [stackNat]
        have start : (s.reg 2).toNat - 2384 + 2032 = (s.reg 2).toNat - 352 := by omega
        have finish : (s.reg 2).toNat - 2384 + 2384 = (s.reg 2).toNat := by omega
        rw [start, finish]
        rcases hb with rfl | rfl | rfl
        · exact shapeLayout.2.2
        · exact shapeLayout.2.1
        · exact shapeLayout.1
    · have outputPin : Person.ConvNest.oT.W ρ = Person.ConvGuard.outP s := by
        rw [Person.ConvNest.oT_eq]
        rfl
      have shapeLayout := Person.Fast.LeftTypedHead.shape_output_gaps pre (length ▸ positive)
      apply Person.Fast.DisjointLeftVisit.descriptorOutputFact_of_gaps
      · rw [outputPin]
        rcases hb with rfl | rfl | rfl
        · exact shapeLayout.2.2.1
        · exact shapeLayout.2.1.1
        · exact shapeLayout.1.1
      · rw [outputPin, length]
        rcases hb with rfl | rfl | rfl
        · exact shapeLayout.2.2.2
        · exact shapeLayout.2.1.2
        · exact shapeLayout.1.2
  apply left_nest_head_of_facts entry guard pc zero pointers parameters inputs shape remaining
  intro f hf
  rcases List.mem_append.mp hf with old | descriptor
  · rcases List.mem_append.mp old with h | operands
    · rcases List.mem_append.mp h with arithmetic | memory
      · exact left_value_facts pre guard frame stackLo stackHi f arithmetic
      · exact geometry f memory
    · exact source f operands
  · exact descriptors f descriptor

#print axioms left_nest_head

/-- Both exact ELF paths now supply the rank-zero invariants in the
common candidate data view. The original path is also retained in the
physical Linux process for lifting its later segments. -/
theorem paired_rank_zero_heads {OS : Type} {model : Model OS}
    {chooseL chooseR : Selector OS} (T : Typed.TokEnv)
    {l body : NoCompiler.Deployment.Linux.Config OS} {r finishL finishR : State}
    {Z : Word → Prop} {ι : Typed.Val} {F : Typed.TokFp} {n : Nat}
    (entryL : Entry Person.ConvHot.Drc Person.ConvHot.ec l.cpu.integer)
    (entryB : Entry Person.Conv.FastPath.CandidateBody.DmB 0x10e2e0 body.cpu.integer)
    (patch : Person.ConvGuard.EndFacts r body.cpu.integer)
    (preL : Person.Conv.FastPath.CandidatePre.σL.Pre T ι F l.cpu.integer)
    (preB : Person.Conv.FastPath.CandidatePre.σB.Pre T ι F body.cpu.integer)
    (guardR : Person.ConvGuard.Guard r)
    (data : NoCompiler.ISA.RV64.Rel.Replacement.Congr.AgZ Z l.cpu.integer r)
    (reads : ∀ x, ((Person.Conv.FastPath.CandidatePre.σL.spec T).perm (ι, F) l.cpu.integer).readable x → ¬ Z x)
    (layout : ∀ c ∈ Person.Conv.FastPath.CandidatePre.σL.entryCaps, ∀ x, c.fp ι F x →
      ¬ (NoCompiler.ISA.RV64.Spec.stackRegion l.cpu.integer 2384).mem x)
    (stackLo : 2384 ≤ (l.cpu.integer.reg 2).toNat)
    (stackHi : (l.cpu.integer.reg 2).toNat ≤ 0x1000000000000000)
    (bodyHi : body.cpu.integer.reg 2 ≤ 0x1000000000000000)
    (runL : Core.Run (NoCompiler.ISA.RV64.Rel.Replacement.Context.stepOf Person.Conv.FinalImage.cLc) (inDom Person.ConvHot.Drc)
      l.cpu.integer finishL)
    (runR : Core.Run.N (NoCompiler.ISA.RV64.Rel.Replacement.Context.stepOf Person.Conv.FinalImage.cRcF) (inDom Person.ConvHot.Drc)
      n body.cpu.integer finishR)
    (mapL : ((Person.Conv.Original.Exit.σL.spec T).perm (ι, F) l.cpu.integer).le (model.permissions l.os))
    (execL : ∀ u, inDom Person.ConvHot.Drc u →
      (∃ i, Person.Conv.FinalImage.cLc.instr u.pc = some i) → model.executable l.os u.pc .ordinary)
    (accessR : NoCompiler.Deployment.Linux.ReplayAccess Person.Conv.FinalImage.cRcF Person.ConvHot.Drc
      model.permissions model.executable body) :
    let w := Person.Fast.FirstCellInputs.blockWords l.cpu.integer
    ∃ (headL headR : NoCompiler.Deployment.Linux.Config OS) (virtualL virtualFinish : State) (NL NR : Nat),
      0 < NL ∧ 0 < NR ∧
      Person.Fast.DisjointLeftVisit.spec.Inv Person.Conv.FastPath.Reorder.PairCell.mach NoCompiler.ISA.RV64.Rel.Lowered.isa w NL 0 virtualL ∧
      rightNestSpec.Inv Person.Conv.FastPath.Reorder.PairCell.mach NoCompiler.ISA.RV64.Rel.Lowered.isa w NR 0 headR.cpu.integer ∧
      (∀ x, ¬ Person.Conv.FastPath.Reorder.PairCell.originalCert.left.Z NoCompiler.ISA.RV64.Rel.Lowered.isa w x →
        virtualL.mem x = headR.cpu.integer.mem x) ∧
      Core.Run (NoCompiler.ISA.RV64.Rel.Replacement.Context.stepOf Person.Conv.FinalImage.cLc) (inDom Person.ConvHot.Drc)
        virtualL virtualFinish ∧
      Core.Run (NoCompiler.ISA.RV64.Rel.Replacement.Context.stepOf Person.Conv.FinalImage.cRcF) (inDom Person.ConvHot.Drc)
        headR.cpu.integer finishR ∧
      NoCompiler.ISA.RV64.Rel.Replacement.Congr.AgZ Z headL.cpu.integer virtualL ∧
      NoCompiler.ISA.RV64.Rel.Replacement.Congr.AgZ Z finishL virtualFinish ∧
      Core.Steps (Execution.step (machine model Person.Program.Original.imgL chooseL)) Execution.running
        (.current l) (.current headL) ∧
      Core.Steps (Execution.step (machine model Person.ConvHot.imgR chooseR)) Execution.running
        (.current body) (.current headR) := by
  obtain ⟨aL, uL, fL, pcL, rankL, frameL, _, savedL, paramsL, inputsL, shapeL, restL,
    tookL, physicalL, tailL, physicalFinal⟩ :=
    original_typed_rank_zero_view (choose := chooseL) T entryL preL guardR reads
      data runL mapL execL
  have sp : l.cpu.integer.reg 2 = r.reg 2 := data.reg (some 2) rfl
  have ra : l.cpu.integer.reg 1 = r.reg 1 := data.reg (some 1) rfl
  have entryR : Entry Person.ConvHot.Drc Person.ConvHot.ec r := by
    refine ⟨(NoCompiler.ISA.RV64.Rel.Replacement.Congr.agz_pc data).symm.trans entryL.pc,
      (NoCompiler.ISA.RV64.Rel.Replacement.Congr.agz_exit data).symm.trans entryL.live, ?_, ?_, ?_⟩
    · rw [← ra]
      exact entryL.ret
    · rw [← ra]
      exact entryL.retAligned
    · rw [← sp]
      exact entryL.sp
  have preR := Person.Conv.FastPath.CandidatePre.pre_agz T preL
    (fun c hc x hx => reads x (Person.Conv.FastPath.CandidatePre.fp_readable _ T hc hx)) data
  have layoutR : ∀ c ∈ Person.Conv.FastPath.CandidatePre.σL.entryCaps, ∀ x, c.fp ι F x →
      ¬ (NoCompiler.ISA.RV64.Spec.stackRegion r 2384).mem x := by
    simpa only [NoCompiler.ISA.RV64.Spec.stackRegion, ← sp] using layout
  have bodySP : body.cpu.integer.reg 2 = r.reg 2 - 96 := by
    have h := patch.sp
    change body.cpu.integer.reg 2 = r.reg 2 + (0#64 - 96#64) at h
    rw [h]
    bv_omega
  have clear := Person.Fast.FilterClear.filter_clear preR guardR layoutR (sp ▸ stackLo)
    (sp ▸ stackHi) preB (fun _ _ => rfl) bodySP
  obtain ⟨aR, pcR, _, origin, frameR, tookR, _, _, tailR⟩ :=
    candidate_head_of_typed_body (choose := chooseR) T entryB preB bodyHi runR accessR clear
  obtain ⟨NL, posL, invL⟩ := left_nest_head entryR preR guardR
    pcL rankL frameL savedL paramsL inputsL shapeL restL layoutR (sp ▸ stackLo) (sp ▸ stackHi)
  obtain ⟨NR, posR, invR⟩ :=
    right_nest_head origin pcR entryL patch preL guardR data reads layout stackLo stackHi
  have agree := heads_agree_in_candidate_data patch frameL frameR
  have same := Person.Fast.FirstCellInputs.agree preL data reads
  rw [← same] at invL agree
  exact ⟨aL, aR, uL, fL, NL, NR, posL, posR, invL, invR, agree, tailL, Core.Run.ofN tailR,
    physicalL, physicalFinal, tookL, tookR⟩

#print axioms paired_rank_zero_heads

#print axioms candidate_disjoint_inv_from_origin
#print axioms candidate_disjoint_inv_from_agreed_entry
#print axioms candidate_disjoint_inv_from_typed_layout
#print axioms candidate_disjoint_inv_from_head
#print axioms candidate_inv_from_head
end Person.Program.Linux
