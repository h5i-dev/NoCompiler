import PersonScan.RightNextPixel
import PersonScan.DisjointNestRule
open NoCompiler.ISA.RV64

namespace Person.Program.Linux

open NoCompiler NoCompiler.Rel NoCompiler.Rel.Reorder
open Person.Fast
open Person.Conv.FinalImage (cRcF)
open Person.ConvHot (Drc)

private abbrev M := PairCellReorder.mach
private abbrev R := rightNestSpec

/-- Strict counted progress to the concrete right cell boundary, with the
successor cut when that boundary is a further pixel of the same pair. -/
theorem right_visit_next_pixel {entry s finish : State} {N k n : Nat}
    {T : Typed.TokEnv} {ι : Typed.Val} {F : Typed.TokFp}
    (inv : R.Inv M NoCompiler.ISA.RV64.Rel.Lowered.isa (FirstCellInputs.blockWords entry) N k s)
    (pre : Person.Conv.FastPath.CandidatePre.σL.Pre T ι F entry)
    (guard : Person.ConvGuard.Guard entry)
    (layout : ∀ c ∈ Person.Conv.FastPath.CandidatePre.σL.entryCaps, ∀ x, c.fp ι F x →
      ¬ (NoCompiler.ISA.RV64.Spec.stackRegion entry 2384).mem x)
    (ra : aligned (s.reg 1) 4) (sp : aligned (s.reg 2) 16)
    (run : Core.Run.N (M.step cRcF) (M.inD Drc) n s finish) :
    ∃ u m, m < n ∧ Core.Run.N (M.step cRcF) (M.inD Drc) m u finish ∧
      (R.toSideAt M NoCompiler.ISA.RV64.Rel.Lowered.isa cRcF Drc (FirstCellInputs.blockWords entry) N
        RightCellReplay.PairFinished).Seg k s u ∧
      (u.pc = 0x10e4a4 → u.reg 20 ≠ 0 →
        R.Inv M NoCompiler.ISA.RV64.Rel.Lowered.isa (FirstCellInputs.blockWords entry) N (k + 1) u) := by
  obtain ⟨ρ, shared, atCut, cells, replay⟩ := right_visit_preserves_buffer inv pre guard layout ra sp
  obtain ⟨u, m, ⟨pair, regs, buffer⟩, steps, less, tail⟩ := replay run
  refine ⟨u, m, less, tail, right_pair_segment steps pair, ?_⟩
  intro pc nonzero
  have packed : PairCellRightSegment.bufferInv.Holds 1 (nextPixelEnv ρ u) :=
    buffer (nextPixelEnv ρ u) rfl rfl rfl rfl rfl
  exact next_pixel_inv atCut.cut atCut.link atCut.uf shared atCut.rank atCut.count pair regs
    pc regs.2.2.2.1 nonzero cells packed

end Person.Program.Linux
