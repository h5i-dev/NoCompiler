import PersonScan.RightNestCell
open NoCompiler.ISA.RV64

namespace Person.Program.Linux

open NoCompiler NoCompiler.Rel NoCompiler.Rel.Reorder
open Person.Fast

/-- Stack alignment comes from the fixed entry valuation and the exact
frame size. Every recovered right cut uses that same pointer. -/
theorem right_cut_stack_aligned {entry s : State} {N k : Nat}
    (entrySP : aligned (entry.reg 2) 16)
    (inv : rightNestSpec.Inv PairCellReorder.mach NoCompiler.ISA.RV64.Rel.Lowered.isa
      (FirstCellInputs.blockWords entry) N k s) :
    aligned (s.reg 2) 16 := by
  obtain ⟨ρ, cut, _, _, shared, _, _, _⟩ := inv
  have sp : s.reg 2 = ρ.w 2 := cut.2.2.2.2.2.2.1 (2, .var 2) (by decide +kernel)
  rw [sp, shared 2 (by decide)]
  change aligned (entry.reg 2 - 2384#64) 16
  change (entry.reg 2).toNat % 16 = 0 at entrySP
  change (entry.reg 2 - 2384#64).toNat % 16 = 0
  rw [BitVec.toNat_sub]
  change ((2 ^ 64 - 2384 + (entry.reg 2).toNat) % 2 ^ 64) % 16 = 0
  omega

end Person.Program.Linux
