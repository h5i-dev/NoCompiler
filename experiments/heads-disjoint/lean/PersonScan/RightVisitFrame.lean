import PersonScan.RightNestRank
open NoCompiler.ISA.RV64

namespace Person.Program.Linux

open NoCompiler NoCompiler.Rel NoCompiler.Rel.Reorder
open Person.Fast

/-- Both concrete output stores miss the scratch slots even when the
output region lies above the stack pointer. -/
theorem right_visit_scratch {s u : State} (visit : RightCellReplay.PairFinished s u)
    (even : 2384 ≤ (s.reg 23 - 1#64 - s.reg 2).toNat)
    (odd : 2384 ≤ (s.reg 23 - s.reg 2).toNat)
    {x : Word} (inside : (zoneR (s.reg 2) 0 2384).mem x) : u.mem x = s.mem x := by
  have off : (x - s.reg 2).toNat < 2384 := by
    change (x - (s.reg 2 - (0 : Word))).toNat < 0 + 2384 at inside
    have off : s.reg 2 - (0 : Word) = s.reg 2 := BitVec.sub_zero _
    rw [off, Nat.zero_add] at inside
    exact inside
  apply visit.2 x
  · intro h
    rw [h] at off
    omega
  · intro h
    rw [h] at off
    omega

/-- The output advance consumes the unchanged channel stride slot. -/
theorem right_visit_stride {s u : State} (visit : RightCellReplay.PairFinished s u)
    (regs : RightCellReplay.Advance.Registers s u)
    (even : 2384 ≤ (s.reg 23 - 1#64 - s.reg 2).toNat)
    (odd : 2384 ≤ (s.reg 23 - s.reg 2).toNat) :
    u.reg 23 = s.reg 23 + loadVal .ld s.mem (s.reg 2 + 128) := by
  rw [regs.2.2.1]
  apply congrArg (s.reg 23 + ·)
  apply NoCompiler.Rel.loadVal_congr .ld
  apply Machine.readLE_congr
  intro i hi
  change i < 8 at hi
  apply right_visit_scratch (s := s) (u := u) visit even odd
  change ((s.reg 2 + 128#64 + BitVec.ofNat 64 i) - (s.reg 2 - 0#64)).toNat < 2384
  have addr : s.reg 2 + 128#64 + BitVec.ofNat 64 i - (s.reg 2 - 0#64) =
      128#64 + BitVec.ofNat 64 i := by bv_omega
  rw [addr, BitVec.toNat_add]
  change (128 + (BitVec.ofNat 64 i).toNat) % 2 ^ 64 < 2384
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2 ^ 64)]
  omega

end Person.Program.Linux
