import NoCompiler.Rel.Main
import RelTests.Sum
-- Exact join after a replacement, with the existing relational checker.
-- RelTests/E2EToy.lean composes `C1; B; C2` with `C1; B'; C2` from `Obs.Eq` with outs = [a0];
-- C2 then still has to be shown not to depend on the other registers. Here the certificate
-- compares every register (x1-x31) and all memory (zone = 0): if accepted, the two exit
-- states agree on everything C2 can read.
-- * The cut must also list the registers neither side touches (`keep`), else they are
--   forgotten at the loop head and cannot be compared at the exit.
-- * sumR leaves a1 = end pointer where sumL leaves 0: rejected, for a1 only (an #eval over
--   x1-x31; the kernel replay of the rejection exceeded the 8G cap and is not kept).
-- * sumR with one fix-up (`li a1, 0` before `mv a0, a2`; B padded with a nop) is accepted.
-- (An earlier variant of this file with doc comments ran out of the 8G cap; cause not isolated.)
open NoCompiler NoCompiler.Rel
namespace E2EExactJoin
def allRegs : List Reg := [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31]
def BL : Code := ⟨0x2000#64, RelTests.Sum.sumL.words.push 0x00000013#32⟩
def BR0 : Code := RelTests.Sum.sumR
/-- sumR with `li a1, 0` before `mv a0, a2`: leaves the same a1 as sumL. -/
def BR1 : Code := ⟨0x2000#64, #[0x00000613#32, 0x00058c63#32, 0x20a5e5b3#32, 0x00053683#32, 0x00850513#32, 0x00d60633#32, 0xfeb51ae3#32, 0x00000593#32, 0x00060513#32, 0x00008067#32]⟩
def D : Dom := [(0x2000, 40)]
def keep : List (Reg × Tm) := ([2,3,4,5,6,7,8,9,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31] : List Nat).map fun r => ((Fin.ofNat 32 r : Reg), (Tm.var r))
def certAll : Cert := { RelTests.Sum.cert with outs := allRegs, cuts := RelTests.Sum.cert.cuts.map fun C => { C with pcL := 0x2008#64, regsL := C.regsL ++ keep, regsR := C.regsR ++ keep } }
-- a0 only: accepted
example : check BL D 0x2000 BR0 D 0x2000 { certAll with outs := [10] } = true := by decide +kernel
-- all registers and all memory, B′ with the a1 fix-up: accepted
theorem exact_ok : check BL D 0x2000 BR1 D 0x2000 certAll = true := by decide +kernel
theorem exact_equiv : PartialEquiv BL D 0x2000 BR1 D 0x2000 certAll.Pre certAll.obs :=
  check_sound exact_ok (by decide +kernel)
end E2EExactJoin
