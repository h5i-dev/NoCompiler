import Person.Program.Replacement.HotFalse
import Person.Generated.HotPatch.ScansRequant

/-!
# The stack window after conv's first instruction (`hS1`)

conv's first instruction is `addi sp, sp, -0x160`; the stack map's window at `0x8d3ec` is
`[(0xf8, 104)]`, i.e. `[sp' + 0xf8, sp' + 0xf8 + 104) = [sp - 104, sp)`: the entry's 104-byte
stack region.
-/
namespace Person.Program.Replacement.OneShot.ResumeWindow
open NoCompiler NoCompiler.Rel NoCompiler.ISA.RV64.Rel.Replacement.Context NoCompiler.Deployment.RV64
open Person.Generated.HotPatch.ScansRequant (S)

theorem wAt_S : wAt S 0x8d3ec#64 = [(0xf8, 104)] := by native_decide

theorem stepA_sp (s : NoCompiler.ISA.RV64.State) :
    (Person.ConvGuard.stepA s).reg Reg.sp = s.reg Reg.sp - 0x160 := by
  simp only [Person.ConvGuard.stepA, NoCompiler.ISA.RV64.State.setPc, NoCompiler.ISA.RV64.State.setReg, NoCompiler.ISA.RV64.State.reg, Reg.sp, evalI]
  simp [NoCompiler.ISA.RV64.State.upd]
  bv_omega

theorem hS1 : ∀ (s : NoCompiler.ISA.RV64.State) (x : Word), (NoCompiler.ISA.RV64.Spec.stackRegion s 104).mem x →
    inWin (wAt S 0x8d3ec#64) ((Person.ConvGuard.stepA s).reg Reg.sp) x := by
  intro s x hx
  rw [wAt_S, stepA_sp]
  refine ⟨(0xf8, 104), List.mem_singleton_self _, ?_⟩
  simp only [NoCompiler.ISA.RV64.Spec.stackRegion, Machine.Region.mem] at hx
  have : s.reg Reg.sp - 0x160 + (0xf8 : Word) = s.reg Reg.sp - BitVec.ofNat 64 104 := by bv_omega
  show (x - (s.reg Reg.sp - 0x160 + (0xf8 : Word))).toNat < 104
  rw [this]; exact hx

end Person.Program.Replacement.OneShot.ResumeWindow
