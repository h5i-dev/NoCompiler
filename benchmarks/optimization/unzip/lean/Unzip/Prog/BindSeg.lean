import Unzip.Prog.Defs
import Unzip.Prog.Bind

/-! A segment's code is the words the files hold (`BindAll` ties each segment to `Bind*`'s
theorem about its words by `rfl`). -/
namespace NoCompiler.Unzip.Prog
open NoCompiler NoCompiler.Deployment NoCompiler.Deployment.RV64.Elf NoCompiler.Unzip.Elf

open NoCompiler.Rel.Replacement in
/-- A segment's instructions are those of words the original file holds at its base. -/
def BoundL (s : NoCompiler.Rel.Replacement.Seg Prog.L Nat) : Prop :=
  ∃ ws : Array (BitVec 32), s.codeL = NoCompiler.ISA.AArch64.instrAt ⟨s.base, ws⟩ ∧
    Image.rvBind Orig.image s.base.toNat ⟨s.base, ws⟩ = true

open NoCompiler.Rel.Replacement in
/-- A segment's patched instructions are those of words the patched file holds at its base. -/
def BoundR (s : NoCompiler.Rel.Replacement.Seg Prog.L Nat) : Prop :=
  ∃ ws : Array (BitVec 32), s.codeR = NoCompiler.ISA.AArch64.instrAt ⟨s.base, ws⟩ ∧
    Image.rvBind Patched.image s.base.toNat ⟨s.base, ws⟩ = true

end NoCompiler.Unzip.Prog
