import NoCompiler.Typed.Soundness.Address
import NoCompiler.Typed.Semantics.Capability
import NoCompiler.Typed.Semantics.Signature
import NoCompiler.ISA.RV64.Typed.Sem
import NoCompiler.ISA.RV64.Model.Mem
import NoCompiler.ISA.RV64.Model.Lemmas
open NoCompiler.ISA.RV64

open NoCompiler.Logic

/-! RV64 address facts: the stack region below the entry `sp`. -/

namespace NoCompiler.ISA.RV64.Typed
open NoCompiler.Typed NoCompiler.ISA.RV64.Typed

/-- The stack region below the entry `sp`, by numbers. -/
theorem stack_mem_iff (s0 : State) (K : Nat) (hK : K ≤ (s0.reg Reg.sp).toNat) (x : Word) :
    (NoCompiler.ISA.RV64.Spec.stackRegion s0 K).mem x ↔
      (s0.reg Reg.sp).toNat - K ≤ x.toNat ∧ x.toNat < (s0.reg Reg.sp).toNat :=
  Machine.Region.below_mem_iff (s0.reg Reg.sp) K hK x

end NoCompiler.ISA.RV64.Typed
