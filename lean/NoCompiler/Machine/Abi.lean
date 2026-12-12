import NoCompiler.Core.CallProof
import NoCompiler.Machine.Memory.Permission

namespace NoCompiler.Machine

/-- Integer register convention for call entry and return. Additional ISA state
    may have separate preservation obligations in a callee's postcondition. -/
structure Abi (w : Nat) (R : Type) where
  sp : R
  link : R
  preserved : List R
  stackAlignment : Nat
  linkTarget : BitVec w → BitVec w
  linkOk : BitVec w → Bool

namespace Abi

/-- Check stack alignment, validity and exclusion of the return target, and frame permissions. -/
def checkEntry (abi : Abi w R) (callee : Dom w) (parent : Perm w) (bytes : Nat)
    (sp link : BitVec w) : Bool :=
  decide (sp.toNat % abi.stackAlignment = 0) &&
    abi.linkOk link && !decide (callee.mem (abi.linkTarget link)) &&
    checkStack parent sp bytes

structure Entry (abi : Abi w R) (callee : Dom w) (parent : Perm w) (bytes : Nat)
    (sp link : BitVec w) : Prop where
  stackAligned : sp.toNat % abi.stackAlignment = 0
  linkValid : abi.linkOk link = true
  linkOutside : ¬ callee.mem (abi.linkTarget link)
  writable : parent.canWrite (sp - BitVec.ofNat w bytes) bytes

theorem checkEntry_sound {abi : Abi w R} {callee : Dom w} {parent : Perm w} {bytes : Nat}
    {sp link : BitVec w} (h : abi.checkEntry callee parent bytes sp link = true) :
    abi.Entry callee parent bytes sp link := by
  simp only [checkEntry, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    decide_eq_false_iff_not] at h
  obtain ⟨⟨⟨hsp, hlink⟩, hout⟩, hwrite⟩ := h
  exact ⟨hsp, hlink, hout, checkStack_sound hwrite⟩

/-- Integer callee-saved registers have their entry values on return. -/
def preserves (abi : Abi w R) {S : Type} (read : S → R → BitVec w) (s t : S) : Prop :=
  ∀ r ∈ abi.preserved, read t r = read s r

end Abi

end NoCompiler.Machine
