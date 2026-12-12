import NoCompiler.Machine.Abi
import NoCompiler.Machine.Word64

namespace NoCompiler.Machine

/-! ### 64-bit call entry, register-free

The entry obligations that RV64 and AArch64 share: stack and link alignment, link outside the
callee, writable frame. Only alignments and permissions; the register convention is per ISA. -/

/-- The register-free part of a 64-bit ABI (`checkEntry` reads no registers). -/
def abi64 (spAlign linkAlign : Nat) : Abi 64 Unit where
  sp := ()
  link := ()
  preserved := []
  stackAlignment := spAlign
  linkTarget := id
  linkOk := fun link => decide (aligned link linkAlign)

/-- Decidable 64-bit call-entry ABI check parameterized by stack and link alignment. -/
def abi64Ok (spAlign linkAlign : Nat) (callee : Dom 64) (parent : Perm 64) (stackBytes : Nat)
    (sp link : BitVec 64) : Bool :=
  (abi64 spAlign linkAlign).checkEntry callee parent stackBytes sp link

theorem abi64Ok_eq (spAlign linkAlign : Nat) (callee : Dom 64) (parent : Perm 64)
    (stackBytes : Nat) (sp link : BitVec 64) :
    abi64Ok spAlign linkAlign callee parent stackBytes sp link =
      (decide (aligned sp spAlign) && decide (aligned link linkAlign) &&
        !decide (callee.mem link) && checkStack parent sp stackBytes) :=
  rfl

/-- Propositional 64-bit call-entry ABI obligations guaranteed by `abi64Ok`. -/
structure Abi64Holds (spAlign linkAlign : Nat) (callee : Dom 64) (parent : Perm 64) (stackBytes : Nat)
    (sp link : BitVec 64) : Prop where
  stackAligned : aligned sp spAlign
  linkAligned : aligned link linkAlign
  linkOutside : ¬ callee.mem link
  stack : parent.canWrite (sp - BitVec.ofNat 64 stackBytes) stackBytes

theorem abi64_sound {spAlign linkAlign : Nat} {callee : Dom 64} {parent : Perm 64}
    {stackBytes : Nat} {sp link : BitVec 64}
    (h : abi64Ok spAlign linkAlign callee parent stackBytes sp link = true) :
    Abi64Holds spAlign linkAlign callee parent stackBytes sp link := by
  have entry := Abi.checkEntry_sound (abi := abi64 spAlign linkAlign) h
  exact ⟨entry.stackAligned, of_decide_eq_true entry.linkValid, entry.linkOutside, entry.writable⟩

/-- A typed callee's frame is writable under the parent permission whenever its loans fit. -/
theorem abi64_of_frame {spAlign linkAlign : Nat} {callee : Dom 64} {loans parent : Perm 64}
    {stackBytes : Nat} {sp link : BitVec 64}
    (hsp : aligned sp spAlign) (hlink : aligned link linkAlign) (hout : ¬ callee.mem link)
    (frame : (⟨sp - BitVec.ofNat 64 stackBytes, stackBytes⟩ : Region 64) ∈ loans.wr)
    (permissions : loans.le parent) :
    Abi64Holds spAlign linkAlign callee parent stackBytes sp link :=
  ⟨hsp, hlink, hout, Perm.canWrite_mono permissions
    (Perm.canWrite_of_covers frame (by simp [Region.covers]))⟩

end NoCompiler.Machine
