import NoCompiler.ISA.Armv7EM.Rel.Main
open NoCompiler.ISA.Armv7EM

/-! The dead stack zone below the entry `sp` may not wrap below address 0: `RelEntry.spNoWrap`
(part of every `NoCompiler.ISA.Armv7EM.Rel.PartialEquiv` entry condition) rejects a zone larger than `sp`. -/
namespace RelTests.Armv7emWrap
open NoCompiler NoCompiler.ISA.Armv7EM NoCompiler.ISA.Armv7EM.Typed NoCompiler.ISA.Armv7EM.Rel

/-- Rejected: an 8-byte zone at `sp = 4` would cover `0xFFFFFFFC..0x3`. -/
theorem zone_across_zero_rejected {DL DR : Dom32} {s : NoCompiler.ISA.Armv7EM.State}
    (hsp : s.reg NoCompiler.ISA.Armv7EM.Reg4.sp = 4#32) : ¬ RelEntry DL DR 8 s := by
  intro h
  have := h.spNoWrap
  rw [hsp] at this
  simp at this

/-- Accepted: the same zone at `sp = 8` ends exactly at address 0 and passes `spNoWrap`. -/
theorem zone_to_zero_ok {s : NoCompiler.ISA.Armv7EM.State} (hsp : s.reg NoCompiler.ISA.Armv7EM.Reg4.sp = 8#32) :
    8 ≤ (s.reg NoCompiler.ISA.Armv7EM.Reg4.sp).toNat := by
  rw [hsp]; decide

/-- The zone of `PartialEquiv` is `[sp - zone, sp)` with no wrap: `Spec.stackRegion` at an entry
    satisfying `spNoWrap` starts at `sp - zone` as a natural number. -/
theorem zone_start {s : NoCompiler.ISA.Armv7EM.State} {z : Nat} (h : z ≤ (s.reg NoCompiler.ISA.Armv7EM.Reg4.sp).toNat) :
    ((s.reg NoCompiler.ISA.Armv7EM.Reg4.sp) - BitVec.ofNat 32 z).toNat = (s.reg NoCompiler.ISA.Armv7EM.Reg4.sp).toNat - z := by
  have := (s.reg NoCompiler.ISA.Armv7EM.Reg4.sp).isLt
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show z < 2 ^ 32 by omega)]
  omega

end RelTests.Armv7emWrap
