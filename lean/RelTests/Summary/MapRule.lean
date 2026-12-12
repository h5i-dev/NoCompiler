import NoCompiler.Rel.Summary.Map
import NoCompiler.ISA.RV64.Rel.Checker.Soundness

/-! # The map summary of a buffer-filling loop (Rel/Reorder/Map.lean)

The conv candidate's packing loop: the counter `k = a2` runs from `w = a6` up to `w + D`
(`D = s10`); iteration `k` stores the 8-byte word `(lb[k + D] << 24) + lb[k]` at
`buf + 8(k - w)` (`buf = a5`), with `a0 = buf + 8(k - w)` and `a1 = D - (k - w)`. `MapSpec.check` runs
one iteration from the head; `map_sound` gives the exit memory: the head's outside the buffer,
the buffer's words the stored terms. The weights lie below the buffer (`w + 2D ≤ buf`), so the
loads miss it; without that fact, or with a wrong stored term, rejected.
-/

namespace RelTests.MapRule
open NoCompiler NoCompiler.Rel NoCompiler.Rel.Reorder

/-- ```
  mv a0, a5; mv a1, s10; mv a2, a6
head: add a3, a2, s10; lb a3, 0(a3); lb a4, 0(a2); slli a3, a3, 24; add a3, a3, a4
  sd a3, 0(a0); addi a0, a0, 8; addi a1, a1, -1; addi a2, a2, 1; bnez a1, head
  ret
``` -/
def pk : Code := ⟨0xc000#64, #[0x00078513#32, 0x000d0593#32, 0x00080613#32, 0x01a606b3#32,
  0x00068683#32, 0x00060703#32, 0x01869693#32, 0x00e686b3#32, 0x00d53023#32, 0x00850513#32,
  0xfff58593#32, 0x00160613#32, 0xfc059ee3#32, 0x00008067#32]⟩
def Dk : Dom := [(0xc000, 56)]

abbrev I := NoCompiler.ISA.RV64.Rel.Lowered.isa
def dec := decArith

/-- As the certificate tool writes it (relcert.rs `MAP_SRC`; its test `map_block` pins this
    literal). -/
def MK : MapSpec :=
  { C := { pcL := 0xc00c#64, pcR := 0xc00c#64, vars := [32], regsL := [((10 : Reg), ((.rop .add (.var 15) (.rop .mul (.lit 0x8#64) (.rop .sub (.var 32) (.var 16)))) : Tm)), ((11 : Reg), ((.rop .sub (.var 26) (.rop .sub (.var 32) (.var 16))) : Tm)), ((12 : Reg), ((.var 32) : Tm)), ((1 : Reg), ((.var 1) : Tm)), ((2 : Reg), ((.var 2) : Tm)), ((3 : Reg), ((.var 3) : Tm)), ((4 : Reg), ((.var 4) : Tm)), ((5 : Reg), ((.var 5) : Tm)), ((6 : Reg), ((.var 6) : Tm)), ((7 : Reg), ((.var 7) : Tm)), ((8 : Reg), ((.var 8) : Tm)), ((9 : Reg), ((.var 9) : Tm)), ((15 : Reg), ((.var 15) : Tm)), ((16 : Reg), ((.var 16) : Tm)), ((17 : Reg), ((.var 17) : Tm)), ((18 : Reg), ((.var 18) : Tm)), ((19 : Reg), ((.var 19) : Tm)), ((20 : Reg), ((.var 20) : Tm)), ((21 : Reg), ((.var 21) : Tm)), ((22 : Reg), ((.var 22) : Tm)), ((23 : Reg), ((.var 23) : Tm)), ((24 : Reg), ((.var 24) : Tm)), ((25 : Reg), ((.var 25) : Tm)), ((26 : Reg), ((.var 26) : Tm)), ((27 : Reg), ((.var 27) : Tm)), ((28 : Reg), ((.var 28) : Tm)), ((29 : Reg), ((.var 29) : Tm)), ((30 : Reg), ((.var 30) : Tm)), ((31 : Reg), ((.var 31) : Tm))], regsR := [((10 : Reg), ((.rop .add (.var 15) (.rop .mul (.lit 0x8#64) (.rop .sub (.var 32) (.var 16)))) : Tm)), ((11 : Reg), ((.rop .sub (.var 26) (.rop .sub (.var 32) (.var 16))) : Tm)), ((12 : Reg), ((.var 32) : Tm)), ((1 : Reg), ((.var 1) : Tm)), ((2 : Reg), ((.var 2) : Tm)), ((3 : Reg), ((.var 3) : Tm)), ((4 : Reg), ((.var 4) : Tm)), ((5 : Reg), ((.var 5) : Tm)), ((6 : Reg), ((.var 6) : Tm)), ((7 : Reg), ((.var 7) : Tm)), ((8 : Reg), ((.var 8) : Tm)), ((9 : Reg), ((.var 9) : Tm)), ((15 : Reg), ((.var 15) : Tm)), ((16 : Reg), ((.var 16) : Tm)), ((17 : Reg), ((.var 17) : Tm)), ((18 : Reg), ((.var 18) : Tm)), ((19 : Reg), ((.var 19) : Tm)), ((20 : Reg), ((.var 20) : Tm)), ((21 : Reg), ((.var 21) : Tm)), ((22 : Reg), ((.var 22) : Tm)), ((23 : Reg), ((.var 23) : Tm)), ((24 : Reg), ((.var 24) : Tm)), ((25 : Reg), ((.var 25) : Tm)), ((26 : Reg), ((.var 26) : Tm)), ((27 : Reg), ((.var 27) : Tm)), ((28 : Reg), ((.var 28) : Tm)), ((29 : Reg), ((.var 29) : Tm)), ((30 : Reg), ((.var 30) : Tm)), ((31 : Reg), ((.var 31) : Tm))], facts := [((.br .bltu (.var 26) (.lit 0x100000000#64)) : Tm), ((.bnot (.br .bltu (.var 15) (.rop .add (.rop .add (.var 16) (.var 26)) (.var 26)))) : Tm), ((.br .bltu (.var 15) (.lit 0x1000000000000000#64)) : Tm), ((.br .bltu (.var 16) (.lit 0x1000000000000000#64)) : Tm), ((.bnot (.br .bltu (.var 32) (.var 16))) : Tm), ((.br .bltu (.var 32) (.rop .add (.var 16) (.var 26))) : Tm)] }, E := { pcL := 0xc034#64, pcR := 0xc034#64, vars := [], regsL := [((1 : Reg), ((.var 1) : Tm)), ((2 : Reg), ((.var 2) : Tm)), ((3 : Reg), ((.var 3) : Tm)), ((4 : Reg), ((.var 4) : Tm)), ((5 : Reg), ((.var 5) : Tm)), ((6 : Reg), ((.var 6) : Tm)), ((7 : Reg), ((.var 7) : Tm)), ((8 : Reg), ((.var 8) : Tm)), ((9 : Reg), ((.var 9) : Tm)), ((15 : Reg), ((.var 15) : Tm)), ((16 : Reg), ((.var 16) : Tm)), ((17 : Reg), ((.var 17) : Tm)), ((18 : Reg), ((.var 18) : Tm)), ((19 : Reg), ((.var 19) : Tm)), ((20 : Reg), ((.var 20) : Tm)), ((21 : Reg), ((.var 21) : Tm)), ((22 : Reg), ((.var 22) : Tm)), ((23 : Reg), ((.var 23) : Tm)), ((24 : Reg), ((.var 24) : Tm)), ((25 : Reg), ((.var 25) : Tm)), ((26 : Reg), ((.var 26) : Tm)), ((27 : Reg), ((.var 27) : Tm)), ((28 : Reg), ((.var 28) : Tm)), ((29 : Reg), ((.var 29) : Tm)), ((30 : Reg), ((.var 30) : Tm)), ((31 : Reg), ((.var 31) : Tm))], regsR := [((1 : Reg), ((.var 1) : Tm)), ((2 : Reg), ((.var 2) : Tm)), ((3 : Reg), ((.var 3) : Tm)), ((4 : Reg), ((.var 4) : Tm)), ((5 : Reg), ((.var 5) : Tm)), ((6 : Reg), ((.var 6) : Tm)), ((7 : Reg), ((.var 7) : Tm)), ((8 : Reg), ((.var 8) : Tm)), ((9 : Reg), ((.var 9) : Tm)), ((15 : Reg), ((.var 15) : Tm)), ((16 : Reg), ((.var 16) : Tm)), ((17 : Reg), ((.var 17) : Tm)), ((18 : Reg), ((.var 18) : Tm)), ((19 : Reg), ((.var 19) : Tm)), ((20 : Reg), ((.var 20) : Tm)), ((21 : Reg), ((.var 21) : Tm)), ((22 : Reg), ((.var 22) : Tm)), ((23 : Reg), ((.var 23) : Tm)), ((24 : Reg), ((.var 24) : Tm)), ((25 : Reg), ((.var 25) : Tm)), ((26 : Reg), ((.var 26) : Tm)), ((27 : Reg), ((.var 27) : Tm)), ((28 : Reg), ((.var 28) : Tm)), ((29 : Reg), ((.var 29) : Tm)), ((30 : Reg), ((.var 30) : Tm)), ((31 : Reg), ((.var 31) : Tm))], facts := [] }, k := 32, k0 := ((.var 16) : Tm), fixed := [], base := ((.var 15) : Tm), h := ((.rop .add (.sh .slli (.ld .lb (.mvar 1) (.rop .add (.var 32) (.var 26))) 24) (.ld .lb (.mvar 1) (.var 32))) : Tm), N := ((.rop .add (.var 16) (.var 26)) : Tm), fuel := 16 }

theorem mk_ok : MK.check I dec pk Dk = true := by native_decide

/- A wrong stored term (the bytes swapped): rejected. -/
def swapped : Tm := .rop .add (.sh .slli (.ld .lb (.mvar 1) (.var 32)) 24)
  (.ld .lb (.mvar 1) (.rop .add (.var 32) (.var 26)))
#guard ({ MK with h := swapped } : MapSpec).check I dec pk Dk = false
/- Without the weights below the buffer, the loads may hit it: rejected. -/
#guard ({ MK with C := { MK.C with facts := MK.C.facts.eraseIdx 1 } } : MapSpec).check I dec pk Dk = false
/- A wrong base: rejected. -/
#guard ({ MK with base := .var 16 } : MapSpec).check I dec pk Dk = false

end RelTests.MapRule
