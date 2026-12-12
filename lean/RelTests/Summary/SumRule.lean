import NoCompiler.Rel.Summary.Sum
import NoCompiler.ISA.RV64.Rel.Checker.Soundness

/-! # The sum summary of a counter loop (Rel/Reorder/Sum.lean)

`acc = Σ_{k<N} in[k]` (bytes, zero-extended), with a 64-bit `add` (`f`) and a 32-bit `addw` (`g`)
accumulator. `SumSpec.check` runs one iteration from the head; `sum_sound` gives the exit value as
the fold of the update over the iterations (`wfold_add`, `wfold_addw` close it).

Registers: `a1 = in`, `a2 = N`; `t0` the counter (`var 32`), `a3` the accumulator (`var 33`); at the
exit `a3 = var 34`.
-/

namespace RelTests.SumRule
open NoCompiler NoCompiler.Rel NoCompiler.Rel.Reorder

/-- ```
  li t0, 0; li a3, 0
head: add t2, a1, t0; lbu t1, 0(t2); add a3, a3, t1; addi t0, t0, 1; bltu t0, a2, head
  mv a0, a3; ret
``` -/
def f : Code := ⟨0x1000#64, #[0x00000293#32, 0x00000693#32, 0x005583b3#32, 0x0003c303#32,
  0x006686b3#32, 0x00128293#32, 0xfec2e8e3#32, 0x00068513#32, 0x00008067#32]⟩
def Df : Dom := [(0x1000, 36)]

/-- The same with `addw a3, a3, t1`. -/
def g : Code := ⟨0x2000#64, #[0x00000293#32, 0x00000693#32, 0x005583b3#32, 0x0003c303#32,
  0x006686bb#32, 0x00128293#32, 0xfec2e8e3#32, 0x00068513#32, 0x00008067#32]⟩
def Dg : Dom := [(0x2000, 36)]

def lt (a b : Tm) : Tm := .br .bltu a b

/-- Registers kept at a cut: all but `t0`, `t1`, `t2`, `a3`. -/
def kept : List Reg :=
  [1, 2, 3, 4, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29,
   30, 31]

def headCut (pc : Word) : Cut :=
  let regs : List (Reg × Tm) := (5, .var 32) :: (13, .var 33) :: kept.map fun r => (r, .var r.val)
  { pcL := pc, pcR := pc, vars := [32, 33], regsL := regs, regsR := regs,
    facts := [lt (.var 32) (.var 12), lt (.var 12) (.lit 0x100000000)] }

def exitCut (pc : Word) : Cut :=
  let regs : List (Reg × Tm) := (13, .var 34) :: kept.map fun r => (r, .var r.val)
  { pcL := pc, pcR := pc, vars := [34], regsL := regs, regsR := regs }

/-- One iteration adds `in[k]`. -/
def byte : Tm := .ld .lbu (.mvar 1) (.rop .add (.var 11) (.var 32))

def SF : SumSpec :=
  { C := headCut 0x1008, E := exitCut 0x101c, k := 32, a := 33, s := 34, fixed := [], g := byte,
    N := .var 12, fuel := 16 }

def SG : SumSpec :=
  { C := headCut 0x2008, E := exitCut 0x201c, k := 32, a := 33, s := 34, fixed := [], g := byte,
    N := .var 12, fuel := 16, w32 := true }

abbrev I := NoCompiler.ISA.RV64.Rel.Lowered.isa
def dec := decArith

theorem f_ok : SF.check I dec f Df = true := by native_decide
theorem g_ok : SG.check I dec g Dg = true := by native_decide

/-- `SF` as the certificate tool writes it (relcert.rs `SUM_SRC`; its test `sum_block` pins this
    literal). -/
def SC : SumSpec :=
  { C := { pcL := 0x1008#64, pcR := 0x1008#64, vars := [32, 33], regsL := [((5 : Reg), ((.var 32) : Tm)), ((13 : Reg), ((.var 33) : Tm)), ((1 : Reg), ((.var 1) : Tm)), ((2 : Reg), ((.var 2) : Tm)), ((3 : Reg), ((.var 3) : Tm)), ((4 : Reg), ((.var 4) : Tm)), ((8 : Reg), ((.var 8) : Tm)), ((9 : Reg), ((.var 9) : Tm)), ((10 : Reg), ((.var 10) : Tm)), ((11 : Reg), ((.var 11) : Tm)), ((12 : Reg), ((.var 12) : Tm)), ((14 : Reg), ((.var 14) : Tm)), ((15 : Reg), ((.var 15) : Tm)), ((16 : Reg), ((.var 16) : Tm)), ((17 : Reg), ((.var 17) : Tm)), ((18 : Reg), ((.var 18) : Tm)), ((19 : Reg), ((.var 19) : Tm)), ((20 : Reg), ((.var 20) : Tm)), ((21 : Reg), ((.var 21) : Tm)), ((22 : Reg), ((.var 22) : Tm)), ((23 : Reg), ((.var 23) : Tm)), ((24 : Reg), ((.var 24) : Tm)), ((25 : Reg), ((.var 25) : Tm)), ((26 : Reg), ((.var 26) : Tm)), ((27 : Reg), ((.var 27) : Tm)), ((28 : Reg), ((.var 28) : Tm)), ((29 : Reg), ((.var 29) : Tm)), ((30 : Reg), ((.var 30) : Tm)), ((31 : Reg), ((.var 31) : Tm))], regsR := [((5 : Reg), ((.var 32) : Tm)), ((13 : Reg), ((.var 33) : Tm)), ((1 : Reg), ((.var 1) : Tm)), ((2 : Reg), ((.var 2) : Tm)), ((3 : Reg), ((.var 3) : Tm)), ((4 : Reg), ((.var 4) : Tm)), ((8 : Reg), ((.var 8) : Tm)), ((9 : Reg), ((.var 9) : Tm)), ((10 : Reg), ((.var 10) : Tm)), ((11 : Reg), ((.var 11) : Tm)), ((12 : Reg), ((.var 12) : Tm)), ((14 : Reg), ((.var 14) : Tm)), ((15 : Reg), ((.var 15) : Tm)), ((16 : Reg), ((.var 16) : Tm)), ((17 : Reg), ((.var 17) : Tm)), ((18 : Reg), ((.var 18) : Tm)), ((19 : Reg), ((.var 19) : Tm)), ((20 : Reg), ((.var 20) : Tm)), ((21 : Reg), ((.var 21) : Tm)), ((22 : Reg), ((.var 22) : Tm)), ((23 : Reg), ((.var 23) : Tm)), ((24 : Reg), ((.var 24) : Tm)), ((25 : Reg), ((.var 25) : Tm)), ((26 : Reg), ((.var 26) : Tm)), ((27 : Reg), ((.var 27) : Tm)), ((28 : Reg), ((.var 28) : Tm)), ((29 : Reg), ((.var 29) : Tm)), ((30 : Reg), ((.var 30) : Tm)), ((31 : Reg), ((.var 31) : Tm))], facts := [((.br .bltu (.var 32) (.var 12)) : Tm), ((.br .bltu (.var 12) (.lit 0x100000000#64)) : Tm)] }, E := { pcL := 0x101c#64, pcR := 0x101c#64, vars := [34], regsL := [((13 : Reg), ((.var 34) : Tm)), ((1 : Reg), ((.var 1) : Tm)), ((2 : Reg), ((.var 2) : Tm)), ((3 : Reg), ((.var 3) : Tm)), ((4 : Reg), ((.var 4) : Tm)), ((8 : Reg), ((.var 8) : Tm)), ((9 : Reg), ((.var 9) : Tm)), ((10 : Reg), ((.var 10) : Tm)), ((11 : Reg), ((.var 11) : Tm)), ((12 : Reg), ((.var 12) : Tm)), ((14 : Reg), ((.var 14) : Tm)), ((15 : Reg), ((.var 15) : Tm)), ((16 : Reg), ((.var 16) : Tm)), ((17 : Reg), ((.var 17) : Tm)), ((18 : Reg), ((.var 18) : Tm)), ((19 : Reg), ((.var 19) : Tm)), ((20 : Reg), ((.var 20) : Tm)), ((21 : Reg), ((.var 21) : Tm)), ((22 : Reg), ((.var 22) : Tm)), ((23 : Reg), ((.var 23) : Tm)), ((24 : Reg), ((.var 24) : Tm)), ((25 : Reg), ((.var 25) : Tm)), ((26 : Reg), ((.var 26) : Tm)), ((27 : Reg), ((.var 27) : Tm)), ((28 : Reg), ((.var 28) : Tm)), ((29 : Reg), ((.var 29) : Tm)), ((30 : Reg), ((.var 30) : Tm)), ((31 : Reg), ((.var 31) : Tm))], regsR := [((13 : Reg), ((.var 34) : Tm)), ((1 : Reg), ((.var 1) : Tm)), ((2 : Reg), ((.var 2) : Tm)), ((3 : Reg), ((.var 3) : Tm)), ((4 : Reg), ((.var 4) : Tm)), ((8 : Reg), ((.var 8) : Tm)), ((9 : Reg), ((.var 9) : Tm)), ((10 : Reg), ((.var 10) : Tm)), ((11 : Reg), ((.var 11) : Tm)), ((12 : Reg), ((.var 12) : Tm)), ((14 : Reg), ((.var 14) : Tm)), ((15 : Reg), ((.var 15) : Tm)), ((16 : Reg), ((.var 16) : Tm)), ((17 : Reg), ((.var 17) : Tm)), ((18 : Reg), ((.var 18) : Tm)), ((19 : Reg), ((.var 19) : Tm)), ((20 : Reg), ((.var 20) : Tm)), ((21 : Reg), ((.var 21) : Tm)), ((22 : Reg), ((.var 22) : Tm)), ((23 : Reg), ((.var 23) : Tm)), ((24 : Reg), ((.var 24) : Tm)), ((25 : Reg), ((.var 25) : Tm)), ((26 : Reg), ((.var 26) : Tm)), ((27 : Reg), ((.var 27) : Tm)), ((28 : Reg), ((.var 28) : Tm)), ((29 : Reg), ((.var 29) : Tm)), ((30 : Reg), ((.var 30) : Tm)), ((31 : Reg), ((.var 31) : Tm))], facts := [] }, k := 32, a := 33, s := 34, fixed := [], g := ((.ld .lbu (.mvar 1) (.rop .add (.var 11) (.var 32))) : Tm), N := ((.var 12) : Tm), fuel := 16, w32 := false }

theorem sc_ok : SC.check I dec f Df = true := by native_decide

-- Rejections, evaluated (`#guard`).
/- The 64-bit summary for the `addw` loop, and the 32-bit one for the `add` loop. -/
#guard SG.check I dec f Df = false
#guard SF.check I dec g Dg = false
/- A wrong summand (`in[k+1]`). -/
#guard ({ SF with g := .ld .lbu (.mvar 1) (.rop .add (.rop .add (.var 11) (.var 32)) (.lit 1)) } :
  SumSpec).check I dec f Df = false
/- A summand over a variable that is not kept (the accumulator itself). -/
#guard ({ SF with g := .var 33 } : SumSpec).check I dec f Df = false
/- A wrong bound. -/
#guard ({ SF with N := .rop .add (.var 12) (.lit 1) } : SumSpec).check I dec f Df = false
/- The exit taken for the head. -/
#guard ({ SF with E := exitCut 0x1008 } : SumSpec).check I dec f Df = false

end RelTests.SumRule
