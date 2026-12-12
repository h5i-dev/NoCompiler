import NoCompiler.ISA.RV64.Rel.Checker.Soundness
open NoCompiler.ISA.RV64.Rel

/-! # Calls as one step (`Cert.calls`, Gen `summ`)

Both functions call a leaf `absd` (`|a0 - a1|`, two paths) and add 1 to its result, the right one
through `t0` and `+3 - 2`. With `calls` listing `absd`, each call is one step: the callee's two
paths are merged into `a0 = ite (a0 <s a1) (a1 - a0) (a0 - a1)`, one path per side, and the two
results are the same term. A right side adding 2 is refused.

```
f:    addi sp, sp, -16; sd ra, 8(sp); jal ra, absd
      addi a0, a0, 1                      # right: mv t0, a0; addi a0, t0, 3; addi a0, a0, -2
      ld ra, 8(sp); addi sp, sp, 16; ret
      .p2align 6
absd: blt a0, a1, 1f; sub a0, a0, a1; ret
1:    sub a0, a1, a0; ret
```
-/

namespace RelTests.CallSummary
open NoCompiler NoCompiler.Rel

def nops : Array (BitVec 32) := Array.replicate 9 0x00000013#32
def absd : Array (BitVec 32) :=
  #[0x00b54663#32, 0x40b50533#32, 0x00008067#32, 0x40a58533#32, 0x00008067#32]

def cL : Code := ⟨0x1000#64, #[0xff010113#32, 0x00113423#32, 0x038000ef#32, 0x00150513#32,
  0x00813083#32, 0x01010113#32, 0x00008067#32] ++ nops ++ absd⟩
def cR : Code := ⟨0x2000#64, #[0xff010113#32, 0x00113423#32, 0x038000ef#32, 0x00050293#32,
  0x00328513#32, 0xffe50513#32, 0x00813083#32, 0x01010113#32, 0x00008067#32] ++
  Array.replicate 7 0x00000013#32 ++ absd⟩
/-- The right side adding 2. -/
def cN : Code := ⟨0x2000#64, #[0xff010113#32, 0x00113423#32, 0x038000ef#32, 0x00250513#32,
  0x00813083#32, 0x01010113#32, 0x00008067#32] ++ nops ++ absd⟩
def DL : Dom := [(0x1000, 84)]
def DR : Dom := [(0x2000, 84)]

def X : Cert := { outs := [10], zone := 16, calls := [0x1040, 0x2040] }

theorem call_step : check cL DL 0x1000 cR DR 0x2000 X = true := by native_decide
theorem call_step_neg : check cL DL 0x1000 cN DR 0x2000 X = false := by native_decide

/-- One path per side with the call summarized, two without. -/
def ends (X : Cert) : Option Nat :=
  (Gen.explore NoCompiler.ISA.RV64.Rel.Lowered.isa (Gen.cfgL NoCompiler.ISA.RV64.Rel.Lowered.isa decArith X cL DL) X.fuel [] (entrySide 0x1000)
    []).map List.length

theorem one_path : ends X = some 1 := by native_decide
theorem two_paths : ends { X with calls := [] } = some 2 := by native_decide

end RelTests.CallSummary
