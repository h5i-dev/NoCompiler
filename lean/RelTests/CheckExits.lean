import NoCompiler.ISA.RV64.Rel.Checker.Total
open NoCompiler.ISA.RV64.Rel

/-!
Exit addresses (`Cert.exits`) and the run-existence check (`runsV`), on one-instruction codes.

- Both sides `j 0x1100` from 0x1000: accepted with `exit 0x1100`, rejected without it, rejected
  with the exit inside a region, and rejected when the right side jumps to another exit.
- `runsV`: `addi a0, a0, 1; ret` has a run when `ra` is aligned (`ret` to a misaligned `ra` gets
  stuck); `lw a0, 0(a0); ret` has none without `a0 & 3 == 0`, and has one with it.

`native_decide` (the default route): `Lean.ofReduceBool`, `Lean.trustCompiler`.
-/

namespace RelTests.CheckExits
open NoCompiler NoCompiler.Rel

/-- `jal x0, 0x100` at 0x1000. -/
def jTo1100 : Code := ⟨0x1000, #[0x1000006f]⟩
/-- `jal x0, 0x104` at 0x1000. -/
def jTo1104 : Code := ⟨0x1000, #[0x1040006f]⟩
def D : Dom := [(0x1000, 4)]

def cert (exits : List Word) : Cert := { outs := [10], zone := 0, exits := exits }

theorem exit_accepted : checkV jTo1100 D 0x1000 jTo1100 D 0x1000 (cert [0x1100]) = true := by
  native_decide

theorem exit_needed : checkV jTo1100 D 0x1000 jTo1100 D 0x1000 (cert []) = false := by
  native_decide

theorem exit_in_region_rejected :
    checkV jTo1100 D 0x1000 jTo1100 D 0x1000 (cert [0x1100, 0x1000]) = false := by
  native_decide

theorem different_exits_rejected :
    checkV jTo1100 D 0x1000 jTo1104 D 0x1000 (cert [0x1100, 0x1104]) = false := by
  native_decide

/-- `addi a0, a0, 1; ret` at 0x2000. -/
def incr : Code := ⟨0x2000, #[0x00150513, 0x00008067]⟩
/-- `lw a0, 0(a0); ret` at 0x2000. -/
def load : Code := ⟨0x2000, #[0x00052503, 0x00008067]⟩
def D2 : Dom := [(0x2000, 8)]

/-- `r & 3 == 0`. -/
def aligned (r : Reg) : Tm := .br .beq (.rop .and (.var r) (.lit 3)) (.lit 0)

/-- `ret` jumps to `ra`: without `ra` aligned the run may get stuck there. -/
theorem runs_incr_ra : runsV incr D2 0x2000 (cert []) = false := by native_decide

theorem runs_incr : runsV incr D2 0x2000 { cert [] with pre := [aligned 1] } = true := by
  native_decide

theorem runs_load_misaligned :
    runsV load D2 0x2000 { cert [] with pre := [aligned 1] } = false := by native_decide

theorem runs_load_aligned :
    runsV load D2 0x2000 { cert [] with pre := [aligned 1, aligned 10] } = true := by
  native_decide

end RelTests.CheckExits
