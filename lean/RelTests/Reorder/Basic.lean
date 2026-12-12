import NoCompiler.Rel.Reorder.Certificate
import NoCompiler.ISA.RV64.Rel.Checker.Soundness
open NoCompiler.ISA.RV64
open NoCompiler.ISA.RV64.Rel

/-! # The reorder rule (docs/implementation/relational-checker.md, "Reordering loop iterations")

`out[i] = in[i] + 1` for `i < N`, forward (left) and backward (right). Each iteration writes
its own cell `out + i` and reads `in`, which lies after `out`. The rule checks each side once
(`Spec.check`, `visitOk`) and compares the cells (`pairCheck`); `reorder_full` then gives equal
memory at the exits.

Registers: `a0 = out`, `a1 = in`, `a2 = N`; `t0` the counter.
-/

namespace RelTests.Reorder
open NoCompiler NoCompiler.Rel NoCompiler.Rel.Reorder

/-- ```
  li t0, 0
head: add t2, a1, t0; lbu t1, 0(t2); addi t1, t1, 1
  add t2, a0, t0; sb t1, 0(t2); addi t0, t0, 1; bltu t0, a2, head
  ret
``` -/
def fwd : Code := ⟨0x1000#64, #[0x00000293#32, 0x005583b3#32, 0x0003c303#32, 0x00130313#32,
  0x005503b3#32, 0x00638023#32, 0x00128293#32, 0xfec2e4e3#32, 0x00008067#32]⟩
def Df : Dom := [(0x1000, 36)]

/-- ```
  mv t0, a2
head: addi t0, t0, -1; add t2, a1, t0; lbu t1, 0(t2); addi t1, t1, 1
  add t2, a0, t0; sb t1, 0(t2); bnez t0, head
  ret
``` -/
def bwd : Code := ⟨0x2000#64, #[0x00060293#32, 0xfff28293#32, 0x005583b3#32, 0x0003c303#32,
  0x00130313#32, 0x005503b3#32, 0x00638023#32, 0xfe0294e3#32, 0x00008067#32]⟩
def Db : Dom := [(0x2000, 36)]

/-- Forward, reading the *next* out cell: `out[i] = out[i+1] + 1` (each iteration reads a cell a
    later iteration writes). -/
def rawf : Code := ⟨0x3000#64, #[0x00000293#32, 0x005503b3#32, 0x0013c303#32, 0x00130313#32,
  0x00638023#32, 0x00128293#32, 0xfec2e6e3#32, 0x00008067#32]⟩
def Drf : Dom := [(0x3000, 32)]

/-- The same, backward: it reads the cells the earlier iterations already wrote. -/
def rawb : Code := ⟨0x4000#64, #[0x00060293#32, 0xfff28293#32, 0x005503b3#32, 0x0013c303#32,
  0x00130313#32, 0x00638023#32, 0xfe0296e3#32, 0x00008067#32]⟩
def Drb : Dom := [(0x4000, 32)]

def le (a b : Tm) : Tm := .br .bgeu b a
def lt (a b : Tm) : Tm := .br .bltu a b
def add (a b : Tm) : Tm := .rop .add a b

/-- `in` after `out`, both below `2^60` (no wrap-around), `N < 2^32`. -/
def sepFacts : List Tm :=
  [le (add (.var 10) (.var 12)) (.var 11), lt (.var 11) (.lit 0x1000000000000000),
   lt (.var 10) (.lit 0x1000000000000000),
   lt (.var 12) (.lit 0x100000000)]

/-- All registers but `t0`, `t1`, `t2` kept; `t0 = var 32`. -/
def kept : List Reg :=
  [1, 2, 3, 4, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28,
   29, 30, 31]

def headCut (pc : Word) (facts : List Tm) : Cut :=
  let regs : List (Reg × Tm) := (5, .var 32) :: kept.map fun r => (r, .var r.val)
  { pcL := pc, pcR := pc, vars := [32], regsL := regs, regsR := regs, facts := facts }

/-- Left: rank `t0`, cell `out + t0`. -/
def SL : Spec :=
  { C := headCut 0x1004 (lt (.var 32) (.var 12) :: sepFacts), exit := 0x1020,
    rank := .reg 5, N := .reg 12, cells := [.add (.reg 10) (.reg 5)], zone := 0, fuel := 64 }

/-- Right: `t0 = c` counts down from `N`; rank `N − c`, cell `out + c − 1`. -/
def SR : Spec :=
  { C := headCut 0x2004 (le (.lit 1) (.var 32) :: le (.var 32) (.var 12) :: sepFacts), exit := 0x2020,
    rank := .add (.reg 12) (.mul (.lit (-1)) (.reg 5)), N := .reg 12,
    cells := [.add (.add (.reg 10) (.reg 5)) (.lit (-1))], zone := 0, fuel := 64 }

abbrev I := NoCompiler.ISA.RV64.Rel.Lowered.isa
abbrev M (tr : List Event) := traceMach tr
def dec := decArith
def outT : Tm := .var 10
def lenT : Tm := .var 12

theorem left_ok : SL.check I dec fwd Df = true := by native_decide
theorem left_visit : SL.visitOk I dec outT lenT 64 = true := by native_decide
theorem right_ok : SR.check I dec bwd Db = true := by native_decide
theorem right_visit : SR.visitOk I dec outT lenT 64 = true := by native_decide
theorem pair_ok : pairCheck I dec SL SR (SL.ends I dec fwd Df) (SR.ends I dec bwd Db) outT lenT = true := by
  native_decide

/-- **The two nests agree**: started at their first head visits (counter `0`, resp. `N`) on the
    same memory, with the same entry registers, they reach `ret` with equal memory. -/
theorem fwd_bwd (tr : List Event) (w0 : Nat → Word) {N : Nat} (hN : 0 < N)
    {u0 v0 sfL sfR : (M tr).S} {nL nR : Nat}
    (hiL : SL.Inv (M tr) I w0 N 0 u0) (hiR : SR.Inv (M tr) I w0 N 0 v0)
    (runL : Core.Run.N ((M tr).step fwd) ((M tr).inD Df) nL u0 sfL)
    (runR : Core.Run.N ((M tr).step bwd) ((M tr).inD Db) nR v0 sfR)
    (h0 : (M tr).mem u0 = (M tr).mem v0) :
    ∃ uE vE, SL.Exit (M tr) I w0 uE ∧ SR.Exit (M tr) I w0 vE ∧
      (∀ x, ¬ SL.Z I w0 x → (M tr).mem uE x = (M tr).mem vE x) := by
  obtain ⟨uE, vE, h1, h2, _, _, h5, -, -⟩ := reorder_full (traceSym tr) decArith_sound left_ok
    left_visit right_ok right_visit (Gen.callsOk_nil rfl) (Gen.callsOk_nil rfl) rfl rfl pair_ok (linksHold_nil _ _) w0 hN hN hiL hiR runL runR (fun x _ => congrFun h0 x)
  exact ⟨uE, vE, h1, h2, h5⟩

/-- The `reorder` block of the same proof as the certificate tool writes it (relcert.rs
    `REORDER_SRC`; its test `reorder_block` pins this literal). -/
def RC : ReorderCert :=
  { left := { C := { pcL := 0x1004#64, pcR := 0x1004#64, vars := [32], regsL := [((5 : Reg), ((.var 32) : Tm)), ((1 : Reg), ((.var 1) : Tm)), ((2 : Reg), ((.var 2) : Tm)), ((3 : Reg), ((.var 3) : Tm)), ((4 : Reg), ((.var 4) : Tm)), ((8 : Reg), ((.var 8) : Tm)), ((9 : Reg), ((.var 9) : Tm)), ((10 : Reg), ((.var 10) : Tm)), ((11 : Reg), ((.var 11) : Tm)), ((12 : Reg), ((.var 12) : Tm)), ((13 : Reg), ((.var 13) : Tm)), ((14 : Reg), ((.var 14) : Tm)), ((15 : Reg), ((.var 15) : Tm)), ((16 : Reg), ((.var 16) : Tm)), ((17 : Reg), ((.var 17) : Tm)), ((18 : Reg), ((.var 18) : Tm)), ((19 : Reg), ((.var 19) : Tm)), ((20 : Reg), ((.var 20) : Tm)), ((21 : Reg), ((.var 21) : Tm)), ((22 : Reg), ((.var 22) : Tm)), ((23 : Reg), ((.var 23) : Tm)), ((24 : Reg), ((.var 24) : Tm)), ((25 : Reg), ((.var 25) : Tm)), ((26 : Reg), ((.var 26) : Tm)), ((27 : Reg), ((.var 27) : Tm)), ((28 : Reg), ((.var 28) : Tm)), ((29 : Reg), ((.var 29) : Tm)), ((30 : Reg), ((.var 30) : Tm)), ((31 : Reg), ((.var 31) : Tm))], regsR := [((5 : Reg), ((.var 32) : Tm)), ((1 : Reg), ((.var 1) : Tm)), ((2 : Reg), ((.var 2) : Tm)), ((3 : Reg), ((.var 3) : Tm)), ((4 : Reg), ((.var 4) : Tm)), ((8 : Reg), ((.var 8) : Tm)), ((9 : Reg), ((.var 9) : Tm)), ((10 : Reg), ((.var 10) : Tm)), ((11 : Reg), ((.var 11) : Tm)), ((12 : Reg), ((.var 12) : Tm)), ((13 : Reg), ((.var 13) : Tm)), ((14 : Reg), ((.var 14) : Tm)), ((15 : Reg), ((.var 15) : Tm)), ((16 : Reg), ((.var 16) : Tm)), ((17 : Reg), ((.var 17) : Tm)), ((18 : Reg), ((.var 18) : Tm)), ((19 : Reg), ((.var 19) : Tm)), ((20 : Reg), ((.var 20) : Tm)), ((21 : Reg), ((.var 21) : Tm)), ((22 : Reg), ((.var 22) : Tm)), ((23 : Reg), ((.var 23) : Tm)), ((24 : Reg), ((.var 24) : Tm)), ((25 : Reg), ((.var 25) : Tm)), ((26 : Reg), ((.var 26) : Tm)), ((27 : Reg), ((.var 27) : Tm)), ((28 : Reg), ((.var 28) : Tm)), ((29 : Reg), ((.var 29) : Tm)), ((30 : Reg), ((.var 30) : Tm)), ((31 : Reg), ((.var 31) : Tm))], facts := [((.bnot (.br .bltu (.var 11) (.rop .add (.var 10) (.var 12)))) : Tm), ((.br .bltu (.var 11) (.lit 0x1000000000000000#64)) : Tm), ((.br .bltu (.var 10) (.lit 0x1000000000000000#64)) : Tm), ((.br .bltu (.var 12) (.lit 0x100000000#64)) : Tm), ((.br .bltu (.var 32) (.var 12)) : Tm)] }, exit := 0x1020#64, rank := (.reg 5), N := (.reg 12), cells := [(.add (.reg 10) (.reg 5))], zone := 0, fuel := 64 }, right := { C := { pcL := 0x2004#64, pcR := 0x2004#64, vars := [32], regsL := [((5 : Reg), ((.var 32) : Tm)), ((1 : Reg), ((.var 1) : Tm)), ((2 : Reg), ((.var 2) : Tm)), ((3 : Reg), ((.var 3) : Tm)), ((4 : Reg), ((.var 4) : Tm)), ((8 : Reg), ((.var 8) : Tm)), ((9 : Reg), ((.var 9) : Tm)), ((10 : Reg), ((.var 10) : Tm)), ((11 : Reg), ((.var 11) : Tm)), ((12 : Reg), ((.var 12) : Tm)), ((13 : Reg), ((.var 13) : Tm)), ((14 : Reg), ((.var 14) : Tm)), ((15 : Reg), ((.var 15) : Tm)), ((16 : Reg), ((.var 16) : Tm)), ((17 : Reg), ((.var 17) : Tm)), ((18 : Reg), ((.var 18) : Tm)), ((19 : Reg), ((.var 19) : Tm)), ((20 : Reg), ((.var 20) : Tm)), ((21 : Reg), ((.var 21) : Tm)), ((22 : Reg), ((.var 22) : Tm)), ((23 : Reg), ((.var 23) : Tm)), ((24 : Reg), ((.var 24) : Tm)), ((25 : Reg), ((.var 25) : Tm)), ((26 : Reg), ((.var 26) : Tm)), ((27 : Reg), ((.var 27) : Tm)), ((28 : Reg), ((.var 28) : Tm)), ((29 : Reg), ((.var 29) : Tm)), ((30 : Reg), ((.var 30) : Tm)), ((31 : Reg), ((.var 31) : Tm))], regsR := [((5 : Reg), ((.var 32) : Tm)), ((1 : Reg), ((.var 1) : Tm)), ((2 : Reg), ((.var 2) : Tm)), ((3 : Reg), ((.var 3) : Tm)), ((4 : Reg), ((.var 4) : Tm)), ((8 : Reg), ((.var 8) : Tm)), ((9 : Reg), ((.var 9) : Tm)), ((10 : Reg), ((.var 10) : Tm)), ((11 : Reg), ((.var 11) : Tm)), ((12 : Reg), ((.var 12) : Tm)), ((13 : Reg), ((.var 13) : Tm)), ((14 : Reg), ((.var 14) : Tm)), ((15 : Reg), ((.var 15) : Tm)), ((16 : Reg), ((.var 16) : Tm)), ((17 : Reg), ((.var 17) : Tm)), ((18 : Reg), ((.var 18) : Tm)), ((19 : Reg), ((.var 19) : Tm)), ((20 : Reg), ((.var 20) : Tm)), ((21 : Reg), ((.var 21) : Tm)), ((22 : Reg), ((.var 22) : Tm)), ((23 : Reg), ((.var 23) : Tm)), ((24 : Reg), ((.var 24) : Tm)), ((25 : Reg), ((.var 25) : Tm)), ((26 : Reg), ((.var 26) : Tm)), ((27 : Reg), ((.var 27) : Tm)), ((28 : Reg), ((.var 28) : Tm)), ((29 : Reg), ((.var 29) : Tm)), ((30 : Reg), ((.var 30) : Tm)), ((31 : Reg), ((.var 31) : Tm))], facts := [((.bnot (.br .bltu (.var 11) (.rop .add (.var 10) (.var 12)))) : Tm), ((.br .bltu (.var 11) (.lit 0x1000000000000000#64)) : Tm), ((.br .bltu (.var 10) (.lit 0x1000000000000000#64)) : Tm), ((.br .bltu (.var 12) (.lit 0x100000000#64)) : Tm), ((.bnot (.br .bltu (.var 32) (.lit 0x1#64))) : Tm), ((.bnot (.br .bltu (.var 12) (.var 32))) : Tm)] }, exit := 0x2020#64, rank := (.add (.reg 12) (.mul (.lit 0xffffffffffffffff#64) (.reg 5))), N := (.reg 12), cells := [(.add (.add (.reg 10) (.reg 5)) (.mul (.lit 0xffffffffffffffff#64) (.lit 0x1#64)))], zone := 0, fuel := 64 }, out := ((.var 10) : Tm), len := ((.var 12) : Tm) }

theorem rc_ok : RC.check I dec fwd Df bwd Db = true := by native_decide

/-! ### Slots and cut variables (`AExp.slot`, `AExp.cvar`)

The forward loop keeps `out` in a stack slot (`sd a0, -8(sp)`; the cell is `[sp − 8] + t0`,
the zone the 8 bytes below `sp`); the backward loop's rank is `N − c` with the cut variable `c`. -/

/-- ```
  sd a0, -8(sp); li t0, 0
head: add t2, a1, t0; lbu t1, 0(t2); addi t1, t1, 1
  ld t3, -8(sp); add t2, t3, t0; sb t1, 0(t2); addi t0, t0, 1; bltu t0, a2, head
  ret
``` -/
def fwd2 : Code := ⟨0x5000#64, #[0xfea13c23#32, 0x00000293#32, 0x005583b3#32, 0x0003c303#32,
  0x00130313#32, 0xff813e03#32, 0x005e03b3#32, 0x00638023#32, 0x00128293#32, 0xfec2e2e3#32,
  0x00008067#32]⟩
def Df2 : Dom := [(0x5000, 44)]

/-- `out` and `in` end below the zone `[sp − 8, sp)`. -/
def stackFacts : List Tm :=
  [le (add (.var 10) (.var 12)) (.rop .sub (.var 2) (.lit 8)),
   le (add (add (.var 11) (.var 12)) (.lit 8)) (.rop .sub (.var 2) (.lit 8)),
   le (.lit 8) (.var 2), lt (.var 2) (.lit 0x4000000000000000)]

/-- The slot: `[sp − 8] = out`. -/
def slot8 : List (Tm × Nat × Tm) := [(.rop .add (.var 2) (.lit (-8)), 8, .var 10)]

def kept2 : List Reg := kept.filter (· != 28)

def headCut2 (pc : Word) (facts : List Tm) : Cut :=
  let regs : List (Reg × Tm) := (5, .var 32) :: kept2.map fun r => (r, .var r.val)
  { pcL := pc, pcR := pc, vars := [32], regsL := regs, regsR := regs, slotsL := slot8,
    slotsR := slot8, facts := facts }

def SL2 : Spec :=
  { C := headCut2 0x5008 (lt (.var 32) (.var 12) :: sepFacts ++ stackFacts), exit := 0x5028,
    rank := .reg 5, N := .reg 12, cells := [.add (.slot 2 (-8)) (.reg 5)], zone := 8, fuel := 64 }

def SR2 : Spec :=
  { C := headCut 0x2004 (le (.lit 1) (.var 32) :: le (.var 32) (.var 12) :: sepFacts ++ stackFacts),
    exit := 0x2020, rank := .add (.reg 12) (.mul (.lit (-1)) (.cvar 32)), N := .reg 12,
    cells := [.add (.add (.reg 10) (.reg 5)) (.lit (-1))], zone := 8, fuel := 64 }

/-- The same proof as the certificate tool writes it (relcert.rs `REORDER2_SRC`; its test
    `reorder_slot_cvar` pins this literal). -/
def RC2 : ReorderCert :=
  { left := { C := { pcL := 0x5008#64, pcR := 0x5008#64, vars := [32], regsL := [((5 : Reg), ((.var 32) : Tm)), ((1 : Reg), ((.var 1) : Tm)), ((2 : Reg), ((.var 2) : Tm)), ((3 : Reg), ((.var 3) : Tm)), ((4 : Reg), ((.var 4) : Tm)), ((8 : Reg), ((.var 8) : Tm)), ((9 : Reg), ((.var 9) : Tm)), ((10 : Reg), ((.var 10) : Tm)), ((11 : Reg), ((.var 11) : Tm)), ((12 : Reg), ((.var 12) : Tm)), ((13 : Reg), ((.var 13) : Tm)), ((14 : Reg), ((.var 14) : Tm)), ((15 : Reg), ((.var 15) : Tm)), ((16 : Reg), ((.var 16) : Tm)), ((17 : Reg), ((.var 17) : Tm)), ((18 : Reg), ((.var 18) : Tm)), ((19 : Reg), ((.var 19) : Tm)), ((20 : Reg), ((.var 20) : Tm)), ((21 : Reg), ((.var 21) : Tm)), ((22 : Reg), ((.var 22) : Tm)), ((23 : Reg), ((.var 23) : Tm)), ((24 : Reg), ((.var 24) : Tm)), ((25 : Reg), ((.var 25) : Tm)), ((26 : Reg), ((.var 26) : Tm)), ((27 : Reg), ((.var 27) : Tm)), ((29 : Reg), ((.var 29) : Tm)), ((30 : Reg), ((.var 30) : Tm)), ((31 : Reg), ((.var 31) : Tm))], regsR := [((5 : Reg), ((.var 32) : Tm)), ((1 : Reg), ((.var 1) : Tm)), ((2 : Reg), ((.var 2) : Tm)), ((3 : Reg), ((.var 3) : Tm)), ((4 : Reg), ((.var 4) : Tm)), ((8 : Reg), ((.var 8) : Tm)), ((9 : Reg), ((.var 9) : Tm)), ((10 : Reg), ((.var 10) : Tm)), ((11 : Reg), ((.var 11) : Tm)), ((12 : Reg), ((.var 12) : Tm)), ((13 : Reg), ((.var 13) : Tm)), ((14 : Reg), ((.var 14) : Tm)), ((15 : Reg), ((.var 15) : Tm)), ((16 : Reg), ((.var 16) : Tm)), ((17 : Reg), ((.var 17) : Tm)), ((18 : Reg), ((.var 18) : Tm)), ((19 : Reg), ((.var 19) : Tm)), ((20 : Reg), ((.var 20) : Tm)), ((21 : Reg), ((.var 21) : Tm)), ((22 : Reg), ((.var 22) : Tm)), ((23 : Reg), ((.var 23) : Tm)), ((24 : Reg), ((.var 24) : Tm)), ((25 : Reg), ((.var 25) : Tm)), ((26 : Reg), ((.var 26) : Tm)), ((27 : Reg), ((.var 27) : Tm)), ((29 : Reg), ((.var 29) : Tm)), ((30 : Reg), ((.var 30) : Tm)), ((31 : Reg), ((.var 31) : Tm))], slotsL := [(((.rop .sub (.var 2) (.lit 0x8#64)) : Tm), 8, ((.var 10) : Tm))], slotsR := [(((.rop .sub (.var 2) (.lit 0x8#64)) : Tm), 8, ((.var 10) : Tm))], facts := [((.bnot (.br .bltu (.var 11) (.rop .add (.var 10) (.var 12)))) : Tm), ((.br .bltu (.var 11) (.lit 0x1000000000000000#64)) : Tm), ((.br .bltu (.var 10) (.lit 0x1000000000000000#64)) : Tm), ((.br .bltu (.var 12) (.lit 0x100000000#64)) : Tm), ((.bnot (.br .bltu (.rop .sub (.var 2) (.lit 0x8#64)) (.rop .add (.var 10) (.var 12)))) : Tm), ((.bnot (.br .bltu (.rop .sub (.var 2) (.lit 0x8#64)) (.rop .add (.rop .add (.var 11) (.var 12)) (.lit 0x8#64)))) : Tm), ((.bnot (.br .bltu (.var 2) (.lit 0x8#64))) : Tm), ((.br .bltu (.var 2) (.lit 0x4000000000000000#64)) : Tm), ((.br .bltu (.var 32) (.var 12)) : Tm)] }, exit := 0x5028#64, rank := (.reg 5), N := (.reg 12), cells := [(.add (.slot 2 0xfffffffffffffff8#64) (.reg 5))], zone := 8, fuel := 64 }, right := { C := { pcL := 0x2004#64, pcR := 0x2004#64, vars := [32], regsL := [((5 : Reg), ((.var 32) : Tm)), ((1 : Reg), ((.var 1) : Tm)), ((2 : Reg), ((.var 2) : Tm)), ((3 : Reg), ((.var 3) : Tm)), ((4 : Reg), ((.var 4) : Tm)), ((8 : Reg), ((.var 8) : Tm)), ((9 : Reg), ((.var 9) : Tm)), ((10 : Reg), ((.var 10) : Tm)), ((11 : Reg), ((.var 11) : Tm)), ((12 : Reg), ((.var 12) : Tm)), ((13 : Reg), ((.var 13) : Tm)), ((14 : Reg), ((.var 14) : Tm)), ((15 : Reg), ((.var 15) : Tm)), ((16 : Reg), ((.var 16) : Tm)), ((17 : Reg), ((.var 17) : Tm)), ((18 : Reg), ((.var 18) : Tm)), ((19 : Reg), ((.var 19) : Tm)), ((20 : Reg), ((.var 20) : Tm)), ((21 : Reg), ((.var 21) : Tm)), ((22 : Reg), ((.var 22) : Tm)), ((23 : Reg), ((.var 23) : Tm)), ((24 : Reg), ((.var 24) : Tm)), ((25 : Reg), ((.var 25) : Tm)), ((26 : Reg), ((.var 26) : Tm)), ((27 : Reg), ((.var 27) : Tm)), ((28 : Reg), ((.var 28) : Tm)), ((29 : Reg), ((.var 29) : Tm)), ((30 : Reg), ((.var 30) : Tm)), ((31 : Reg), ((.var 31) : Tm))], regsR := [((5 : Reg), ((.var 32) : Tm)), ((1 : Reg), ((.var 1) : Tm)), ((2 : Reg), ((.var 2) : Tm)), ((3 : Reg), ((.var 3) : Tm)), ((4 : Reg), ((.var 4) : Tm)), ((8 : Reg), ((.var 8) : Tm)), ((9 : Reg), ((.var 9) : Tm)), ((10 : Reg), ((.var 10) : Tm)), ((11 : Reg), ((.var 11) : Tm)), ((12 : Reg), ((.var 12) : Tm)), ((13 : Reg), ((.var 13) : Tm)), ((14 : Reg), ((.var 14) : Tm)), ((15 : Reg), ((.var 15) : Tm)), ((16 : Reg), ((.var 16) : Tm)), ((17 : Reg), ((.var 17) : Tm)), ((18 : Reg), ((.var 18) : Tm)), ((19 : Reg), ((.var 19) : Tm)), ((20 : Reg), ((.var 20) : Tm)), ((21 : Reg), ((.var 21) : Tm)), ((22 : Reg), ((.var 22) : Tm)), ((23 : Reg), ((.var 23) : Tm)), ((24 : Reg), ((.var 24) : Tm)), ((25 : Reg), ((.var 25) : Tm)), ((26 : Reg), ((.var 26) : Tm)), ((27 : Reg), ((.var 27) : Tm)), ((28 : Reg), ((.var 28) : Tm)), ((29 : Reg), ((.var 29) : Tm)), ((30 : Reg), ((.var 30) : Tm)), ((31 : Reg), ((.var 31) : Tm))], facts := [((.bnot (.br .bltu (.var 11) (.rop .add (.var 10) (.var 12)))) : Tm), ((.br .bltu (.var 11) (.lit 0x1000000000000000#64)) : Tm), ((.br .bltu (.var 10) (.lit 0x1000000000000000#64)) : Tm), ((.br .bltu (.var 12) (.lit 0x100000000#64)) : Tm), ((.bnot (.br .bltu (.rop .sub (.var 2) (.lit 0x8#64)) (.rop .add (.var 10) (.var 12)))) : Tm), ((.bnot (.br .bltu (.rop .sub (.var 2) (.lit 0x8#64)) (.rop .add (.rop .add (.var 11) (.var 12)) (.lit 0x8#64)))) : Tm), ((.bnot (.br .bltu (.var 2) (.lit 0x8#64))) : Tm), ((.br .bltu (.var 2) (.lit 0x4000000000000000#64)) : Tm), ((.bnot (.br .bltu (.var 32) (.lit 0x1#64))) : Tm), ((.bnot (.br .bltu (.var 12) (.var 32))) : Tm)] }, exit := 0x2020#64, rank := (.add (.reg 12) (.mul (.lit 0xffffffffffffffff#64) (.cvar 32))), N := (.reg 12), cells := [(.add (.add (.reg 10) (.reg 5)) (.mul (.lit 0xffffffffffffffff#64) (.lit 0x1#64)))], zone := 8, fuel := 64 }, out := ((.var 10) : Tm), len := ((.var 12) : Tm) }

/-- The hand-built specs above give the same check. -/
theorem rc2_specs : ({ left := SL2, right := SR2, out := outT, len := lenT } : ReorderCert).check
    I dec fwd2 Df2 bwd Db = true := by native_decide

theorem rc2_ok : RC2.check I dec fwd2 Df2 bwd Db = true := by native_decide

/- A cut variable in a cell is refused (cells are a function of the machine state). -/
#guard ({ SR2 with cells := [.add (.add (.reg 10) (.cvar 32)) (.lit (-1))] } : Spec).check I dec bwd Db = false
/- A slot the cut does not declare: the cell's start term keeps its load, not pure. -/
#guard ({ SL2 with cells := [.add (.slot 2 (-16)) (.reg 5)] } : Spec).visitOk I dec outT lenT 64 = false

-- Rejections, evaluated (`#guard`).
/- Read after write across iterations: `out[i] = out[i+1] + 1` forward against backward (they
   differ: forward reads the old `out[i+1]`, backward the new one). Each side passes its own check;
   the cell comparison fails. -/
def factsF : List Tm := lt (.var 32) (.var 12) :: sepFacts
def factsB : List Tm := le (.lit 1) (.var 32) :: le (.var 32) (.var 12) :: sepFacts
def SF : Spec := { SL with C := headCut 0x3004 factsF, exit := 0x301c }
def SB : Spec := { SR with C := headCut 0x4004 factsB, exit := 0x401c }
#guard SF.check I dec rawf Drf && SB.check I dec rawb Drb
#guard pairCheck I dec SF SB (SF.ends I dec rawf Drf) (SB.ends I dec rawb Drb) outT lenT = false
/- Forward against the read-after-write backward loop (different functions): rejected. -/
#guard pairCheck I dec SL SB (SL.ends I dec fwd Df) (SB.ends I dec rawb Drb) outT lenT = false
/- Overlapping writes: every iteration claims the one cell `out`; the stores to `out + i` are
   outside it. -/
#guard ({ SL with cells := [.reg 10] } : Spec).check I dec fwd Df = false
/- Two iterations with one cell: the cell `out` for every iteration of a loop that stores there
   only is refused by the injectivity check (the two-copy query). -/
#guard ({ SL with cells := [.reg 10] } : Spec).visitOk I dec outT lenT 64 = false
/- A missing cell: no cell for the stored byte. -/
#guard ({ SL with cells := [] } : Spec).check I dec fwd Df = false
/- A wrong mapping: the backward loop's cell as `out + c` (off by one). -/
#guard ({ SR with cells := [.add (.reg 10) (.reg 5)] } : Spec).check I dec bwd Db = false
/- A wrong rank: the counter itself, which goes down. -/
#guard ({ SR with rank := .reg 5 } : Spec).check I dec bwd Db = false

/- The certificate with the right cell off by one. -/
#guard ({ RC with right := { RC.right with cells := [.add (.reg 10) (.reg 5)] } } : ReorderCert).check
  I dec fwd Df bwd Db = false

end RelTests.Reorder
