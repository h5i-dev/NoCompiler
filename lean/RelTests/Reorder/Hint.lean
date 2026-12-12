import RelTests.Reorder.Basic

/-! # A lemma hint inside a reorder unit (docs/implementation/relational-checker.md)

Two loops writing `out[2c] = out[2c+1] = in[c] + 1`, the left one computing the offset in
32 bits (`mulw`, as a compiler's `int` index does), the right one in 64 (`slli`). The left
cells are the addresses as the code computes them, `out + mulw(c, 2)` (+1). That they are the
right side's cells, and within `out .. out + len`, needs `mulw(c, 2) = 2c`, which the linear
decision does not know: the `mulwExact` hint (`c ≤ 2^30 − 1`, from `c < N < 2^30`) gives it.
Without the hint the certificate is rejected.
-/

namespace RelTests.ReorderHint
open NoCompiler NoCompiler.Rel NoCompiler.Rel.Reorder RelTests.Reorder

/-- ```
  li t0, 0
head: add t2, a1, t0; lbu t1, 0(t2); addi t1, t1, 1; li t4, 2; mulw t3, t0, t4
  add t2, a0, t3; sb t1, 0(t2); sb t1, 1(t2); addi t0, t0, 1; bltu t0, a2, head
  ret
``` -/
def lw : Code := ⟨0x6000#64, #[0x00000293#32, 0x005583b3#32, 0x0003c303#32, 0x00130313#32,
  0x00200e93#32, 0x03d28e3b#32, 0x01c503b3#32, 0x00638023#32, 0x006380a3#32, 0x00128293#32,
  0xfcc2eee3#32, 0x00008067#32]⟩
def Dl : Dom := [(0x6000, 48)]

/-- The same with `slli t3, t0, 1` for the `li`/`mulw` pair. -/
def rw : Code := ⟨0x7000#64, #[0x00000293#32, 0x005583b3#32, 0x0003c303#32, 0x00130313#32,
  0x00129e13#32, 0x01c503b3#32, 0x00638023#32, 0x006380a3#32, 0x00128293#32, 0xfec2e0e3#32,
  0x00008067#32]⟩
def Dr : Dom := [(0x7000, 44)]

/-- As the certificate tool writes it (relcert.rs `REORDER_HINT_SRC`; its test
    `reorder_hint_block` pins this literal). -/
def RH : ReorderCert :=
  { left := { C := { pcL := 0x6004#64, pcR := 0x6004#64, vars := [32], regsL := [((5 : Reg), ((.var 32) : Tm)), ((1 : Reg), ((.var 1) : Tm)), ((2 : Reg), ((.var 2) : Tm)), ((3 : Reg), ((.var 3) : Tm)), ((4 : Reg), ((.var 4) : Tm)), ((8 : Reg), ((.var 8) : Tm)), ((9 : Reg), ((.var 9) : Tm)), ((10 : Reg), ((.var 10) : Tm)), ((11 : Reg), ((.var 11) : Tm)), ((12 : Reg), ((.var 12) : Tm)), ((13 : Reg), ((.var 13) : Tm)), ((14 : Reg), ((.var 14) : Tm)), ((15 : Reg), ((.var 15) : Tm)), ((16 : Reg), ((.var 16) : Tm)), ((17 : Reg), ((.var 17) : Tm)), ((18 : Reg), ((.var 18) : Tm)), ((19 : Reg), ((.var 19) : Tm)), ((20 : Reg), ((.var 20) : Tm)), ((21 : Reg), ((.var 21) : Tm)), ((22 : Reg), ((.var 22) : Tm)), ((23 : Reg), ((.var 23) : Tm)), ((24 : Reg), ((.var 24) : Tm)), ((25 : Reg), ((.var 25) : Tm)), ((26 : Reg), ((.var 26) : Tm)), ((27 : Reg), ((.var 27) : Tm)), ((30 : Reg), ((.var 30) : Tm)), ((31 : Reg), ((.var 31) : Tm))], regsR := [((5 : Reg), ((.var 32) : Tm)), ((1 : Reg), ((.var 1) : Tm)), ((2 : Reg), ((.var 2) : Tm)), ((3 : Reg), ((.var 3) : Tm)), ((4 : Reg), ((.var 4) : Tm)), ((8 : Reg), ((.var 8) : Tm)), ((9 : Reg), ((.var 9) : Tm)), ((10 : Reg), ((.var 10) : Tm)), ((11 : Reg), ((.var 11) : Tm)), ((12 : Reg), ((.var 12) : Tm)), ((13 : Reg), ((.var 13) : Tm)), ((14 : Reg), ((.var 14) : Tm)), ((15 : Reg), ((.var 15) : Tm)), ((16 : Reg), ((.var 16) : Tm)), ((17 : Reg), ((.var 17) : Tm)), ((18 : Reg), ((.var 18) : Tm)), ((19 : Reg), ((.var 19) : Tm)), ((20 : Reg), ((.var 20) : Tm)), ((21 : Reg), ((.var 21) : Tm)), ((22 : Reg), ((.var 22) : Tm)), ((23 : Reg), ((.var 23) : Tm)), ((24 : Reg), ((.var 24) : Tm)), ((25 : Reg), ((.var 25) : Tm)), ((26 : Reg), ((.var 26) : Tm)), ((27 : Reg), ((.var 27) : Tm)), ((30 : Reg), ((.var 30) : Tm)), ((31 : Reg), ((.var 31) : Tm))], facts := [((.bnot (.br .bltu (.var 11) (.rop .add (.var 10) (.rop .mul (.lit 0x2#64) (.var 12))))) : Tm), ((.br .bltu (.var 11) (.lit 0x1000000000000000#64)) : Tm), ((.br .bltu (.var 10) (.lit 0x1000000000000000#64)) : Tm), ((.br .bltu (.var 12) (.lit 0x40000000#64)) : Tm), ((.br .bltu (.var 32) (.var 12)) : Tm)] }, exit := 0x602c#64, rank := (.reg 5), N := (.reg 12), cells := [(.add (.reg 10) (.rw .mulw (.reg 5) (.lit 0x2#64))), (.add (.add (.reg 10) (.rw .mulw (.reg 5) (.lit 0x2#64))) (.lit 0x1#64))], zone := 0, fuel := 64 }, right := { C := { pcL := 0x7004#64, pcR := 0x7004#64, vars := [32], regsL := [((5 : Reg), ((.var 32) : Tm)), ((1 : Reg), ((.var 1) : Tm)), ((2 : Reg), ((.var 2) : Tm)), ((3 : Reg), ((.var 3) : Tm)), ((4 : Reg), ((.var 4) : Tm)), ((8 : Reg), ((.var 8) : Tm)), ((9 : Reg), ((.var 9) : Tm)), ((10 : Reg), ((.var 10) : Tm)), ((11 : Reg), ((.var 11) : Tm)), ((12 : Reg), ((.var 12) : Tm)), ((13 : Reg), ((.var 13) : Tm)), ((14 : Reg), ((.var 14) : Tm)), ((15 : Reg), ((.var 15) : Tm)), ((16 : Reg), ((.var 16) : Tm)), ((17 : Reg), ((.var 17) : Tm)), ((18 : Reg), ((.var 18) : Tm)), ((19 : Reg), ((.var 19) : Tm)), ((20 : Reg), ((.var 20) : Tm)), ((21 : Reg), ((.var 21) : Tm)), ((22 : Reg), ((.var 22) : Tm)), ((23 : Reg), ((.var 23) : Tm)), ((24 : Reg), ((.var 24) : Tm)), ((25 : Reg), ((.var 25) : Tm)), ((26 : Reg), ((.var 26) : Tm)), ((27 : Reg), ((.var 27) : Tm)), ((29 : Reg), ((.var 29) : Tm)), ((30 : Reg), ((.var 30) : Tm)), ((31 : Reg), ((.var 31) : Tm))], regsR := [((5 : Reg), ((.var 32) : Tm)), ((1 : Reg), ((.var 1) : Tm)), ((2 : Reg), ((.var 2) : Tm)), ((3 : Reg), ((.var 3) : Tm)), ((4 : Reg), ((.var 4) : Tm)), ((8 : Reg), ((.var 8) : Tm)), ((9 : Reg), ((.var 9) : Tm)), ((10 : Reg), ((.var 10) : Tm)), ((11 : Reg), ((.var 11) : Tm)), ((12 : Reg), ((.var 12) : Tm)), ((13 : Reg), ((.var 13) : Tm)), ((14 : Reg), ((.var 14) : Tm)), ((15 : Reg), ((.var 15) : Tm)), ((16 : Reg), ((.var 16) : Tm)), ((17 : Reg), ((.var 17) : Tm)), ((18 : Reg), ((.var 18) : Tm)), ((19 : Reg), ((.var 19) : Tm)), ((20 : Reg), ((.var 20) : Tm)), ((21 : Reg), ((.var 21) : Tm)), ((22 : Reg), ((.var 22) : Tm)), ((23 : Reg), ((.var 23) : Tm)), ((24 : Reg), ((.var 24) : Tm)), ((25 : Reg), ((.var 25) : Tm)), ((26 : Reg), ((.var 26) : Tm)), ((27 : Reg), ((.var 27) : Tm)), ((29 : Reg), ((.var 29) : Tm)), ((30 : Reg), ((.var 30) : Tm)), ((31 : Reg), ((.var 31) : Tm))], facts := [((.bnot (.br .bltu (.var 11) (.rop .add (.var 10) (.rop .mul (.lit 0x2#64) (.var 12))))) : Tm), ((.br .bltu (.var 11) (.lit 0x1000000000000000#64)) : Tm), ((.br .bltu (.var 10) (.lit 0x1000000000000000#64)) : Tm), ((.br .bltu (.var 12) (.lit 0x40000000#64)) : Tm), ((.br .bltu (.var 32) (.var 12)) : Tm)] }, exit := 0x7028#64, rank := (.reg 5), N := (.reg 12), cells := [(.add (.reg 10) (.mul (.reg 5) (.lit 0x2#64))), (.add (.add (.reg 10) (.mul (.reg 5) (.lit 0x2#64))) (.lit 0x1#64))], zone := 0, fuel := 64 }, out := ((.var 10) : Tm), len := ((.rop .mul (.lit 0x2#64) (.var 12)) : Tm), lemmas := [{ lem := .mulwExact, args := [((.var 32) : Tm), ((.lit 0x2#64) : Tm), ((.lit 0x3fffffff#64) : Tm), ((.lit 0x2#64) : Tm)] }] }

/-- The sides explore with the certificate's hints as well: a side's exploration (`Spec.cfg`)
    decides its forks and loads with `decLem S.hints S.decX`, its own `hints`, while
    `ReorderCert.check` gives the lemmas only to the obligations' `dec`. As Person's
    `VisitCheck` does (`{ … with hints := RC.hints }`). -/
def withHints (R : ReorderCert) : ReorderCert :=
  { R with left := { R.left with hints := R.hints }, right := { R.right with hints := R.hints } }

theorem rh_ok : (withHints RH).check I dec lw Dl rw Dr = true := by native_decide

/- Without the hint: rejected. -/
#guard (withHints { RH with lemmas := [] }).check I dec lw Dl rw Dr = false
/- A hint whose premise the path does not give (bound too small): rejected. -/
#guard (withHints { RH with lemmas := [{ lem := .mulwExact, args := [.var 32, .lit 2, .lit 15, .lit 2]}] }).check
  I dec lw Dl rw Dr = false

end RelTests.ReorderHint
