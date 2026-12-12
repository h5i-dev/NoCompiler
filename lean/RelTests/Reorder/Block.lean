import NoCompiler.Rel.Checker.Gen.ReorderBlock
import RelTests.Reorder.Basic
open NoCompiler.ISA.RV64.Rel

/-! # A reorder block inside the general checker (`checkWithBlocks`)

The functions `fwd` and `bwd` of RelTests/Reorder.lean, whole: the general checker runs from the
entries to the heads (`li t0, 0` against `mv t0, a2`), where the reorder block takes over; from the
block's exit cut it runs on to the `ret`s and compares the kept registers and the memory. -/

namespace RelTests.ReorderBlock
open NoCompiler NoCompiler.Rel NoCompiler.Rel.Gen NoCompiler.ISA.RV64.Rel.Gen NoCompiler.Rel.Reorder RelTests.Reorder

/-- The registers both loops keep, at their exits. -/
def exitCut (pc : Word) : Cut :=
  let regs : List (Reg × Tm) := kept.map fun r => (r, .var r.val)
  { pcL := pc, pcR := pc, regsL := regs, regsR := regs }

def BL : Spec := { SL with exitC := some (exitCut 0x1020) }
def BR : Spec := { SR with exitC := some (exitCut 0x2020) }

def B : Block := { R := { left := BL, right := BR, out := outT, len := lenT } }

/-- The general cut at the heads: `t0 = 0` on the left, `t0 = N` on the right. -/
def headsCut : Cut :=
  let regs : List (Reg × Tm) := kept.map fun r => (r, .var r.val)
  { pcL := 0x1004, pcR := 0x2004, regsL := (5, .lit 0) :: regs, regsR := (5, .var 12) :: regs,
    facts := lt (.lit 0) (.var 12) :: sepFacts }

def X : Cert := { outs := [], zone := 0, pre := lt (.lit 0) (.var 12) :: sepFacts, cuts := [headsCut] }

/-- The callee-saved registers. -/
def keepRegs : List Reg := [2, 8, 9, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27]

def checks := defaultChecks I dec keepRegs X

theorem blocks_ok : checkWithBlocks I dec checks (fun _ _ p => p) fwd Df bwd Db X (entrySide 0x1000)
    (entrySide 0x2000) [B] = true := by native_decide

/-- **The functions agree**: from entry states the general checker relates (`Ctx`, `Rep`, the entry
    facts), finished runs of `fwd` and `bwd` end with equal kept registers and memory. -/
theorem fwd_bwd_whole (tr : List Event) {s t l r : (M tr).S} {ρ : Env}
    (ctx : Ctx I ρ s Df Db X.entryMemR ((M tr).mem t))
    (left : Rep (M tr) I.ra ρ (entrySide 0x1000) s) (right : Rep (M tr) I.ra ρ (entrySide 0x2000) t)
    (pre : (factsPath X.pre).Holds ρ)
    (runL : Core.Run ((M tr).step fwd) ((M tr).inD Df) s l)
    (runR : Core.Run ((M tr).step bwd) ((M tr).inD Db) t r) :
    FinalFrom keepRegs I X.outs X.zone s l r ((M tr).mem t) :=
  checkWithBlocks_sound (traceSym tr) decArith_sound blocks_ok
    (fun B hB => ReorderCert.linksOk_nil (by simp at hB; subst hB; rfl)) (fun _ _ _ _ h => h)
    ctx left right rfl rfl pre
    (fun _ _ _ _ _ _ path checked ctx left right pc _ => by
      obtain ⟨regs, memory⟩ := Bool.and_eq_true_iff.mp checked
      exact final_obs (traceSym tr) decArith_sound path rfl regs memory ctx left right pc)
    runL runR

/-- The same block as the certificate tool writes it (relcert.rs `REORDER_GEN_SRC`, the `reorder`
    block of RelTests/Reorder.lean with `block`, `bind a0 = a0` and the callee-saved registers at the
    exits; its test `reorder_gen_block` pins this literal). -/
def BT : Block := { R := { left := { C := { pcL := 0x1004#64, pcR := 0x1004#64, vars := [32], regsL := [((5 : Reg), ((.var 32) : Tm)), ((1 : Reg), ((.var 1) : Tm)), ((2 : Reg), ((.var 2) : Tm)), ((3 : Reg), ((.var 3) : Tm)), ((4 : Reg), ((.var 4) : Tm)), ((8 : Reg), ((.var 8) : Tm)), ((9 : Reg), ((.var 9) : Tm)), ((10 : Reg), ((.var 10) : Tm)), ((11 : Reg), ((.var 11) : Tm)), ((12 : Reg), ((.var 12) : Tm)), ((13 : Reg), ((.var 13) : Tm)), ((14 : Reg), ((.var 14) : Tm)), ((15 : Reg), ((.var 15) : Tm)), ((16 : Reg), ((.var 16) : Tm)), ((17 : Reg), ((.var 17) : Tm)), ((18 : Reg), ((.var 18) : Tm)), ((19 : Reg), ((.var 19) : Tm)), ((20 : Reg), ((.var 20) : Tm)), ((21 : Reg), ((.var 21) : Tm)), ((22 : Reg), ((.var 22) : Tm)), ((23 : Reg), ((.var 23) : Tm)), ((24 : Reg), ((.var 24) : Tm)), ((25 : Reg), ((.var 25) : Tm)), ((26 : Reg), ((.var 26) : Tm)), ((27 : Reg), ((.var 27) : Tm)), ((28 : Reg), ((.var 28) : Tm)), ((29 : Reg), ((.var 29) : Tm)), ((30 : Reg), ((.var 30) : Tm)), ((31 : Reg), ((.var 31) : Tm))], regsR := [((5 : Reg), ((.var 32) : Tm)), ((1 : Reg), ((.var 1) : Tm)), ((2 : Reg), ((.var 2) : Tm)), ((3 : Reg), ((.var 3) : Tm)), ((4 : Reg), ((.var 4) : Tm)), ((8 : Reg), ((.var 8) : Tm)), ((9 : Reg), ((.var 9) : Tm)), ((10 : Reg), ((.var 10) : Tm)), ((11 : Reg), ((.var 11) : Tm)), ((12 : Reg), ((.var 12) : Tm)), ((13 : Reg), ((.var 13) : Tm)), ((14 : Reg), ((.var 14) : Tm)), ((15 : Reg), ((.var 15) : Tm)), ((16 : Reg), ((.var 16) : Tm)), ((17 : Reg), ((.var 17) : Tm)), ((18 : Reg), ((.var 18) : Tm)), ((19 : Reg), ((.var 19) : Tm)), ((20 : Reg), ((.var 20) : Tm)), ((21 : Reg), ((.var 21) : Tm)), ((22 : Reg), ((.var 22) : Tm)), ((23 : Reg), ((.var 23) : Tm)), ((24 : Reg), ((.var 24) : Tm)), ((25 : Reg), ((.var 25) : Tm)), ((26 : Reg), ((.var 26) : Tm)), ((27 : Reg), ((.var 27) : Tm)), ((28 : Reg), ((.var 28) : Tm)), ((29 : Reg), ((.var 29) : Tm)), ((30 : Reg), ((.var 30) : Tm)), ((31 : Reg), ((.var 31) : Tm))], facts := [((.bnot (.br .bltu (.var 11) (.rop .add (.var 10) (.var 12)))) : Tm), ((.br .bltu (.var 11) (.lit 0x1000000000000000#64)) : Tm), ((.br .bltu (.var 10) (.lit 0x1000000000000000#64)) : Tm), ((.br .bltu (.var 12) (.lit 0x100000000#64)) : Tm), ((.br .bltu (.var 32) (.var 12)) : Tm)] }, exit := 0x1020#64, rank := (.reg 5), N := (.reg 12), cells := [(.add (.reg 10) (.reg 5))], zone := 0, fuel := 64, exitC := some { pcL := 0x1020#64, pcR := 0x1020#64, vars := [], regsL := [((1 : Reg), ((.var 1) : Tm)), ((2 : Reg), ((.var 2) : Tm)), ((8 : Reg), ((.var 8) : Tm)), ((9 : Reg), ((.var 9) : Tm)), ((18 : Reg), ((.var 18) : Tm)), ((19 : Reg), ((.var 19) : Tm)), ((20 : Reg), ((.var 20) : Tm)), ((21 : Reg), ((.var 21) : Tm)), ((22 : Reg), ((.var 22) : Tm)), ((23 : Reg), ((.var 23) : Tm)), ((24 : Reg), ((.var 24) : Tm)), ((25 : Reg), ((.var 25) : Tm)), ((26 : Reg), ((.var 26) : Tm)), ((27 : Reg), ((.var 27) : Tm))], regsR := [((1 : Reg), ((.var 1) : Tm)), ((2 : Reg), ((.var 2) : Tm)), ((8 : Reg), ((.var 8) : Tm)), ((9 : Reg), ((.var 9) : Tm)), ((18 : Reg), ((.var 18) : Tm)), ((19 : Reg), ((.var 19) : Tm)), ((20 : Reg), ((.var 20) : Tm)), ((21 : Reg), ((.var 21) : Tm)), ((22 : Reg), ((.var 22) : Tm)), ((23 : Reg), ((.var 23) : Tm)), ((24 : Reg), ((.var 24) : Tm)), ((25 : Reg), ((.var 25) : Tm)), ((26 : Reg), ((.var 26) : Tm)), ((27 : Reg), ((.var 27) : Tm))], facts := [] } }, right := { C := { pcL := 0x2004#64, pcR := 0x2004#64, vars := [32], regsL := [((5 : Reg), ((.var 32) : Tm)), ((1 : Reg), ((.var 1) : Tm)), ((2 : Reg), ((.var 2) : Tm)), ((3 : Reg), ((.var 3) : Tm)), ((4 : Reg), ((.var 4) : Tm)), ((8 : Reg), ((.var 8) : Tm)), ((9 : Reg), ((.var 9) : Tm)), ((10 : Reg), ((.var 10) : Tm)), ((11 : Reg), ((.var 11) : Tm)), ((12 : Reg), ((.var 12) : Tm)), ((13 : Reg), ((.var 13) : Tm)), ((14 : Reg), ((.var 14) : Tm)), ((15 : Reg), ((.var 15) : Tm)), ((16 : Reg), ((.var 16) : Tm)), ((17 : Reg), ((.var 17) : Tm)), ((18 : Reg), ((.var 18) : Tm)), ((19 : Reg), ((.var 19) : Tm)), ((20 : Reg), ((.var 20) : Tm)), ((21 : Reg), ((.var 21) : Tm)), ((22 : Reg), ((.var 22) : Tm)), ((23 : Reg), ((.var 23) : Tm)), ((24 : Reg), ((.var 24) : Tm)), ((25 : Reg), ((.var 25) : Tm)), ((26 : Reg), ((.var 26) : Tm)), ((27 : Reg), ((.var 27) : Tm)), ((28 : Reg), ((.var 28) : Tm)), ((29 : Reg), ((.var 29) : Tm)), ((30 : Reg), ((.var 30) : Tm)), ((31 : Reg), ((.var 31) : Tm))], regsR := [((5 : Reg), ((.var 32) : Tm)), ((1 : Reg), ((.var 1) : Tm)), ((2 : Reg), ((.var 2) : Tm)), ((3 : Reg), ((.var 3) : Tm)), ((4 : Reg), ((.var 4) : Tm)), ((8 : Reg), ((.var 8) : Tm)), ((9 : Reg), ((.var 9) : Tm)), ((10 : Reg), ((.var 10) : Tm)), ((11 : Reg), ((.var 11) : Tm)), ((12 : Reg), ((.var 12) : Tm)), ((13 : Reg), ((.var 13) : Tm)), ((14 : Reg), ((.var 14) : Tm)), ((15 : Reg), ((.var 15) : Tm)), ((16 : Reg), ((.var 16) : Tm)), ((17 : Reg), ((.var 17) : Tm)), ((18 : Reg), ((.var 18) : Tm)), ((19 : Reg), ((.var 19) : Tm)), ((20 : Reg), ((.var 20) : Tm)), ((21 : Reg), ((.var 21) : Tm)), ((22 : Reg), ((.var 22) : Tm)), ((23 : Reg), ((.var 23) : Tm)), ((24 : Reg), ((.var 24) : Tm)), ((25 : Reg), ((.var 25) : Tm)), ((26 : Reg), ((.var 26) : Tm)), ((27 : Reg), ((.var 27) : Tm)), ((28 : Reg), ((.var 28) : Tm)), ((29 : Reg), ((.var 29) : Tm)), ((30 : Reg), ((.var 30) : Tm)), ((31 : Reg), ((.var 31) : Tm))], facts := [((.bnot (.br .bltu (.var 11) (.rop .add (.var 10) (.var 12)))) : Tm), ((.br .bltu (.var 11) (.lit 0x1000000000000000#64)) : Tm), ((.br .bltu (.var 10) (.lit 0x1000000000000000#64)) : Tm), ((.br .bltu (.var 12) (.lit 0x100000000#64)) : Tm), ((.bnot (.br .bltu (.var 32) (.lit 0x1#64))) : Tm), ((.bnot (.br .bltu (.var 12) (.var 32))) : Tm)] }, exit := 0x2020#64, rank := (.add (.reg 12) (.mul (.lit 0xffffffffffffffff#64) (.reg 5))), N := (.reg 12), cells := [(.add (.add (.reg 10) (.reg 5)) (.mul (.lit 0xffffffffffffffff#64) (.lit 0x1#64)))], zone := 0, fuel := 64, exitC := some { pcL := 0x2020#64, pcR := 0x2020#64, vars := [], regsL := [((1 : Reg), ((.var 1) : Tm)), ((2 : Reg), ((.var 2) : Tm)), ((8 : Reg), ((.var 8) : Tm)), ((9 : Reg), ((.var 9) : Tm)), ((18 : Reg), ((.var 18) : Tm)), ((19 : Reg), ((.var 19) : Tm)), ((20 : Reg), ((.var 20) : Tm)), ((21 : Reg), ((.var 21) : Tm)), ((22 : Reg), ((.var 22) : Tm)), ((23 : Reg), ((.var 23) : Tm)), ((24 : Reg), ((.var 24) : Tm)), ((25 : Reg), ((.var 25) : Tm)), ((26 : Reg), ((.var 26) : Tm)), ((27 : Reg), ((.var 27) : Tm))], regsR := [((1 : Reg), ((.var 1) : Tm)), ((2 : Reg), ((.var 2) : Tm)), ((8 : Reg), ((.var 8) : Tm)), ((9 : Reg), ((.var 9) : Tm)), ((18 : Reg), ((.var 18) : Tm)), ((19 : Reg), ((.var 19) : Tm)), ((20 : Reg), ((.var 20) : Tm)), ((21 : Reg), ((.var 21) : Tm)), ((22 : Reg), ((.var 22) : Tm)), ((23 : Reg), ((.var 23) : Tm)), ((24 : Reg), ((.var 24) : Tm)), ((25 : Reg), ((.var 25) : Tm)), ((26 : Reg), ((.var 26) : Tm)), ((27 : Reg), ((.var 27) : Tm))], facts := [] } }, out := ((.var 10) : Tm), len := ((.var 12) : Tm) }, bind := [((10 : Nat), ((.var 10) : Tm))] }

theorem bt_ok : checkWithBlocks I dec checks (fun _ _ p => p) fwd Df bwd Db X (entrySide 0x1000)
    (entrySide 0x2000) [BT] = true := by native_decide

/- Without the block, the general checker cannot pass the loops at the heads cut. -/
#guard checkWithChecks I dec checks (fun _ _ p => p) fwd Df bwd Db X (entrySide 0x1000)
    (entrySide 0x2000) = false

/- A block whose right nest's cell is off by one: rejected. -/
#guard checkWithBlocks I dec checks (fun _ _ p => p) fwd Df bwd Db X (entrySide 0x1000)
    (entrySide 0x2000)
    [{ B with R := { B.R with right := { BR with cells := [.add (.reg 10) (.reg 5)] } } }] = false

end RelTests.ReorderBlock
