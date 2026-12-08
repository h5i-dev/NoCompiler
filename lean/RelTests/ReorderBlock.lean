import NoCompiler.Rel.Reorder.GenBlock
import RelTests.Reorder

/-! # A reorder block inside the general checker (`checkWithBlocks`)

The functions `fwd` and `bwd` of RelTests/Reorder.lean, whole: the general checker runs from the
entries to the heads (`li t0, 0` against `mv t0, a2`), where the reorder block takes over; from the
block's exit cut it runs on to the `ret`s and compares the kept registers and the memory. -/

namespace RelTests.ReorderBlock
open NoCompiler NoCompiler.Rel NoCompiler.Rel.Gen NoCompiler.Rel.Reorder RelTests.Reorder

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
    (fun _ _ _ _ _ _ path checked ctx left right pcL pcR => by
      obtain ⟨regs, memory⟩ := Bool.and_eq_true_iff.mp checked
      exact final_obs (traceSym tr) decArith_sound path rfl regs memory ctx left right pcL pcR)
    runL runR

/- Without the block, the general checker cannot pass the loops at the heads cut. -/
#guard checkWithChecks I dec checks (fun _ _ p => p) fwd Df bwd Db X (entrySide 0x1000)
    (entrySide 0x2000) = false

/- A block whose right nest's cell is off by one: rejected. -/
#guard checkWithBlocks I dec checks (fun _ _ p => p) fwd Df bwd Db X (entrySide 0x1000)
    (entrySide 0x2000)
    [{ B with R := { B.R with right := { BR with cells := [.add (.reg 10) (.reg 5)] } } }] = false

end RelTests.ReorderBlock
