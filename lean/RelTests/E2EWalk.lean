import RelTests.E2ETwoCalls
import NoCompiler.Rel.Walk
-- The two-call program of E2ETwoCalls, now through the generic walker `Rel.Walk.walk`:
-- the unchanged code is handled by one Bool table (`ctx_ok`, kernel `decide`) and no
-- instruction-specific proof; the changed function is the black box `call_abi`
-- (`Rel.equiv_of_typed` via `SumTotal.total_equiv` + `Agree.run_transport`).
-- Syscalls under any common environment `E`.
namespace RelTests.E2EWalk
open NoCompiler NoCompiler.Rel NoCompiler.Rel.Agree NoCompiler.Rel.Walk RelTests.SumTotal
open RelTests.E2ETwoCalls (ofList saved E Eret PA PB agreeL agreeR call_abi)

def all : Reg → Bool := fun _ => true

/-- Registers known equal at each pc of the unchanged code. -/
def Vtbl : List (Word × (Reg → Bool)) :=
  [(0x11100, all), (0x11104, all), (0x11108, all), (0x1110c, Eret),
   (0x11110, ofList (saved ++ [10])), (0x11114, ofList (saved ++ [10, 11])),
   (0x11118, Eret), (0x1111c, ofList (saved ++ [10, 17]))]
def V (q : Word) : Reg → Bool := match Vtbl.lookup q with | some v => v | none => Eret

/-- Left constants (only `a7 = 93` before the ECALL). -/
def K (q : Word) : Konst := if q = 0x1111c#64 then [(17, 93#64)] else []

theorem ctx_ok : ctxOk PA PB DL eL V K E Eret = true := by decide +kernel
theorem no_jalr : noJalr PA DL = true := by decide +kernel
theorem dom_eq : DR = DL := by decide

/-- Whole-program partial equivalence, in every common environment `E`. Hypothesis `callPre`
    (O3, the caller's side of the contract): every reachable call of B satisfies the callee
    signatures and has an aligned sp. It is what a typed proof of the caller provides at its call
    sites; nothing else about the unchanged code is proved by hand. -/
theorem e2e (Env : Walk.Env) (T : Typed.TokEnv) (s l r : State) (hpc : s.pc = 0x11100#64)
    (callPre : ∀ u, Reach Env PA s u → u.pc = eL →
      aligned (u.reg Reg.sp) 16 ∧ ∃ a b : Typed.Val × Typed.TokFp,
        fnL.sig.Pre T a.1 a.2 u ∧ fnR.sig.Pre T b.1 b.2 u)
    (runL : Core.Run (StepE Env PA Perm.top) Live s l)
    (runR : Core.Run (StepE Env PB Perm.top) Live s r) :
    l.exit = r.exit ∧ l.trace = r.trace := by
  refine walk ctx_ok agreeL (dom_eq ▸ agreeR) (indirect_of_noJalr no_jalr) ?_
    (by rw [hpc]; decide) (by rw [hpc]; intro x hx; simp [K] at hx) runL runR
  intro uE t m mR rE pE xE agE raD raA bL bR
  obtain ⟨sp, a, b, hpL, hpR⟩ := callPre uE rE pE
  obtain ⟨ex, tr, ret⟩ := call_abi T a b agE ⟨pE, xE, raD, raA, sp⟩ hpL hpR bL (dom_eq ▸ bR)
  exact ⟨ex, tr, fun hx => let ⟨ag, pc, _, pres⟩ := ret hx; ⟨ag, pc, pres⟩⟩


theorem no_ecall_R : ∀ pc, DL.mem pc → PB.instr pc ≠ some .ecall := by
  have h : PB.entries.all (fun x => !decide (DL.mem x.1) || decode x.2 != some .ecall) = true := by
    decide +kernel
  intro pc hD hi
  obtain ⟨w, hw, hd⟩ := fetch_of_instr hi
  have := List.all_eq_true.1 h _ (Code.mem_entries_of_fetch hw)
  simp [hD, hd] at this

/-- Totality of B′ from an agreeing entry state: the typed proof of B′ (`total_equiv`'s first
    conjunct) gives a finished run from the left entry state; `run_transport` moves it. -/
theorem call_total (T : Typed.TokEnv) (a b : Typed.Val × Typed.TokFp) {tL tR : State}
    (ag : Agree E tL tR) (heL : Entry DL eL tL)
    (hpL : fnL.sig.Pre T a.1 a.2 tL) (hpR : fnR.sig.Pre T b.1 b.2 tL) :
    ∃ mR, NoCompiler.Rel.Run codeR DR tR mR := by
  have hcs : tL.setPc eR = tL := by
    have : tL.pc = eR := heL.pc
    cases tL; simp_all [State.setPc]
  obtain ⟨⟨-, sR, -, bR⟩, -⟩ := total_equiv T tL a b heL hpL (hcs ▸ heL) (hcs ▸ hpR)
  rw [hcs] at bR
  have raL : ∀ w, ((tL.reg 1 + (0 : BitVec 12).signExtend 64) &&& ~~~1, w) ∉ codeR.entries := by
    intro w hw
    rw [E2ETwoCalls.ret_mask _ heL.retAligned] at hw
    apply heL.ret
    have := of_decide_eq_true (List.all_eq_true.1 E2ETwoCalls.entries_in _ hw)
    simpa [DR, DL, fnR, fnL, RelTests.SumTotal.Right.fn_sum_endptr,
      RelTests.SumTotal.Left.fn_sum] using this
  have agL : Agree (E2ETwoCalls.VR tL.pc) tL tR := by
    rw [show tL.pc = 0x11120#64 from heL.pc]; exact ag
  obtain ⟨mR, bR', -⟩ := run_transport E2ETwoCalls.certR E2ETwoCalls.outsideR bR agL raL
  exact ⟨mR, bR'⟩

/-- **Left finishes ⇒ right finishes alike** (in every common environment): `C[B′]` is never
    stuck or diverging where `C[B]` finishes. B and B′ themselves finish and access only what
    their signatures allow (typed checker); the unchanged code steps in lockstep. -/
theorem e2e_total (Env : Walk.Env) (T : Typed.TokEnv) (s l : State) (hpc : s.pc = 0x11100#64)
    (callPre : ∀ u, Reach Env PA s u → u.pc = eL →
      aligned (u.reg Reg.sp) 16 ∧ ∃ a b : Typed.Val × Typed.TokFp,
        fnL.sig.Pre T a.1 a.2 u ∧ fnR.sig.Pre T b.1 b.2 u)
    (runL : Core.Run (StepE Env PA Perm.top) Live s l) :
    ∃ r, Core.Run (StepE Env PB Perm.top) Live s r ∧ l.exit = r.exit ∧ l.trace = r.trace := by
  refine walk_total ctx_ok agreeL (dom_eq ▸ agreeR) no_ecall_R (indirect_of_noJalr no_jalr) ?_ ?_
    (by rw [hpc]; decide) (by rw [hpc]; intro x hx; simp [K] at hx) runL
  · intro uE t m mR rE pE xE agE raD raA bL bR
    obtain ⟨sp, a, b, hpL, hpR⟩ := callPre uE rE pE
    obtain ⟨ex, tr, ret⟩ := call_abi T a b agE ⟨pE, xE, raD, raA, sp⟩ hpL hpR bL (dom_eq ▸ bR)
    exact ⟨ex, tr, fun hx => let ⟨ag, pc, _, pres⟩ := ret hx; ⟨ag, pc, pres⟩⟩
  · intro uE t m rE pE xE agE raD raA _
    obtain ⟨sp, a, b, hpL, hpR⟩ := callPre uE rE pE
    obtain ⟨mR, bR⟩ := call_total T a b agE ⟨pE, xE, raD, raA, sp⟩ hpL hpR
    exact ⟨mR, dom_eq ▸ bR⟩

end RelTests.E2EWalk
-- Axiom audit (expected: propext, Classical.choice, Quot.sound).
#print axioms RelTests.E2EWalk.e2e
#print axioms RelTests.E2EWalk.e2e_total
