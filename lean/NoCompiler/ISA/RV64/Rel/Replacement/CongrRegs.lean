import NoCompiler.ISA.RV64.Rel.Replacement.Congr
open NoCompiler.ISA.RV64

/-!
RV64 **step congruence modulo a register set and a memory zone**: `step_congrZ` with the agreeing
registers and flags `V`, `F` given (for dead registers). Two codes holding the same instruction at
the pc take matching steps from states agreeing on `V`, `F` and memory outside `Z`, when the step
loads no byte of `Z` and the instruction's computed agreeing set from `V`, `F` exists (it reads no
register outside `V`); the results agree on that computed set.
-/
namespace NoCompiler.ISA.RV64.Rel.Replacement.Congr
open NoCompiler.Rel
open NoCompiler NoCompiler.Rel NoCompiler.Rel.Replacement NoCompiler.ISA.RV64.Rel.Replacement.Context NoCompiler.Machine

theorem step_congrVZ {c d : Code} {V : NoCompiler.ISA.RV64.Lowering.Reg → Bool} {F : FlagBit → Bool}
    {Z : Word → Prop} {i : Instr} {ops : List NoCompiler.ISA.RV64.Lowering.Op} {a : Ab NoCompiler.ISA.RV64.Lowering.Reg}
    {s s' t : State} (st : stepOf c s s') (hi : c.instr s.pc = some i)
    (hd : d.instr s.pc = some i) (hne : i ≠ .ecall)
    (hl : NoCompiler.ISA.RV64.Lowering.lower i = some ops) (hp : postList (fun _ => 1) true V F ops = some a)
    (ag : MAgree V F Z (NoCompiler.ISA.RV64.Lowering.view s) (NoCompiler.ISA.RV64.Lowering.view t))
    (miss : ∀ e ∈ (L.runAt i ops s).2, MissesRd Z e) :
    ∃ t', stepOf d t t' ∧ MAgree a.1 a.2 Z (NoCompiler.ISA.RV64.Lowering.view s') (NoCompiler.ISA.RV64.Lowering.view t') := by
  cases st with
  | sys _ hi' _ _ => rw [hi] at hi'; cases hi'; exact absurd rfl hne
  | exec hx hi' hok he =>
    rw [hi] at hi'
    cases hi'
    obtain ⟨ev, h | ⟨s1, t1, hs1, ht1, ag1⟩⟩ :=
      NoCompiler.Rel.Replacement.Lowered.exec_congr L (fun _ => 1) (fun _ _ _ _ => by simp [L, NoCompiler.ISA.RV64.Lowering.isa, NoCompiler.ISA.RV64.Lowering.sem]) hl hp ag miss
    · exact absurd he (by rw [show exec i s = L.exec i s from rfl, h.1]; simp)
    · have e1 : s1 = s' := by
        have : L.exec i s = exec i s := rfl
        rw [this, he] at hs1; cases hs1; rfl
      subst e1
      have hpc' : t.pc = s.pc := ag.pc.symm
      have hxt : t.exit = none := by
        have := ag.aux
        simp only [NoCompiler.ISA.RV64.Lowering.view, Prod.mk.injEq] at this
        rw [← this.2.2]; exact hx
      have hrt := runAt_ok hl (show exec i t = some t1 from ht1)
      have hr := runAt_ok hl he
      have hokt : InstrOk Perm.top i t := (NoCompiler.Rel.Replacement.Lowered.instrOk_congr L Perm.top hl ev hr hrt).mp hok
      exact ⟨t1, .exec hxt (hpc' ▸ hd) hokt ht1, ag1⟩

end NoCompiler.ISA.RV64.Rel.Replacement.Congr
