import Person.Program.Replacement.OneShot.Elf
import Person.Program.Replacement.OneShot.Targets
import NoCompiler.Deployment.RV64.Liveness.DeadEdges
open NoCompiler.ISA.RV64.Rel

namespace Person.Program.Replacement.OneShot.DeadEdges
open NoCompiler NoCompiler.Rel NoCompiler.Deployment.RV64 NoCompiler.Deployment.RV64.Elf
open NoCompiler.ISA.RV64.Rel.Replacement.Context
open Person.Program.Original (getL imgL)
open Person.Program.Replacement.OneShot.Targets (pairs)
open Person.Generated.HotPatch.ScansRequant (K S Xd Xj)

private theorem register_pairs :
    pairs.all (fun (_, q, t) => vLe (vAt K t) (postV imgL.fetch K q)) = true := by
  rw [Person.Program.Original.fetchL]
  decide +kernel

theorem regs {E : SysEnv} {initial b c : NoCompiler.ISA.RV64.Mixed.State}
    (prev : HasPairPredecessor E imgL fullDom initial pairs b)
    (step : NoCompiler.ISA.RV64.Mixed.Step imgL Perm.top b c) :
    vLe (vAt K c.integer.pc) (postV imgL.fetch K b.integer.pc) = true :=
  dead_regs_of_pair Person.Program.Replacement.OneShot.Targets.checked register_pairs prev step

theorem return_window_rejected : stackEdgeOk imgL.fetch S 0x8be48 0x8be18 = false := by
  rw [Person.Program.Original.fetchL]
  decide +kernel

private theorem return_sp :
    ((imgL.fetch 0x8be48).bind NoCompiler.ISA.RV64.Mixed.decodeFetched).bind spStep = some 0 := by
  rw [Person.Program.Original.fetchL]
  decide +kernel

private theorem source_window : wAt S 0x8be48 = [(0xfffffffffffffe58, 104)] := by decide +kernel
private theorem target_window : wAt S 0x8be18 = [(0xffffffffffffff98, 104)] := by decide +kernel

/-- The proposed inner-call continuation is incompatible with the current return window. -/
theorem return_stack_conflict {b c : NoCompiler.ISA.RV64.Mixed.State} (hs : b.integer.pc = 0x8be48)
    (ht : c.integer.pc = 0x8be18) (step : NoCompiler.ISA.RV64.Mixed.Step imgL Perm.top b c) :
    ∃ x, inWin (wAt S b.integer.pc) (b.integer.reg Reg.sp) x ∧
      ¬ inWin (wAt S c.integer.pc) (c.integer.reg Reg.sp) x := by
  obtain ⟨raw, op, hf, hd, _, run⟩ := step_inv step
  have hsp := return_sp
  rw [← hs] at hsp
  simp only [hf, hd, Option.bind_some] at hsp
  have hsame := spStep_sound run hsp
  change c.integer.reg Reg.sp = b.integer.reg Reg.sp + 0#64 at hsame
  rw [BitVec.add_zero] at hsame
  rw [hs, ht, source_window, target_window, hsame]
  let sp := b.integer.reg Reg.sp
  refine ⟨sp + 0xfffffffffffffe58, ⟨_, List.mem_singleton_self _, ?_⟩, ?_⟩
  · change ((sp + 0xfffffffffffffe58) - (sp + 0xfffffffffffffe58)).toNat < 104
    simp
  · rintro ⟨p, hp, hx⟩
    have hp' : p = (0xffffffffffffff98, 104) := List.mem_singleton.mp hp
    subst p
    change ((sp + 0xfffffffffffffe58) - (sp + 0xffffffffffffff98)).toNat < 104 at hx
    have hdiff : (sp + 0xfffffffffffffe58) - (sp + 0xffffffffffffff98) = 0xfffffffffffffec0 := by
      bv_omega
    rw [hdiff] at hx
    exact (by decide : ¬ (0xfffffffffffffec0 : Word).toNat < 104) hx

/-- The existing whole-process jump premise excludes this return whenever the source is reached. -/
theorem hjs_excludes_return {E : SysEnv} {start b c : NoCompiler.ISA.RV64.Mixed.State}
    (hjs : DeadStackJumpHyp E imgL fullDom start S Xj)
    (hr : ReachedM E imgL fullDom start b) (hp : inP fullDom b)
    (hs : b.integer.pc = 0x8be48) (ht : c.integer.pc = 0x8be18)
    (step : NoCompiler.ISA.RV64.Mixed.Step imgL Perm.top b c) : False := by
  obtain ⟨x, hin, hout⟩ := return_stack_conflict hs ht step
  exact hout (hjs b c hr hp (by rw [hs]; decide) step x hin)

/-- The indirect caller's continuation is absent from the generated stack map. -/
theorem indirect_caller_missing : S.lookup (0x89f44 : Word) = none := by decide +kernel

/-- If the return observed by the Linux execution is a reached step of the mixed model,
the current stack-jump premise also excludes it. -/
theorem hjs_excludes_indirect_return {E : SysEnv} {start b c : NoCompiler.ISA.RV64.Mixed.State}
    (hjs : DeadStackJumpHyp E imgL fullDom start S Xj)
    (hr : ReachedM E imgL fullDom start b) (hp : inP fullDom b)
    (hs : b.integer.pc = 0x8be48) (ht : c.integer.pc = 0x89f44)
    (step : NoCompiler.ISA.RV64.Mixed.Step imgL Perm.top b c) : False := by
  let x := b.integer.reg Reg.sp + 0xfffffffffffffe58
  have hin : inWin (wAt S b.integer.pc) (b.integer.reg Reg.sp) x := by
    rw [hs, source_window]
    refine ⟨_, List.mem_singleton_self _, ?_⟩
    change (x - x).toNat < 104
    simp
  have hout := hjs b c hr hp (by rw [hs]; decide) step x hin
  rw [ht, wAt_none indirect_caller_missing] at hout
  exact inWin_nil hout

theorem indirect_return_registers_rejected :
    vLe (vAt K 0x89f44) (postV imgL.fetch K 0x8be48) = false := by
  rw [Person.Program.Original.fetchL]
  decide +kernel

/-- The register map also rejects the observed indirect continuation. -/
theorem hjump_excludes_indirect_return {E : SysEnv} {start b c : NoCompiler.ISA.RV64.Mixed.State}
    (hjump : DeadJumpHyp E imgL fullDom start K Xd)
    (hr : ReachedM E imgL fullDom start b) (hp : inP fullDom b)
    (hs : b.integer.pc = 0x8be48) (ht : c.integer.pc = 0x89f44)
    (step : NoCompiler.ISA.RV64.Mixed.Step imgL Perm.top b c) : False := by
  have check := hjump b c hr hp (by rw [hs]; decide) step
  rw [hs, ht, indirect_return_registers_rejected] at check
  cases check

end Person.Program.Replacement.OneShot.DeadEdges

#print axioms Person.Program.Replacement.OneShot.DeadEdges.hjs_excludes_return

#print axioms Person.Program.Replacement.OneShot.DeadEdges.hjs_excludes_indirect_return

#print axioms Person.Program.Replacement.OneShot.DeadEdges.hjump_excludes_indirect_return
