import Person.Program.Linux.Launch
import NoCompiler.Deployment.Linux.OutcomeCoupling
open NoCompiler.ISA.RV64
open NoCompiler.ISA.RV64.Rel

/-! Checked rules for the shared phase. Paired startup can apply them to
ordinary code and corresponding OS answers without replaying a
particular syscall trace. -/
namespace Person.Program.Linux
open NoCompiler NoCompiler.Rel NoCompiler.Rel.Replacement
open NoCompiler.Deployment.Linux NoCompiler.Deployment.RV64
open Person.Program.Replacement.OneShot.Elf (Zp Zall)

theorem shared_syscall_rule {OS : Type} {model : Model OS}
    {chooseL chooseR : Selector OS} {osRel : OS → OS → Prop}
    {l r : Config OS} {outL outR : Outcome OS}
    (related : SharedPhase osRel (.current l) (.current r))
    (live : l.cpu.integer.exit = none)
    (fetchL : Person.Program.Original.imgL.fetch l.cpu.integer.pc = some (.ordinary, 0x73))
    (fetchR : Person.ConvHot.imgR.fetch r.cpu.integer.pc = some (.ordinary, 0x73))
    (execL : model.executable l.os l.cpu.integer.pc .ordinary)
    (execR : model.executable r.os r.cpu.integer.pc .ordinary)
    (left : Resolved model.admissible chooseL l.os l.cpu.integer outL)
    (right : Resolved model.admissible chooseR r.os r.cpu.integer outR)
    (reply : CoupledOutcome (fun x => Zp x ∨ Zall x) osRel outL outR) :
    BoundaryRule (machine model Person.Program.Original.imgL chooseL)
      (machine model Person.ConvHot.imgR chooseR) (SharedPhase osRel) (.current l) (.current r) := by
  have liveR := agm_exit related.1 ▸ live
  exact syscall_rule fetchL fetchR execL execR live liveR left right
    (reply.project related.1 related.2.1)

theorem shared_hardware_rule {OS : Type} {model : Model OS}
    {chooseL chooseR : Selector OS} {osRel : OS → OS → Prop}
    {l r : Config OS} {u : NoCompiler.ISA.RV64.Mixed.State} {P : Perm}
    (related : SharedPhase osRel (.current l) (.current r))
    (live : l.cpu.integer.exit = none)
    (agreeFetch : Person.Program.Original.imgL.fetch l.cpu.integer.pc =
      Person.ConvHot.imgR.fetch l.cpu.integer.pc)
    (readable : ∀ raw op, Person.Program.Original.imgL.fetch l.cpu.integer.pc = some raw →
      NoCompiler.ISA.RV64.Mixed.decodeFetched raw = some op →
      ∀ e ∈ NoCompiler.ISA.RV64.Lowering.Mixed.evs (raw.1, op) l.cpu, MissesRd (fun x => Zp x ∨ Zall x) e)
    (exec : ∀ raw, Person.Program.Original.imgL.fetch l.cpu.integer.pc = some raw →
      model.executable l.os l.cpu.integer.pc raw.1 ∧ model.executable r.os r.cpu.integer.pc raw.1)
    (supported : ∀ raw op, Person.Program.Original.imgL.fetch l.cpu.integer.pc = some raw →
      NoCompiler.ISA.RV64.Mixed.decodeFetched raw = some op → ∀ encoding, op ≠ .unmodeled encoding)
    (leftPerm : P.le (model.permissions l.os)) (rightPerm : P.le (model.permissions r.os))
    (step : NoCompiler.ISA.RV64.Mixed.Step Person.Program.Original.imgL P l.cpu u)
    (advances : u.integer.pc ≠ l.cpu.integer.pc) :
    BoundaryRule (machine model Person.Program.Original.imgL chooseL)
      (machine model Person.ConvHot.imgR chooseR) (SharedPhase osRel) (.current l) (.current r) := by
  obtain ⟨v, stepR, together⟩ := step_congrM step agreeFetch readable related.1
  have samePC : l.cpu.integer.pc = r.cpu.integer.pc := agm_pc related.1
  have liveR : r.cpu.integer.exit = none := agm_exit related.1 ▸ live
  have left : machine model Person.Program.Original.imgL chooseL l (.next ⟨u, l.os⟩) := by
    cases step with
    | exec fetch decoded running allowed performed =>
      exact .hardware fetch (exec _ fetch).1 decoded (supported _ _ fetch decoded)
        (.exec fetch decoded running (allowed.mono leftPerm) performed)
  have right : machine model Person.ConvHot.imgR chooseR r (.next ⟨v, r.os⟩) := by
    cases stepR with
    | @exec raw op fetch decoded running allowed performed =>
      have fetchL : Person.Program.Original.imgL.fetch l.cpu.integer.pc = some raw := by rwa [agreeFetch, samePC]
      exact .hardware fetch (exec _ fetchL).2 decoded (supported _ _ fetchL decoded)
        (.exec fetch decoded running (allowed.mono rightPerm) performed)
  have sameExit := agm_exit together
  have nextRelated : SharedPhase osRel (.current ⟨u, l.os⟩) (.current ⟨v, r.os⟩) := by
    refine ⟨together, related.2.1, congrArg (Option.map Stop.exit) sameExit, ?_⟩
    change u.integer.exit = none ↔ v.integer.exit = none
    rw [sameExit]
  have detL : Core.Det (Execution.step (machine model Person.Program.Original.imgL chooseL)) Execution.running :=
    Execution.step_det (fun _ _ _ => resolved_step_det)
  have detR : Core.Det (Execution.step (machine model Person.ConvHot.imgR chooseR)) Execution.running :=
    Execution.step_det (fun _ _ _ => resolved_step_det)
  have firstL : Execution.step (machine model Person.Program.Original.imgL chooseL)
      (.current l) (.current ⟨u, l.os⟩) := .take live left
  have firstR : Execution.step (machine model Person.ConvHot.imgR chooseR)
      (.current r) (.current ⟨v, r.os⟩) := .take liveR right
  exact BoundaryRule.ofChunks detL detR (show (Execution.current l).running from live)
    (show (Execution.current r).running from liveR) firstL (.refl _) firstR (.refl _)
    (by intro same; exact advances (congrArg (fun e : Execution OS => e.config.cpu.integer.pc) same).symm)
    (by
      intro same
      have pc : r.cpu.integer.pc = v.integer.pc :=
        congrArg (fun e : Execution OS => e.config.cpu.integer.pc) same
      exact advances ((agm_pc together).trans (pc.symm.trans samePC.symm)))
    nextRelated

end Person.Program.Linux
