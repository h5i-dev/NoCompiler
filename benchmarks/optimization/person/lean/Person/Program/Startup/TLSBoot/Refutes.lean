import Person.Program.Startup.TLSBoot.OriginalTermination
import Person.Program.Startup.TLSBoot.CandidateTermination

/-! A concrete obstruction to the full-visible-byte deployment goal.
In the startup model the linked FENCE produces a stuck terminal state
before normal process exit. -/
namespace Person.Program.Linux.TLSBoot

open NoCompiler NoCompiler.Rel NoCompiler.Deployment.RV64 NoCompiler.Deployment.Linux

set_option Elab.async false

/-- For the paired legal boot, an admitted original resolver grants its
first heap allocation. Every admitted candidate resolver either grants the
corresponding request (different observable TLS pointer) or declines it
(and stops at the unsupported mmap request). -/
theorem no_candidate_match {choose : Selector NoCompiler.Deployment.Linux.LPSStartup.OS} (valid : Admitted choose) :
    ¬ Core.ObservableEquiv
      (Execution.step (machine startupModel Person.Program.Original.imgL preferGrowth))
      (Execution.step (machine startupModel Person.ConvHot.imgR choose))
      Execution.running Execution.trace (Execution.observe visible)
      (.current (initial false)) (.current (initial true)) := by
  have canGrow : NoCompiler.Deployment.Linux.Brk.CanGrow (initial false).os.vm (requestAddress false) := loaded_growth_left
  have policy := preferredSecond originalFirst canGrow
  obtain ⟨left, runLeft, stopLeft, wordLeft⟩ :=
    growth_terminal originalFirst originalGrowth preferGrowth_admitted policy
  rcases classifySecond candidateFirst (valid (initial true).os (secondCpu true).integer) with grow | refuse
  · obtain ⟨right, runRight, _, wordRight⟩ :=
      growth_terminal candidateFirst candidateGrowth valid grow
    apply terminal_tls_word_refutes_pair runLeft runRight
    rw [wordLeft, wordRight]
    decide
  · obtain ⟨right, runRight, stopRight⟩ := refusal_terminal candidateFirst candidateRefusal valid refuse
    intro equiv
    obtain ⟨r, same, observed⟩ := equiv.leftResult left runLeft
    have unique : Core.Det (Execution.step (machine startupModel Person.ConvHot.imgR choose)) Execution.running :=
      Execution.step_det (fun _ _ _ => resolved_step_det)
    have rEq := Core.Run.det unique same runRight
    subst r
    have stop := observed.1
    rw [stopLeft, stopRight] at stop
    contradiction

/-- The unmodified observation and current startup model cannot support a
total pairing of globally admitted syscall resolvers on these exact ELFs. -/
theorem no_complete_goal
    (paired : Handoff NoCompiler.Deployment.Linux.LPSStartup.OS witnessPolicy (loadedBoot 0x1000000) →
      Selector NoCompiler.Deployment.Linux.LPSStartup.OS → Selector NoCompiler.Deployment.Linux.LPSStartup.OS → Prop) :
    ¬ PersonGoal startupModel (fun _ => Admitted) (fun _ => Admitted) paired := by
  intro goal
  obtain ⟨complete, agrees⟩ := goal boot
  obtain ⟨choose, valid, both⟩ := complete.left preferGrowth preferGrowth_admitted
  exact no_candidate_match valid (agrees preferGrowth choose both)

#print axioms no_candidate_match
#print axioms no_complete_goal

end Person.Program.Linux.TLSBoot
