import Person.Program.Runtime.Allocator.Compact

namespace Person.Program.Linux.TLSBoot
open NoCompiler NoCompiler.Rel NoCompiler.Deployment.Linux
set_option maxRecDepth 10000

noncomputable def afterBinsQuery (candidate : Bool) : Option NoCompiler.ISA.RV64.Mixed.State := do
  let s ← binsWalk candidate
  allocatorWalk candidate (allocatorOS candidate) 450 (fastCompactBins 127 s)

theorem replay_to_query_after_bins {candidate : Bool} {pick : Selector NoCompiler.Deployment.Linux.LPSStartup.OS}
    {r s : NoCompiler.ISA.RV64.Mixed.State} (random : randomWalk candidate = some r)
    (found : afterBinsQuery candidate = some s) :
      let os := allocatorOS candidate
      let post := returnState r.integer (NoCompiler.Deployment.Linux.Readlink.output (r.integer.reg 10) allocatorSeed) []
      Core.Steps (Execution.step (machine startupModel (image candidate) pick)) Execution.running
        (.current ⟨{r with integer := post}, os⟩) (.current ⟨s, os⟩) ∧
      (image candidate).fetch s.integer.pc = some (.ordinary, 0x73) ∧ s.integer.exit = none := by
  obtain ⟨bins, entered, before⟩ := replay_through_bins (pick := pick) random
  have checked := found
  rw [afterBinsQuery, entered] at checked
  have expanded : allocatorWalk candidate (allocatorOS candidate) 450 (binsBatch 127 bins) = some s := by
    rw [← fastCompactBins_eq]
    exact checked
  obtain ⟨after, fetched, live⟩ := allocator_walk_sound (candidate := candidate) (os := allocatorOS candidate)
    (s := binsBatch 127 bins) (t := s) (pick := pick) 450 expanded
  exact ⟨before.trans after, fetched, live⟩

#print axioms replay_to_query_after_bins

end Person.Program.Linux.TLSBoot
