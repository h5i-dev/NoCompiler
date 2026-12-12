import Person.Program.Linux.ReadlinkProcess

namespace Person.Program.Linux.TLSBoot
open NoCompiler NoCompiler.Rel NoCompiler.Deployment.Linux

/-- A common absolute executable path for the concrete startup replay. -/
def randomReplayTarget : List Byte := [47, 112, 101, 114, 115, 111, 110, 46, 101, 108, 102]

noncomputable def randomWalk (candidate : Bool) : Option NoCompiler.ISA.RV64.Mixed.State := do
  let s ← readlinkWalk candidate
  let os := {(afterGrowth candidate).os with tid := some 1}
  let post := returnState s.integer (NoCompiler.Deployment.Linux.Readlink.output (s.integer.reg 12) randomReplayTarget) []
  walk candidate os (.ordinary, 0x73) 1500 {s with integer := post}

def randomArgs (s : NoCompiler.ISA.RV64.Mixed.State) : Word × Word × Word × Word × Word :=
  (s.integer.reg 17, s.integer.reg 10, s.integer.reg 11, s.integer.reg 12, s.integer.pc)

private noncomputable def randomWriteOK (candidate : Bool) (s : NoCompiler.ISA.RV64.Mixed.State) : Bool :=
  (afterGrowth candidate).os.vm.perm.wr.any
    (fun r => decide ((s.integer.reg 10 - r.base).toNat + 8 ≤ r.size))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
set_option Elab.async false in
theorem random_profile (candidate : Bool) :
    ∃ s, randomWalk candidate = some s ∧ randomArgs s = (278, 0x10c380, 8, 1, 0xc9410) ∧
      (afterGrowth candidate).os.vm.perm.canWrite (s.integer.reg 10) 8 := by
  have checked : (randomWalk candidate).map (fun s => (randomArgs s, randomWriteOK candidate s)) =
      some ((278, 0x10c380, 8, 1, 0xc9410), true) := by
    cases candidate <;> decide +kernel
  obtain ⟨s, found, facts⟩ := Option.map_eq_some_iff.mp checked
  have write : randomWriteOK candidate s = true := congrArg Prod.snd facts
  obtain ⟨r, member, fits⟩ := List.any_eq_true.mp write
  exact ⟨s, found, congrArg Prod.fst facts,
    Machine.Perm.canWrite_of_covers member (of_decide_eq_true fits)⟩

#print axioms random_profile

end Person.Program.Linux.TLSBoot
