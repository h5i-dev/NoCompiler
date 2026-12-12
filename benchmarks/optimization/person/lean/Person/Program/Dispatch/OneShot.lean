import Person.Program.Original
import NoCompiler.Rel.Replacement.Mixed.Address.LoadCall

namespace Person.Program.Dispatch.OneShot
open NoCompiler NoCompiler.Rel.ReplaceMixed
open Person.Program.Original (imgL)

def invoke : LoadCallFlow :=
  ⟨0x89f34, [0x89f38, 0x89f3c], 0x89f40, 26, 24, 12⟩

def resetTemps : LoadCallFlow :=
  ⟨0x89f4c, [0x89f50, 0x89f54], 0x89f58, 12, 40, 12⟩

theorem invoke_checked : invoke.check imgL.fetch = true := by
  rw [Person.Program.Original.fetchL]
  decide +kernel

theorem resetTemps_checked : resetTemps.check imgL.fetch = true := by
  rw [Person.Program.Original.fetchL]
  decide +kernel

end Person.Program.Dispatch.OneShot

#print axioms Person.Program.Dispatch.OneShot.invoke_checked
#print axioms Person.Program.Dispatch.OneShot.resetTemps_checked
#print axioms NoCompiler.Rel.ReplaceMixed.LoadCallFlow.target
