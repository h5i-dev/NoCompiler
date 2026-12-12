import Person.Orig
import NoCompiler.Rel.Replacement.Mixed.Address.LoadCall

namespace PersonScan.OneShotDispatch
open NoCompiler NoCompiler.Rel.ReplaceMixed
open Person.Orig (imgL)

def invoke : LoadCallFlow :=
  ⟨0x89f34, [0x89f38, 0x89f3c], 0x89f40, 26, 24, 12⟩

def resetTemps : LoadCallFlow :=
  ⟨0x89f4c, [0x89f50, 0x89f54], 0x89f58, 12, 40, 12⟩

theorem invoke_checked : invoke.check imgL.fetch = true := by
  rw [Person.Orig.fetchL]
  decide +kernel

theorem resetTemps_checked : resetTemps.check imgL.fetch = true := by
  rw [Person.Orig.fetchL]
  decide +kernel

end PersonScan.OneShotDispatch

#print axioms PersonScan.OneShotDispatch.invoke_checked
#print axioms PersonScan.OneShotDispatch.resetTemps_checked
#print axioms NoCompiler.Rel.ReplaceMixed.LoadCallFlow.target
