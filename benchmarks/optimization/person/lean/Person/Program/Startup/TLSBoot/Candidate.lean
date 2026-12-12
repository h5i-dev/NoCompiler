import Person.Program.Startup.TLSBoot.Outcomes

namespace Person.Program.Linux.TLSBoot

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem candidateFirst : (firstRequest true).map firstRegisters = some firstValues := by
  decide +kernel

#print axioms candidateFirst

end Person.Program.Linux.TLSBoot
