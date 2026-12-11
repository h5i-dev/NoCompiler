import PersonScan.LinuxTLSBootOutcomes

namespace PersonScan.LinuxFinal.TLSBoot

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem candidateFirst : (firstRequest true).map firstRegisters = some firstValues := by
  decide +kernel

#print axioms candidateFirst

end PersonScan.LinuxFinal.TLSBoot
