import PersonScan.LinuxTLSBootOriginal

namespace PersonScan.LinuxFinal.TLSBoot

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem originalGrowth : (growthWalk false).map fenceWords = some (0xcffdc, 0x10d0c0) := by
  decide +kernel

#print axioms originalGrowth

end PersonScan.LinuxFinal.TLSBoot
