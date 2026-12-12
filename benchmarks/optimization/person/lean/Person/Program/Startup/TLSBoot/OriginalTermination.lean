import Person.Program.Startup.TLSBoot.Original

namespace Person.Program.Linux.TLSBoot

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem originalGrowth : (growthWalk false).map fenceWords = some (0xcffdc, 0x10d0c0) := by
  decide +kernel

#print axioms originalGrowth

end Person.Program.Linux.TLSBoot
