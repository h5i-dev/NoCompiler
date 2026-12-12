import Person.Program.Startup.TLSBoot.Candidate

namespace Person.Program.Linux.TLSBoot

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem candidateGrowth : (growthWalk true).map fenceWords = some (0xcffdc, 0x10f0c0) := by
  decide +kernel

#print axioms candidateGrowth

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem candidateRefusal : (refusalWalk true).map mmapWords = some (0xd0a8e, 222) := by
  decide +kernel

#print axioms candidateRefusal

end Person.Program.Linux.TLSBoot
