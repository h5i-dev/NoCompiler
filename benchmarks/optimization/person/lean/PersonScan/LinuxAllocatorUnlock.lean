import PersonScan.LinuxAllocatorAfterBins

namespace PersonScan.LinuxFinal.TLSBoot
open NoCompiler NoCompiler.Rel LinuxProcess

/-- First allocator lock release after initializing the bin links. -/
def unlockPC : Word := 0xc56dc

noncomputable def unlockWalk (candidate : Bool) : Option RV64Mixed.State := do
  let s ← binsWalk candidate
  allocatorWalkUntil candidate (allocatorOS candidate) (fun pc _ => pc == unlockPC) 8
    (fastCompactBins 127 s)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 14000000 in
set_option Elab.async false in
theorem unlock_profile (candidate : Bool) :
    ∃ s, unlockWalk candidate = some s ∧ s.integer.reg 15 = 0xe3aa8 := by
  have checked : (unlockWalk candidate).map (fun s => s.integer.reg 15) = some 0xe3aa8 := by
    cases candidate <;> decide +kernel
  exact Option.map_eq_some_iff.mp checked

#print axioms unlock_profile

end PersonScan.LinuxFinal.TLSBoot
