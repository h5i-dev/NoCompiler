import Person.Program.Runtime.Allocator.Route

namespace Person.Program.Linux.TLSBoot
open NoCompiler NoCompiler.Rel NoCompiler.Deployment.Linux

def binsLoopPC : Word := 0xc56c2

noncomputable def binsWalk (candidate : Bool) : Option NoCompiler.ISA.RV64.Mixed.State := do
  let s ← randomWalk candidate
  let os := allocatorOS candidate
  let post := returnState s.integer (NoCompiler.Deployment.Linux.Readlink.output (s.integer.reg 10) allocatorSeed) []
  allocatorWalkUntil candidate os (fun pc _ => pc == binsLoopPC) 64 {s with integer := post}

def binsRegisters (s : NoCompiler.ISA.RV64.Mixed.State) : Word × Word :=
  (s.integer.reg 15, s.integer.reg 14)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 14000000 in
set_option Elab.async false in
theorem bins_profile (candidate : Bool) :
    ∃ s, binsWalk candidate = some s ∧ binsRegisters s = (0xe3b00, 0xe42f0) := by
  have checked : (binsWalk candidate).map binsRegisters = some (0xe3b00, 0xe42f0) := by
    cases candidate <;> decide +kernel
  exact Option.map_eq_some_iff.mp checked

#print axioms bins_profile

end Person.Program.Linux.TLSBoot
