import Person.Program.Runtime.Allocator.Replay

namespace Person.Program.Linux.TLSBoot
open NoCompiler NoCompiler.Rel LinuxProcess

def allocatorSeed : List Byte := [27, 53, 97, 43, 113, 23, 251, 199]

noncomputable def allocatorOS (candidate : Bool) : LPSStartup.OS :=
  {(afterGrowth candidate).os with tid := some 1}

noncomputable def allocatorQueryWalk (candidate : Bool) : Option RV64Mixed.State := do
  let s ← randomWalk candidate
  let os := allocatorOS candidate
  let post := returnState s.integer (Readlink.output (s.integer.reg 10) allocatorSeed) []
  allocatorWalk candidate os 2500 {s with integer := post}

noncomputable def allocatorGrowthWalk (candidate : Bool) : Option (RV64Mixed.State × RV64Mixed.State) := do
  let query ← allocatorQueryWalk candidate
  let os := allocatorOS candidate
  let growth ← allocatorWalk candidate os 150
    {query with integer := query.integer.sysRet os.vm.currentBrk}
  pure (query, growth)

def allocatorArgs (s : RV64Mixed.State) : Word × Word × Word :=
  (s.integer.pc, s.integer.reg 17, s.integer.reg 10)

end Person.Program.Linux.TLSBoot
