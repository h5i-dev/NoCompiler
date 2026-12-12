import Person.Program.Runtime.Allocator.Replay

namespace Person.Program.Linux.TLSBoot
open NoCompiler NoCompiler.Rel NoCompiler.Deployment.Linux

def allocatorSeed : List Byte := [27, 53, 97, 43, 113, 23, 251, 199]

noncomputable def allocatorOS (candidate : Bool) : NoCompiler.Deployment.Linux.LPSStartup.OS :=
  {(afterGrowth candidate).os with tid := some 1}

noncomputable def allocatorQueryWalk (candidate : Bool) : Option NoCompiler.ISA.RV64.Mixed.State := do
  let s ← randomWalk candidate
  let os := allocatorOS candidate
  let post := returnState s.integer (NoCompiler.Deployment.Linux.Readlink.output (s.integer.reg 10) allocatorSeed) []
  allocatorWalk candidate os 2500 {s with integer := post}

noncomputable def allocatorGrowthWalk (candidate : Bool) : Option (NoCompiler.ISA.RV64.Mixed.State × NoCompiler.ISA.RV64.Mixed.State) := do
  let query ← allocatorQueryWalk candidate
  let os := allocatorOS candidate
  let growth ← allocatorWalk candidate os 150
    {query with integer := query.integer.sysRet os.vm.currentBrk}
  pure (query, growth)

def allocatorArgs (s : NoCompiler.ISA.RV64.Mixed.State) : Word × Word × Word :=
  (s.integer.pc, s.integer.reg 17, s.integer.reg 10)

end Person.Program.Linux.TLSBoot
