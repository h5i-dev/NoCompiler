import Person.ConvPreLEnd
namespace Person.ConvReorder
open NoCompiler NoCompiler.Rel NoCompiler.Rel.Gen NoCompiler.Rel.Reorder
theorem preL_n : preLRuns.map List.length = some 1 := by native_decide
theorem preL_writes : preLB.writesOk Lowered.isa decP preLE = true := by native_decide
theorem preL_pc : preLE.1.pc = some preLB.exit := by native_decide
theorem preL_rank : decP preLE.2.1 (eqT (.rop .add (preLB.sT decP preLB.rank) (.lit 1))
    (preLB.sT decP preLB.N)) = some true := by native_decide
theorem preL_cutOk : Lowered.isa.cutOk preLE.1 preLE.1 = true := by native_decide
theorem preL_vars : headCE.vars.all (fun v => match thE v with | some t => isWT t | none => false) = true := by
  native_decide
theorem preL_base : (headCE.base preLE.1 preLE.1).isM = true := by native_decide
end Person.ConvReorder
