import Person.ConvPreLEnd
namespace Person.ConvReorder
open NoCompiler NoCompiler.Rel NoCompiler.Rel.Gen NoCompiler.Rel.Reorder
theorem preL_facts : headCE.facts.all (fun f => decP preLE.2.1 (norm (substUsing thE muE f)) == some true) = true := by
  native_decide
end Person.ConvReorder
