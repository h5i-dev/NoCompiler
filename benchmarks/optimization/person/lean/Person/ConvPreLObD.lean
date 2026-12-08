import Person.ConvPreLEnd
namespace Person.ConvReorder
open NoCompiler NoCompiler.Rel NoCompiler.Rel.Gen NoCompiler.Rel.Reorder
theorem preL_pc' : preLE.1.pc = some preLB.exit := by native_decide
end Person.ConvReorder
