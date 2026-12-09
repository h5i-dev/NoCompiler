import Person.ConvPreLEnd

/-! L's prelude, the static part of its check. -/
namespace Person.ConvReorder
open NoCompiler NoCompiler.Rel NoCompiler.Rel.Gen NoCompiler.Rel.Reorder

theorem preL_pre : preLB.pre Lowered.isa = true := by native_decide

end Person.ConvReorder
