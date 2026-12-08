import Person.LevelDec

/-! `RC.left.check`'s parts: the static part and at most 32 explored ends. -/
namespace Person.CheckL
open NoCompiler NoCompiler.Rel NoCompiler.Rel.Gen NoCompiler.Rel.Reorder Person.ConvReorder Person.LevelDec

theorem pre : RC.left.pre I = true := by native_decide

theorem bound : (RC.left.runs I decV cL DL).map (fun l => decide (l.length ≤ 4 * 8)) = some true := by
  native_decide

end Person.CheckL
