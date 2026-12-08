import Person.LevelDec

/-! `RC.right.check`'s parts: the static part and at most 32 explored ends. -/
namespace Person.CheckR
open NoCompiler NoCompiler.Rel NoCompiler.Rel.Gen NoCompiler.Rel.Reorder Person.ConvReorder Person.LevelDec

theorem pre : RC.right.pre I = true := by native_decide

theorem bound : (RC.right.runs I decV cR DR).map (fun l => decide (l.length ≤ 4 * 8)) = some true := by
  native_decide

end Person.CheckR
