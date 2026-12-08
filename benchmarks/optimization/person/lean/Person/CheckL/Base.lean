import Person.LevelDec

/-! `SL.check`'s parts: the static part and at most 32 explored ends. -/
namespace Person.CheckL
open NoCompiler NoCompiler.Rel NoCompiler.Rel.Gen NoCompiler.Rel.Reorder Person.ConvReorder Person.LevelDec

theorem pre : SL.pre I = true := by native_decide

theorem bound : (SL.runs I decH cL DL).map (fun l => decide (l.length ≤ 4 * 8)) = some true := by
  native_decide

end Person.CheckL
