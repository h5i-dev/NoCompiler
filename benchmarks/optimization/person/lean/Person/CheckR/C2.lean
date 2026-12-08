import Person.LevelDec

/-! `RC.right.check`: explored ends 16–23 pass `endOk`. -/
namespace Person.CheckR
open NoCompiler NoCompiler.Rel NoCompiler.Rel.Gen NoCompiler.Rel.Reorder Person.ConvReorder Person.LevelDec

theorem chunk2 : (RC.right.runs I decV cR DR).map (fun l => ((l.drop (2 * 8)).take 8).all
    (RC.right.endOk I decV)) = some true := by
  native_decide

end Person.CheckR
