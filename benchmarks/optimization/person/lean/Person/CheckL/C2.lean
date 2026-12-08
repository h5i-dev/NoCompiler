import Person.LevelDec

/-! `RC.left.check`: explored ends 16–23 pass `endOk`. -/
namespace Person.CheckL
open NoCompiler NoCompiler.Rel NoCompiler.Rel.Gen NoCompiler.Rel.Reorder Person.ConvReorder Person.LevelDec

theorem chunk2 : (RC.left.runs I decV cL DL).map (fun l => ((l.drop (2 * 8)).take 8).all
    (RC.left.endOk I decV)) = some true := by
  native_decide

end Person.CheckL
