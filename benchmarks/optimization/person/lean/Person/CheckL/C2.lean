import Person.LevelDec

/-! `SL.check`: explored ends 16–23 pass `endOk`. -/
namespace Person.CheckL
open NoCompiler NoCompiler.Rel NoCompiler.Rel.Gen NoCompiler.Rel.Reorder Person.ConvReorder Person.LevelDec

theorem chunk2 : (SL.runs I decH cL DL).map (fun l => ((l.drop (2 * 8)).take 8).all
    (SL.endOk I decH)) = some true := by
  native_decide

end Person.CheckL
