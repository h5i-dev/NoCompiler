import Person.LevelDec

/-! `SL.check`: explored ends 0–7 pass `endOk`. -/
namespace Person.CheckL
open NoCompiler NoCompiler.Rel NoCompiler.Rel.Gen NoCompiler.Rel.Reorder Person.ConvReorder Person.LevelDec

theorem chunk0 : (SL.runs I decH cL DL).map (fun l => ((l.drop (0 * 8)).take 8).all
    (SL.endOk I decH)) = some true := by
  native_decide

end Person.CheckL
