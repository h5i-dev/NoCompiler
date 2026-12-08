import Person.LevelDec

/-! `SR.check`: explored ends 24–31 pass `endOk`. -/
namespace Person.CheckR
open NoCompiler NoCompiler.Rel NoCompiler.Rel.Gen NoCompiler.Rel.Reorder Person.ConvReorder Person.LevelDec

theorem chunk3 : (SR.runs I decH cR DR).map (fun l => ((l.drop (3 * 8)).take 8).all
    (SR.endOk I decH)) = some true := by
  native_decide

end Person.CheckR
