import Person.ConvReorder
import NoCompiler.Rel.Reorder.Value

/-! The decision for the level checks (compiled: `NoCompiler.Rel.Reorder.ConvDec.decV`):
    `decFast` first, `Person.ConvReorder.dec` only where it is undecided. -/
namespace Person.LevelDec
open NoCompiler NoCompiler.Rel

abbrev decV := NoCompiler.Rel.Reorder.ConvDec.decV

theorem decV_sound : DecSound decV := NoCompiler.Rel.Reorder.ConvDec.decV_sound

end Person.LevelDec
