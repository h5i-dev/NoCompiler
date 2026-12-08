import Person.ConvReorder
import NoCompiler.Rel.Reorder.Value

/-! The decision for the level checks' obligations: `decFast` first, `Person.ConvReorder.dec`
    (with its hard-query filter) only where it is undecided. -/
namespace Person.LevelDec
open NoCompiler NoCompiler.Rel

def decV := decTwo Person.ConvReorder.dec

theorem decV_sound : DecSound decV := decTwo_sound Person.ConvReorder.dec_sound

end Person.LevelDec
