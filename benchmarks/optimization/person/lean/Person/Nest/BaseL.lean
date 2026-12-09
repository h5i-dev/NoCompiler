import Person.Nest.TabLOk
import Person.Nest.DecS
import NoCompiler.Rel.Symbolic.WExact
import NoCompiler.Rel.Symbolic.Obl

/-! L's base decider: the fast linear refutation with exact 32-bit operations and the visit
table's facts (no level decider: what it leaves open goes to the obligation table). The obligations it leaves open are `Person.Nest.OblL`. -/
namespace Person.ConvNest
open NoCompiler NoCompiler.Rel NoCompiler.Rel.Gen NoCompiler.Rel.Reorder

def baseL : Path → Tm → Option Bool := decAug tabL (decWx decFast)

theorem baseL_sound : DecSound baseL := decAug_sound tabL_ok (decWx_sound decFast_sound)

/-- The final decider: `baseL`, then the obligation table `tab`, inside and after simplification. -/
def decFin (tab : List (Path × Tm × Bool)) : Path → Tm → Option Bool :=
  Person.NestDec.decS (decAfter tab baseL) (decAfter tab baseL)

theorem decFin_sound {tab : List (Path × Tm × Bool)} (ht : TabOk tab) : DecSound (decFin tab) :=
  Person.NestDec.decS_sound (decAfter_sound ht baseL_sound) (decAfter_sound ht baseL_sound)

end Person.ConvNest
