import Person.CheckR.Base
import Person.CheckR.C0
import Person.CheckR.C1
import Person.CheckR.C2
import Person.CheckR.C3

/-! R's check (`RC.right` under `decV`), from its parts. -/
namespace Person.CheckR
open NoCompiler NoCompiler.Rel NoCompiler.Rel.Gen NoCompiler.Rel.Reorder Person.ConvReorder Person.LevelDec

theorem check : RC.right.check I decV cR DR = true :=
  Spec.check_of_chunks I decV RC.right 4 8 (by decide) pre bound fun j hj => match j, hj with
  | 0, _ => chunk0
  | 1, _ => chunk1
  | 2, _ => chunk2
  | 3, _ => chunk3
  | _ + 4, h => absurd h (by omega)

end Person.CheckR
