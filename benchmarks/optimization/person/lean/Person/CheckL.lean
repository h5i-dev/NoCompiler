import Person.CheckL.Base
import Person.CheckL.C0
import Person.CheckL.C1
import Person.CheckL.C2
import Person.CheckL.C3

/-! L's check (`RC.left` under `decV`), from its parts. -/
namespace Person.CheckL
open NoCompiler NoCompiler.Rel NoCompiler.Rel.Gen NoCompiler.Rel.Reorder Person.ConvReorder Person.LevelDec

theorem check : RC.left.check I decV cL DL = true :=
  Spec.check_of_chunks I decV RC.left 4 8 (by decide) pre bound fun j hj => match j, hj with
  | 0, _ => chunk0
  | 1, _ => chunk1
  | 2, _ => chunk2
  | 3, _ => chunk3
  | _ + 4, h => absurd h (by omega)

end Person.CheckL
