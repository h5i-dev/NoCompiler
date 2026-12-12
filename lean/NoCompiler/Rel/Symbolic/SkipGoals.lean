import NoCompiler.Rel.Symbolic.Arithmetic.Decide

/-!
A decision that gives up at once on the goals a caller-supplied filter `skip` selects (checked on
the goal's normal form). Sound for any `skip`: it only answers less than `dec`. A program's own
heuristic (which goals are not worth the search) is the `skip` it passes; none lives here.
-/
namespace NoCompiler.Rel.Symbolic
open NoCompiler NoCompiler.Rel

/-- `dec`, except `none` at once on a goal whose normal form `skip` selects. -/
def skipGoals (skip : Tm → Bool) (dec : Path → Tm → Option Bool) (P : Path) (c : Tm) : Option Bool :=
  if skip (norm c) then none else dec P c

theorem skipGoals_sound {skip : Tm → Bool} {dec : Path → Tm → Option Bool} (hd : DecSound dec) :
    DecSound (skipGoals skip dec) := by
  intro ρ P c b h hP
  unfold skipGoals at h
  split at h
  · cases h
  · exact hd ρ P c b h hP

end NoCompiler.Rel.Symbolic
