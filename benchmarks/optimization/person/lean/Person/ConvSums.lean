import Person.LevelDec

/-!
# The two inner sums, checked on their own

L's ic loop (0x8d794 → 0x8d7b8: `acc = addw(acc, mulw(addw(128, in_k), f_k))`) and nc_pair_dot's
loop (0x8e148 → 0x8e1f8: eight packed words times eight offset input bytes per step, 64-bit adds):
each `SumSpec.check` passes, so `sum_sound` gives the fold (`wfold`) from a head visit to the exit.
-/
namespace Person.ConvSums
open NoCompiler NoCompiler.Rel NoCompiler.Rel.Reorder Person.ConvReorder Person.LevelDec

theorem icL_check : RC.left.jumps.all (fun J => J.check I decV cL DL) = true := by native_decide

theorem pairDot_check : RC.right.jumps.all (fun J => J.check I decV cR DR) = true := by native_decide

end Person.ConvSums
