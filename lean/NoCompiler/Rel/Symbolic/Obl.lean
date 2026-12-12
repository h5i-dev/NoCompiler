import NoCompiler.Rel.Symbolic.Decision.Table.Basic
import NoCompiler.Rel.Certificate

/-!
Residual obligations. A decider `base` decides what it can; the queries it leaves open are
**obligations**: `(P', t)` with `P'` the literals of the query's path that share variables with `t`
(transitively), each proved as a Lean theorem on its own (`TabOk`). `decAfter tab base` answers
`base` first and then the table. `shrinkP` is what a generator uses to state an obligation small.
-/
namespace NoCompiler.Rel

/-- `base`, then the table (an entry applies when its path is part of the query's). -/
def decAfter (tab : List (Path × Tm × Bool)) (base : Path → Tm → Option Bool) :
    Path → Tm → Option Bool :=
  fun P t => match base P t with
    | some b => some b
    | none => match tab.find? (fun e => decide (e.2.1 = t) && e.1.all (fun q => P.contains q)) with
      | some e => some e.2.2
      | none => none

theorem decAfter_sound {tab : List (Path × Tm × Bool)} {base : Path → Tm → Option Bool}
    (ht : TabOk tab) (hb : DecSound base) : DecSound (decAfter tab base) := by
  intro ρ P c b h hP
  unfold decAfter at h
  split at h
  · rename_i b' hb'; cases h; exact hb ρ P c _ hb' hP
  · exact decTabSub_sound (dec := fun _ _ => none) ht (fun _ _ _ _ h _ => by cases h) ρ P c b
      (by unfold decTabSub; exact h) hP

/-- One decider, then another. -/
def decOr (a b : Path → Tm → Option Bool) : Path → Tm → Option Bool :=
  fun P t => match a P t with
    | some x => some x
    | none => b P t

theorem decOr_sound {a b : Path → Tm → Option Bool} (ha : DecSound a) (hb : DecSound b) :
    DecSound (decOr a b) := by
  intro ρ P c x h hP
  unfold decOr at h
  split at h
  · exact ha ρ P c _ (by rename_i hh; rw [← h]; exact hh) hP
  · exact hb ρ P c x h hP

/-- The literals of `P` that share variables with `t`, closed under sharing (`n` rounds). -/
def shrinkP (P : Path) (t : Tm) : Nat → List Tm → Path
  | 0, _ => P.filter fun q => (leaves q.1).any fun l => (leaves t).contains l
  | n + 1, ls =>
    let sel := P.filter fun q => (leaves q.1).any fun l => ls.contains l
    let ls' := ls ++ sel.flatMap (fun q => leaves q.1)
    if ls'.length == ls.length then sel else shrinkP P t n ls'

end NoCompiler.Rel
