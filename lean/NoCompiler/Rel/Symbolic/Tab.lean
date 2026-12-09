import NoCompiler.Rel.Checker.SoundExplore

/-! A table of decided queries in front of a decider: each entry `(P, t, b)` says `t` is `b`
wherever `P` holds, proved outside the checker (`TabOk`), e.g. by hand for nonlinear facts. -/
namespace NoCompiler.Rel

def decTab (tab : List (Path × Tm × Bool)) (dec : Path → Tm → Option Bool) : Path → Tm → Option Bool :=
  fun P t => match tab.find? (fun e => decide (e.1 = P) && decide (e.2.1 = t)) with
    | some e => some e.2.2
    | none => dec P t

def TabOk (tab : List (Path × Tm × Bool)) : Prop := ∀ e ∈ tab, ∀ ρ, Path.Holds ρ e.1 → e.2.1.B ρ = e.2.2

theorem decTab_sound {tab : List (Path × Tm × Bool)} {dec : Path → Tm → Option Bool}
    (ht : TabOk tab) (hd : DecSound dec) : DecSound (decTab tab dec) := by
  intro ρ P c b h hP
  unfold decTab at h
  split at h
  · rename_i e he
    have hm := List.mem_of_find?_eq_some he
    have hp := List.find?_some he
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
    obtain ⟨rfl, rfl⟩ := hp
    cases h
    exact ht e hm ρ hP
  · exact hd ρ P c b h hP

/-- `decTab` up to paths: an entry `(Q, t, b)` answers `t` on every path that has `Q`'s literals
    (the obligations of a whole exploration, whose paths carry more literals than the entry
    needs). -/
def decTabSub (tab : List (Path × Tm × Bool)) (dec : Path → Tm → Option Bool) :
    Path → Tm → Option Bool :=
  fun P t => match tab.find? (fun e => decide (e.2.1 = t) && e.1.all (fun q => P.contains q)) with
    | some e => some e.2.2
    | none => dec P t

theorem decTabSub_sound {tab : List (Path × Tm × Bool)} {dec : Path → Tm → Option Bool}
    (ht : TabOk tab) (hd : DecSound dec) : DecSound (decTabSub tab dec) := by
  intro ρ P c b h hP
  unfold decTabSub at h
  split at h
  · rename_i e he
    have hm := List.mem_of_find?_eq_some he
    have hp := List.find?_some he
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.contains_iff_mem] at hp
    obtain ⟨rfl, hsub⟩ := hp
    cases h
    exact ht e hm ρ (fun q hq => hP q (hsub q hq))
  · exact hd ρ P c b h hP

end NoCompiler.Rel
