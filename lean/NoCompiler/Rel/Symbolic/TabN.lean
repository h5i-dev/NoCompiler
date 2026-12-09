import NoCompiler.Rel.Symbolic.Tab
import NoCompiler.Rel.Symbolic.Sound

/-! A table of decisions made outside (an SMT-driven exploration in Rust), in the exploration's
own spelling: each entry's premises and claim are normalised here (`norm`, as the checker's own
literals are), so a term spelled differently but normalising alike is found. Each entry is a
fact proved separately (`TabNOk`: by a checked refutation or by hand). -/
namespace NoCompiler.Rel

/-- An entry: premises (literals), the claim, its value. -/
abbrev TabN := List (Path × Tm × Bool)

def normLit (q : Tm × Bool) : Tm × Bool :=
  let l := litOf (norm q.1); (l.1, if q.2 then l.2 else !l.2)

/-- The entries normalised as the checker spells its literals and queries. -/
def TabN.norm (tab : TabN) : List (Path × Tm × Bool) :=
  tab.map fun e => (e.1.map normLit, Rel.norm e.2.1, e.2.2)

def TabNOk (tab : TabN) : Prop := TabOk tab

theorem normLit_B (ρ : Env) (q : Tm × Bool) (h : q.1.B ρ = q.2) : (normLit q).1.B ρ = (normLit q).2 := by
  have hl := litOf_B ρ (Rel.norm q.1)
  rw [norm_B, h] at hl
  simp only [normLit]
  revert hl; cases q.2 <;> cases (litOf (Rel.norm q.1)).1.B ρ <;> cases (litOf (Rel.norm q.1)).2 <;> simp

theorem normLit_B' (ρ : Env) (q : Tm × Bool) (h : (normLit q).1.B ρ = (normLit q).2) : q.1.B ρ = q.2 := by
  have hl := litOf_B ρ (Rel.norm q.1)
  rw [norm_B] at hl
  simp only [normLit] at h
  revert hl h; cases q.2 <;> cases q.1.B ρ <;> cases (litOf (Rel.norm q.1)).1.B ρ <;>
    cases (litOf (Rel.norm q.1)).2 <;> simp

theorem TabN.norm_ok {tab : TabN} (ht : TabNOk tab) : TabOk tab.norm := by
  intro e he ρ hP
  obtain ⟨e0, he0, rfl⟩ := List.mem_map.1 he
  simp only [norm_B]
  exact ht e0 he0 ρ (fun q hq => normLit_B' ρ q (hP _ (List.mem_map.2 ⟨q, hq, rfl⟩)))

/-- `decTabSub` over the normalised table. -/
def decTabN (tab : TabN) (dec : Path → Tm → Option Bool) : Path → Tm → Option Bool :=
  decTabSub tab.norm dec

theorem decTabN_sound {tab : TabN} {dec : Path → Tm → Option Bool} (ht : TabNOk tab)
    (hd : DecSound dec) : DecSound (decTabN tab dec) :=
  decTabSub_sound (TabN.norm_ok ht) hd

/-- The entries as facts added to every path that carries their premises (`decAug`). -/
def decAugN (tab : TabN) (d : Path → Tm → Option Bool) : Path → Tm → Option Bool :=
  decAug tab.norm d

theorem decAugN_sound {tab : TabN} {d : Path → Tm → Option Bool} (ht : TabNOk tab)
    (hd : DecSound d) : DecSound (decAugN tab d) :=
  decAug_sound (TabN.norm_ok ht) hd

end NoCompiler.Rel
