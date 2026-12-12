import NoCompiler.Rel.Symbolic.Arithmetic.WExact

/-! `decWx` with the path's literals rewritten too (`decWxP`): a guard's fact over loads,
`0 <u lw(..)·lw(..)·lw(..)`, then reads `0 <u H·W·OD`. -/
namespace NoCompiler.Rel

/-- A path's literals rewritten the same way (equalities, exact 32-bit operations, `norm`). -/
def wxLit (P : Path) (t : Tm) : Tm := norm (wx P (rwP P t))

theorem wxLit_B {P : Path} {ρ : Env} (hP : P.Holds ρ) (t : Tm) : (wxLit P t).B ρ = t.B ρ := by
  simp only [wxLit, Tm.B]
  rw [norm_eval ρ, wx_eval hP, rwP_eval hP]

/-- The path with its literals also in rewritten form. -/
def wxPath (P : Path) : Path := P ++ P.map (fun q => (wxLit P q.1, q.2))

theorem wxPath_holds {P : Path} {ρ : Env} (hP : P.Holds ρ) : (wxPath P).Holds ρ := by
  intro q hq
  rcases List.mem_append.1 hq with hq | hq
  · exact hP q hq
  · obtain ⟨q', hq', rfl⟩ := List.mem_map.1 hq
    show (wxLit P q'.1).B ρ = q'.2
    rw [wxLit_B hP]; exact hP q' hq'

/-- `d` on the query rewritten by the path's equalities, 32-bit operations made exact and
    normalized, under the path with its literals rewritten too; else `d` on the query itself. -/
def decWxP (d : Path → Tm → Option Bool) (P : Path) (c : Tm) : Option Bool :=
  match d (wxPath P) (wxLit P c) with
  | some b => some b
  | none => d P c

theorem decWxP_sound {d : Path → Tm → Option Bool} (hd : DecSound d) : DecSound (decWxP d) := by
  intro ρ P c b h hP
  unfold decWxP at h
  cases hb : d (wxPath P) (wxLit P c) with
  | some b' =>
    rw [hb] at h; cases h
    have := hd ρ _ _ _ hb (wxPath_holds hP)
    rw [wxLit_B hP] at this
    exact this
  | none => rw [hb] at h; exact hd ρ P c b h hP

end NoCompiler.Rel
