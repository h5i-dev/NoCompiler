import Person.Nest.TabRL
import Person.Nest.HvalL
import NoCompiler.Rel.Symbolic.TabLin

/-! L's linear table entries: each refuted (its claim negated) by the linear procedure, or, the few
it leaves (flag combinations, `addw`), decided by L's decider on the entry's own premises. -/
namespace Person.ConvNest
open NoCompiler NoCompiler.Rel

theorem tabN_split {t : TabN} (p : Path × Tm × Bool → Bool) (h1 : TabNOk (t.filter p))
    (h2 : TabNOk (t.filter (fun e => !p e))) : TabNOk t := by
  intro e he
  cases hp : p e
  · exact h2 e (List.mem_filter.2 ⟨he, by simp [hp]⟩)
  · exact h1 e (List.mem_filter.2 ⟨he, hp⟩)

def linP (e : Path × Tm × Bool) : Bool := refutes (TabN.query e)

set_option maxHeartbeats 0 in
theorem tabRLLin_ok : TabNOk tabRLLin :=
  tabN_split linP (linOk_sound refutes_sound' (by native_decide)) (decOk_sound dL_sound (by native_decide))

end Person.ConvNest
