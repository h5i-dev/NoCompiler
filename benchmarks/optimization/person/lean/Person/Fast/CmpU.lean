import Person.Fast.FinU
import Person.ConvCertSame

/-! `finU` reads memory only through its channel's words, so the closed forms compare with it. -/
namespace Person.Fast
open NoCompiler NoCompiler.Rel NoCompiler.Rel.Reorder Person.ConvNest

theorem finU_congr : FinCongr finU := by
  intro w0 m m' oc a h11 h12 h17
  unfold finU
  rw [finTU_W (ρ := finEnvU w0 m oc a) (m := m') (w0 := w0) (oc := oc) (a := a) rfl]
  intro i hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [finEnvU, finEnv, h11, h12, h17]

end Person.Fast
