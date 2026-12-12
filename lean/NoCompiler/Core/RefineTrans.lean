import NoCompiler.Core.Refine
/-!
# Composing conditional refinements

`CondTotalRefine.trans`: two conditional total refinements compose (no determinism needed:
`Exec` covers every run of the middle program). `TotalRefine.trans_cond`: a total refinement then
a conditional one.
-/

namespace NoCompiler.Core
variable {σ : Type} {stepA stepB stepC : σ → σ → Prop} {inA inB inC : σ → Prop}

/-- **Conditional refinement composes**: no determinism needed (`Exec` covers every run). -/
theorem CondTotalRefine.trans {o1 o2 : σ → σ → Prop} {a0 b0 c0 : σ}
    (h1 : CondTotalRefine stepA stepB inA inB o1 a0 b0)
    (h2 : CondTotalRefine stepB stepC inB inC o2 b0 c0) :
    CondTotalRefine stepA stepC inA inC (fun a c => ∃ b, o1 a b ∧ o2 b c) a0 c0 := by
  intro ha
  have hb := h1 ha
  refine (h2 (hb.mono fun _ _ => trivial)).mono ?_
  rintro c ⟨b, rb, ob⟩
  obtain ⟨a, ra, oa⟩ := Exec.run_all (step' := stepB) (fun _ _ _ _ h => h) hb b rb
  exact ⟨a, ra, b, oa, ob⟩

/-- A total refinement then a conditional one. -/
theorem TotalRefine.trans_cond {o1 o2 : σ → σ → Prop} {a0 b0 c0 : σ}
    (h1 : TotalRefine stepA stepB inA inB o1 a0 b0)
    (h2 : CondTotalRefine stepB stepC inB inC o2 b0 c0) :
    CondTotalRefine stepA stepC inA inC (fun a c => ∃ b, o1 a b ∧ o2 b c) a0 c0 := by
  intro ha
  refine (h2 (h1.2 ha)).mono ?_
  rintro c ⟨b, rb, ob⟩
  obtain ⟨a, ra, oa⟩ := h1.1 b rb
  exact ⟨a, ra, b, oa, ob⟩

end NoCompiler.Core
