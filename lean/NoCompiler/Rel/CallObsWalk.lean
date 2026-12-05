import NoCompiler.Rel.CallObs
import NoCompiler.Rel.Walk

/-
`CallObs` for a whole-program run (`Walk.Reach`, any environment): for a `main` that never
returns (`post = false`), every reachable state satisfies the type checker's observation
(`obs_of_main`); the walker's `indirect` premise (`ret` targets in `Tab.J`) follows
(`indirect_of_obs`). Proved once for the original program; the walker's `box` (calls of the
changed function) and `indirect` take it for every candidate `B′`.
-/
namespace NoCompiler.Rel
open NoCompiler.Typed

section main
variable {c : Code} {A : Word → State → Prop} {J : Word → List Word}

/-- A whole-program run from a state whose runs inside `D` only end by exiting stays inside `D`. -/
theorem steps_of_reach {Env : Walk.Env} {P : Perm} {D : Dom} {Q : State → Prop} {s0 : State}
    (hQ : ∀ m, Q m → m.exit ≠ none) (h : Reach c P D Q s0) :
    ∀ u, Walk.Reach Env c s0 u → Steps c D s0 u ∧ Reach c P D Q u := by
  intro u hu
  induction hu with
  | refl => exact ⟨.refl _, h⟩
  | @step u u' _ st ih =>
    obtain ⟨hs, hR⟩ := ih
    cases hR with
    | done hq =>
      obtain ⟨_, _, _, live⟩ := st.1.instrOk
      exact absurd live (hQ _ hq)
    | step hd hex hall =>
      obtain ⟨_, h₁⟩ := hex
      exact ⟨Steps.trans hs (.step hd st.1 (.refl _)), hall _ (h₁.restrict st.1)⟩

/-- **The whole program**: from an admitted entry of a `main` that meets `MeetsO` and never
    returns (`post = false`), with `A` at its entry, in every environment, every reachable live
    state satisfies the observation: a `jal ra` enters its callee in a state satisfying `A`; a
    `jalr` lands in `J` of its row. -/
theorem obs_of_main {Dm : Dom} {em : Word} {T : TokEnv} {σ : Sig}
    (hM : MeetsO c A J Dm em T σ) (hnr : σ.post = .ff) {s0 : State} {a : Val × TokFp}
    (he : Entry Dm em s0) (hpre : (σ.spec T).pre a s0) (hA0 : A em s0) (Env : Walk.Env) :
    ∀ u, Walk.Reach Env c s0 u → u.exit = none →
      (∀ (off : BitVec 21) (u₁ : State), c.instr u.pc = some (.jal 1 off) →
        NoCompiler.exec (.jal 1 off) u = some u₁ → A u₁.pc u₁) ∧
      (∀ (rd rs : Reg) (off : BitVec 12) (u₁ : State), c.instr u.pc = some (.jalr rd rs off) →
        NoCompiler.exec (.jalr rd rs off) u = some u₁ → u₁.pc ∈ J u.pc) := by
  have hQ : ∀ m, (Final Dm m ∧ (σ.spec T).Done a s0 m) → m.exit ≠ none := by
    rintro m ⟨-, hd | hd⟩
    · obtain ⟨-, -, -, hpost⟩ := hd
      obtain ⟨ι', F', -, -, hph, -⟩ := hpost
      rw [hnr] at hph
      simp [Constr.holds, Constr.eval] at hph
    · exact hd.1
  intro u hu hx
  obtain ⟨hs, hR⟩ := steps_of_reach (Env := Env) hQ (hM.1 a s0 he hpre) u hu
  cases hR with
  | done hq => exact absurd hx (hQ _ hq)
  | step hd _ _ => exact hM.2.2 a s0 he hpre hA0 u hs hd hx

/-- The walker's `indirect` premise from the observation's jump-table half (`obs_of_main`). -/
theorem indirect_of_obs {Env : Walk.Env} {W : Code} {s0 : State} {T : Walk.Tab}
    (h : ∀ u, Walk.Reach Env W s0 u → u.exit = none → ∀ (rd rs : Reg) (off : BitVec 12) (u₁ : State),
      W.instr u.pc = some (.jalr rd rs off) → NoCompiler.exec (.jalr rd rs off) u = some u₁ →
      u₁.pc ∈ T.J u.pc) :
    ∀ u u' rd rs off, Walk.Reach Env W s0 u → T.cov u.pc = true →
      W.instr u.pc = some (.jalr rd rs off) → Walk.StepE Env W Perm.top u u' → u'.pc ∈ T.J u.pc := by
  intro u u' rd rs off hr _ hi hst
  obtain ⟨_, _, _, live⟩ := hst.1.instrOk
  cases hst.1 with
  | exec _ hi' _ hx' => rw [hi] at hi'; cases hi'; exact h u hr live rd rs off u' hi hx'
  | sys _ hi' _ _ => rw [hi] at hi'; cases hi'

end main

end NoCompiler.Rel
