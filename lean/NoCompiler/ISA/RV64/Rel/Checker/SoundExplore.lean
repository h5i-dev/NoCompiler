import NoCompiler.ISA.RV64.Rel.Equiv
import NoCompiler.ISA.RV64.Rel.SoundStep
open NoCompiler.ISA.RV64

/-! Counted runs and steps inside a region, for RV64. The soundness conditions on the decision
    procedure and the load simplifier (`DecSound`, `LdSound`) are in `Rel/Symbolic/DecSound.lean`. -/
namespace NoCompiler.ISA.RV64.Rel
open NoCompiler.Rel

/-- `Run` with its number of steps. -/
inductive RunN (c : Code) (D : Dom) : Nat → State → State → Prop
  | done {s : State} : Final D s → RunN c D 0 s s
  | step {n : Nat} {s s₁ s' : State} : D.mem s.pc → Step c Perm.top s s₁ → RunN c D n s₁ s' →
      RunN c D (n + 1) s s'

theorem Run.toN {c : Code} {D : Dom} {s s' : State} (h : Run c D s s') : ∃ n, RunN c D n s s' := by
  induction h with
  | done hf => exact ⟨0, .done hf⟩
  | step hd hs _ ih => obtain ⟨n, hn⟩ := ih; exact ⟨n + 1, .step hd hs hn⟩

theorem Run.ofN {c : Code} {D : Dom} {n : Nat} {s s' : State} (h : RunN c D n s s') : Run c D s s' := by
  induction h with
  | done hf => exact .done hf
  | step hd hs _ ih => exact .step hd hs ih

/-- A run from a final state has ended. -/
theorem RunN.final {c : Code} {D : Dom} {n : Nat} {s s' : State} (h : RunN c D n s s')
    (hf : Final D s) : s' = s := by
  cases h with
  | done _ => rfl
  | step hd hs _ =>
    rcases hf with hf | hf
    · exact absurd hd hf
    · obtain ⟨_, _, _, he⟩ := hs.instrOk; exact absurd he hf

/-- Finitely many steps inside the region: the shared `Core.Steps`. -/
abbrev Steps (c : Code) (D : Dom) : State → State → Prop :=
  Core.Steps (Step c Perm.top) (fun s => D.mem s.pc)

theorem Steps.trans {c : Code} {D : Dom} {s t u : State} (h1 : Steps c D s t) (h2 : Steps c D t u) :
    Steps c D s u :=
  Core.Steps.trans h1 h2

end NoCompiler.ISA.RV64.Rel
