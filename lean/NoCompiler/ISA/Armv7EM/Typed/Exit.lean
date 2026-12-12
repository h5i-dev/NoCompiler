import NoCompiler.ISA.Armv7EM.Typed.Guarantees
import NoCompiler.Typed.Semantics.Ends

/-!
# How a typed ARMv7E-M run ends, under an explicit exit policy

The names of `NoCompiler/ISA/RV64/Typed/Exit.lean` on ARMv7E-M; the policy algebra is
ISA-independent (`NoCompiler/Typed/Semantics/Ends.lean`). Bare metal: there is no process to
end, so `Exited` is `False` and `Ends pol` is `Returned` for every policy. `NoCompiler.ISA.Armv7EM.Spec.Done`
is `Ends .returns`: `MeetsTotal.returns`; with `MeetsTotalWith.mono`, also `.mayExit`
(`MeetsTotal.ends`), the statement the three ISAs share. A halted core is not an exit: a run
that halts does not meet either policy.
-/
namespace NoCompiler.ISA.Armv7EM.Typed

open NoCompiler.Typed (ExitPolicy Meaning)

variable (prof : NoCompiler.ISA.Armv7EM.Profile) (c : NoCompiler.ISA.Armv7EM.Code) (D : NoCompiler.ISA.Armv7EM.Dom32)
  (entry : NoCompiler.ISA.Armv7EM.Addr32) (T : NoCompiler.ISA.Armv7EM.Typed.TokEnv32) (σ : NoCompiler.Typed.Sig)

/-- The run returned: running, at `lr & ~1`, IT state clear, callee-saved registers preserved,
    the exit conditions. -/
def Returned (a : NoCompiler.Logic.Val × NoCompiler.ISA.Armv7EM.Typed.TokFp32) (s s' : NoCompiler.ISA.Armv7EM.State) : Prop :=
  s'.halted = false ∧ s'.pc = NoCompiler.ISA.Armv7EM.returnPc (s.reg NoCompiler.ISA.Armv7EM.Reg4.lr) ∧ s'.itState = 0#8 ∧
    NoCompiler.ISA.Armv7EM.Preserved s s' ∧ (NoCompiler.ISA.Armv7EM.Typed.Sig32.spec σ T).post a s s'

/-- The run ended the process: never, on bare metal. -/
def Exited (_ : NoCompiler.ISA.Armv7EM.State) : Prop := False

/-- How a run ends under the policy `pol`. -/
abbrev Ends (pol : ExitPolicy) : NoCompiler.Logic.Val × NoCompiler.ISA.Armv7EM.Typed.TokFp32 → NoCompiler.ISA.Armv7EM.State →
    NoCompiler.ISA.Armv7EM.State → Prop :=
  NoCompiler.Typed.Ends (Returned T σ) Exited pol

/-- ⟦σ⟧, total, with the memory frame, as a function of the end condition. -/
def meaningTotal : Meaning (NoCompiler.Logic.Val × NoCompiler.ISA.Armv7EM.Typed.TokFp32) NoCompiler.ISA.Armv7EM.State where
  Meets P := ∀ a s, NoCompiler.ISA.Armv7EM.Entry D entry s → (NoCompiler.ISA.Armv7EM.Typed.Sig32.spec σ T).pre a s →
    NoCompiler.ISA.Armv7EM.Protected c ((NoCompiler.ISA.Armv7EM.Typed.Sig32.spec σ T).perm a s) →
    NoCompiler.ISA.Armv7EM.Exec prof c ((NoCompiler.ISA.Armv7EM.Typed.Sig32.spec σ T).perm a s) D
      (fun s' => P a s s' ∧ NoCompiler.ISA.Armv7EM.Frame ((NoCompiler.ISA.Armv7EM.Typed.Sig32.spec σ T).perm a s) s.mem s'.mem) s
  mono hPQ h a s he hp hc := Core.Exec.mono (fun _ hq => ⟨hPQ a s _ hq.1, hq.2⟩) (h a s he hp hc)

/-- ⟦σ⟧ with the frame, without termination, as a function of the end condition. -/
def meaningPartial : Meaning (NoCompiler.Logic.Val × NoCompiler.ISA.Armv7EM.Typed.TokFp32) NoCompiler.ISA.Armv7EM.State where
  Meets P := ∀ a s, NoCompiler.ISA.Armv7EM.Entry D entry s → (NoCompiler.ISA.Armv7EM.Typed.Sig32.spec σ T).pre a s →
    NoCompiler.ISA.Armv7EM.Protected c ((NoCompiler.ISA.Armv7EM.Typed.Sig32.spec σ T).perm a s) →
    NoCompiler.ISA.Armv7EM.ExecP prof c ((NoCompiler.ISA.Armv7EM.Typed.Sig32.spec σ T).perm a s) D
      (fun s' => P a s s' ∧ NoCompiler.ISA.Armv7EM.Frame ((NoCompiler.ISA.Armv7EM.Typed.Sig32.spec σ T).perm a s) s.mem s'.mem) s
  mono hPQ h a s he hp hc n :=
    Core.ReachP.mono (fun _ hq => ⟨hq.1, hPQ a s _ hq.2.1, hq.2.2⟩) (h a s he hp hc n)

/-- ⟦σ⟧, total, with the memory frame, under the exit policy `pol`. -/
def MeetsTotalWith (pol : ExitPolicy) : Prop :=
  (meaningTotal prof c D entry T σ).With (Returned T σ) Exited pol

/-- ⟦σ⟧ with the frame, without termination, under the exit policy `pol`. -/
def MeetsPartialWith (pol : ExitPolicy) : Prop :=
  (meaningPartial prof c D entry T σ).With (Returned T σ) Exited pol

variable {prof c D entry T σ}

theorem Ends.mono {p q : ExitPolicy} (hpq : p ≤ q) {a s s'} (h : Ends T σ p a s s') :
    Ends T σ q a s s' :=
  NoCompiler.Typed.Ends.mono hpq h

/-- `NoCompiler.ISA.Armv7EM.Spec.Done` is `Ends .returns`. -/
theorem done_iff_ends {a s s'} :
    (NoCompiler.ISA.Armv7EM.Typed.Sig32.spec σ T).Done a s s' ↔ Ends T σ .returns a s s' := by
  simp only [NoCompiler.ISA.Armv7EM.Spec.Done, Ends, NoCompiler.Typed.Ends, Returned,
    ExitPolicy.not_allows_returns, false_and, or_false]

theorem MeetsTotalWith.mono {p q : ExitPolicy} (hpq : p ≤ q)
    (h : MeetsTotalWith prof c D entry T σ p) : MeetsTotalWith prof c D entry T σ q :=
  Meaning.With.mono hpq h

theorem MeetsPartialWith.mono {p q : ExitPolicy} (hpq : p ≤ q)
    (h : MeetsPartialWith prof c D entry T σ p) : MeetsPartialWith prof c D entry T σ q :=
  Meaning.With.mono hpq h

/-- What the checker proves, with the exit policy explicit: every run returns. -/
theorem MeetsTotal.returns (h : MeetsTotal prof c D entry T σ) :
    MeetsTotalWith prof c D entry T σ .returns :=
  Meaning.with_of_done (M := meaningTotal prof c D entry T σ) done_iff_ends h

theorem MeetsPartial.returns (h : MeetsPartial prof c D entry T σ) :
    MeetsPartialWith prof c D entry T σ .returns :=
  Meaning.with_of_done (M := meaningPartial prof c D entry T σ) done_iff_ends h

/-- The statement shared with RV64 and AArch64: return, or end the process. -/
theorem MeetsTotal.ends (h : MeetsTotal prof c D entry T σ) :
    MeetsTotalWith prof c D entry T σ .mayExit :=
  Meaning.mayExit_of_done (M := meaningTotal prof c D entry T σ) done_iff_ends h

theorem MeetsPartial.ends (h : MeetsPartial prof c D entry T σ) :
    MeetsPartialWith prof c D entry T σ .mayExit :=
  Meaning.mayExit_of_done (M := meaningPartial prof c D entry T σ) done_iff_ends h

/-- Conversely, `Ends .returns` is `MeetsTotal`. -/
theorem MeetsTotalWith.meetsTotal (h : MeetsTotalWith prof c D entry T σ .returns) :
    MeetsTotal prof c D entry T σ :=
  Meaning.done_of_with (M := meaningTotal prof c D entry T σ) done_iff_ends h

end NoCompiler.ISA.Armv7EM.Typed
