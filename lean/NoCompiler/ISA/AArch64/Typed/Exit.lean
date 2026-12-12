import NoCompiler.ISA.AArch64.Typed.Guarantees
import NoCompiler.Typed.Semantics.Ends

/-!
# How a typed AArch64 run ends, under an explicit exit policy

The names of `NoCompiler/ISA/RV64/Typed/Exit.lean` on AArch64; the policy algebra is
ISA-independent (`NoCompiler/Typed/Semantics/Ends.lean`). `MeetsTotalWith` carries the memory
frame (`NoCompiler.ISA.AArch64.Frame`), like `MeetsTotal` (`NoCompiler.ISA.AArch64.Typed.MeetsF`).
-/
namespace NoCompiler.ISA.AArch64.Typed

open NoCompiler.Typed (ExitPolicy Meaning)

variable (c : Code) (D : Dom) (entry : Word) (T : NoCompiler.Typed.TokEnv)
  (σ : NoCompiler.Typed.Sig)

/-- The run returned: running, at the entry `x30`, callee-saved state preserved, the exit
    conditions. -/
def Returned (a : NoCompiler.Logic.Val × NoCompiler.Typed.TokFp) (s s' : Arm64.State) : Prop :=
  s'.status = .Running ∧ s'.pc = NoCompiler.ISA.AArch64.reg s NoCompiler.ISA.AArch64.Reg.x30 ∧ NoCompiler.ISA.AArch64.Preserved s s' ∧
    (NoCompiler.ISA.AArch64.Typed.Sig.spec σ T).post a s s'

/-- The run ended the process. -/
def Exited (s' : Arm64.State) : Prop := ∃ code, s'.status = .Exited code

/-- How a run ends under the policy `pol`. -/
abbrev Ends (pol : ExitPolicy) : NoCompiler.Logic.Val × NoCompiler.Typed.TokFp → Arm64.State →
    Arm64.State → Prop :=
  NoCompiler.Typed.Ends (Returned T σ) Exited pol

/-- ⟦σ⟧, total, with the memory frame, as a function of the end condition. -/
def meaningTotal : Meaning (NoCompiler.Logic.Val × NoCompiler.Typed.TokFp) Arm64.State where
  Meets P := ∀ a s, NoCompiler.ISA.AArch64.Entry D entry s → (NoCompiler.ISA.AArch64.Typed.Sig.spec σ T).pre a s →
    NoCompiler.ISA.AArch64.Mapped ((NoCompiler.ISA.AArch64.Typed.Sig.spec σ T).perm a s) s.mem → NoCompiler.ISA.AArch64.Protected c ((NoCompiler.ISA.AArch64.Typed.Sig.spec σ T).perm a s) →
    NoCompiler.ISA.AArch64.Exec c ((NoCompiler.ISA.AArch64.Typed.Sig.spec σ T).perm a s) D
      (fun s' => P a s s' ∧ NoCompiler.ISA.AArch64.Frame ((NoCompiler.ISA.AArch64.Typed.Sig.spec σ T).perm a s) s.mem s'.mem) s
  mono hPQ h a s he hp hm hc :=
    Core.Exec.mono (fun _ hq => ⟨hPQ a s _ hq.1, hq.2⟩) (h a s he hp hm hc)

/-- ⟦σ⟧ with the frame, without termination, as a function of the end condition. -/
def meaningPartial : Meaning (NoCompiler.Logic.Val × NoCompiler.Typed.TokFp) Arm64.State where
  Meets P := ∀ a s, NoCompiler.ISA.AArch64.Entry D entry s → (NoCompiler.ISA.AArch64.Typed.Sig.spec σ T).pre a s →
    NoCompiler.ISA.AArch64.Mapped ((NoCompiler.ISA.AArch64.Typed.Sig.spec σ T).perm a s) s.mem → NoCompiler.ISA.AArch64.Protected c ((NoCompiler.ISA.AArch64.Typed.Sig.spec σ T).perm a s) →
    NoCompiler.ISA.AArch64.ExecP c ((NoCompiler.ISA.AArch64.Typed.Sig.spec σ T).perm a s) D
      (fun s' => P a s s' ∧ NoCompiler.ISA.AArch64.Frame ((NoCompiler.ISA.AArch64.Typed.Sig.spec σ T).perm a s) s.mem s'.mem) s
  mono hPQ h a s he hp hm hc n :=
    Core.ReachP.mono (fun _ hq => ⟨hq.1, hPQ a s _ hq.2.1, hq.2.2⟩) (h a s he hp hm hc n)

/-- ⟦σ⟧, total, with the memory frame, under the exit policy `pol`. -/
def MeetsTotalWith (pol : ExitPolicy) : Prop :=
  (meaningTotal c D entry T σ).With (Returned T σ) Exited pol

/-- ⟦σ⟧ with the frame, without termination, under the exit policy `pol`. -/
def MeetsPartialWith (pol : ExitPolicy) : Prop :=
  (meaningPartial c D entry T σ).With (Returned T σ) Exited pol

variable {c D entry T σ}

theorem Ends.mono {p q : ExitPolicy} (hpq : p ≤ q) {a s s'} (h : Ends T σ p a s s') :
    Ends T σ q a s s' :=
  NoCompiler.Typed.Ends.mono hpq h

/-- `NoCompiler.ISA.AArch64.Spec.Done` is `Ends σ.exits`: the signature's own policy. -/
theorem done_iff_ends {a s s'} : (NoCompiler.ISA.AArch64.Typed.Sig.spec σ T).Done a s s' ↔ Ends T σ σ.exits a s s' := by
  simp only [NoCompiler.ISA.AArch64.Spec.Done, Ends, NoCompiler.Typed.Ends, Returned, Exited, NoCompiler.ISA.AArch64.Typed.Sig.spec]

theorem MeetsTotalWith.mono {p q : ExitPolicy} (hpq : p ≤ q)
    (h : MeetsTotalWith c D entry T σ p) : MeetsTotalWith c D entry T σ q :=
  Meaning.With.mono hpq h

theorem MeetsPartialWith.mono {p q : ExitPolicy} (hpq : p ≤ q)
    (h : MeetsPartialWith c D entry T σ p) : MeetsPartialWith c D entry T σ q :=
  Meaning.With.mono hpq h

/-- What the checker proves, with the exit policy explicit: the signature's own (`σ.exits`). -/
theorem MeetsTotal.returnsOrExits (h : MeetsTotal c D entry T σ) :
    MeetsTotalWith c D entry T σ σ.exits :=
  Meaning.with_of_done (M := meaningTotal c D entry T σ) done_iff_ends h

/-- The statement shared by every signature: return, or end the process. -/
theorem MeetsTotal.ends (h : MeetsTotal c D entry T σ) : MeetsTotalWith c D entry T σ .mayExit :=
  Meaning.mayExit_of_done (M := meaningTotal c D entry T σ) done_iff_ends h

/-- A signature without `exits`: every run returns. -/
theorem MeetsTotal.returns (h : MeetsTotal c D entry T σ) (hr : σ.exits = .returns) :
    MeetsTotalWith c D entry T σ .returns :=
  hr ▸ MeetsTotal.returnsOrExits h

theorem MeetsPartial.returnsOrExits (h : MeetsPartial c D entry T σ) :
    MeetsPartialWith c D entry T σ σ.exits :=
  Meaning.with_of_done (M := meaningPartial c D entry T σ) done_iff_ends h

theorem MeetsPartial.ends (h : MeetsPartial c D entry T σ) :
    MeetsPartialWith c D entry T σ .mayExit :=
  Meaning.mayExit_of_done (M := meaningPartial c D entry T σ) done_iff_ends h

/-- Conversely, `Ends σ.exits` is `MeetsTotal`. -/
theorem MeetsTotalWith.meetsTotal (h : MeetsTotalWith c D entry T σ σ.exits) :
    MeetsTotal c D entry T σ :=
  Meaning.done_of_with (M := meaningTotal c D entry T σ) done_iff_ends h

end NoCompiler.ISA.AArch64.Typed
