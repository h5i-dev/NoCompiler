import NoCompiler.ISA.RV64.Typed.Guarantees
import NoCompiler.Typed.Semantics.Ends
open NoCompiler.ISA.RV64

/-!
# How a typed RV64 run ends, under an explicit exit policy

`Ends pol`: returned (`Returned`), or `pol` allows exiting and the process exited (`Exited`).
The policy algebra is ISA-independent (`NoCompiler/Typed/Semantics/Ends.lean`); this file gives
RV64's `Returned`, `Exited` and its meaning as a function of the end condition (`meaningTotal`,
`meaningPartial`), and the same names as `ISA.AArch64.Typed` and `ISA.Armv7EM.Typed`.
`Sig.spec` (`onExit := σ.exits.Allows`) is `Ends σ.exits`: `MeetsTotal.returnsOrExits`;
every signature gives `Ends .mayExit` (`MeetsTotal.ends`), one without `exits` also `.returns`.
-/
namespace NoCompiler.ISA.RV64.Typed

open NoCompiler.Typed (ExitPolicy Meaning)

variable (c : Code) (D : Dom) (entry : Word) (T : NoCompiler.Typed.TokEnv)
  (σ : NoCompiler.Typed.Sig)

/-- The run returned: running, at the entry `ra`, callee-saved registers preserved, the exit
    conditions (`Sig.Post`). -/
def Returned (a : NoCompiler.Logic.Val × NoCompiler.Typed.TokFp) (s s' : State) : Prop :=
  s'.exit = none ∧ s'.pc = s.reg Reg.ra ∧ Preserved s s' ∧ σ.Post T a.1 a.2 s s'

/-- The run ended the process. -/
def Exited (s' : State) : Prop := s'.exit ≠ none

/-- How a run ends under the policy `pol`. -/
abbrev Ends (pol : ExitPolicy) : NoCompiler.Logic.Val × NoCompiler.Typed.TokFp → State → State →
    Prop :=
  NoCompiler.Typed.Ends (Returned T σ) Exited pol

/-- ⟦σ⟧, total, as a function of the end condition. -/
def meaningTotal : Meaning (NoCompiler.Logic.Val × NoCompiler.Typed.TokFp) State where
  Meets P := ∀ a s, Entry D entry s → (σ.spec T).pre a s →
    Exec c ((σ.spec T).perm a s) D (P a s) s
  mono hPQ h a s he hp := NoCompiler.ISA.RV64.Exec.mono (fun _ => hPQ a s _) (h a s he hp)

/-- ⟦σ⟧ without termination, as a function of the end condition. -/
def meaningPartial : Meaning (NoCompiler.Logic.Val × NoCompiler.Typed.TokFp) State where
  Meets P := ∀ a s, Entry D entry s → (σ.spec T).pre a s →
    ExecP c ((σ.spec T).perm a s) D (P a s) s
  mono hPQ h a s he hp n := NoCompiler.ISA.RV64.ReachP.mono (fun _ hq => ⟨hq.1, hPQ a s _ hq.2⟩) (h a s he hp n)

/-- ⟦σ⟧, total, under the exit policy `pol`. -/
def MeetsTotalWith (pol : ExitPolicy) : Prop :=
  (meaningTotal c D entry T σ).With (Returned T σ) Exited pol

/-- ⟦σ⟧ without termination, under the exit policy `pol`. -/
def MeetsPartialWith (pol : ExitPolicy) : Prop :=
  (meaningPartial c D entry T σ).With (Returned T σ) Exited pol

variable {c D entry T σ}

theorem Ends.mono {p q : ExitPolicy} (hpq : p ≤ q) {a s s'} (h : Ends T σ p a s s') :
    Ends T σ q a s s' :=
  NoCompiler.Typed.Ends.mono hpq h

/-- `Sig.spec`'s `Done` is `Ends σ.exits`: the signature's own policy. -/
theorem done_iff_ends {a s s'} : (σ.spec T).Done a s s' ↔ Ends T σ σ.exits a s s' := by
  simp only [NoCompiler.ISA.RV64.Spec.Done, Ends, NoCompiler.Typed.Ends, Returned, Exited, NoCompiler.Typed.Sig.spec]
  constructor
  · rintro (h | ⟨h1, h2⟩)
    · exact .inl h
    · exact .inr ⟨h2, h1⟩
  · rintro (h | ⟨h1, h2⟩)
    · exact .inl h
    · exact .inr ⟨h2, h1⟩

theorem MeetsTotalWith.mono {p q : ExitPolicy} (hpq : p ≤ q)
    (h : MeetsTotalWith c D entry T σ p) : MeetsTotalWith c D entry T σ q :=
  Meaning.With.mono hpq h

theorem MeetsPartialWith.mono {p q : ExitPolicy} (hpq : p ≤ q)
    (h : MeetsPartialWith c D entry T σ p) : MeetsPartialWith c D entry T σ q :=
  Meaning.With.mono hpq h

theorem MeetsTotalWith.toPartial {p : ExitPolicy} (h : MeetsTotalWith c D entry T σ p) :
    MeetsPartialWith c D entry T σ p :=
  fun a s he hp => NoCompiler.ISA.RV64.ReachP.of_reach (h a s he hp)

/-- What the checker proves, with the exit policy explicit: the signature's own (`σ.exits`;
    `returns` unless the signature says `exits`). -/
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

end NoCompiler.ISA.RV64.Typed
