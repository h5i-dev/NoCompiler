import NoCompiler.ISA.AArch64.Typed.Sem

/-!
# What a typed AArch64 function guarantees: public names

The names of `ISA.RV64.Typed` (`NoCompiler/ISA/RV64/Typed/Guarantees.lean`) on AArch64. The
total and partial meanings are the ones with the memory frame (`NoCompiler.ISA.AArch64.Typed.MeetsF`, `NoCompiler.ISA.AArch64.Typed.MeetsFP`):
what the checker proves and what a caller assumes of a callee. Entry assumptions are AArch64's:
`NoCompiler.ISA.AArch64.Entry`, the precondition, the lent memory `Mapped`, the code not writable (`Protected`).
`Terminates` includes memory safety (steps are permission-checked).
-/
namespace NoCompiler.ISA.AArch64.Typed

variable (c : Code) (D : Dom) (entry : Word) (T : NoCompiler.Typed.TokEnv)
  (σ : NoCompiler.Typed.Sig)

/-- ⟦σ⟧, total, with the memory frame (`NoCompiler.ISA.AArch64.Typed.MeetsF`). -/
abbrev MeetsTotal : Prop := NoCompiler.ISA.AArch64.Typed.MeetsF c D entry T σ

/-- ⟦σ⟧ with the frame, without termination (`NoCompiler.ISA.AArch64.Typed.MeetsFP`). -/
abbrev MeetsPartial : Prop := NoCompiler.ISA.AArch64.Typed.MeetsFP c D entry T σ

/-- Every prefix of every run from a valid entry is safe under the signature's permission. -/
def MemorySafe : Prop :=
  ∀ a s, NoCompiler.ISA.AArch64.Entry D entry s → (NoCompiler.ISA.AArch64.Typed.Sig.spec σ T).pre a s →
    NoCompiler.ISA.AArch64.Mapped ((NoCompiler.ISA.AArch64.Typed.Sig.spec σ T).perm a s) s.mem → NoCompiler.ISA.AArch64.Protected c ((NoCompiler.ISA.AArch64.Typed.Sig.spec σ T).perm a s) →
    NoCompiler.ISA.AArch64.ExecP c ((NoCompiler.ISA.AArch64.Typed.Sig.spec σ T).perm a s) D (fun _ => True) s

/-- Every run from a valid entry leaves the function or ends the process, by safe steps. -/
def Terminates : Prop :=
  ∀ a s, NoCompiler.ISA.AArch64.Entry D entry s → (NoCompiler.ISA.AArch64.Typed.Sig.spec σ T).pre a s →
    NoCompiler.ISA.AArch64.Mapped ((NoCompiler.ISA.AArch64.Typed.Sig.spec σ T).perm a s) s.mem → NoCompiler.ISA.AArch64.Protected c ((NoCompiler.ISA.AArch64.Typed.Sig.spec σ T).perm a s) →
    NoCompiler.ISA.AArch64.Exec c ((NoCompiler.ISA.AArch64.Typed.Sig.spec σ T).perm a s) D (fun _ => True) s

/-- Wherever a run stops, the memory is as `NoCompiler.ISA.AArch64.Frame` says (bytes not writable unchanged,
    permissions and lazy-free bits kept). -/
def FramePreserved : Prop :=
  ∀ a s, NoCompiler.ISA.AArch64.Entry D entry s → (NoCompiler.ISA.AArch64.Typed.Sig.spec σ T).pre a s →
    NoCompiler.ISA.AArch64.Mapped ((NoCompiler.ISA.AArch64.Typed.Sig.spec σ T).perm a s) s.mem → NoCompiler.ISA.AArch64.Protected c ((NoCompiler.ISA.AArch64.Typed.Sig.spec σ T).perm a s) →
    NoCompiler.ISA.AArch64.ExecP c ((NoCompiler.ISA.AArch64.Typed.Sig.spec σ T).perm a s) D
      (fun s' => NoCompiler.ISA.AArch64.Frame ((NoCompiler.ISA.AArch64.Typed.Sig.spec σ T).perm a s) s.mem s'.mem) s

variable {c D entry T σ}

namespace MeetsPartial

theorem postcondition (h : MeetsPartial c D entry T σ) :
    ∀ a s, NoCompiler.ISA.AArch64.Entry D entry s → (NoCompiler.ISA.AArch64.Typed.Sig.spec σ T).pre a s →
      NoCompiler.ISA.AArch64.Mapped ((NoCompiler.ISA.AArch64.Typed.Sig.spec σ T).perm a s) s.mem →
      NoCompiler.ISA.AArch64.Protected c ((NoCompiler.ISA.AArch64.Typed.Sig.spec σ T).perm a s) →
      NoCompiler.ISA.AArch64.ExecP c ((NoCompiler.ISA.AArch64.Typed.Sig.spec σ T).perm a s) D ((NoCompiler.ISA.AArch64.Typed.Sig.spec σ T).Done a s) s :=
  fun a s he hp hm hc n => Core.ReachP.mono (fun _ hq => ⟨hq.1, hq.2.1⟩) (h a s he hp hm hc n)

theorem memorySafe (h : MeetsPartial c D entry T σ) : MemorySafe c D entry T σ :=
  fun a s he hp hm hc n => Core.ReachP.mono (fun _ hq => ⟨hq.1, trivial⟩) (h a s he hp hm hc n)

theorem framePreserved (h : MeetsPartial c D entry T σ) : FramePreserved c D entry T σ :=
  fun a s he hp hm hc n => Core.ReachP.mono (fun _ hq => ⟨hq.1, hq.2.2⟩) (h a s he hp hm hc n)

end MeetsPartial

namespace MeetsTotal

theorem toPartial (h : MeetsTotal c D entry T σ) : MeetsPartial c D entry T σ :=
  NoCompiler.ISA.AArch64.VerifiedImgF.partial h

/-- The total meaning without the frame (`NoCompiler.ISA.AArch64.Typed.Meets`). -/
theorem meets (h : MeetsTotal c D entry T σ) : NoCompiler.ISA.AArch64.Typed.Meets c D entry T σ := NoCompiler.ISA.AArch64.Typed.MeetsF.meets h

theorem postcondition (h : MeetsTotal c D entry T σ) :
    ∀ a s, NoCompiler.ISA.AArch64.Entry D entry s → (NoCompiler.ISA.AArch64.Typed.Sig.spec σ T).pre a s →
      NoCompiler.ISA.AArch64.Mapped ((NoCompiler.ISA.AArch64.Typed.Sig.spec σ T).perm a s) s.mem →
      NoCompiler.ISA.AArch64.Protected c ((NoCompiler.ISA.AArch64.Typed.Sig.spec σ T).perm a s) →
      NoCompiler.ISA.AArch64.Exec c ((NoCompiler.ISA.AArch64.Typed.Sig.spec σ T).perm a s) D ((NoCompiler.ISA.AArch64.Typed.Sig.spec σ T).Done a s) s :=
  meets h

theorem terminates (h : MeetsTotal c D entry T σ) : Terminates c D entry T σ :=
  fun a s he hp hm hc => Core.Exec.mono (fun _ _ => trivial) (h a s he hp hm hc)

theorem memorySafe (h : MeetsTotal c D entry T σ) : MemorySafe c D entry T σ :=
  MeetsPartial.memorySafe (toPartial h)

theorem framePreserved (h : MeetsTotal c D entry T σ) : FramePreserved c D entry T σ :=
  MeetsPartial.framePreserved (toPartial h)

end MeetsTotal

end NoCompiler.ISA.AArch64.Typed
