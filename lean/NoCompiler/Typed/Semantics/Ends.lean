import NoCompiler.Typed.Language.ExitPolicy

/-!
# How a typed run ends, under an explicit exit policy: the ISA-independent part

An ISA gives `Returned a s s'` (the run returned with the exit conditions) and `Exited s'`
(the run ended the process; `False` on bare metal). `Ends Returned Exited pol` is "returned, or
`pol` allows exiting and the run exited".

An ISA's meaning of a signature, as a function of the end condition, is a `Meaning`: a predicate
`Meets P` on end conditions, monotone in `P`. It carries the ISA's entry hypotheses, its run
relation (total `Exec` or partial `ExecP`) and its frame conjunct, if any. `Meaning.With pol` is
`Meets (Ends Returned Exited pol)`. The policy algebra (`With.mono`, from `Done ↔ Ends pol` to
`With pol` and back, `.mayExit` for every signature) is proved here once, for RV64, AArch64 and
ARMv7E-M (`ISA.*.Typed.Exit`).
-/
namespace NoCompiler.Typed

variable {Arg State : Type}

/-- How a run ends under the policy `pol`: returned, or `pol` allows exiting and it exited. -/
def Ends (Returned : Arg → State → State → Prop) (Exited : State → Prop) (pol : ExitPolicy)
    (a : Arg) (s s' : State) : Prop :=
  Returned a s s' ∨ (pol.Allows ∧ Exited s')

theorem Ends.mono {R : Arg → State → State → Prop} {E : State → Prop} {p q : ExitPolicy}
    (hpq : p ≤ q) {a s s'} (h : Ends R E p a s s') : Ends R E q a s s' :=
  h.imp_right fun ⟨hp, hx⟩ => ⟨hpq hp, hx⟩

/-- An ISA's meaning of a signature as a function of the end condition, monotone in it. -/
structure Meaning (Arg State : Type) where
  Meets : (Arg → State → State → Prop) → Prop
  mono : ∀ {P Q : Arg → State → State → Prop}, (∀ a s s', P a s s' → Q a s s') →
    Meets P → Meets Q

namespace Meaning

variable (M : Meaning Arg State) (R : Arg → State → State → Prop) (E : State → Prop)

/-- The meaning under the exit policy `pol`. -/
def With (pol : ExitPolicy) : Prop := M.Meets (Ends R E pol)

variable {M R E}

theorem With.mono {p q : ExitPolicy} (hpq : p ≤ q) (h : M.With R E p) : M.With R E q :=
  M.mono (fun _ _ _ => Ends.mono hpq) h

/-- If the ISA's end condition `Done` is `Ends pol`, meeting `Done` is meeting `With pol`. -/
theorem with_of_done {Done : Arg → State → State → Prop} {pol : ExitPolicy}
    (hd : ∀ {a s s'}, Done a s s' ↔ Ends R E pol a s s') (h : M.Meets Done) : M.With R E pol :=
  M.mono (fun _ _ _ => hd.mp) h

theorem done_of_with {Done : Arg → State → State → Prop} {pol : ExitPolicy}
    (hd : ∀ {a s s'}, Done a s s' ↔ Ends R E pol a s s') (h : M.With R E pol) : M.Meets Done :=
  M.mono (fun _ _ _ => hd.mpr) h

/-- Every signature: return, or end the process. -/
theorem mayExit_of_done {Done : Arg → State → State → Prop} {pol : ExitPolicy}
    (hd : ∀ {a s s'}, Done a s s' ↔ Ends R E pol a s s') (h : M.Meets Done) :
    M.With R E .mayExit :=
  (with_of_done hd h).mono (ExitPolicy.le_mayExit _)

end Meaning

end NoCompiler.Typed
