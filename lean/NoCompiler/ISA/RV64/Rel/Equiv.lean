import NoCompiler.Core.Equiv
import NoCompiler.ISA.RV64.Model.Spec
open NoCompiler.ISA.RV64

/-
Functional equivalence of two machine-code functions (docs/specification/equivalence.md).

Part of the trusted base, with NoCompiler/Spec.lean: what an equivalence theorem says is
exactly what this file says.

`Run c D s s'`: a finite execution of the code image `c` from `s` that stays inside the code
region `D` until it reaches `s'`, the first state outside `D` (or after the process ended).
Steps are the machine's (`Step` under the permission that allows everything: memory safety
is the type checker's business, not this file's).

`Obs.Eq o s0 sL sR`: what the caller of a function entered in `s0` can tell apart when the
two runs are over: where control went, whether the process ended and how, the events, the
registers `o.outs` and every byte of memory except the `o.zone` bytes below the entry stack
pointer (the callee's stack frame, dead after the return).

`PartialEquiv`: started in the same state, `s` at the left function's entry and the same state
at the right one's, any two runs that end are observably equal. Together with the unary
`Meets` of both functions (they terminate and stay safe), this is total equivalence
(`NoCompiler.ISA.RV64.Rel.equiv_of_meets`).
-/
namespace NoCompiler.ISA.RV64.Rel

/-- A finished execution inside `D`: from `s` to the first final state `s'`. -/
inductive Run (c : Code) (D : Dom) : State → State → Prop
  | done {s : State} : Final D s → Run c D s s
  | step {s s₁ s' : State} : D.mem s.pc → Step c Perm.top s s₁ → Run c D s₁ s' → Run c D s s'

/-- What is compared at the end. -/
structure Obs where
  /-- Registers whose final values must agree (the results: `a0`, `a1`). -/
  outs : List Reg
  /-- Bytes below the entry `sp` that are not compared (both functions' stack). -/
  zone : Nat

/-- The two final states look the same to the caller of the call entered in `s0`. -/
def Obs.Eq (o : Obs) (s0 sL sR : State) : Prop :=
  sL.pc = sR.pc ∧ sL.exit = sR.exit ∧ sL.trace = sR.trace ∧
    (∀ r ∈ o.outs, sL.reg r = sR.reg r) ∧
    (∀ x, ¬ (NoCompiler.ISA.RV64.Spec.stackRegion s0 o.zone).mem x → sL.mem x = sR.mem x)

/-- The entry conditions shared by both sides: the return address is outside both code
    regions and 4-byte aligned (as `Entry` requires of a call). -/
structure RelEntry (DL DR : Dom) (s : State) : Prop where
  live : s.exit = none
  retL : ¬ DL.mem (s.reg Reg.ra)
  retR : ¬ DR.mem (s.reg Reg.ra)
  retAligned : aligned (s.reg Reg.ra) 4

/-- Partial equivalence of the function at `eL` in `cL` and the one at `eR` in `cR` for entry
    states satisfying `pre`: any two finished runs from the same state are observably equal. -/
def PartialEquiv (cL : Code) (DL : Dom) (eL : Word) (cR : Code) (DR : Dom) (eR : Word)
    (pre : State → Prop) (o : Obs) : Prop :=
  ∀ s sL sR, s.pc = eL → RelEntry DL DR s → pre s →
    Run cL DL s sL → Run cR DR (s.setPc eR) sR → o.Eq s sL sR

/-- Expose the RV64 certificate through the common run transport interface. -/
theorem PartialEquiv.commonEntry
    {cL cR : Code} {DL DR : Dom} {eL eR : Word} {pre : State → Prop} {o : Obs}
    (h : PartialEquiv cL DL eL cR DR eR pre o) :
    ∀ s l r, (s.pc = eL ∧ RelEntry DL DR s ∧ pre s) →
      Run cL DL s l → Run cR DR (s.setPc eR) r → o.Eq s l r :=
  fun s l r ⟨pc, entry, hp⟩ => h s l r pc entry hp

/-! ## The RV64 forms are the shared ones (`Core.Equiv`)

`Run` is `Core.Run` of the RV64 step with the region "inside `D` and not ended"; `PartialEquiv` is
`Core.PartialEquiv` with the right side entered at `eR` and the entry conditions in `pre`. -/

/-- The region of an RV64 run: inside `D`, process not ended. -/
def inRun (D : Dom) (s : State) : Prop := D.mem s.pc ∧ s.exit = none

theorem Run.toCore {c : Code} {D : Dom} {s s' : State} (h : Run c D s s') :
    Core.Run (Step c Perm.top) (inRun D) s s' := by
  induction h with
  | done hf => exact .done fun ⟨hm, he⟩ => hf.elim (· hm) (· he)
  | step hd hs _ ih =>
    obtain ⟨_, _, _, he⟩ := hs.instrOk
    exact .step ⟨hd, he⟩ hs ih

theorem Run.ofCore {c : Code} {D : Dom} {s s' : State}
    (h : Core.Run (Step c Perm.top) (inRun D) s s') : Run c D s s' := by
  induction h with
  | @done u hn =>
    refine .done ?_
    by_cases hm : D.mem u.pc
    · exact .inr fun he => hn ⟨hm, he⟩
    · exact .inl hm
  | step hd hs _ ih => exact .step hd.1 hs ih

theorem Run.iff_core {c : Code} {D : Dom} {s s' : State} :
    Run c D s s' ↔ Core.Run (Step c Perm.top) (inRun D) s s' :=
  ⟨Run.toCore, Run.ofCore⟩

theorem PartialEquiv.iff_core {cL cR : Code} {DL DR : Dom} {eL eR : Word} {pre : State → Prop}
    {o : Obs} :
    PartialEquiv cL DL eL cR DR eR pre o ↔
      Core.PartialEquiv (Step cL Perm.top) (inRun DL) (Step cR Perm.top) (inRun DR) id
        (fun s => s.setPc eR) (fun s => s.pc = eL ∧ RelEntry DL DR s ∧ pre s) o.Eq := by
  constructor
  · intro h s sL sR ⟨hpc, hent, hp⟩ hL hR
    exact h s sL sR hpc hent hp (Run.ofCore hL) (Run.ofCore hR)
  · intro h s sL sR hpc hent hp hL hR
    exact h s sL sR ⟨hpc, hent, hp⟩ hL.toCore hR.toCore

end NoCompiler.ISA.RV64.Rel
