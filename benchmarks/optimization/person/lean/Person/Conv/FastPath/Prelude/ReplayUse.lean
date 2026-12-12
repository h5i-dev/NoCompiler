import Person.Conv.FastPath.Prelude.EntryReplay
import NoCompiler.ISA.RV64.Rel.Replacement.Context
open NoCompiler.ISA.RV64
open NoCompiler.ISA.RV64.Rel

set_option maxHeartbeats 2500000

namespace Person.Fast

namespace PersonFullUse
open NoCompiler NoCompiler.Rel NoCompiler.Rel.Gen NoCompiler.ISA.RV64.Rel.Gen

/-- Use small checked slices to replay a full-image concrete run. All steps
    still belong to the original machine and the caller's full domain. -/
def mach (full : Code) : Mach Code Dom :=
  { NoCompiler.ISA.RV64.Rel.Lowered.machU Person.RqContract.u with step := fun _ => NoCompiler.ISA.RV64.Rel.Replacement.Context.stepOf full }

def isa (slice : Code) : Isa Code Dom :=
  { NoCompiler.ISA.RV64.Rel.Lowered.isa with sym := fun _ ld pc s =>
      if (slice.fetch pc).isSome then NoCompiler.ISA.RV64.Rel.Lowered.isa.sym slice ld pc s else .stuck }

theorem sound {full slice : Code}
    (matched : ∀ pc w, slice.fetch pc = some w → full.fetch pc = some w) :
    Sym (mach full) (isa slice) := by
  let original := NoCompiler.ISA.RV64.Rel.Lowered.symU Person.RqContract.u
  refine ⟨original.ra_lt, original.sp_lt, original.inDom_iff, original.cutOk_sound,
    ?_, original.calls_ok⟩
  intro _ ld ρ σ s u pc loads rep atPC ra uf step
  change Covers (mach full) NoCompiler.ISA.RV64.Rel.Lowered.isa.ra ρ u
    (if (slice.fetch pc).isSome then NoCompiler.ISA.RV64.Rel.Lowered.isa.sym slice ld pc σ else .stuck)
  cases observed : slice.fetch pc with
  | none => simp [Covers]
  | some word =>
    simp only [Option.isSome_some, ite_true]
    have eq : NoCompiler.ISA.RV64.Rel.Lowered.isa.sym slice ld pc σ = NoCompiler.ISA.RV64.Rel.Lowered.isa.sym full ld pc σ := by
      unfold NoCompiler.ISA.RV64.Rel.Lowered.isa NoCompiler.ISA.RV64.Rel.Lowered.symL Code.instr
      simp only [observed, matched pc word observed]
    rw [eq]
    exact original.sound full ld ρ σ s u pc loads rep atPC ra uf step

def cfg (slice : Code) (D : Dom) (cuts : List (Word × Nat)) : Gen.Cfg Code Dom :=
  { c := slice, D, cuts, inDom := NoCompiler.ISA.RV64.Rel.Lowered.isa.inDom, dec := Path.lookup }

def play (slice : Code) (D : Dom) (cuts : List (Word × Nat)) (fuel : Nat)
    (entry : Word) (seed : Path) (tree : Replay) : ReplayOut :=
  Gen.replay (isa slice) (cfg slice D cuts) replayStamp fuel [] (entrySide entry) seed tree

theorem consumePrefix {full slice : Code} {D : Dom} {cuts : List (Word × Nat)}
    {fuel : Nat} {entry : Word} {seed : Path} {tree : Replay} {outs : List (Side × Path)}
    {s sf : State} {n : Nat}
    (matched : ∀ pc w, slice.fetch pc = some w → full.fetch pc = some w)
    (ok : play slice D cuts fuel entry seed tree = some outs)
    (rep : Rep (mach full) (isa slice).ra (Gen.entryEnv (M := mach full) s) (entrySide entry) s)
    (ra : (mach full).retOk ((Gen.entryEnv (M := mach full) s).w (isa slice).ra))
    (facts : seed.Holds (Gen.entryEnv (M := mach full) s))
    (run : Core.Run.N (NoCompiler.ISA.RV64.Rel.Replacement.Context.stepOf full) (inDom D) n s sf) :
    Reached (M := mach full) (isa slice).ra (cfg slice D cuts)
      (Gen.entryEnv (M := mach full) s) outs n s sf :=
  Gen.replay_sound (sound matched) (cfg slice D cuts) rfl lookup_sound
    (fun ρ _ op m a _ => nf_eval ρ (.ld op m a)) replayStamp ra rfl
    _ _ _ _ _ _ ok s n rep facts run

/-- Consume any accepted plan using an ordinary concrete prefix postcondition.
    The proof obligation is per checked output, in its original entry environment. -/
theorem applyPlan {full slice : Code} {D : Dom} {cuts : List (Word × Nat)}
    {fuel : Nat} {entry : Word} {seed : Path} {tree : Replay}
    {s sf : State} {n : Nat} {Post : State → Prop}
    (matched : ∀ pc w, slice.fetch pc = some w → full.fetch pc = some w)
    (ok : (play slice D cuts fuel entry seed tree).isSome = true)
    (rep : Rep (mach full) (isa slice).ra (Gen.entryEnv (M := mach full) s) (entrySide entry) s)
    (ra : (mach full).retOk ((Gen.entryEnv (M := mach full) s).w (isa slice).ra))
    (facts : seed.Holds (Gen.entryEnv (M := mach full) s))
    (run : Core.Run.N (NoCompiler.ISA.RV64.Rel.Replacement.Context.stepOf full) (inDom D) n s sf)
    (vc : ∀ o ∈ (play slice D cuts fuel entry seed tree).getD [],
      o.2.Holds (Gen.entryEnv (M := mach full) s) →
      ∀ u, Rep (mach full) (isa slice).ra (Gen.entryEnv (M := mach full) s) o.1 u → Post u) :
    ∃ u m, Post u ∧ Core.Steps (NoCompiler.ISA.RV64.Rel.Replacement.Context.stepOf full) (inDom D) s u ∧
      Core.Run.N (NoCompiler.ISA.RV64.Rel.Replacement.Context.stepOf full) (inDom D) m u sf ∧ m < n := by
  cases h : play slice D cuts fuel entry seed tree with
  | none => simp [h] at ok
  | some outs =>
    obtain ⟨o, ho, hp, u, m, hr, tail, progress, prefixSteps⟩ :=
      consumePrefix matched h rep ra facts run
    exact ⟨u, m, vc o (by simpa only [h, Option.getD_some] using ho) hp u hr,
      prefixSteps, tail, progress⟩

open Person.ConvHot (Drc)

theorem leftPlan : (play LPrelude.code Drc LPrelude.cuts LPrelude.fuel LPrelude.entry []
    LPrelude.tree).isSome = true := by decide +kernel

theorem jumpPlan : (play RJump.code Drc RJump.cuts RJump.fuel RJump.entry []
    RJump.tree).isSome = true := by decide +kernel

theorem patchPlan : (play RPatch.code Drc RPatch.cuts RPatch.fuel RPatch.entry []
    RPatch.tree).isSome = true := by decide +kernel

theorem mapStepPlan : (play RRepackStep.code Drc RRepackStep.cuts RRepackStep.fuel RRepackStep.entry []
    RRepackStep.tree).isSome = true := by decide +kernel

theorem commitPlan : (play RPostMapGuarded.code Drc RPostMapGuarded.cuts RPostMapGuarded.fuel
    RPostMapGuarded.entry RPostMapGuarded.seed RPostMapGuarded.tree).isSome = true := by decide +kernel

theorem setupPlan : (play RSetup.code Drc RSetup.cuts RSetup.fuel RSetup.entry []
    RSetup.tree).isSome = true := by decide +kernel

theorem splitBodyPlan : (play RBody.code Drc RBody.cuts RBody.fuel RBody.entry []
    RBody.tree).isSome = true := by decide +kernel

#print axioms consumePrefix
#print axioms applyPlan
#print axioms commitPlan
end PersonFullUse

end Person.Fast
