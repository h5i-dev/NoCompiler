import NoCompiler.Rel.Summary.SumJump
import NoCompiler.Rel.Summary.MapJump

/-!
The jumps a unit's exploration makes: past a sum loop (Rel/Reorder/Jump.lean) or a map loop
(Rel/Reorder/MapJump.lean), one interface for both (`Jmp`), and the record a path keeps of each
(`JRec`).
-/
namespace NoCompiler.Rel.Reorder
open NoCompiler NoCompiler.Rel NoCompiler.ISA.RV64.Rel.Gen

/-- A jump: past a sum loop (Rel/Reorder/Jump.lean) or a map loop (Rel/Reorder/MapJump.lean). -/
inductive Jmp where
  | sum (J : SumSpec)
  | map (J : MapSpec)

namespace Jmp
variable {Img DomT : Type}

def h : Jmp → Word
  | .sum J => J.h
  | .map J => J.hd

def jumpOk (J : Jmp) (I : Isa Img DomT) (dec : Path → Tm → Option Bool) (c : Img) (D : DomT)
    (d : Nat) (oA : Rel.Side) (P : Path) : Bool :=
  match J with
  | .sum J => J.jumpOk I dec c D d oA P
  | .map J => J.jumpOk I dec c D d oA P

def cont (J : Jmp) (d : Nat) (oA : Rel.Side) : Rel.Side :=
  match J with
  | .sum J => J.cont d oA
  | .map J => J.cont d oA

def contPath (J : Jmp) (d : Nat) (oA : Rel.Side) (P : Path) : Path :=
  match J with
  | .sum J => J.contPath d oA P
  | .map J => J.contPath d oA P

def stable (J : Jmp) (d : Nat) (oA : Rel.Side) : Bool :=
  match J with
  | .sum J => J.stable d oA
  | .map J => J.stable d oA

/-- What the jump leaves; for a map jump also `stable` (the writes check reads the head through
    it). -/
def Fact (J : Jmp) (d : Nat) (oA : Rel.Side) (ρ : Env) : Prop :=
  match J with
  | .sum J => J.Fact d oA ρ
  | .map J => J.stable d oA = true ∧ J.Fact d oA ρ

theorem cont_pc (J : Jmp) (d : Nat) (oA : Rel.Side) : (J.cont d oA).pc.isSome = true := by
  cases J <;> rfl

theorem fact_congr {J : Jmp} {d : Nat} {oA : Rel.Side} (hs : J.stable d oA = true) {ρ ρ' : Env}
    (h : Agree (fb d + 1) ρ ρ') (hf : J.Fact d oA ρ) : J.Fact d oA ρ' := by
  cases J with
  | sum J => exact J.fact_congr hs h hf
  | map J => exact ⟨hf.1, J.fact_congr hs h hf.2⟩

theorem jumpOk_stable {J : Jmp} {I : Isa Img DomT} {dec : Path → Tm → Option Bool} {c : Img}
    {D : DomT} {d : Nat} {oA : Rel.Side} {P : Path} (h : J.jumpOk I dec c D d oA P = true) :
    J.stable d oA = true := by
  cases J with
  | sum J =>
    simp only [jumpOk, SumSpec.jumpOk, Bool.and_eq_true] at h; exact h.2
  | map J =>
    simp only [jumpOk, MapSpec.jumpOk, Bool.and_eq_true] at h; exact h.1.2

theorem jump_sound {M : Mach Img DomT} {I : Isa Img DomT} {dec : Path → Tm → Option Bool}
    (hI : Sym M I) (hdec : DecSound dec) {J : Jmp} {c : Img} {D : DomT} {d : Nat}
    {oA : Rel.Side} {P : Path} (hj : J.jumpOk I dec c D d oA P = true) (hpc : oA.pc = some J.h)
    (w0 : Nat → Word) {ρ : Env} (hw : ∀ i, i < 32 → ρ.w i = w0 i) (hu : ρ.u = M.uf)
    (hret : M.retOk (ρ.w I.ra)) {uJ : M.S} (hrep : Rep M I.ra ρ oA uJ) (hP : P.Holds ρ)
    {n : Nat} {sf : M.S} (hrun : Core.Run.N (M.step c) (M.inD D) n uJ sf) :
    ∃ uE m, m < n ∧ Core.Run.N (M.step c) (M.inD D) m uE sf ∧
      Core.Steps (M.step c) (M.inD D) uJ uE ∧ ∃ ρ' : Env, Agree (fb d) ρ ρ' ∧
        Rep M I.ra ρ' (J.cont d oA) uE ∧ (J.contPath d oA P).Holds ρ' ∧ J.Fact d oA ρ' := by
  cases J with
  | sum J => exact Reorder.jump_sound hI hdec hj hpc w0 hw hu hret hrep hP hrun
  | map J =>
    obtain ⟨uE, m, hm, hr, hs, ρ', hag, hrep', hP', hF⟩ :=
      J.jump_sound hI hdec hj hpc w0 hw hu hret hrep hP hrun
    exact ⟨uE, m, hm, hr, hs, ρ', hag, hrep', hP', jumpOk_stable (J := .map J) hj, hF⟩

end Jmp

/-- A jump on a path: the loop, its depth, and the explored state at its head. -/
abbrev JRec := Jmp × Nat × Rel.Side

end NoCompiler.Rel.Reorder
