import NoCompiler.Typed.Soundness.State
import NoCompiler.ISA.RV64.Typed.Checker
open NoCompiler.ISA.RV64

open NoCompiler.Logic
open NoCompiler.Typed NoCompiler.ISA.RV64.Typed

/-
The invariant of a checked function (the proof's D6, I1–I8, for frameless functions
without calls), and Lemma 4: subtyping carries it along an edge.
-/
namespace NoCompiler.ISA.RV64.Typed
open NoCompiler.Typed NoCompiler.ISA.RV64.Typed

end NoCompiler.ISA.RV64.Typed

/- Lemmas on the shared `STy` keep its namespace (dot notation). -/
namespace NoCompiler.Typed.STy
open NoCompiler.ISA.RV64.Typed
/-- A register's recorded type holds of it. -/
theorem reg_hasInt {ι : Val} {S : STy} {s : State} (hr : ∀ p ∈ S.regs, HasInt ι (s.reg p.1) p.2)
    {r : Reg} {e : IExpr} (h : S.reg r = some e) : HasInt ι (s.reg r) e := by
  unfold reg at h
  split at h
  · rename_i h0; cases h; subst h0; simp [NoCompiler.ISA.RV64.State.reg, HasInt]
  · exact hr _ (lookup_mem h)

end NoCompiler.Typed.STy

namespace NoCompiler.ISA.RV64.Typed
open NoCompiler.Typed

/-- `x` is in one of the frame's address-taken ranges, the frame being allocated at depth
    `d` (the proof's `A`; empty at depth 0). -/
def Fn.inFrame (f : Fn) (s0 : State) (d : Nat) (x : Word) : Prop :=
  ∃ F, f.frame = some F ∧ d = F.size ∧ d ≠ 0 ∧
    ∃ r ∈ F.addr, r.1 ≤ (x - (s0.reg Reg.sp - BitVec.ofNat 64 d)).toNat ∧
      (x - (s0.reg Reg.sp - BitVec.ofNat 64 d)).toNat < r.1 + r.2

/-- The frame is allocated at depth `d`, or not at all (S3). -/
def Fn.depthOk (f : Fn) (d : Nat) : Prop := d = 0 ∨ (∃ F, f.frame = some F ∧ d = F.size ∧ F.size ≠ 0) ∨
  ∃ F, f.frame = some F ∧ d = F.pre ∧ F.pre ≠ 0 ∧ F.size ≠ 0

/-- The invariant at a point of type `S` (D6), relative to the entry state `s0`, the
    entry valuation `ι0` and the function's permission `P`. -/
structure Inv (f : Fn) (T : TokEnv) (P : Perm) (s0 : State) (ι0 : Val)
    (S : STy) (s : State) (ι : Val) (F : TokFp) : Prop where
  facts : Typed.FactsHold S.facts ι
  regs : Typed.RegsHold S.regs s.reg ι
  prot : ∀ x ∈ f.protectedVars, ι x = ι0 x
  valid : Typed.CapsValid T S.caps ι F s.mem
  sep : Typed.CapsSep S.caps ι F
  stack : Typed.CapsIn S.caps ι F fun x =>
    (NoCompiler.ISA.RV64.Spec.stackRegion s0 f.sig.stack).mem x → f.inFrame s0 S.depth x
  perm : Typed.CapsPerm S.caps ι F P.readable P.writable
  ids : (S.caps.map (·.id)).Nodup
  sp : s.reg Reg.sp = s0.reg Reg.sp - BitVec.ofNat 64 S.depth
  live : s.exit = none
  depth : f.depthOk S.depth
  slots : ∀ p ∈ S.slots, (∃ Fr, f.frame = some Fr ∧ Fr.slotOk S.depth p.1 = true) ∧
    (∀ i, i < 8 → (NoCompiler.ISA.RV64.Spec.stackRegion s0 f.sig.stack).mem
        (s0.reg Reg.sp - BitVec.ofNat 64 S.depth + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 i) ∧
      ¬ f.inFrame s0 S.depth
        (s0.reg Reg.sp - BitVec.ofNat 64 S.depth + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 i)) ∧
    HasInt ι (read64 s.mem (s0.reg Reg.sp - BitVec.ofNat 64 S.depth + BitVec.ofNat 64 p.1)) p.2
  stackW : ∀ x, (NoCompiler.ISA.RV64.Spec.stackRegion s0 f.sig.stack).mem x → P.writable x
  spAl : (s0.reg Reg.sp).toNat % 16 = 0
  stackLe : f.sig.stack ≤ (s0.reg Reg.sp).toNat

namespace Inv
variable {f : Fn} {T : TokEnv} {P : Perm} {s0 : State} {ι0 : Val} {S : STy} {s : State} {ι : Val}
  {F : TokFp}

theorem hyps (h : Inv f T P s0 ι0 S s ι F) : ∀ p ∈ S.hyps, p.holds ι := STy.hyps_holds h.facts h.valid

theorem ent (h : Inv f T P s0 ι0 S s ι F) {ψ : Constr} (he : S.ent ψ = true) : ψ.holds ι :=
  STy.ent_sound he h.hyps

end Inv


/-- Lemma 4 (weakening): an edge check carries the invariant to the target's type. -/
theorem Inv.sub {f : Fn} {T : TokEnv} {P : Perm} {s0 : State} {ι0 : Val} {S S' : STy} {s : State}
    {ι : Val} {F : TokFp} {θ : Subst} (hI : Inv f T P s0 ι0 S s ι F) (hs : S.sub θ S' = true)
    (hθ : ∀ p ∈ θ, p.1 ∉ f.protectedVars) : Inv f T P s0 ι0 S' s (IExpr.upd ι θ) F := by
  unfold STy.sub at hs
  simp only [Bool.and_eq_true, List.all_eq_true, List.any_eq_true] at hs
  obtain ⟨⟨⟨⟨⟨⟨hfacts, hregs⟩, hid'⟩, hid⟩, hcaps⟩, hdep⟩, hslots⟩ := hs
  simp only [beq_iff_eq] at hdep
  have hh := hI.hyps
  -- every capability of S' refines one of S
  have hcap : Typed.Refines T F ι (IExpr.upd ι θ) S.caps S'.caps := by
    intro c' hc'
    obtain ⟨c, hc, h⟩ := hcaps c' hc'
    exact ⟨c, hc, STy.capSub_sound h hh⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hdep ▸ hI.sp, hI.live, hdep ▸ hI.depth, ?_, hI.stackW,
    hI.spAl, hI.stackLe⟩
  · intro p hp
    have := hI.ent (hfacts p hp)
    simpa [Constr.holds] using this
  · intro p hp
    have := hregs p hp
    split at this
    · rename_i e he
      have h1 := STy.reg_hasInt hI.regs he
      have h2 := STy.entEqMod_sound this hh
      exact h1.congr' (by simpa using h2)
    · cases this
  · intro x hx
    rw [upd_of_not_mem (fun p hp e => hθ p hp (e ▸ hx))]
    exact hI.prot x hx
  · exact hI.valid.refine hcap
  · exact hI.sep.refine hcap.fp
  · rw [hdep]; exact hI.stack.refine hcap.fp
  · exact hI.perm.refine hcap.fp
  · simpa using hid'
  · intro p hp
    have := hslots p hp
    split at this
    · rename_i e he
      obtain ⟨h1, h3, h2⟩ := hI.slots _ (lookup_mem he)
      rw [hdep]
      refine ⟨h1, h3, h2.congr' (by simpa using STy.entEqMod_sound this hh)⟩
    · cases this



end NoCompiler.ISA.RV64.Typed
