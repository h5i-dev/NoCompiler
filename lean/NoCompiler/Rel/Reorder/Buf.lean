import NoCompiler.Rel.Reorder.Jmp
import NoCompiler.Rel.Reorder.Agree

/-!
# A buffer invariant at a unit head

A unit head may carry an invariant on a buffer in the zone (`BufInv`): its first `N` 8-byte words
from `base` are `h` at their index (`cv`), all over the head cut's variables, the entry registers
and the cut's memory. The per-cell comparison does not see the zone, so a link that reads the
buffer (a summary over it, `LinksOk`) gets the invariant as a premise; the rule proves it at every
head visit:

* at an end back at the head (`BufInv.endOk`), at a fresh index `cv < N'` (the end's bound): the
  end memory's word there is the end's `h`, decided under the end's path, with two kinds of
  instances of what is known at that index as literals: the start's invariant (when the bound is
  unchanged), and each map jump's stored word (when its count is the bound). Loads of a map jump's
  fresh memory outside its buffer read its head memory (`redir`).
-/
namespace NoCompiler.Rel.Reorder
open NoCompiler NoCompiler.Rel NoCompiler.Rel.Gen

/-- A buffer invariant: words `base + 8i`, `i < N`, are `h` with `cv := i`. -/
structure BufInv where
  base : Tm
  N : Tm
  cv : Nat
  h : Tm

/-- The word at index `i`. -/
def BufInv.Hv (B : BufInv) (ρ : Env) (i : Word) : Word :=
  B.h.W { ρ with w := fun j => if j = B.cv then i else ρ.w j }

/-- **The invariant**, at a head valuation `ρ` whose cut memory is the variable `mv`. -/
def BufInv.Holds (B : BufInv) (mv : Nat) (ρ : Env) : Prop :=
  ∀ i : Word, i < B.N.W ρ → loadVal .ld (ρ.m mv) (B.base.W ρ + 8 * i) = B.Hv ρ i

/-- A path's map jumps. -/
def mapRecs : List JRec → List (MapSpec × Nat × Rel.Side)
  | [] => []
  | (.map J, d, oA) :: rs => (J, d, oA) :: mapRecs rs
  | _ :: rs => mapRecs rs

theorem mem_mapRecs {J : MapSpec} {d : Nat} {oA : Rel.Side} :
    ∀ {rs : List JRec}, (J, d, oA) ∈ mapRecs rs → (Jmp.map J, d, oA) ∈ rs
  | [], h => by cases h
  | (.map J', d', oA') :: rs, h => by
    simp only [mapRecs, List.mem_cons, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩ | h
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (mem_mapRecs h)
  | (.sum _, _, _) :: rs, h => List.mem_cons_of_mem _ (mem_mapRecs (rs := rs) (by simpa [mapRecs] using h))

section
variable (dec : Path → Tm → Option Bool) (P : Path) (rs : List (MapSpec × Nat × Rel.Side))

/-- The head memory a load of the fresh memory `j` at `a` reads, if it misses that jump's
    buffer. -/
def redirMem (j : Nat) (a : Tm) : Option Tm :=
  rs.findSome? fun r => if j == fb r.2.1 && r.1.missOk dec r.2.2 P a 8 then some r.2.2.mem else none

/-- Loads of map jumps' fresh memories outside their buffers, from their head memories. -/
def redir : Tm → Tm
  | .ld op (.mvar j) a =>
    let a' := redir a
    match redirMem dec P rs j a' with
    | some m => .ld op m a'
    | none => .ld op (.mvar j) a'
  | .ld op m a => .ld op (redir m) (redir a)
  | .rop op a b => .rop op (redir a) (redir b)
  | .rwop op a b => .rwop op (redir a) (redir b)
  | .uop op a => .uop op (redir a)
  | .sh op a n => .sh op (redir a) n
  | .shw op a n => .shw op (redir a) n
  | .uf k a b c => .uf k (redir a) (redir b) (redir c)
  | .b2w c => .b2w (redir c)
  | .br op a b => .br op (redir a) (redir b)
  | .bnot c => .bnot (redir c)
  | .ite c a b => .ite (redir c) (redir a) (redir b)
  | .st w m a v => .st w (redir m) (redir a) (redir v)
  | t => t

end

section
variable {Img DomT : Type} {dec : Path → Tm → Option Bool}

/-- What `stable` gives: head terms evaluate as at the loop's head, whose memory is `oA`'s. -/
theorem MapSpec.stable_parts {J : MapSpec} {d : Nat} {oA : Rel.Side} (hs : J.stable d oA = true)
    (ρ : Env) : (∀ t, (J.subT oA t).W ρ = t.W (J.bEnv oA ρ)) ∧
      (J.bEnv oA ρ).m J.C.mem = oA.mem.M ρ := by
  have hs' := hs
  unfold MapSpec.stable at hs'
  simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, List.all_eq_true] at hs'
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hpins, -⟩, hbM⟩, hkeep⟩, hmr⟩, hbC⟩, hbR⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := hs'
  have hθ : ∀ i t, pin J.C [] oA oA i = some t → isWT t = true := fun i t h => by
    by_cases hi : i ∈ J.C.vars
    · have := hpins i hi; rw [h] at this; simp only [Bool.and_eq_true] at this; exact this.2
    · rw [pin_none hi] at h; cases h
  have hμ := cutMemories_isM (C := J.C) (σL := oA) (σR := oA) hbM (by simp [hmr])
  refine ⟨fun t => ?_, ?_⟩
  · show ((substUsing _ _ t).eval ρ).W = _
    rw [substUsing_eval' ρ hθ hμ]; rfl
  · simp only [MapSpec.bEnv, Env.cutUsing, Cut.memories, hmr, hkeep, Cut.base, hbC, hbR]
    simp

/-- **A miss, sound.** The bytes `missOk` checks lie outside the buffer the jump's fact
    describes. -/
theorem MapSpec.missOk_out (hdec : DecSound dec) {J : MapSpec} {d : Nat} {oA : Rel.Side}
    (hs : J.stable d oA = true) {P : Path} {ρ : Env} (hP : P.Holds ρ)
    (hB : (J.base.W (J.bEnv oA ρ)).toNat + 8 * (J.NN (J.bEnv oA ρ)).toNat < 2 ^ 64) {a : Tm}
    {w : Nat} (h : J.missOk dec oA P a w = true) :
    ∀ i, i < w → 8 * (J.NN (J.bEnv oA ρ)).toNat ≤
      (a.W ρ + BitVec.ofNat 64 i - J.base.W (J.bEnv oA ρ)).toNat := by
  intro i hi
  obtain ⟨hsub, -⟩ := J.stable_parts hs ρ
  have hyW : (Tm.rop .add a (.lit (BitVec.ofNat 64 i))).W ρ = a.W ρ + BitVec.ofNat 64 i := rfl
  have hEndW : (J.subT oA J.endT).W ρ = J.base.W (J.bEnv oA ρ) + 8 * J.NN (J.bEnv oA ρ) := by rw [hsub]; rfl
  have h8N : (8 * J.NN (J.bEnv oA ρ)).toNat = 8 * (J.NN (J.bEnv oA ρ)).toNat := by
    have : (J.base.W (J.bEnv oA ρ)).toNat + 8 * (J.NN (J.bEnv oA ρ)).toNat < 2 ^ 64 := hB
    rw [BitVec.toNat_mul]; simp; omega
  have hB' : (J.base.W (J.bEnv oA ρ)).toNat + 8 * (J.NN (J.bEnv oA ρ)).toNat < 2 ^ 64 := hB
  have hbl := (J.base.W (J.bEnv oA ρ)).isLt
  have hm := List.all_eq_true.1 h i (List.mem_range.2 hi)
  generalize hy : a.W ρ + BitVec.ofNat 64 i = y
  rw [hy] at hyW
  rcases Bool.or_eq_true_iff.1 hm with hb | he
  · have := hdec ρ P _ true (beq_iff_eq.1 hb) hP
    rw [show Tm.br .bltu (Tm.rop .add a (.lit (BitVec.ofNat 64 i))) (J.subT oA J.base) =
      NLemma.ltT (Tm.rop .add a (.lit (BitVec.ofNat 64 i))) (J.subT oA J.base) from rfl,
      NLemma.ltT_B, hyW, hsub] at this
    have hyb := of_decide_eq_true this
    show 8 * (J.NN (J.bEnv oA ρ)).toNat ≤ (y - J.base.W (J.bEnv oA ρ)).toNat
    rw [BitVec.toNat_sub, Nat.mod_eq_of_lt (by omega)]
    omega
  · have := hdec ρ P _ true (beq_iff_eq.1 he) hP
    rw [NLemma.leT_B, hyW, hEndW] at this
    have hey := of_decide_eq_true this
    rw [BitVec.toNat_add, h8N, Nat.mod_eq_of_lt hB'] at hey
    show 8 * (J.NN (J.bEnv oA ρ)).toNat ≤ (y - J.base.W (J.bEnv oA ρ)).toNat
    rw [BitVec.toNat_sub, show 2 ^ 64 - (J.base.W (J.bEnv oA ρ)).toNat + y.toNat =
      (y.toNat - (J.base.W (J.bEnv oA ρ)).toNat) + 2 ^ 64 by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by have := y.isLt; omega)]
    omega

/-- **Redirecting, sound**, under the path and the map jumps' facts. -/
theorem redir_eval (hdec : DecSound dec) {P : Path} {ρ : Env} (hP : P.Holds ρ)
    {rs : List (MapSpec × Nat × Rel.Side)}
    (hF : ∀ r ∈ rs, r.1.stable r.2.1 r.2.2 = true ∧ r.1.Fact r.2.1 r.2.2 ρ) :
    ∀ t, (redir dec P rs t).eval ρ = t.eval ρ := by
  intro t
  induction t with
  | ld op m a ihm iha =>
    have ha' : (redir dec P rs a).W ρ = a.W ρ := by unfold Tm.W; rw [iha]
    cases m with
    | mvar j =>
      simp only [redir]
      split
      · rename_i mt hmt
        obtain ⟨r, hr, hsome⟩ := List.exists_of_findSome?_eq_some hmt
        split at hsome
        · rename_i hc
          cases hsome
          simp only [Bool.and_eq_true, beq_iff_eq] at hc
          obtain ⟨hj, hmiss⟩ := hc
          obtain ⟨hst, ⟨hM1, -⟩, hB⟩ := hF r hr
          obtain ⟨-, hCm⟩ := r.1.stable_parts hst ρ
          show V.w (loadVal op (r.2.2.mem.M ρ) ((redir dec P rs a).W ρ)) =
            V.w (loadVal op (ρ.m j) (a.W ρ))
          rw [ha']
          refine congrArg _ (loadVal_congr op _ fun i hi => ?_)
          have hout := r.1.missOk_out hdec hst hP hB hmiss i hi
          rw [ha'] at hout
          show r.2.2.mem.M ρ _ = ρ.m j _
          rw [hj, hM1 _ hout, hCm]
        · cases hsome
      · simp only [Tm.eval, iha]
    | _ => simp_all [redir, Tm.eval]
  | ite c a b ihc iha ihb => simp only [redir, Tm.eval, ihc, iha, ihb]
  | _ => simp_all [redir, Tm.eval]

end

end NoCompiler.Rel.Reorder
