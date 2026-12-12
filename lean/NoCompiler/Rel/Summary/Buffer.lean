import NoCompiler.Rel.Summary.JumpDispatch
import NoCompiler.Rel.Symbolic.Agree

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
open NoCompiler NoCompiler.Rel NoCompiler.ISA.RV64.Rel.Gen

/-- A buffer invariant: words `base + 8i`, `i < N`, are `h` with `cv := i`. -/
structure BufInv where
  base : Tm
  N : Tm
  cv : Nat
  h : Tm

/-- `ρ` with the word variable `v` set to `x`. -/
def _root_.NoCompiler.Rel.Env.setW (ρ : Env) (v : Nat) (x : Word) : Env :=
  { ρ with w := fun j => if j = v then x else ρ.w j }

/-- The word at index `i`. -/
def BufInv.Hv (B : BufInv) (ρ : Env) (i : Word) : Word := B.h.W (ρ.setW B.cv i)

/-- **The invariant**, at a head valuation `ρ` whose cut memory is the variable `mv`. -/
def BufInv.Holds (B : BufInv) (mv : Nat) (ρ : Env) : Prop :=
  ∀ i : Word, i < B.N.W ρ → loadVal .ld (ρ.m mv) (B.base.W ρ + 8 * i) = B.Hv ρ i

/-- Transport a buffer invariant across a frame, given agreement on its coordinates
and the words it is expected to hold. -/
theorem BufInv.holds_of_frame {B : BufInv} {mv : Nat} {before after : Env}
    (old : B.Holds mv before)
    (base : B.base.W after = B.base.W before)
    (count : B.N.W after = B.N.W before)
    (contents : ∀ i, i < B.N.W after → B.Hv after i = B.Hv before i)
    (frame : ∀ i, i < B.N.W after → ∀ j : Nat, j < 8 →
      after.m mv (B.base.W after + 8 * i + BitVec.ofNat 64 j) =
      before.m mv (B.base.W after + 8 * i + BitVec.ofNat 64 j)) :
    B.Holds mv after := by
  intro i hi
  have preserved : loadVal .ld (after.m mv) (B.base.W after + 8 * i) =
      loadVal .ld (before.m mv) (B.base.W after + 8 * i) :=
    NoCompiler.Rel.loadVal_congr .ld (Machine.readLE_congr (frame i hi))
  rw [preserved, base, contents i hi]
  exact old i (count ▸ hi)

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

/-- An instance of what is known at index `cv`: a 64-bit load of memory `j` at `addr` is `val`
    when `cv < bound`. -/
structure BInst where
  j : Nat
  addr : Tm
  bound : Tm
  val : Tm

/-- The instance holds at `ρ`. -/
def BInst.Ok (cv : Nat) (x : BInst) (ρ : Env) : Prop :=
  (ρ.w cv).toNat < (x.bound.W ρ).toNat → loadVal .ld (ρ.m x.j) (x.addr.W ρ) = x.val.W ρ

section
variable (dec : Path → Tm → Option Bool) (P : Path) (cv : Nat) (xs : List BInst)
  (rs : List (MapSpec × Nat × Rel.Side))

/-- The value of a 64-bit load of memory `j` at `a`, from an instance whose address and bound the
    path proves. -/
def instFind (j : Nat) (a : Tm) : Option Tm :=
  (xs.find? fun x => x.j == j && isWT x.val && dec P (eqT a x.addr) == some true &&
    dec P (NLemma.ltT (.var cv) x.bound) == some true).map (·.val)

/-- The head memory a `w`-byte load of the fresh memory `j` at `a` reads, if it misses that
    jump's buffer. -/
def redirMem (j w : Nat) (a : Tm) : Option Tm :=
  rs.findSome? fun r => if j == fb r.2.1 && r.1.missOk dec r.2.2 P a w then some r.2.2.mem else none

/-- **The rewrite**: 64-bit loads an instance gives, and loads of map jumps' fresh memories
    outside their buffers from their head memories. -/
def redir : Tm → Tm
  | .ld op (.mvar j) a =>
    let a' := redir a
    match op, instFind dec P cv xs j a' with
    | .ld, some v => v
    | _, _ =>
      match redirMem dec P rs j op.width a' with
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
  have hm := J.missOk_byte dec hdec h hP hi
  generalize hy : a.W ρ + BitVec.ofNat 64 i = y
  rw [hy] at hyW
  dsimp only [NLemma.addT] at hm
  rw [hyW] at hm
  rcases hm with hyb | hey
  · rw [hsub] at hyb
    show 8 * (J.NN (J.bEnv oA ρ)).toNat ≤ (y - J.base.W (J.bEnv oA ρ)).toNat
    rw [BitVec.toNat_sub, Nat.mod_eq_of_lt (by omega)]
    omega
  · rw [hEndW] at hey
    rw [BitVec.toNat_add, h8N, Nat.mod_eq_of_lt hB'] at hey
    show 8 * (J.NN (J.bEnv oA ρ)).toNat ≤ (y - J.base.W (J.bEnv oA ρ)).toNat
    rw [BitVec.toNat_sub, show 2 ^ 64 - (J.base.W (J.bEnv oA ρ)).toNat + y.toNat =
      (y.toNat - (J.base.W (J.bEnv oA ρ)).toNat) + 2 ^ 64 by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by have := y.isLt; omega)]
    omega

theorem instFind_eval (hdec : DecSound dec) {P : Path} {ρ : Env} (hP : P.Holds ρ) {cv : Nat}
    {xs : List BInst} (hxs : ∀ x ∈ xs, x.Ok cv ρ) {j : Nat} {a v : Tm}
    (h : instFind dec P cv xs j a = some v) : v.eval ρ = .w (loadVal .ld (ρ.m j) (a.W ρ)) := by
  obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 h
  have hm := List.find?_some hx
  simp only [Bool.and_eq_true, beq_iff_eq] at hm
  obtain ⟨⟨⟨hj, hw⟩, he⟩, hl⟩ := hm
  have ea := hdec ρ P _ true he hP
  rw [eqT_B, beq_iff_eq] at ea
  have el := hdec ρ P _ true hl hP
  rw [NLemma.ltT_B] at el
  rw [eval_of_isWT hw, ea, ← hj, hxs x (List.mem_of_find?_eq_some hx) (of_decide_eq_true el)]

/-- **Rewriting, sound**, under the path, the instances and the map jumps' facts. -/
theorem redir_eval (hdec : DecSound dec) {P : Path} {ρ : Env} (hP : P.Holds ρ) {cv : Nat}
    {xs : List BInst} (hxs : ∀ x ∈ xs, x.Ok cv ρ) {rs : List (MapSpec × Nat × Rel.Side)}
    (hF : ∀ r ∈ rs, r.1.stable r.2.1 r.2.2 = true ∧ r.1.Fact r.2.1 r.2.2 ρ) :
    ∀ t, (redir dec P cv xs rs t).eval ρ = t.eval ρ := by
  intro t
  induction t with
  | ld op m a ihm iha =>
    have ha' : (redir dec P cv xs rs a).W ρ = a.W ρ := by unfold Tm.W; rw [iha]
    cases m with
    | mvar j =>
      simp only [redir]
      split
      · rename_i v hv
        rw [instFind_eval hdec hP hxs hv, ha']; rfl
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
          simp only [Tm.eval, Tm.eval_W, Tm.eval_M]
          rw [ha']
          refine congrArg _ (NoCompiler.Rel.loadVal_congr _ (readLE_congr _ _ fun i hi => ?_))
          have hout := r.1.missOk_out hdec hst hP hB hmiss i hi
          rw [ha'] at hout
          show r.2.2.mem.M ρ _ = (Tm.mvar j).M ρ _
          simp only [Tm.M, Tm.eval, V.M]
          rw [hj, hM1 _ hout, hCm]; rfl
        · cases hsome
      · simp only [Tm.eval, iha]
    | _ => simp_all [redir, Tm.eval]
  | ite c a b ihc iha ihb => simp only [redir, Tm.eval, ihc, iha, ihb]
  | _ => simp_all [redir, Tm.eval]

/-! ### The instances, sound -/

theorem setW_agree {ρ : Env} {v : Nat} {x : Word} {k : Nat} (hk : k ≤ v) : Agree k ρ (ρ.setW v x) :=
  ⟨fun i hi => by simp only [Env.setW]; rw [if_neg (by omega)], rfl, fun _ _ => rfl, rfl⟩

/-- Cutting commutes with setting a variable the cut does not pin and its terms do not read. -/
theorem cutUsing_setW {ρ : Env} {θ μ : Nat → Option Tm} {v : Nat} {x : Word} (hv : θ v = none)
    (hθ : ∀ i t, θ i = some t → t.W (ρ.setW v x) = t.W ρ)
    (hμ : ∀ j t, μ j = some t → t.M (ρ.setW v x) = t.M ρ) :
    (ρ.setW v x).cutUsing θ μ = (ρ.cutUsing θ μ).setW v x := by
  simp only [Env.cutUsing, Env.setW, Env.mk.injEq, and_true, true_and]
  refine ⟨funext fun i => ?_, funext fun j => ?_⟩
  · by_cases hi : i = v
    · subst hi; simp [hv]
    · cases h : θ i with
      | none => simp [hi]
      | some t => have := hθ i t h; simp only [Env.setW] at this; simp [hi, this]
  · cases h : μ j with
    | none => rfl
    | some t => have := hμ j t h; simp only [Env.setW] at this; simpa using this

/-- The start's instance: the invariant at index `cv`. -/
def BufInv.inst (B : BufInv) (mv : Nat) : BInst :=
  { j := mv, addr := .rop .add B.base (.rop .mul (.lit 8) (.var B.cv)), bound := B.N, val := B.h }

/-- `cv`'s instance from the invariant: base and bound read the cut's variables (not `cv`) and
    memory. -/
theorem BufInv.inst_ok {B : BufInv} {vs : List Nat} {mv : Nat} (hcv : 32 ≤ B.cv)
    (hnv : B.cv ∉ vs) (hb : Tm.within vs mv B.base = true) (hN : Tm.within vs mv B.N = true)
    {ρ : Env} (hH : B.Holds mv ρ) (i : Word) : (B.inst mv).Ok B.cv (ρ.setW B.cv i) := by
  have hag : ∀ t, Tm.within vs mv t = true → t.W (ρ.setW B.cv i) = t.W ρ := fun t ht =>
    congrArg V.W (Tm.eval_within (ρ := ρ.setW B.cv i) (ρ' := ρ) (fun j hj => by
      show (if j = B.cv then i else ρ.w j) = ρ.w j
      rw [if_neg]; rintro rfl
      rcases hj with hj | hj
      · omega
      · exact hnv hj) rfl rfl t ht)
  intro hlt
  have hi : ((ρ.setW B.cv i).w B.cv) = i := by simp [Env.setW]
  rw [hi, show (B.inst mv).bound = B.N from rfl, hag _ hN] at hlt
  have e := hH i (BitVec.lt_def.2 hlt)
  show loadVal .ld (ρ.m mv) (B.base.W (ρ.setW B.cv i) + 8 * (ρ.setW B.cv i).w B.cv) = _
  rw [hag _ hb, hi, e]; rfl

/-- `k ↦ k0 + cv`. -/
def MapSpec.kSub (J : MapSpec) (cv : Nat) (v : Nat) : Option Tm :=
  if v = J.k then some (.rop .add J.k0 (.var cv)) else none

/-- A map jump's instance: its stored word at index `cv`. -/
def MapSpec.inst (J : MapSpec) (d : Nat) (oA : Rel.Side) (cv : Nat) : BInst :=
  { j := fb d, addr := .rop .add (J.subT oA J.base) (.rop .mul (.lit 8) (.var cv)),
    bound := J.subT oA (.rop .sub J.N J.k0),
    val := J.subT oA (substUsing (J.kSub cv) (fun _ => none) J.h) }

theorem MapSpec.inst_ok {J : MapSpec} {d : Nat} {oA : Rel.Side} (hs : J.stable d oA = true)
    {cv : Nat} (hcv : fb d ≤ cv) (hnv : cv ∉ J.C.vars) (hk : cv ≠ J.k) {ρ : Env}
    (hF : J.Fact d oA ρ) (i : Word) : (J.inst d oA cv).Ok cv (ρ.setW cv i) := by
  have hs' := hs
  unfold MapSpec.stable at hs'
  simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, List.all_eq_true] at hs'
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hpins, hbU⟩, -⟩, hkeep⟩, hmr⟩, -⟩, -⟩, hwh⟩, hwb⟩, hwN⟩, hwk0⟩, hfix⟩ := hs'
  have h32 : 32 ≤ cv := Nat.le_trans (by unfold fb; omega) hcv
  have hfixv : ∀ v ∈ J.fixed, v ≠ cv := fun v hv e => hnv (e ▸ List.contains_iff_mem.1 (hfix v hv))
  obtain ⟨hsub, -⟩ := J.stable_parts hs (ρ.setW cv i)
  let ρb := J.bEnv oA ρ
  -- the jump's head valuation at `ρ.setW cv i` is `ρb` with `cv` set
  have hag := setW_agree (ρ := ρ) (x := i) hcv
  have hbE : J.bEnv oA (ρ.setW cv i) = ρb.setW cv i := by
    refine cutUsing_setW (pin_none hnv) (fun v t ht => ?_) (fun j t ht => ?_)
    · have hv : v ∈ J.C.vars := by
        refine Decidable.byContradiction fun hv => ?_
        rw [pin_none hv] at ht; cases ht
      have := hpins v hv; rw [ht] at this
      simp only [Bool.and_eq_true] at this
      exact hag.W t this.1
    · simp only [Cut.memories, hmr] at ht
      simp only [reduceCtorEq, if_false, beq_iff_eq, hkeep] at ht
      split at ht
      · cases ht; exact hag.M _ hbU
      · cases ht
  have hfixW : ∀ t, Tm.within J.fixed J.C.mem t = true → t.W (ρb.setW cv i) = t.W ρb :=
    fun t ht => congrArg V.W (Tm.eval_within (ρ := ρb.setW cv i) (ρ' := ρb) (fun j hj => by
      show (if j = cv then i else ρb.w j) = ρb.w j
      rw [if_neg]; rintro rfl
      rcases hj with hj | hj
      · omega
      · exact hfixv _ hj rfl) rfl rfl t ht)
  intro hlt
  have hi : (ρ.setW cv i).w cv = i := by simp [Env.setW]
  rw [hi] at hlt
  change (i.toNat) < ((J.subT oA (.rop .sub J.N J.k0)).W (ρ.setW cv i)).toNat at hlt
  rw [hsub, hbE, show (Tm.rop .sub J.N J.k0).W (ρb.setW cv i) =
    J.N.W (ρb.setW cv i) - J.k0.W (ρb.setW cv i) from rfl, hfixW _ hwN, hfixW _ hwk0] at hlt
  have hiN : i < J.NN ρb := BitVec.lt_def.2 hlt
  have e := hF.1.2 i hiN
  show loadVal .ld (ρ.m (fb d)) ((J.subT oA J.base).W (ρ.setW cv i) +
    8 * (ρ.setW cv i).w cv) = (J.subT oA (substUsing (J.kSub cv) (fun _ => none) J.h)).W (ρ.setW cv i)
  have hθk : ∀ v t, J.kSub cv v = some t → isWT t = true := fun v t h => by
    unfold MapSpec.kSub at h; split at h
    · cases h; rfl
    · cases h
  rw [hsub, hsub, hbE, hfixW _ hwb, hi]
  show _ = ((substUsing (J.kSub cv) (fun _ => none) J.h).eval (ρb.setW cv i)).W
  rw [substUsing_eval' _ hθk (fun _ _ h => by cases h)]
  have hH : (J.h.eval ((ρb.setW cv i).cutUsing (J.kSub cv) fun _ => none)).W =
      J.H ρb (J.k0.W ρb + i) :=
    congrArg V.W (Tm.eval_within (ρ := (ρb.setW cv i).cutUsing (J.kSub cv) fun _ => none)
      (ρ' := ρb.setW J.k (J.k0.W ρb + i)) (fun j hj => ?_) rfl rfl J.h hwh)
  case refine_1 =>
    show (match J.kSub cv j with
      | some t => t.W (ρb.setW cv i) | none => (ρb.setW cv i).w j) =
        (ρb.setW J.k (J.k0.W ρb + i)).w j
    by_cases hjk : j = J.k
    · have e : J.kSub cv j = some (.rop .add J.k0 (.var cv)) := by simp [MapSpec.kSub, hjk]
      rw [e]
      show J.k0.W (ρb.setW cv i) + (ρb.setW cv i).w cv = (if j = J.k then J.k0.W ρb + i else ρb.w j)
      rw [if_pos hjk, hfixW _ hwk0]; simp [Env.setW]
    · have e : J.kSub cv j = none := by simp [MapSpec.kSub, hjk]
      rw [e]
      show (if j = cv then i else ρb.w j) = (if j = J.k then J.k0.W ρb + i else ρb.w j)
      rw [if_neg hjk, if_neg]; rintro rfl
      rcases hj with hj | hj
      · omega
      · rcases List.mem_cons.1 hj with hj | hj
        · exact hjk hj
        · exact hfixv _ hj rfl
  rw [hH]
  show BitVec.ofNat 64 (readLE (ρ.m (fb d)) (J.base.W ρb + 8 * i) 8) = _
  rw [e, BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- The jump's head valuation with `cv` set: `cv` is not pinned, and the pins and memory read
    below `fb d ≤ cv`. -/
theorem MapSpec.bEnv_setW {J : MapSpec} {d : Nat} {oA : Rel.Side} (hs : J.stable d oA = true)
    {cv : Nat} (hcv : fb d ≤ cv) (hnv : cv ∉ J.C.vars) (ρ : Env) (i : Word) :
    J.bEnv oA (ρ.setW cv i) = (J.bEnv oA ρ).setW cv i := by
  have hs' := hs
  unfold MapSpec.stable at hs'
  simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, List.all_eq_true] at hs'
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hpins, hbU⟩, -⟩, hkeep⟩, hmr⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := hs'
  have hag := setW_agree (ρ := ρ) (x := i) hcv
  refine cutUsing_setW (pin_none hnv) (fun v t ht => ?_) (fun j t ht => ?_)
  · have hv : v ∈ J.C.vars := by
      refine Decidable.byContradiction fun hv => ?_
      rw [pin_none hv] at ht; cases ht
    have := hpins v hv; rw [ht] at this
    simp only [Bool.and_eq_true] at this
    exact hag.W t this.1
  · simp only [Cut.memories, hmr] at ht
    simp only [reduceCtorEq, if_false, beq_iff_eq, hkeep] at ht
    split at ht
    · cases ht; exact hag.M _ hbU
    · cases ht

/-- A map jump's fact does not read `cv`. -/
theorem MapSpec.fact_setW {J : MapSpec} {d : Nat} {oA : Rel.Side} (hs : J.stable d oA = true)
    {cv : Nat} (hcv : fb d ≤ cv) (hnv : cv ∉ J.C.vars) (hk : cv ≠ J.k) {ρ : Env}
    (hF : J.Fact d oA ρ) (i : Word) : J.Fact d oA (ρ.setW cv i) := by
  have hs' := hs
  unfold MapSpec.stable at hs'
  simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, List.all_eq_true] at hs'
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, hwh⟩, hwb⟩, hwN⟩, hwk0⟩, hfix⟩ := hs'
  have h32 : 32 ≤ cv := Nat.le_trans (by unfold fb; omega) hcv
  have hfixv : ∀ v ∈ J.fixed, v ≠ cv := fun v hv e => hnv (e ▸ List.contains_iff_mem.1 (hfix v hv))
  let ρb := J.bEnv oA ρ
  have hfixW : ∀ t, Tm.within J.fixed J.C.mem t = true → t.W (ρb.setW cv i) = t.W ρb :=
    fun t ht => congrArg V.W (Tm.eval_within (ρ := ρb.setW cv i) (ρ' := ρb) (fun j hj => by
      show (if j = cv then i else ρb.w j) = ρb.w j
      rw [if_neg]; rintro rfl
      rcases hj with hj | hj
      · omega
      · exact hfixv _ hj rfl) rfl rfl t ht)
  have hH : ∀ x, J.H (ρb.setW cv i) x = J.H ρb x := fun x =>
    congrArg V.W (Tm.eval_within (ρ := (ρb.setW cv i).setW J.k x) (ρ' := ρb.setW J.k x)
      (fun j hj => by
        show (if j = J.k then x else if j = cv then i else ρb.w j) = (if j = J.k then x else ρb.w j)
        by_cases hjk : j = J.k
        · rw [if_pos hjk, if_pos hjk]
        · rw [if_neg hjk, if_neg hjk, if_neg]; rintro rfl
          rcases hj with hj | hj
          · omega
          · rcases List.mem_cons.1 hj with hj | hj
            · exact hjk hj
            · exact hfixv _ hj rfl) rfl rfl J.h hwh)
  have hNN : J.NN (ρb.setW cv i) = J.NN ρb := by
    unfold MapSpec.NN; rw [hfixW _ hwN, hfixW _ hwk0]
  obtain ⟨⟨hM1, hM2⟩, hB⟩ := hF
  unfold MapSpec.Fact MapSpec.Mem
  rw [MapSpec.bEnv_setW hs hcv hnv, hNN, hfixW _ hwb, hfixW _ hwk0]
  refine ⟨⟨fun y hy => hM1 y hy, fun x hx => by rw [hH]; exact hM2 x hx⟩, hB⟩

end

/-! ### The check at an end back at the head -/

section
variable (dec : Path → Tm → Option Bool) (C : Cut) (n : Nat)

/-- The head's memory at the end. -/
def memE (o : Rel.Side) (C : Cut) : Tm := (C.memories o o C.mem).getD (.mvar C.mem)

/-- **The buffer at an end back at the head**: at a fresh index `cv` below the end's bound, the
    end memory's word is the end's `h`, under the path, the start's invariant and the map jumps'
    stored words at `cv`. -/
def BufInv.endOkX (B : BufInv) (st : Bool) (o : Rel.Side × Path × List JRec) : Bool :=
  let θ := pin C [] o.1 o.1
  let μ := C.memories o.1 o.1
  let rs := mapRecs o.2.2
  let xs := (if st then [B.inst C.mem] else []) ++ rs.map fun r => r.1.inst r.2.1 r.2.2 B.cv
  let Q := (NLemma.ltT (.var B.cv) (substUsing θ μ B.N), true) :: o.2.1
  let rwT := fun t => redir dec Q B.cv xs rs (simpP dec Q t)
  C.vars.all (fun v => match θ v with | some t => t.under B.cv && isWT t | none => true) &&
    (memE o.1 C).under B.cv && (memE o.1 C).isM &&
    o.2.1.all (fun q => q.1.under B.cv) &&
    (substUsing θ μ B.N).under B.cv && (substUsing θ μ B.base).under B.cv &&
    rs.all (fun r => decide (fb r.2.1 ≤ B.cv) && !r.1.C.vars.contains B.cv && r.1.k != B.cv) &&
    eqUnder dec n Q
      (rwT (.ld .ld (memE o.1 C) (.rop .add (substUsing θ μ B.base) (.rop .mul (.lit 8) (.var B.cv)))))
      (rwT (substUsing θ μ B.h))

/-- At an end back at the head, with the start's invariant. -/
def BufInv.endOk (B : BufInv) (o : Rel.Side × Path × List JRec) : Bool := B.endOkX dec C n true o

/-- At the end of a prelude: the buffer from the map jumps alone (no invariant at the start). -/
def BufInv.preOk (B : BufInv) (o : Rel.Side × Path × List JRec) : Bool := B.endOkX dec C n false o

end

section
variable {dec : Path → Tm → Option Bool}

/-- The invariant reads the cut's variables, `cv` and the cut's memory only. -/
theorem BufInv.holds_agree {B : BufInv} {vs : List Nat} {mv : Nat}
    (hb : Tm.within vs mv B.base = true) (hN : Tm.within vs mv B.N = true)
    (hh : Tm.within (B.cv :: vs) mv B.h = true) {ρ ρ' : Env}
    (hw : ∀ i, (i < 32 ∨ i ∈ vs) → ρ'.w i = ρ.w i) (hm : ρ'.m mv = ρ.m mv) (hu : ρ'.u = ρ.u)
    (hH : B.Holds mv ρ) : B.Holds mv ρ' := by
  have hW : ∀ t, Tm.within vs mv t = true → t.W ρ' = t.W ρ := fun t ht =>
    congrArg V.W (Tm.eval_within (ρ := ρ') (ρ' := ρ) hw hm hu t ht)
  intro i hi
  rw [hW _ hN] at hi
  rw [hW _ hb, hm, hH i hi]
  refine congrArg V.W (Tm.eval_within (ρ := ρ.setW B.cv i) (ρ' := ρ'.setW B.cv i) (fun j hj => ?_)
    hm.symm hu.symm B.h hh)
  show (if j = B.cv then i else ρ.w j) = (if j = B.cv then i else ρ'.w j)
  by_cases hj' : j = B.cv
  · rw [if_pos hj', if_pos hj']
  · rw [if_neg hj', if_neg hj']
    rcases hj with hj | hj
    · exact (hw j (Or.inl hj)).symm
    · rcases List.mem_cons.1 hj with hj | hj
      · exact absurd hj hj'
      · exact (hw j (Or.inr hj)).symm

theorem memories_some {C : Cut} {o : Rel.Side} (hmr : C.memRight = none) {j : Nat} {t : Tm}
    (h : C.memories o o j = some t) : j = C.mem ∧ memE o C = t := by
  have hj : j = C.mem := by
    simp only [Cut.memories, hmr, reduceCtorEq, if_false, beq_iff_eq] at h
    split at h
    · assumption
    · cases h
  subst hj
  exact ⟨rfl, by simp [memE, h]⟩

theorem memE_M {C : Cut} {o : Rel.Side} {θ : Nat → Option Tm} (ρ : Env) :
    (ρ.cutUsing θ (C.memories o o)).m C.mem = (memE o C).M ρ := by
  simp only [Env.cutUsing, memE]
  cases h : C.memories o o C.mem with
  | none => rfl
  | some t => rfl

/-- **The check, sound**: the invariant holds at the next head valuation. -/
theorem BufInv.endOkX_sound (hdec : DecSound dec) {C : Cut} {n : Nat} {B : BufInv} {st : Bool}
    {o : Rel.Side × Path × List JRec} (h : B.endOkX dec C n st o = true) (hmr : C.memRight = none)
    (hcv : 32 ≤ B.cv) (hnv : B.cv ∉ C.vars) (hb : Tm.within C.vars C.mem B.base = true)
    (hN : Tm.within C.vars C.mem B.N = true) {ρ : Env} (hP : o.2.1.Holds ρ)
    (hH : st = true → B.Holds C.mem ρ)
    (hJ : ∀ r ∈ mapRecs o.2.2, r.1.stable r.2.1 r.2.2 = true ∧ r.1.Fact r.2.1 r.2.2 ρ) :
    B.Holds C.mem (ρ.cutUsing (pin C [] o.1 o.1) (C.memories o.1 o.1)) := by
  unfold BufInv.endOkX at h
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    bne_iff_ne, ne_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hpins, hmU⟩, hmM⟩, hPU⟩, hNU⟩, hbU⟩, hrs⟩, hcmp⟩ := h
  let θ := pin C [] o.1 o.1
  let μ := C.memories o.1 o.1
  have hθ : ∀ v t, θ v = some t → isWT t = true ∧ t.under B.cv = true := fun v t ht => by
    have hv : v ∈ C.vars := by
      refine Decidable.byContradiction fun hv => ?_
      rw [show θ v = none from pin_none hv] at ht; cases ht
    have := hpins v hv
    rw [show pin C [] o.1 o.1 v = some t from ht] at this
    simp only [Bool.and_eq_true] at this
    exact ⟨this.2, this.1⟩
  have hμ : ∀ j t, μ j = some t → t.isM = true ∧ t.under B.cv = true := fun j t ht => by
    obtain ⟨-, e⟩ := memories_some hmr ht
    rw [← e]; exact ⟨hmM, hmU⟩
  intro i hi
  let ρi := ρ.setW B.cv i
  have hag := setW_agree (ρ := ρ) (x := i) (Nat.le_refl B.cv)
  have hsub : ∀ t, (substUsing θ μ t).W ρ = t.W (ρ.cutUsing θ μ) := fun t => by
    unfold Tm.W; rw [substUsing_eval' ρ (fun v t h => (hθ v t h).1) (fun j t h => (hμ j t h).1)]
  have hcut : ρi.cutUsing θ μ = (ρ.cutUsing θ μ).setW B.cv i :=
    cutUsing_setW (pin_none hnv) (fun v t ht => hag.W t (hθ v t ht).2)
      (fun j t ht => hag.M t (hμ j t ht).2)
  -- the path at `ρi`
  have hQ : Path.Holds ρi ((NLemma.ltT (.var B.cv) (substUsing θ μ B.N), true) :: o.2.1) := by
    intro q hq
    rcases List.mem_cons.1 hq with rfl | hq
    · show (NLemma.ltT (.var B.cv) (substUsing θ μ B.N)).B ρi = true
      rw [NLemma.ltT_B, hag.W _ hNU, hsub]
      simp only [decide_eq_true_eq]
      show (ρi.w B.cv).toNat < _
      simp only [ρi, Env.setW, if_true]
      exact BitVec.lt_def.1 hi
    · exact hag.holds (List.all_eq_true.2 hPU) hP q hq
  -- the instances and the jumps' facts at `ρi`
  have hrs' : ∀ r ∈ mapRecs o.2.2, fb r.2.1 ≤ B.cv ∧ B.cv ∉ r.1.C.vars ∧ B.cv ≠ r.1.k :=
    fun r hr => by
      have := hrs r hr
      exact ⟨this.1.1, fun hm => absurd ((List.contains_iff_mem.2 hm).symm.trans this.1.2) (by decide), fun e => this.2 e.symm⟩
  have hxs : ∀ x ∈ (if st then [B.inst C.mem] else []) ++
      (mapRecs o.2.2).map (fun r => r.1.inst r.2.1 r.2.2 B.cv), x.Ok B.cv ρi := by
    intro x hx
    rcases List.mem_append.1 hx with hx | hx
    · cases hst : st
      · simp [hst] at hx
      · simp only [hst, if_true, List.mem_singleton] at hx
        subst hx
        exact BufInv.inst_ok hcv hnv hb hN (hH hst) i
    · obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hx
      obtain ⟨a, b, c⟩ := hrs' r hr
      exact MapSpec.inst_ok (hJ r hr).1 a b c (hJ r hr).2 i
  have hF : ∀ r ∈ mapRecs o.2.2, r.1.stable r.2.1 r.2.2 = true ∧ r.1.Fact r.2.1 r.2.2 ρi :=
    fun r hr => by
      obtain ⟨a, b, c⟩ := hrs' r hr
      exact ⟨(hJ r hr).1, MapSpec.fact_setW (hJ r hr).1 a b c (hJ r hr).2 i⟩
  have hrw : ∀ t, (redir dec ((NLemma.ltT (.var B.cv) (substUsing θ μ B.N), true) :: o.2.1) B.cv
      ((if st then [B.inst C.mem] else []) ++
        (mapRecs o.2.2).map (fun r => r.1.inst r.2.1 r.2.2 B.cv)) (mapRecs o.2.2)
      (simpP dec ((NLemma.ltT (.var B.cv) (substUsing θ μ B.N), true) :: o.2.1) t)).W ρi =
      t.W ρi := fun t => by
    unfold Tm.W; rw [redir_eval hdec hQ hxs hF]; exact congrArg V.W (simpP_eval hdec hQ t)
  have e := eqUnder_sound hdec _ _ _ _ hcmp hQ
  rw [hrw, hrw] at e
  -- the two sides
  have hl : (Tm.ld .ld (memE o.1 C) (.rop .add (substUsing θ μ B.base)
      (.rop .mul (.lit 8) (.var B.cv)))).W ρi =
      loadVal .ld ((ρ.cutUsing θ μ).m C.mem) (B.base.W (ρ.cutUsing θ μ) + 8 * i) := by
    show loadVal .ld ((memE o.1 C).M ρi) ((substUsing θ μ B.base).W ρi + 8 * ρi.w B.cv) = _
    rw [hag.M _ hmU, hag.W _ hbU, hsub, memE_M]
    simp [ρi, Env.setW]
  have hr : (substUsing θ μ B.h).W ρi = B.Hv (ρ.cutUsing θ μ) i := by
    unfold Tm.W
    rw [substUsing_eval' ρi (fun v t h => (hθ v t h).1) (fun j t h => (hμ j t h).1), hcut]
    rfl
  rw [hl, hr] at e
  exact e

theorem BufInv.endOk_sound (hdec : DecSound dec) {C : Cut} {n : Nat} {B : BufInv}
    {o : Rel.Side × Path × List JRec} (h : B.endOk dec C n o = true) (hmr : C.memRight = none)
    (hcv : 32 ≤ B.cv) (hnv : B.cv ∉ C.vars) (hb : Tm.within C.vars C.mem B.base = true)
    (hN : Tm.within C.vars C.mem B.N = true) {ρ : Env} (hP : o.2.1.Holds ρ)
    (hH : B.Holds C.mem ρ)
    (hJ : ∀ r ∈ mapRecs o.2.2, r.1.stable r.2.1 r.2.2 = true ∧ r.1.Fact r.2.1 r.2.2 ρ) :
    B.Holds C.mem (ρ.cutUsing (pin C [] o.1 o.1) (C.memories o.1 o.1)) :=
  BufInv.endOkX_sound hdec h hmr hcv hnv hb hN hP (fun _ => hH) hJ

theorem BufInv.preOk_sound (hdec : DecSound dec) {C : Cut} {n : Nat} {B : BufInv}
    {o : Rel.Side × Path × List JRec} (h : B.preOk dec C n o = true) (hmr : C.memRight = none)
    (hcv : 32 ≤ B.cv) (hnv : B.cv ∉ C.vars) (hb : Tm.within C.vars C.mem B.base = true)
    (hN : Tm.within C.vars C.mem B.N = true) {ρ : Env} (hP : o.2.1.Holds ρ)
    (hJ : ∀ r ∈ mapRecs o.2.2, r.1.stable r.2.1 r.2.2 = true ∧ r.1.Fact r.2.1 r.2.2 ρ) :
    B.Holds C.mem (ρ.cutUsing (pin C [] o.1 o.1) (C.memories o.1 o.1)) :=
  BufInv.endOkX_sound hdec h hmr hcv hnv hb hN hP (fun h => by cases h) hJ

end

end NoCompiler.Rel.Reorder
