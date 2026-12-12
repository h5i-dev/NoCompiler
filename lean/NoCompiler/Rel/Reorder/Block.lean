import NoCompiler.Rel.Reorder.Prelude
import NoCompiler.Rel.Symbolic.Memory.StoreMemory

/-!
# A reorder block as one step of the general checker: the entry link

A reorder certificate's terms name block variables (`var i`, `i < 32`: the values both sides
hold at the block's start, e.g. `param O t4`), not the function's entry registers. At a general
checker cut where the block starts, the two sides' start cuts (the preludes', else the heads' at
rank 0) are checked as one cut (`entryCut`) whose terms rename the block variables to fresh
variables `blockVar + i` (the return link `ra` stays the entry's) and the right side's cut
variables by `off`. `checkCut` pins them from the general cut's sides. Then (`Block.entry_sound`)
the block variables' pinned values `w0` start both sides, and the two memories, one base with
slots in the block's zone, agree outside it.
-/

namespace NoCompiler.Rel.Reorder
open NoCompiler NoCompiler.Rel NoCompiler.ISA.RV64.Rel.Gen

/-- The first of the fresh variables for the block variables. -/
def blockVar : Nat := 2097152

/-- A block variable's term in the general checker's valuation: the bound term (over the entry
    registers), else the fresh variable `blockVar + i`. -/
def bindT (bind : List (Nat × Tm)) (i : Nat) : Tm :=
  match bind.lookup i with
  | some t => if isWT t then t else .var (blockVar + i)
  | none => .var (blockVar + i)

/-- The renaming into the general checker's valuation: block variable `i` (not `ra`) to its term,
    cut variables of `vs` by `off`. -/
def renθ (ra : Nat) (bind : List (Nat × Tm)) (vs : List Nat) (off : Nat) (i : Nat) : Option Tm :=
  if i < 32 then (if i = ra then none else some (bindT bind i))
  else if i ∈ vs then some (.var (i + off)) else none

def rn (θ : Nat → Option Tm) (t : Tm) : Tm := substUsing θ (fun _ => none) t

def rnSlot (θ : Nat → Option Tm) (s : Tm × Nat × Tm) : Tm × Nat × Tm := (rn θ s.1, s.2.1, rn θ s.2.2)

/-- The block variables' fresh variables. -/
def blockVars (ra : Nat) : List Nat := ((List.range 32).filter (· ≠ ra)).map (blockVar + ·)

/-- The two sides' start cuts as one cut of the general checker, with the facts `xf`. -/
def entryCut (ra : Nat) (bind : List (Nat × Tm)) (off : Nat) (CL CR : Cut) (xf : List Tm) : Cut :=
  { pcL := CL.pcL, pcR := CR.pcL,
    vars := CL.vars ++ CR.vars.map (· + off) ++ blockVars ra,
    mem := CL.mem,
    regsL := CL.regsL.map fun q => (q.1, rn (renθ ra bind CL.vars 0) q.2),
    regsR := CR.regsL.map fun q => (q.1, rn (renθ ra bind CR.vars off) q.2),
    slotsL := CL.slotsL.map (rnSlot (renθ ra bind CL.vars 0)),
    slotsR := CR.slotsL.map (rnSlot (renθ ra bind CR.vars off)),
    facts := CL.facts.map (rn (renθ ra bind CL.vars 0)) ++
      CR.facts.map (rn (renθ ra bind CR.vars off)) ++ xf }

/-- A reorder block: the certificate, optional preludes, the right cut variables' shift; the block
    variables bound to terms over the entry registers; the 8-byte frame words (address, value,
    over the entry registers) each side keeps through the block (outside its write zone and the
    out region: saved registers); the exit cut's variable shifts, zone words and memory. -/
structure Block where
  R : ReorderCert
  preL : Option Spec := none
  preR : Option Spec := none
  off : Nat := 65536
  bind : List (Nat × Tm) := []
  keepL : List (Tm × Tm) := []
  keepR : List (Tm × Tm) := []
  offXL : Nat := 131072
  offXR : Nat := 196608
  zv : Nat := 3145728
  mX : Nat := 7

/-- A prelude to the nest `S`: it ends at the head, with the head cut at rank 0 and its buffers. -/
def Spec.asPre (S P : Spec) : Spec :=
  { P with exit := S.h, exitC := some S.headC0, exitBufs := S.bufs, cells := [] }

/-- A side's start cut: the prelude's (rank 0 of 1), else the head's at rank 0. -/
def Spec.startCut (S : Spec) : Option Spec → Cut
  | none => S.headC0
  | some P => P.preC

/-- The spec a side starts in. -/
def Spec.startSpec (S : Spec) : Option Spec → Spec
  | none => S
  | some P => P

section
variable {Img DomT : Type} (I : Isa Img DomT) (dec : Path → Tm → Option Bool)

/-- A start cut fit to be a spec's: one state on both sides, its slots in the zone `(z, zh)`, no
    buffers to hold at the start. -/
def startOk (S : Spec) (C : Cut) (z zh : Nat) : Bool :=
  C.wf && !C.retL && C.pcR == C.pcL && C.regsR == C.regsL && C.slotsR == C.slotsL &&
    C.memRight == none && !C.baseC && !C.baseR && C.pcL == S.C.pcL &&
    S.rank.regsOk true && S.N.regsOk true && S.bufs.isEmpty &&
    C.slotsL.all (fun s => inZoneH I z zh s.1 s.2.1)

/-- The block's `sp` in the general checker's valuation. -/
def Block.spT (B : Block) (ra sp : Nat) : Tm := ((renθ ra B.bind [] 0 sp).getD (.var sp))

/-- The kept words' facts at the start: each holds its value in its side's memory, and lies
    outside the out region. -/
def Block.keepFacts (B : Block) (ra : Nat) (CL CR : Cut) : List Tm :=
  let θ0 := renθ ra B.bind [] 0
  let outG := rn θ0 B.R.out
  let lenG := rn θ0 B.R.len
  let mL := cutMem (CL.slotsL.map (rnSlot (renθ ra B.bind CL.vars 0))) CL.mem
  let mR := cutMem (CR.slotsL.map (rnSlot (renθ ra B.bind CR.vars B.off))) CL.mem
  B.keepL.map (fun k => eqT (.ld (ldOfWidth 8) mL k.1) k.2) ++
    B.keepR.map (fun k => eqT (.ld (ldOfWidth 8) mR k.1) k.2) ++
    (B.keepL ++ B.keepR).flatMap fun k =>
      [NLemma.leT lenG (.rop .sub k.1 outG), NLemma.leT (.lit 8) (.rop .sub outG k.1)]

/-- The block's start cut at a general cut. -/
def Block.entryC (B : Block) (ra : Nat) : Cut :=
  let CL := B.R.left.startCut B.preL
  let CR := B.R.right.startCut B.preR
  entryCut ra B.bind B.off CL CR (B.keepFacts ra CL CR)

/-- The block's start at a general cut whose sides are `σL`, `σR` under `P`. -/
def Block.entryOk (B : Block) (σL σR : Rel.Side) (P : Path) : Bool :=
  let SL := B.R.left.startSpec B.preL
  let SR := B.R.right.startSpec B.preR
  let CL := B.R.left.startCut B.preL
  let CR := B.R.right.startCut B.preR
  let E := B.entryC I.ra
  let spT := B.spT I.ra I.sp
  startOk I SL CL B.R.left.zone B.R.left.zoneHi && startOk I SR CR B.R.left.zone B.R.left.zoneHi &&
    CL.mem == CR.mem && E.wf && σL.pc == some CL.pcL && σR.pc == some CR.pcL &&
    B.bind.all (fun b => Tm.pure 32 b.2) && Tm.pure 32 B.R.out && Tm.pure 32 B.R.len &&
    B.keepL.all (fun k => Tm.pure 32 k.1 && Tm.pure 32 k.2 &&
      outZoneT spT B.R.left.wz B.R.left.wzh k.1 8) &&
    B.keepR.all (fun k => Tm.pure 32 k.1 && Tm.pure 32 k.2 &&
      outZoneT spT B.R.right.wz B.R.right.wzh k.1 8) &&
    checkCut I dec E ((blockVars I.ra).map (·, .lit 0)) σL σR P

end

section
variable {Img DomT : Type} {M : Mach Img DomT} {I : Isa Img DomT} {dec : Path → Tm → Option Bool}

theorem rn_eval {θ : Nat → Option Tm} (hθ : ∀ i t, θ i = some t → isWT t = true) (ρ : Env)
    (t : Tm) : (rn θ t).eval ρ = t.eval (ρ.cutUsing θ fun _ => none) :=
  substUsing_eval' ρ hθ (fun _ _ h => by cases h) t

theorem bindT_isWT (bind : List (Nat × Tm)) (i : Nat) : isWT (bindT bind i) = true := by
  unfold bindT
  split
  · split
    · assumption
    · rfl
  · rfl

theorem renθ_isWT {ra : Nat} {bind : List (Nat × Tm)} {vs : List Nat} {off : Nat} :
    ∀ i t, renθ ra bind vs off i = some t → isWT t = true := by
  intro i t h
  unfold renθ at h
  split at h
  · split at h
    · cases h
    · cases h; exact bindT_isWT bind i
  · split at h
    · cases h; rfl
    · cases h

theorem rn_cutMem (θ : Nat → Option Tm) (mv : Nat) :
    ∀ slots : List (Tm × Nat × Tm), rn θ (cutMem slots mv) = cutMem (slots.map (rnSlot θ)) mv
  | [] => rfl
  | s :: ss => by
    show Tm.st _ (rn θ (cutMem ss mv)) _ _ = _
    rw [rn_cutMem θ mv ss]; rfl

/-- Outside every slot, the memory is the base. -/
theorem cutMem_outside (ρ : Env) (mv : Nat) (x : Word) :
    ∀ slots : List (Tm × Nat × Tm), (∀ s ∈ slots, s.2.1 ≤ (x - s.1.W ρ).toNat) →
      (cutMem slots mv).M ρ x = ρ.m mv x
  | [] , _ => rfl
  | s :: ss, h => by
    show writeLE ((cutMem ss mv).M ρ) (s.1.W ρ) (s.2.2.W ρ).toNat s.2.1 x = _
    rw [writeLE_other _ _ _ _ _ (h s (List.mem_cons_self ..))]
    exact cutMem_outside ρ mv x ss fun s' hs => h s' (List.mem_cons_of_mem _ hs)

/-- The renamed valuation's block variables. -/
def blockW (ra : Nat) (bind : List (Nat × Tm)) (ρ : Env) (i : Nat) : Word :=
  if i = ra then ρ.w i else (bindT bind i).W ρ

theorem renθ_w {ra : Nat} {bind : List (Nat × Tm)} {vs : List Nat} {off : Nat} (ρ : Env) {i : Nat}
    (hi : i < 32) : (ρ.cutUsing (renθ ra bind vs off) fun _ => none).w i = blockW ra bind ρ i := by
  simp only [Env.cutUsing, renθ, hi, ite_true, blockW]
  by_cases h : i = ra
  · simp [h]
  · simp [h]

/-- One side's start cut from the entry cut's side. -/
theorem start_of_entry {CL : Cut} {θ : Nat → Option Tm} (hθ : ∀ i t, θ i = some t → isWT t = true)
    (hwf : CL.retL = false) (hpc : CL.pcR = CL.pcL) (hrg : CL.regsR = CL.regsL)
    (hsl : CL.slotsR = CL.slotsL) (hmr : CL.memRight = none) {ρ : Env} {u : M.S}
    (hp : M.pc u = CL.pcL) (hx : M.live u) (hxi : M.xinit u)
    (hr : ∀ q ∈ CL.regsL.map (fun q => (q.1, rn θ q.2)), M.reg u q.1.val = q.2.W ρ)
    (hm : M.mem u = (cutMem (CL.slotsL.map (rnSlot θ)) CL.mem).M ρ)
    (hf : ∀ f ∈ CL.facts.map (rn θ), f.B ρ = true) :
    CutHolds (M := M) I.ra CL (ρ.cutUsing θ fun _ => none)
      ((ρ.cutUsing θ fun _ => none).w I.ra) u u := by
  have hW : ∀ t, (rn θ t).W ρ = t.W (ρ.cutUsing θ fun _ => none) := fun t => by
    unfold Tm.W; rw [rn_eval hθ]
  have hM : M.mem u = CL.memL.M (ρ.cutUsing θ fun _ => none) := by
    rw [hm, ← rn_cutMem]; unfold Tm.M; rw [rn_eval hθ]; rfl
  have hregs : ∀ q ∈ CL.regsL, M.reg u q.1.val = q.2.W (ρ.cutUsing θ fun _ => none) := fun q hq => by
    rw [← hW]; exact hr (q.1, rn θ q.2) (List.mem_map.2 ⟨q, hq, rfl⟩)
  refine ⟨?_, ?_, hx, hx, hxi, hxi, hregs, hrg ▸ hregs, hM, ?_, fun f hfm => ?_⟩
  · simp [Cut.pcLo, hwf, hp]
  · rw [hpc]; exact hp
  · rw [hM]; simp [Cut.memL, Cut.memR, Cut.rightMemory, hsl, hmr]
  · have := hf (rn θ f) (List.mem_map.2 ⟨f, hfm, rfl⟩)
    unfold Tm.B at this ⊢; rw [rn_eval hθ] at this; exact this

theorem startOk_parts {S : Spec} {C : Cut} {z zh : Nat} (h : startOk I S C z zh = true) :
    C.wf = true ∧ C.retL = false ∧ C.pcR = C.pcL ∧ C.regsR = C.regsL ∧ C.slotsR = C.slotsL ∧
      C.memRight = none ∧ C.pcL = S.C.pcL ∧ S.rank.regsOk true = true ∧
      S.N.regsOk true = true ∧ S.bufs = [] ∧ ∀ s ∈ C.slotsL, inZoneH I z zh s.1 s.2.1 = true := by
  simp only [startOk, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', List.all_eq_true,
    List.isEmpty_iff] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hwf, hrl⟩, hpc⟩, hrg⟩, hsl⟩, hmr⟩, -⟩, -⟩, hpcS⟩, hrk⟩, hNk⟩, hbe⟩, hsz⟩ := h
  exact ⟨hwf, hrl, hpc, hrg, hsl, hmr, hpcS, hrk, hNk, hbe, hsz⟩

/-- One side's start from the entry cut's side: the spec starts at `w0`, and the memory is the
    base outside the zone. -/
theorem side_start (hI : Sym M I) {S : Spec} {pre : Option Spec} {z zh : Nat} {θ : Nat → Option Tm}
    (hθ : ∀ i t, θ i = some t → isWT t = true)
    (hok : startOk I (S.startSpec pre) (S.startCut pre) z zh = true) {ρ : Env} {u : M.S}
    (hp : M.pc u = (S.startCut pre).pcL) (hx : M.live u) (hxi : M.xinit u)
    (hr : ∀ q ∈ (S.startCut pre).regsL.map (fun q => (q.1, rn θ q.2)),
      M.reg u q.1.val = q.2.W ρ)
    (hm : M.mem u = (cutMem ((S.startCut pre).slotsL.map (rnSlot θ)) (S.startCut pre).mem).M ρ)
    (hf : ∀ f ∈ (S.startCut pre).facts.map (rn θ), f.B ρ = true)
    (hret : M.retOk ((ρ.cutUsing θ fun _ => none).w I.ra)) (huf : ρ.u = M.uf)
    (w0 : Nat → Word) (hw : ∀ i, i < 32 → (ρ.cutUsing θ fun _ => none).w i = w0 i) :
    S.Start M I w0 u (pre.map S.asPre) ∧
      ∀ x, ¬ (zoneR (w0 I.sp) z zh).mem x → M.mem u x = ρ.m (S.startCut pre).mem x := by
  obtain ⟨hwf, hrl, hpc, hrg, hsl, hmr, hpcS, hrk, hNk, hbe, hsz⟩ := startOk_parts hok
  have hch := start_of_entry (I := I) hθ hrl hpc hrg hsl hmr hp hx hxi hr hm hf
  refine ⟨?_, fun x hx' => ?_⟩
  · cases pre with
    | none =>
      have h1 : S.C.retL = false := hrl
      exact Spec.inv_of_headC0 hwf (by simp [Cut.pcLo, Spec.h, h1])
        hrk hNk hch hret huf hw (by intro B hB; simp [Spec.startSpec] at hbe; rw [hbe] at hB; cases hB)
    | some P =>
      exact Spec.inv_of_preC (S := S.asPre P) hwf
        (by simp only [Spec.startCut, Spec.preC, Spec.withFacts] at hrl hpcS
            simp [Cut.pcLo, Spec.h, Spec.asPre, hrl]) hrk hNk hch hret huf hw
        (by intro B hB; simp [Spec.startSpec] at hbe; simp [Spec.asPre, hbe] at hB)
  · rw [hm]
    apply cutMem_outside
    intro s hs
    obtain ⟨s0, hs0, rfl⟩ := List.mem_map.1 hs
    refine Nat.le_of_not_lt fun hlt => hx' ?_
    have e : (rn θ s0.1).W ρ = s0.1.W (ρ.cutUsing θ fun _ => none) := by
      unfold Tm.W; rw [rn_eval hθ]
    have := inZoneH_sound I (ρ.cutUsing θ fun _ => none) (hsz s0 hs0) (x := x)
      (by simpa [rnSlot, e] using hlt)
    rwa [hw _ hI.sp_lt] at this

/-- **The block's start, sound**: at a general cut whose sides pass `entryOk`, both sides start
    the reorder certificate's specs at the block variables' values `w0` (the return link the
    entry's), on memories equal outside the zone. -/
theorem Block.entry_sound (hI : Sym M I) (hdec : DecSound dec) {B : Block} {σL σR : Rel.Side}
    {P : Path} (h : B.entryOk I dec σL σR P = true) {ρ : Env} {uL uR : M.S}
    (hL : Rep M I.ra ρ σL uL) (hR : Rep M I.ra ρ σR uR) (hP : P.Holds ρ)
    (hret : M.retOk (ρ.w I.ra)) (huf : ρ.u = M.uf) :
    ∃ ρ4 : Env, (∀ i, i < 32 → ρ4.w i = ρ.w i) ∧ ρ4.u = ρ.u ∧
      (∀ j, j ≠ (B.entryC I.ra).mem → ρ4.m j = ρ.m j) ∧
      B.R.left.Start M I (blockW I.ra B.bind ρ4) uL (B.preL.map B.R.left.asPre) ∧
      B.R.right.Start M I (blockW I.ra B.bind ρ4) uR (B.preR.map B.R.right.asPre) ∧
      (∀ x, ¬ B.R.left.Z I (blockW I.ra B.bind ρ4) x → M.mem uL x = M.mem uR x) ∧
      M.mem uL = (B.entryC I.ra).memL.M ρ4 ∧ M.mem uR = (B.entryC I.ra).memR.M ρ4 ∧
      ∀ f ∈ (B.entryC I.ra).facts, f.B ρ4 = true := by
  unfold Block.entryOk at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hokL, hokR⟩, hmem⟩, hwfE⟩, hpL⟩, hpR⟩, -⟩, -⟩, -⟩, -⟩, -⟩, hcc⟩ := h
  dsimp only [Block.entryC] at hcc hwfE
  generalize hCL : B.R.left.startCut B.preL = CL at *
  generalize hCR : B.R.right.startCut B.preR = CR at *
  have hc := checkCut_sound hI hdec hcc hL hR (by rw [hpL]; rfl) hpR hP
  generalize hρ4 : ρ.cutUsing _ _ = ρ4 at hc
  obtain ⟨hpcL, hpcR, hxL, hxR, hxiL, hxiR, hrL, hrR, hmL, hmR, hfs⟩ := hc
  have hnra : I.ra ∉ (entryCut I.ra B.bind B.off CL CR (B.keepFacts I.ra CL CR)).vars := fun hm => by
    simp only [Cut.wf, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hwfE
    have := hwfE.1.1.1.1.1.1.1 I.ra hm; have := hI.ra_lt; omega
  have hra4 : ρ4.w I.ra = ρ.w I.ra := by
    rw [← hρ4]; simp [Env.cutUsing, pin_none hnra]
  have huf4 : ρ4.u = M.uf := by rw [← hρ4]; exact huf
  have hraL : ∀ vs off, (ρ4.cutUsing (renθ I.ra B.bind vs off) fun _ => none).w I.ra = ρ.w I.ra :=
    fun vs off => by rw [renθ_w ρ4 hI.ra_lt, blockW, if_pos (rfl : I.ra = I.ra), hra4]
  have hwL : ∀ vs off i, i < 32 → (ρ4.cutUsing (renθ I.ra B.bind vs off) fun _ => none).w i =
      blockW I.ra B.bind ρ4 i := fun vs off i hi => renθ_w ρ4 hi
  obtain ⟨sL, oL⟩ := side_start (S := B.R.left) (pre := B.preL) hI renθ_isWT (hCL ▸ hokL)
    (hCL ▸ hpcL) hxL hxiL (hCL ▸ hrL) (hCL ▸ hmL)
    (fun f hf => hfs f (List.mem_append_left _ (List.mem_append_left _ (hCL ▸ hf)))) (by rw [hraL]; exact hret) huf4
    (blockW I.ra B.bind ρ4) (hwL _ _)
  have hmR' : M.mem uR = (cutMem (CR.slotsL.map (rnSlot (renθ I.ra B.bind CR.vars B.off))) CR.mem).M ρ4 := by
    rw [hmR, ← hmem]; rfl
  obtain ⟨sR, oR⟩ := side_start (S := B.R.right) (pre := B.preR) hI renθ_isWT (hCR ▸ hokR)
    (hCR ▸ hpcR) hxR hxiR (hCR ▸ hrR) (hCR ▸ hmR')
    (fun f hf => hfs f (List.mem_append_left _ (List.mem_append_right _ (hCR ▸ hf)))) (by rw [hraL]; exact hret) huf4
    (blockW I.ra B.bind ρ4) (hwL _ _)
  have hwf' := hwfE
  simp only [Cut.wf, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hwf'
  rw [← hCL, ← hCR] at hmL hmR hfs
  refine ⟨ρ4, fun i hi => ?_, by rw [← hρ4]; rfl, fun j hj => ?_, sL, sR, fun x hx => ?_,
    hmL, hmR, hfs⟩
  · have hn : i ∉ (entryCut I.ra B.bind B.off CL CR (B.keepFacts I.ra CL CR)).vars := fun hm => by
      have := hwf'.1.1.1.1.1.1.1 i hm; omega
    rw [← hρ4]; simp [Env.cutUsing, pin_none hn]
  · rw [← hρ4]
    have hj' : j ≠ (entryCut I.ra B.bind B.off CL CR (B.keepFacts I.ra CL CR)).mem := by
      rw [← hCL, ← hCR]; exact hj
    simp only [Env.cutUsing, Cut.memories]
    simp [entryCut] at hj' ⊢
    simp [hj']
  · rw [oL x hx, oR x hx, hCL, hCR, hmem]

end

end NoCompiler.Rel.Reorder
