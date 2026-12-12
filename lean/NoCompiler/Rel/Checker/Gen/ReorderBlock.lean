import NoCompiler.Rel.Reorder.BlockSound

/-!
# Reorder blocks inside the general checker

`checkWithBlocks` is `Gen.checkWithChecks` (no extra cut facts) where a cut at which a reorder
block starts (its two start points) is not followed by an ordinary segment: the block is checked
(`Block.ok`, `Block.entryOk` on the cut's sides) and the checker goes on from the block's exit cut
(`Block.exitCut`). `checkWithBlocks_sound`: the same conclusion as the general checker's, given
each block's links (`ReorderCert.LinksOk`).
-/

namespace NoCompiler.Rel.Reorder
open NoCompiler NoCompiler.Rel NoCompiler.ISA.RV64.Rel.Gen

section
variable {Img DomT : Type} (I : Isa Img DomT) (dec : Path → Tm → Option Bool)

/-- The block (if any) that starts at the cut. -/
def blockAt (blocks : List Block) (C : Cut) : Option Block :=
  blocks.find? fun B => C.pcLo == some (B.R.left.startCut B.preL).pcL &&
    C.pcR == (B.R.right.startCut B.preR).pcL

/-- A block at a cut, and the segment from its exit cut. -/
def blockSegOk (checks : SegmentChecks) (extend : Rel.Side → Rel.Side → Path → Path) (X : Cert)
    (cL : Img) (DL : DomT) (cR : Img) (DR : DomT) (C : Cut) (B : Block) : Bool :=
  B.ok I dec cL DL cR DR &&
    B.entryOk I dec (cutSide false C.pcLo C.regsL C.slotsL C.mem)
      (cutSide true (some C.pcR) C.regsR C.slotsR C.rightMemory) (factsPath C.facts) &&
    (X.entryMemR == 0 || ((B.entryC I.ra).mem != 0 && (B.entryC I.ra).mem != X.entryMemR &&
      B.mX != 0 && B.mX != X.entryMemR)) &&
    match B.R.left.exitC, B.R.right.exitC with
    | some EL, some ER =>
      let C2 := B.exitCut I.ra I.sp EL ER
      C2.wf && checkSegWith I dec checks extend X cL DL cR DR true true []
        (cutSide false C2.pcLo C2.regsL C2.slotsL C2.mem)
        (cutSide true (some C2.pcR) C2.regsR C2.slotsR C2.rightMemory) (factsPath C2.facts)
    | _, _ => false

/-- The general checker with reorder blocks at some of its cuts. -/
def checkWithBlocks (checks : SegmentChecks) (extend : Rel.Side → Rel.Side → Path → Path)
    (cL : Img) (DL : DomT) (cR : Img) (DR : DomT) (X : Cert) (left right : Rel.Side)
    (blocks : List Block) : Bool :=
  X.cuts.all (fun C => C.wf && C.keepsEntryMemories X) &&
    checkSegWith I dec checks extend X cL DL cR DR true true [] left right (factsPath X.pre) &&
    (X.cuts.all fun C =>
      match blockAt blocks C with
      | some B => blockSegOk I dec checks extend X cL DL cR DR C B
      | none =>
        checkSegWith I dec checks extend X cL DL cR DR C.stepL C.stepR C.carry
          (cutSide false C.pcLo C.regsL C.slotsL C.mem)
          (cutSide true (some C.pcR) C.regsR C.slotsR C.rightMemory) (factsPath C.facts)) &&
    X.exits.all (fun p => !I.inDom DL p && !I.inDom DR p)

end

section
variable {Img DomT : Type} {M : Mach Img DomT} {I : Isa Img DomT} {dec : Path → Tm → Option Bool}
  {cL cR : Img} {DL DR : DomT} {X : Cert}

theorem blockAt_mem {blocks : List Block} {C : Cut} {B : Block} (h : blockAt blocks C = some B) :
    B ∈ blocks := List.mem_of_find?_eq_some h

/-- The facts of a cut at the start of its segment. -/
theorem cut_facts {C : Cut} (hwf : C.wf = true) {ρ : Env} {uL uR : M.S} {raw : Word}
    (hc : CutHolds (M := M) I.ra C ρ raw uL uR) :
    (factsPath C.facts).Holds (startEnv (M := M) ρ uL uR) :=
  factsPath_holds fun f hf => by
    have := hc.2.2.2.2.2.2.2.2.2.2 f hf
    unfold startEnv
    rw [Tm.B, noHv_eval _ f (by
      simp only [Cut.wf, Bool.and_eq_true, List.all_eq_true] at hwf
      exact hwf.1.1.1.1.2 f hf), ← Tm.B]
    exact this

private theorem seg_sound_blocks {checks : SegmentChecks} {Observation : M.S → M.S → Prop}
    {extend : Rel.Side → Rel.Side → Path → Path} {blocks : List Block} (hI : Sym M I)
    (hdec : DecSound dec) {left right : Rel.Side}
    (hck : checkWithBlocks I dec checks extend cL DL cR DR X left right blocks = true)
    (hlk : ∀ B ∈ blocks, B.R.LinksOk I)
    (extendSound : ∀ (ρ : Env) (a b : Rel.Side) (path : Path), path.Holds ρ →
      (extend a b path).Holds ρ)
    (s0 t0 sL sR : M.S) (rightMem : Mem)
    (observe : ∀ (ρ : Env) (a b : Rel.Side) (path : Path) (l r : M.S),
      path.Holds ρ → checks.final a b path = true →
      Ctx I ρ s0 DL DR X.entryMemR rightMem →
      Rep M I.ra ρ a l → Rep M I.ra ρ b r → a.pc = b.pc →
      (∀ p, a.pc = some p → X.exits.contains p = true) → Observation l r) :
    ∀ n (stL stR : Bool) (cr : List (Nat × Tm)) (σL σR : Rel.Side) (P : Path) (ρ : Env)
      (uL uR : M.S) (nL nR : Nat), nL + nR = n → (stL || stR) = true →
      checkSegWith I dec checks extend X cL DL cR DR stL stR cr σL σR P = true →
      (stL = true → σL.pc.isSome) → (stR = true → σR.pc.isSome) →
      Ctx I ρ s0 DL DR X.entryMemR rightMem → Rep M I.ra ρ σL uL → Rep M I.ra ρ σR uR →
      P.Holds ρ →
      Gen.RunN (M := M) cL DL nL uL sL → Gen.RunN (M := M) cR DR nR uR sR →
      Core.Steps (M.step cL) (M.inD DL) s0 uL → Core.Steps (M.step cR) (M.inD DR) t0 uR →
      Observation sL sR := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
  intro stL stR cr σL σR P ρ uL uR nL nR hn hst hseg hsL hsR hctx hL hR hP hrL hrR prefixL prefixR
  unfold checkSegWith at hseg
  split at hseg
  · cases hseg
  · rename_i outsL hexL
    obtain ⟨oL, hoL, hPL, u'L, mL, hrepL, hrunL, hmL, segmentL⟩ :=
      sideRun_sound hI (cfgL I dec X cL DL) rfl hdec (resolveP_ld hdec) (callsOk_nil rfl) hctx.retOk hctx.uf hexL hL hP hsL hrL
    have hseg' := List.all_eq_true.1 hseg oL hoL
    split at hseg'
    · cases hseg'
    · rename_i outsR hexR
      obtain ⟨oR, hoR, hPR, u'R, mR, hrepR, hrunR, hmR, segmentR⟩ :=
        sideRun_sound hI (cfgR I dec X cR DR) rfl hdec (resolveP_ld hdec) (callsOk_nil rfl) hctx.retOk hctx.uf hexR hR hPL hsR hrR
      have hlt : mL + mR < n := by
        subst hn
        cases stL <;> cases stR <;> simp at hst hmL hmR <;> omega
      have hpair := List.all_eq_true.1 hseg' oR hoR
      have derived := extendSound ρ oL.1 oR.1 oR.2 hPR
      have next : ∀ C ∈ X.cuts, oL.1.pc = C.pcLo → oR.1.pc = some C.pcR →
          checkCut I dec C cr oL.1 oR.1 (extend oL.1 oR.1 oR.2) = true →
          checks.cut C cr oL.1 oR.1 (extend oL.1 oR.1 oR.2) = true → Observation sL sR := by
        intro C hCm hpl hpr hcc _
        have hcut := checkCut_sound hI hdec hcc hrepL hrepR hpl hpr derived
        have hck' := hck
        unfold checkWithBlocks at hck'
        simp only [Bool.and_eq_true, List.all_eq_true] at hck'
        have ⟨hwf, keepMem⟩ := hck'.1.1.1 C hCm
        have hsegC := hck'.1.2 C hCm
        have hctx' := hctx.cut hI hwf keepMem cr oL.1 oR.1 u'L u'R
        have hnra : I.ra ∉ C.vars := fun hm => by
          simp only [Cut.wf, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hwf
          have := hwf.1.1.1.1.1.1.1 I.ra hm; have := hI.ra_lt; omega
        obtain ⟨rL, rR⟩ := cutSide_rep (M := M) hwf hcut (by
          simp [startEnv, Env.cutUsing, pin_none hnra])
        have hfC := cut_facts hwf hcut
        split at hsegC
        · -- a reorder block
          rename_i B hB
          unfold blockSegOk at hsegC
          simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at hsegC
          obtain ⟨⟨⟨hok, hent⟩, hmem⟩, hrest⟩ := hsegC
          obtain ⟨EL, ER, hEL, hER, uE, vE, ρ5, kL, kR, hkL, hkR, runL', runR', stL', stR', hc5,
              h5w, h5u, h5m⟩ :=
            Block.sound hI hdec hok (hlk B (blockAt_mem hB)) hent rL rR hfC hctx'.retOk hctx'.uf
              hrunL hrunR
          rw [hEL, hER] at hrest
          simp only [Bool.and_eq_true] at hrest
          obtain ⟨hwf2, hseg2⟩ := hrest
          generalize hC2 : B.exitCut I.ra I.sp EL ER = C2 at hc5 hwf2 hseg2
          have hra5 : ρ5.w I.ra = (startEnv (M := M) (ρ.cutUsing (pin C cr oL.1 oR.1)
              (C.memories oL.1 oR.1)) u'L u'R).w I.ra := h5w _ hI.ra_lt
          have hctx5 : Ctx I (startEnv (M := M) ρ5 uE vE) s0 DL DR X.entryMemR rightMem := by
            refine ⟨?_, ?_, ?_, fun i hi => ?_, h5u.trans hctx'.uf, fun hsplit => ?_⟩
            · show ¬ M.inDom DL (M.retPc (ρ5.w I.ra)); rw [hra5]; exact hctx'.retL
            · show ¬ M.inDom DR (M.retPc (ρ5.w I.ra)); rw [hra5]; exact hctx'.retR
            · show M.retOk (ρ5.w I.ra); rw [hra5]; exact hctx'.retOk
            · show ρ5.w i = _; rw [h5w i hi]; exact hctx'.regs i hi
            · rcases hmem with h0 | ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
              · exact absurd h0 hsplit
              · have e := hctx'.entryMemory hsplit
                exact ⟨(h5m 0 (fun e' => h3 e'.symm) (fun e' => h1 e'.symm)).trans e.1,
                  (h5m _ (fun e' => h4 e'.symm) (fun e' => h2 e'.symm)).trans e.2⟩
          have hnra2 : I.ra ∉ C2.vars := fun hm => by
            simp only [Cut.wf, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hwf2
            have := hwf2.1.1.1.1.1.1.1 I.ra hm; have := hI.ra_lt; omega
          obtain ⟨rL2, rR2⟩ := cutSide_rep (M := M) hwf2 hc5 rfl
          have hpc2 : C2.retL = false := by rw [← hC2]; rfl
          exact ih (kL + kR) (by omega) true true [] _ _ _ _ _ _ kL kR rfl rfl hseg2
            (fun _ => by simp [cutSide, Cut.pcLo, hpc2]) (fun _ => by simp [cutSide]) hctx5 rL2 rR2
            (cut_facts hwf2 hc5) runL' runR'
            ((prefixL.trans segmentL).trans stL') ((prefixR.trans segmentR).trans stR')
        · -- an ordinary segment
          have hwf' := hwf
          simp only [Cut.wf, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
            Bool.not_eq_true'] at hwf'
          have hstC : (C.stepL || C.stepR) = true := by simp [hwf'.1.2]
          exact ih (mL + mR) hlt _ _ _ _ _ _ _ _ _ mL mR rfl hstC hsegC
            (by intro h; unfold cutSide Cut.pcLo; rcases hwf'.2 with h' | h' <;> simp_all)
            (by simp [cutSide]) hctx' rL rR hfC hrunL hrunR
            (prefixL.trans segmentL) (prefixR.trans segmentR)
      unfold checkPairUsing at hpair
      split at hpair
      · rename_i hpl hpr
        have fL : ¬ M.inD DL u'L := by
          unfold Mach.inD; have := hrepL.1; rw [hpl] at this; rw [this]; exact fun h => hctx.retL h.1
        have fR : ¬ M.inD DR u'R := by
          unfold Mach.inD; have := hrepR.1; rw [hpr] at this; rw [this]; exact fun h => hctx.retR h.1
        have eL := hrunL.final fL
        have eR := hrunR.final fR
        subst eL; subst eR
        exact observe _ _ _ _ _ _ derived hpair hctx hrepL hrepR (by rw [hpl, hpr])
          (fun p h => by rw [hpl] at h; cases h)
      · rename_i pL pR hpl hpr
        split at hpair
        · rename_i C hC
          have hCe := List.find?_some hC
          simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hCe
          exact next C (List.mem_of_find?_eq_some hC)
            (by rw [hpl]; unfold Cut.pcLo; simp [hCe.1.1, hCe.1.2]) (by rw [hpr, hCe.2])
            (Bool.and_eq_true_iff.mp hpair).1 (Bool.and_eq_true_iff.mp hpair).2
        · simp only [Bool.and_eq_true, beq_iff_eq] at hpair
          obtain ⟨⟨heq, hex⟩, hfin⟩ := hpair
          subst heq
          have hout : (!I.inDom DL pL) = true ∧ (!I.inDom DR pL) = true := by
            unfold checkWithBlocks at hck
            simp only [Bool.and_eq_true, List.all_eq_true] at hck
            exact hck.2 pL (List.contains_iff_mem.mp hex)
          simp only [Bool.not_eq_true'] at hout
          have fL : ¬ M.inD DL u'L := by
            unfold Mach.inD; have := hrepL.1; rw [hpl] at this; rw [this]
            exact fun h => by rw [(hI.inDom_iff DL pL).2 h.1] at hout; cases hout.1
          have fR : ¬ M.inD DR u'R := by
            unfold Mach.inD; have := hrepR.1; rw [hpr] at this; rw [this]
            exact fun h => by rw [(hI.inDom_iff DR pL).2 h.1] at hout; cases hout.2
          have eL := hrunL.final fL
          have eR := hrunR.final fR
          subst eL; subst eR
          exact observe _ _ _ _ _ _ derived hfin hctx hrepL hrepR (by rw [hpl, hpr])
            (fun p h => by rw [hpl] at h; cases h; exact hex)
      · rename_i pR hpl hpr
        split at hpair
        · rename_i C hC
          have hCe := List.find?_some hC
          simp only [Bool.and_eq_true, beq_iff_eq] at hCe
          exact next C (List.mem_of_find?_eq_some hC)
            (by rw [hpl]; unfold Cut.pcLo; simp [hCe.1]) (by rw [hpr, hCe.2])
            (Bool.and_eq_true_iff.mp hpair).1 (Bool.and_eq_true_iff.mp hpair).2
        · cases hpair
      · cases hpair

/-- **The general checker with reorder blocks, sound**: as the general checker's theorem. -/
theorem checkWithBlocks_sound {checks : SegmentChecks} {Observation : M.S → M.S → Prop}
    {extend : Rel.Side → Rel.Side → Path → Path} {blocks : List Block} (hI : Sym M I)
    (hdec : DecSound dec) {initialL initialR : Rel.Side}
    (hck : checkWithBlocks I dec checks extend cL DL cR DR X initialL initialR blocks = true)
    (hlk : ∀ B ∈ blocks, B.R.LinksOk I)
    (extendSound : ∀ (ρ : Env) (a b : Rel.Side) (path : Path), path.Holds ρ →
      (extend a b path).Holds ρ)
    {s t l r : M.S} {ρ : Env}
    (ctx : Ctx I ρ s DL DR X.entryMemR (M.mem t))
    (left : Rep M I.ra ρ initialL s) (right : Rep M I.ra ρ initialR t)
    (leftPc : initialL.pc.isSome) (rightPc : initialR.pc.isSome)
    (pre : (factsPath X.pre).Holds ρ)
    (observe : ∀ (env : Env) (a b : Rel.Side) (path : Path) (u v : M.S),
      path.Holds env → checks.final a b path = true →
      Ctx I env s DL DR X.entryMemR (M.mem t) →
      Rep M I.ra env a u → Rep M I.ra env b v → a.pc = b.pc →
      (∀ p, a.pc = some p → X.exits.contains p = true) → Observation u v)
    (runL : Core.Run (M.step cL) (M.inD DL) s l)
    (runR : Core.Run (M.step cR) (M.inD DR) t r) :
    Observation l r := by
  obtain ⟨nL, stepsL⟩ := runL.toN
  obtain ⟨nR, stepsR⟩ := runR.toN
  have segment : checkSegWith I dec checks extend X cL DL cR DR true true [] initialL initialR
      (factsPath X.pre) = true := by
    unfold checkWithBlocks at hck
    simp only [Bool.and_eq_true] at hck
    exact hck.1.1.2
  exact seg_sound_blocks hI hdec hck hlk extendSound s t l r (M.mem t) observe (nL + nR) true true []
    initialL initialR (factsPath X.pre) ρ s t nL nR rfl rfl segment
    (fun _ => leftPc) (fun _ => rightPc) ctx left right pre stepsL stepsR (.refl s) (.refl t)

end

end NoCompiler.Rel.Reorder
