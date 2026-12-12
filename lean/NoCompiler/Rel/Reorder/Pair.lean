import NoCompiler.Rel.Reorder.Visit
import NoCompiler.Rel.Symbolic.Agree

/-!
The per-cell comparison of the reorder rule (`pairCheck`): for every explored end of a left unit
and of a right unit, relabelled into one valuation, and every left cell `a` and right cell `b`,
either the path proves `a ≠ b`, or the byte the two ends hold at `a` is equal; the right side's
loads from its start memory are first redirected to the left start memory where the path proves
them outside out ∪ zone (`agreeR`). This discharges `reorder_check`'s per-cell hypothesis
(`pair_sound`), giving the rule from checker runs alone (`reorder_full`).
-/
namespace NoCompiler.Rel.Reorder
open NoCompiler NoCompiler.Rel NoCompiler.ISA.RV64.Rel.Gen

def relPath (L : Lab) (P : Path) : Path := P.map fun q => (Tm.relabel L q.1, q.2)


section
variable {Img DomT : Type} (I : Isa Img DomT) (dec : Path → Tm → Option Bool)

/-- `a ↦ b` wherever `a` occurs (syntactically). -/
def rwTm (a b : Tm) (t : Tm) : Tm :=
  if t = a then b else
    match t with
    | .rop op x y => .rop op (rwTm a b x) (rwTm a b y)
    | .rwop op x y => .rwop op (rwTm a b x) (rwTm a b y)
    | .uop op x => .uop op (rwTm a b x)
    | .sh op x n => .sh op (rwTm a b x) n
    | .shw op x n => .shw op (rwTm a b x) n
    | .ld op m x => .ld op (rwTm a b m) (rwTm a b x)
    | .uf k x y z => .uf k (rwTm a b x) (rwTm a b y) (rwTm a b z)
    | .b2w c => .b2w (rwTm a b c)
    | .br op x y => .br op (rwTm a b x) (rwTm a b y)
    | .bnot c => .bnot (rwTm a b c)
    | .ite c x y => .ite (rwTm a b c) (rwTm a b x) (rwTm a b y)
    | .st w m x v => .st w (rwTm a b m) (rwTm a b x) (rwTm a b v)
    | t => t

/-- The equation of a conditional link `¬c ∨ a = b` (`ite c' true (a = b)`). -/
def linkEq : Tm → Option (Tm × Tm)
  | .ite _ (.blit true) (.br .beq a b) => some (a, b)
  | _ => none

/-- The link equations the path proves (word terms): `a ↦ b` rewrites, `a` in normal form (as
    the symbolic execution builds its terms). -/
def linkRws (Q : Path) (links : List Tm) : List (Tm × Tm) :=
  ((links.filterMap linkEq).filter fun e =>
    isWT e.1 && isWT e.2 && decN dec Q (eqT e.1 e.2) == some true).map fun e => (norm e.1, e.2)

/-- `links`: literals over the joint valuation that hold on every pair of ends (`LinksHold`),
    e.g. that the two sides' inner sums are equal, or, conditional on the compared cells being the
    same (`¬(ta = tb) ∨ a = b`), that two inner sums are. Under the compared cells' equality, the
    equations the path then proves rewrite the right side's byte (`linkRws`): the arithmetic
    decision sees no equality under an uninterpreted operation, so the two sides' arguments of a
    shared callee must become the same terms. -/
def pairCheck (SL SR : Spec) (endsL endsR : List (Rel.Side × Path)) (outT lenT : Tm)
    (links : List Tm := []) : Bool :=
  endsL.all fun oL => endsR.all fun oR =>
    let P := relPath labL oL.2 ++ relPath labR oR.2 ++ links.map (·, true)
    SL.cells.all fun a => SR.cells.all fun b =>
      let ta := Tm.relabel labL (SL.sT dec a)
      let tb := Tm.relabel labR (SR.sT dec b)
      let Q := (eqT ta tb, true) :: P
      decN dec P (eqT ta tb) == some false ||
        let l := byteAt (Tm.relabel labL oL.1.mem) ta 0
        eqUnder dec 4 Q l
          (agreeR (decN dec) Q (Tm.relabel labL outT) (Tm.relabel labL lenT)
            (.rop .add (.var (2 * I.sp)) (.lit (BitVec.ofNat 64 SL.zoneHi))) (SL.zone + SL.zoneHi)
            (2 * SR.C.mem + 1) (2 * SL.C.mem)
            (canon (decN dec) Q (ta :: ldAddrs l)
              ((linkRws dec Q links).foldl (fun t e => rwTm e.1 e.2 t)
                (byteAt (Tm.relabel labR oR.1.mem) ta 0))))

/-- What the links must satisfy: they hold in the joint valuation of any two segment ends (the
    two start valuations agree on the entry registers, their start memories outside out ∪ zone,
    their paths hold and their jumps have their folds). -/
def LinksHold (SL SR : Spec) (cL : Img) (DL : DomT) (cR : Img) (DR : DomT) (outT lenT : Tm)
    (links : List Tm) : Prop :=
  ∀ ρa ρb : Env, ∀ eL ∈ SL.endsJ I dec cL DL, ∀ eR ∈ SR.endsJ I dec cR DR,
    ρb.u = ρa.u → (∀ i, i < 32 → ρb.w i = ρa.w i) →
    (factsPath SL.C.facts).Holds ρa → (factsPath SR.C.facts).Holds ρb →
    eL.2.1.Holds ρa → eR.2.1.Holds ρb →
    (∀ r ∈ eL.2.2, r.1.Fact r.2.1 r.2.2 ρa) → (∀ r ∈ eR.2.2, r.1.Fact r.2.1 r.2.2 ρb) →
    (∀ B ∈ SL.bufs, B.Holds SL.C.mem ρa) → (∀ B ∈ SR.bufs, B.Holds SR.C.mem ρb) →
    (∀ y, ¬ (y - outT.W ρa).toNat < (lenT.W ρa).toNat → ¬ (zoneR (ρa.w I.sp) SL.zone SL.zoneHi).mem y →
      ρa.m SL.C.mem y = ρb.m SR.C.mem y) →
    ∀ l ∈ links, l.B (joint ρa ρb) = true

theorem linksHold_nil {SL SR : Spec} {cL : Img} {DL : DomT} {cR : Img} {DR : DomT} {outT lenT : Tm} :
    LinksHold I dec SL SR cL DL cR DR outT lenT [] := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ l hl; cases hl

end

theorem relPath_holds (L : Lab) {ρ ρ' : Env} (h : ∀ t, (Tm.relabel L t).B ρ' = t.B ρ) {P : Path}
    (hP : P.Holds ρ) : (relPath L P).Holds ρ' := by
  intro q hq
  obtain ⟨q', hq', rfl⟩ := List.mem_map.1 hq
  rw [h]; exact hP q' hq'

section
variable {Img DomT : Type} {M : Mach Img DomT} {I : Isa Img DomT} {dec : Path → Tm → Option Bool}

theorem rwTm_eval {a b : Tm} {ρ : Env} (h : a.eval ρ = b.eval ρ) :
    ∀ t, (rwTm a b t).eval ρ = t.eval ρ := by
  intro t
  induction t with
  | _ =>
    unfold rwTm
    split
    · rename_i ht; subst ht; exact h.symm
    · (try simp_all [Tm.eval]) <;> rfl

theorem linkRws_eval {dec : Path → Tm → Option Bool} (hdec : DecSound dec) {Q : Path} {ρ : Env}
    (hQ : Q.Holds ρ) (links : List Tm) (t : Tm) :
    ((linkRws dec Q links).foldl (fun t e => rwTm e.1 e.2 t) t).eval ρ = t.eval ρ := by
  have hall : ∀ e ∈ linkRws dec Q links, e.1.eval ρ = e.2.eval ρ := by
    intro e he
    simp only [linkRws, List.mem_map, List.mem_filter, Bool.and_eq_true, beq_iff_eq] at he
    obtain ⟨e, ⟨-, ⟨h1, h2⟩, h3⟩, rfl⟩ := he
    have := decN_sound hdec ρ Q _ true h3 hQ
    rw [eqT_B] at this
    rw [norm_eval, eval_of_isWT h1, eval_of_isWT h2, (by simpa using this : e.1.W ρ = e.2.W ρ)]
  generalize linkRws dec Q links = L at hall
  induction L generalizing t with
  | nil => rfl
  | cons e L ih =>
    simp only [List.foldl_cons]
    rw [ih _ (fun e' he' => hall e' (List.mem_cons_of_mem _ he')), rwTm_eval (hall e (List.mem_cons_self ..))]

theorem base_cutMem (mv : Nat) : ∀ slots : List (Tm × Nat × Tm), Rel.base (cutMem slots mv) = .mvar mv
  | [] => rfl
  | s :: l => by simp only [cutMem, List.foldr_cons, Rel.base]; exact base_cutMem mv l

/-- The start memory outside the zone is the cut's memory variable. -/
theorem start_mem {S : Spec} (hzst : ∀ p ∈ stores S.start.mem, inZoneH I S.wz S.wzh p.1 p.2 = true)
    (hwz : S.wz ≤ S.zone ∧ S.wzh ≤ S.zoneHi ∧ S.zone + S.zoneHi < 2 ^ 64)
    {ρ : Env} {u : M.S} (hrep : Rep M I.ra ρ S.start u) (y : Word)
    (hz : ¬ (zoneR (ρ.w I.sp) S.zone S.zoneHi).mem y) : M.mem u y = ρ.m S.C.mem y := by
  rw [hrep.2.2.2.2.1, M_of_not_stores ρ y _ fun p hp => Nat.le_of_not_lt fun hlt =>
    hz (zoneR_mono hwz.1 hwz.2.1 hwz.2.2 (inZoneH_sound I ρ (hzst p hp) hlt))]
  show (Rel.base (cutMem S.C.slotsL S.C.mem)).M ρ y = _
  rw [base_cutMem]; rfl

end

section
variable {Img DomT : Type} {M : Mach Img DomT} {I : Isa Img DomT} {dec : Path → Tm → Option Bool}

theorem check_parts {S : Spec} {c : Img} {D : DomT} (hck : S.check I dec c D = true) :
    (∀ a ∈ S.cells, a.regsOk false = true) ∧
      (∀ p ∈ stores S.start.mem, inZoneH I S.wz S.wzh p.1 p.2 = true) := by
  unfold Spec.check Spec.pre at hck
  simp only [Bool.and_eq_true, List.all_eq_true] at hck
  exact ⟨hck.1.1.1.2, hck.1.2⟩

theorem visit_parts {S : Spec} {outT lenT : Tm} {lim : Nat}
    (hv : S.visitOk I dec outT lenT lim = true) :
    Tm.pure 32 outT = true ∧ Tm.pure 32 lenT = true ∧ S.zone + S.zoneHi < 2 ^ 64 := by
  unfold Spec.visitOk at hv
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
  exact ⟨hv.1.1.1.1.1.1.1.1.1.1.1.1.1.2, hv.1.1.1.1.1.1.1.1.1.1.1.1.2,
    hv.1.1.1.1.1.1.1.1.1.1.1.2⟩

theorem visit_wz {S : Spec} {outT lenT : Tm} {lim : Nat}
    (hv : S.visitOk I dec outT lenT lim = true) :
    S.wz ≤ S.zone ∧ S.wzh ≤ S.zoneHi ∧ S.zone + S.zoneHi < 2 ^ 64 := by
  unfold Spec.visitOk at hv
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
  exact ⟨hv.2.1, hv.2.2, hv.1.1.1.1.1.1.1.1.1.1.1.2⟩

/-- **The per-cell comparison, sound**: `pairCheck` gives `reorder_check`'s `hcell`. -/
theorem pair_sound (hI : Sym M I) (hdec : DecSound dec) {cL cR : Img} {DL DR : DomT} {SL SR : Spec}
    {outT lenT : Tm} {lim : Nat} {links : List Tm}
    (hckL : SL.check I dec cL DL = true) (hckR : SR.check I dec cR DR = true)
    (hvL : SL.visitOk I dec outT lenT lim = true)
    (hwzR : SR.wz ≤ SR.zone ∧ SR.wzh ≤ SR.zoneHi ∧ SR.zone + SR.zoneHi < 2 ^ 64)
    (hzone : SR.zone = SL.zone) (hzh : SR.zoneHi = SL.zoneHi)
    (hpair : pairCheck I dec SL SR (SL.ends I dec cL DL) (SR.ends I dec cR DR) outT lenT links = true)
    (hlk : LinksHold I dec SL SR cL DL cR DR outT lenT links)
    (w0 : Nat → Word) (NL NR : Nat) :
    ∀ i j u u' v v' x, SL.Inv M I w0 NL i u → SR.Inv M I w0 NR j v →
      (SL.toSide M I dec cL DL w0 NL).Seg i u u' → (SR.toSide M I dec cR DR w0 NR).Seg j v v' →
      x ∈ SL.addrs M u → x ∈ SR.addrs M v →
      (∀ y, ¬ (y - outT.W (env0 w0)).toNat < (lenT.W (env0 w0)).toNat → ¬ SL.Z I w0 y →
        M.mem u y = M.mem v y) →
      M.mem u x = M.mem v x → M.mem u' x = M.mem v' x := by
  intro i j u u' v v' x _ _ su sv hxu hxv hag _
  obtain ⟨_, _, ρas, hwa, hua, hrepa, hFa, eL, heL, hPL, hrL, hJL, hBL⟩ := su
  obtain ⟨_, _, ρbs, hwb, hub, hrepb, hFb, eR, heR, hPR, hrR, hJR, hBR⟩ := sv
  let oL : Rel.Side × Path := (eL.1, eL.2.1)
  let oR : Rel.Side × Path := (eR.1, eR.2.1)
  have hoL : oL ∈ SL.ends I dec cL DL := List.mem_map.2 ⟨eL, heL, rfl⟩
  have hoR : oR ∈ SR.ends I dec cR DR := List.mem_map.2 ⟨eR, heR, rfl⟩
  obtain ⟨hcL, hzL⟩ := check_parts hckL
  obtain ⟨hcR, hzR⟩ := check_parts hckR
  obtain ⟨hpo, hpl, hz64⟩ := visit_parts hvL
  have hu' : ρbs.u = ρas.u := hub.trans hua.symm
  let ρj := joint ρas ρbs
  have hww : ∀ i < 32, ρbs.w i = ρas.w i := fun i hi => by rw [hwa i hi, hwb i hi]
  have hspa : ρas.w I.sp = w0 I.sp := hwa _ hI.sp_lt
  have hspb : ρbs.w I.sp = w0 I.sp := hwb _ hI.sp_lt
  have hmem : ∀ y, ¬ (y - outT.W ρas).toNat < (lenT.W ρas).toNat →
      ¬ (zoneR (ρas.w I.sp) SL.zone SL.zoneHi).mem y → ρas.m SL.C.mem y = ρbs.m SR.C.mem y := by
    intro y h1 h2
    rw [pure_W (ρ' := env0 w0) (fun k hk => hwa k hk) hpo,
      pure_W (ρ' := env0 w0) (fun k hk => hwa k hk) hpl] at h1
    rw [hspa] at h2
    have hm := hag y h1 h2
    rwa [start_mem hzL (visit_wz hvL) hrepa y (by rw [hspa]; exact h2),
      start_mem hzR hwzR hrepb y (by rw [hspb, hzone, hzh]; exact h2)] at hm
  have hP : Path.Holds ρj (relPath labL oL.2 ++ relPath labR oR.2 ++ links.map (·, true)) := by
    refine Path.holds_append (Path.holds_append ?_ ?_) ?_
    · exact relPath_holds labL (fun t => relabelL_B ρas ρbs t) hPL
    · exact relPath_holds labR (fun t => relabelR_B ρas ρbs hu' hww t) hPR
    · intro q hq
      obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hq
      exact hlk ρas ρbs eL heL eR heR hu' hww hFa hFb hPL hPR hJL hJR hBL hBR hmem l hl
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hxu
  obtain ⟨b, hb, hx⟩ := List.mem_map.1 hxv
  have hta : (Tm.relabel labL (SL.sT dec a)).W ρj = a.eval (M.reg u) (M.mem u) fun _ => 0 := by
    rw [relabelL_W, sT_W hdec hFa, regs_of_rep hrepa _ a (hcL a ha)]; exact cell_cv a (hcL a ha)
  have htb : (Tm.relabel labR (SR.sT dec b)).W ρj = b.eval (M.reg v) (M.mem v) fun _ => 0 := by
    rw [relabelR_W _ _ hu' hww, sT_W hdec hFb, regs_of_rep hrepb _ b (hcR b hb)]; exact cell_cv b (hcR b hb)
  have hpc := List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1
    (List.all_eq_true.1 hpair oL hoL) oR hoR) a ha) b hb
  simp only [Bool.or_eq_true, beq_iff_eq] at hpc
  rcases hpc with hne | heq
  · have := decN_sound hdec ρj _ _ false hne hP
    rw [eqT_B, hta, htb, hx] at this; simp at this
  · have hQ : Path.Holds ρj ((eqT (Tm.relabel labL (SL.sT dec a)) (Tm.relabel labR (SR.sT dec b)), true) ::
        (relPath labL oL.2 ++ relPath labR oR.2 ++ links.map (·, true))) := by
      intro q hq
      rcases List.mem_cons.1 hq with rfl | hq
      · show (eqT _ _).B ρj = true
        rw [eqT_B, hta, htb, hx]; simp
      · exact hP q hq
    have e := eqUnder_sound hdec 4 _ _ _ heq hQ
    -- the agreement of the two start memories outside out ∪ zone
    have hout : (Tm.relabel labL outT).W ρj = outT.W (env0 w0) := by
      rw [relabelL_W]; exact pure_W (fun k hk => hwa k hk) hpo
    have hlen : (Tm.relabel labL lenT).W ρj = lenT.W (env0 w0) := by
      rw [relabelL_W]; exact pure_W (fun k hk => hwa k hk) hpl
    have hsp : (Tm.rop .add (.var (2 * I.sp)) (.lit (BitVec.ofNat 64 SL.zoneHi))).W ρj =
        w0 I.sp + BitVec.ofNat 64 SL.zoneHi := by
      show evalR .add (if 2 * I.sp % 2 = 0 then ρas.w (2 * I.sp / 2) else ρbs.w (2 * I.sp / 2)) _ = _
      simp only [Nat.mul_mod_right, ite_true, Nat.mul_div_cancel_left _ (show 0 < 2 by decide), evalR]
      rw [hwa _ hI.sp_lt]; rfl
    have hag' : ∀ y : Word, ((Tm.relabel labL lenT).W ρj).toNat ≤ (y - (Tm.relabel labL outT).W ρj).toNat →
        SL.zone + SL.zoneHi ≤ (y - ((Tm.rop .add (.var (2 * I.sp)) (.lit (BitVec.ofNat 64 SL.zoneHi))).W ρj -
          BitVec.ofNat 64 (SL.zone + SL.zoneHi))).toNat →
        ρj.m (2 * SR.C.mem + 1) y = ρj.m (2 * SL.C.mem) y := by
      intro y h1 h2
      rw [hout, hlen] at h1
      rw [hsp] at h2
      have nz : ¬ (zoneR (w0 I.sp) SL.zone SL.zoneHi).mem y := by
        have e : w0 I.sp + BitVec.ofNat 64 SL.zoneHi - BitVec.ofNat 64 (SL.zone + SL.zoneHi) =
            w0 I.sp - BitVec.ofNat 64 SL.zone := by
          rw [BitVec.ofNat_add]; bv_omega
        rw [e] at h2
        unfold zoneR Machine.Region.mem; simp only; omega
      have hm := hag y (by omega) nz
      rw [start_mem hzL (visit_wz hvL) hrepa y (by rw [hspa]; exact nz),
        start_mem hzR hwzR hrepb y (by rw [hspb, hzone, hzh]; exact nz)] at hm
      have o1 : (2 * SR.C.mem + 1) % 2 = 0 ↔ False := by simp [Nat.add_mod]
      have o2 : (2 * SR.C.mem + 1) / 2 = SR.C.mem := by simp [Nat.add_div]
      show (if (2 * SR.C.mem + 1) % 2 = 0 then ρas.m ((2 * SR.C.mem + 1) / 2)
          else ρbs.m ((2 * SR.C.mem + 1) / 2)) y =
        (if 2 * SL.C.mem % 2 = 0 then ρas.m (2 * SL.C.mem / 2) else ρbs.m (2 * SL.C.mem / 2)) y
      simp only [o1, o2, ite_false, Nat.mul_mod_right, ite_true,
        Nat.mul_div_cancel_left _ (show 0 < 2 by decide)]
      exact hm.symm
    have hc := (canon_eval (decN_sound hdec) hQ (Tm.relabel labL (SL.sT dec a) ::
      ldAddrs (byteAt (Tm.relabel labL oL.1.mem) (Tm.relabel labL (SL.sT dec a)) 0))
      ((linkRws dec _ links).foldl (fun t e => rwTm e.1 e.2 t)
        (byteAt (Tm.relabel labR oR.1.mem) (Tm.relabel labL (SL.sT dec a)) 0))).trans
      (linkRws_eval hdec hQ links _)
    have hr := agreeR_eval (decN_sound hdec) hQ hz64 hag' (canon (decN dec) ((eqT (Tm.relabel labL (SL.sT dec a))
        (Tm.relabel labR (SR.sT dec b)), true) :: (relPath labL oL.2 ++ relPath labR oR.2 ++ links.map (·, true)))
      (Tm.relabel labL (SL.sT dec a) ::
        ldAddrs (byteAt (Tm.relabel labL oL.1.mem) (Tm.relabel labL (SL.sT dec a)) 0))
      ((linkRws dec ((eqT (Tm.relabel labL (SL.sT dec a)) (Tm.relabel labR (SR.sT dec b)), true) ::
          (relPath labL oL.2 ++ relPath labR oR.2 ++ links.map (·, true))) links).foldl
        (fun t e => rwTm e.1 e.2 t) (byteAt (Tm.relabel labR oR.1.mem) (Tm.relabel labL (SL.sT dec a)) 0)))
    rw [show (agreeR (decN dec) _ _ _ _ _ _ _ (canon (decN dec) _ _ ((linkRws dec _ links).foldl
      (fun t e => rwTm e.1 e.2 t) (byteAt (Tm.relabel labR oR.1.mem)
      (Tm.relabel labL (SL.sT dec a)) 0)))).W ρj = _ from congrArg V.W (hr.trans hc)] at e
    rw [Tm.eval_W, byteAt_W, byteAt_W, relabelL_M, relabelR_M _ _ hu' hww, hta] at e
    rw [hrL.2.2.2.2.1, hrR.2.2.2.2.1]
    have := eq_of_read8 e
    simpa using this

end

section
variable {Img DomT : Type} {M : Mach Img DomT} {I : Isa Img DomT} {dec : Path → Tm → Option Bool}

/-- **The reorder rule from checker runs alone**: both sides checked (`Spec.check`, `visitOk`)
    and the per-cell comparison (`pairCheck`). Two nests started at their first head visits on
    the same memory reach their exits with memories equal outside the zone. -/
theorem reorder_full (hI : Sym M I) (hdec : DecSound dec) {cL cR : Img} {DL DR : DomT}
    {SL SR : Spec} {outT lenT : Tm} {lim : Nat} {links : List Tm}
    (hckL : SL.check I dec cL DL = true) (hvL : SL.visitOk I dec outT lenT lim = true)
    (hckR : SR.check I dec cR DR = true) (hvR : SR.visitOk I dec outT lenT lim = true)
    (hccL : CallsOk M I.ra (SL.cfg I cL DL)) (hccR : CallsOk M I.ra (SR.cfg I cR DR))
    (hzone : SR.zone = SL.zone) (hzh : SR.zoneHi = SL.zoneHi)
    (hpair : pairCheck I dec SL SR (SL.ends I dec cL DL) (SR.ends I dec cR DR) outT lenT links = true)
    (hlk : LinksHold I dec SL SR cL DL cR DR outT lenT links)
    (w0 : Nat → Word) {NL NR : Nat} (hNL : 0 < NL) (hNR : 0 < NR)
    {u0 v0 sfL sfR : M.S} {nL nR : Nat}
    (hiL : SL.Inv M I w0 NL 0 u0) (hiR : SR.Inv M I w0 NR 0 v0)
    (runL : Core.Run.N (M.step cL) (M.inD DL) nL u0 sfL)
    (runR : Core.Run.N (M.step cR) (M.inD DR) nR v0 sfR)
    (h0 : ∀ x, ¬ SL.Z I w0 x → M.mem u0 x = M.mem v0 x) :
    ∃ uE vE, SL.Exit M I w0 uE ∧ SR.Exit M I w0 vE ∧ Core.Steps (M.step cL) (M.inD DL) u0 uE ∧
      Core.Steps (M.step cR) (M.inD DR) v0 vE ∧ (∀ x, ¬ SL.Z I w0 x → M.mem uE x = M.mem vE x) ∧
      (∃ m, m < nL ∧ Core.Run.N (M.step cL) (M.inD DL) m uE sfL) ∧
      (∃ m, m < nR ∧ Core.Run.N (M.step cR) (M.inD DR) m vE sfR) ∧
      (∀ x, ¬ (x - outT.W (env0 w0)).toNat < (lenT.W (env0 w0)).toNat → ¬ SL.WZ I w0 x →
        M.mem uE x = M.mem u0 x) ∧
      (∀ x, ¬ (x - outT.W (env0 w0)).toNat < (lenT.W (env0 w0)).toNat → ¬ SR.WZ I w0 x →
        M.mem vE x = M.mem v0 x) :=
  reorder_check hI hdec hckL hvL hckR hvR hccL hccR hzone hzh w0 hNL hNR hiL hiR runL runR h0
    (pair_sound hI hdec hckL hckR hvL (visit_wz hvR) hzone hzh hpair hlk w0 NL NR)

end

end NoCompiler.Rel.Reorder
