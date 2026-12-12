import NoCompiler.Rel.Reorder.Value
import NoCompiler.Core.Refine

namespace NoCompiler.Rel.Reorder
open NoCompiler NoCompiler.ISA.RV64.Rel.Gen

variable {Img DomT : Type} {M : Mach Img DomT} {I : Isa Img DomT}

/-- A run through a side's loop reaches its exit cut with the summarized
    output and leaves memory outside the output and write zone unchanged. -/
def SideSum (M : Mach Img DomT) (I : Isa Img DomT) (S : Spec) (c : Img) (D : DomT)
    (out len : Tm) (F : (Nat → Word) → (Word → Byte) → Word → Byte) : Prop :=
  ∀ w0 N u sf, 0 < N → S.Inv M I w0 N 0 u →
    Core.Run (M.step c) (M.inD D) u sf →
    ∃ v, S.Exit M I w0 v ∧ Core.Steps (M.step c) (M.inD D) u v ∧
      Core.Run (M.step c) (M.inD D) v sf ∧
      (∀ x, ¬ (x - out.W (env0 w0)).toNat < (len.W (env0 w0)).toNat →
        ¬ S.WZ I w0 x → M.mem v x = M.mem u x) ∧
      ∀ x, (x - out.W (env0 w0)).toNat < (len.W (env0 w0)).toNat →
        M.mem v x = F w0 (M.mem u) x

/-- Lift a checked visit model to the entire outer loop. -/
theorem sum_of_modeled_side {S : Spec} {c : Img} {D : DomT} {out len : Tm} {lim : Nat}
    {visitDec : Path → Tm → Option Bool} {model : (Nat → Word) → M.S → M.S → Prop}
    (visit : S.visitOk I visitDec out len lim = true)
    (sideOk : ∀ w0 N u, S.Inv M I w0 N 0 u →
      (S.toSideAt M I c D w0 N (model w0)).Ok
        (out.W (env0 w0)) (len.W (env0 w0)).toNat (S.Z I w0))
    (F : (Nat → Word) → (Word → Byte) → Word → Byte)
    (value : ∀ w0 N u k a b, S.Inv M I w0 N 0 u → S.Inv M I w0 N k a →
      (S.toSideAt M I c D w0 N (model w0)).Seg k a b →
      (∀ x, ¬ (x - out.W (env0 w0)).toNat < (len.W (env0 w0)).toNat →
        ¬ S.WZ I w0 x → M.mem a x = M.mem u x) →
      ∀ x ∈ S.addrs M a, M.mem b x = F w0 (M.mem u) x) :
    SideSum M I S c D out len F := by
  intro w0 N u sf positive initial run
  obtain ⟨_, counted⟩ := run.toN
  have ok := sideOk w0 N u initial
  have wz := visit_wz visit
  obtain ⟨v, exit, steps, ⟨_, _, tail⟩, frame, result⟩ :=
    (S.toSideAt M I c D w0 N (model w0)).level_sound ok positive (fun _ _ _ _ h => h.2.1)
      (fun k a inv x hx hw => ok.notZ k a inv x hx (zoneR_mono wz.1 wz.2.1 wz.2.2 hw))
      (F w0 (M.mem u)) initial (fun k a b inv seg agree => value w0 N u k a b initial inv seg agree)
      counted
  exact ⟨v, exit, steps, Core.Run.ofN tail, frame, result⟩

/-- Inspect the existing per-side path and visit certificates, then interpret
    the value written by each visit as a function of the initial memory. -/
theorem sum_of_side {S : Spec} {c : Img} {D : DomT} {out len : Tm} {lim : Nat}
    {dec visitDec : Path → Tm → Option Bool}
    (sym : Sym M I) (decSound : DecSound dec) (visitSound : DecSound visitDec)
    (check : S.check I dec c D = true) (calls : CallsOk M I.ra (S.cfg I c D))
    (visit : S.visitOk I visitDec out len lim = true)
    (F : (Nat → Word) → (Word → Byte) → Word → Byte)
    (value : ∀ w0 N u k a b, S.Inv M I w0 N 0 u → S.Inv M I w0 N k a →
      (S.toSide M I dec c D w0 N).Seg k a b →
      (∀ x, ¬ (x - out.W (env0 w0)).toNat < (len.W (env0 w0)).toNat →
        ¬ S.WZ I w0 x → M.mem a x = M.mem u x) →
      ∀ x ∈ S.addrs M a, M.mem b x = F w0 (M.mem u) x) :
    SideSum M I S c D out len F := by
  exact sum_of_modeled_side (model := fun w0 => S.SegEnd M I dec c D w0) visit
    (fun w0 N _ initial => spec_ok2 sym decSound visitSound check calls visit w0 N initial) F value

/-- Reuse a certified list of ends for the side and value checks. Both checks
    can run on the supplied list without replaying symbolic exploration. -/
theorem Spec.checks_of_runs {S : Spec} {c : Img} {D : DomT}
    {dec : Path → Tm → Option Bool} {vals : List Tm}
    {ends : List (Rel.Side × Path × List JRec)}
    (runs : S.runs I dec c D = some ends) (pre : S.pre I = true)
    (endsOk : ends.all (S.endOk I dec) = true)
    (lengthOk : (vals.length == S.cells.length) = true)
    (valuesOk : ends.all (fun e => (S.cells.zip vals).all fun p =>
      eqUnder dec 4 e.2.1 (byteAt e.1.mem (S.sT dec p.1) 0) p.2) = true) :
    S.check I dec c D = true ∧ S.valOk I dec vals c D = true := by
  constructor
  · change (S.pre I && (match S.runs I dec c D with
      | some outs => outs.all (S.endOk I dec)
      | none => false)) = true
    simp [runs, pre, endsOk]
  · simpa [Spec.valOk, Spec.ends, Spec.endsJ, runs, lengthOk, List.all_map, Function.comp_def]
      using valuesOk

/-- Checked symbolic cell values give the side summary. The formula proof concerns
    the interpretation of the terms in the certificate's environment. The
    checker establishes that the implementation writes those terms. -/
theorem sum_of_checked_values {S : Spec} {c : Img} {D : DomT} {out len : Tm} {lim : Nat}
    {dec visitDec : Path → Tm → Option Bool} {vals : List Tm}
    (sym : Sym M I) (decSound : DecSound dec) (visitSound : DecSound visitDec)
    (check : S.check I dec c D = true) (calls : CallsOk M I.ra (S.cfg I c D))
    (visit : S.visitOk I visitDec out len lim = true) (values : S.valOk I dec vals c D = true)
    (F : (Nat → Word) → (Word → Byte) → Word → Byte)
    (formula : ∀ w0 N u k a ρ addr v, S.Inv M I w0 N 0 u → S.Inv M I w0 N k a →
      (∀ x, ¬ (x - out.W (env0 w0)).toNat < (len.W (env0 w0)).toNat →
        ¬ S.WZ I w0 x → M.mem a x = M.mem u x) →
      (addr, v) ∈ S.cells.zip vals →
      (∀ i, i < 32 → ρ.w i = w0 i) → ρ.u = M.uf → Rep M I.ra ρ S.start a →
      (factsPath S.C.facts).Holds ρ →
      (∃ e ∈ S.endsJ I dec c D, e.2.1.Holds ρ ∧ ∀ j ∈ e.2.2, j.1.Fact j.2.1 j.2.2 ρ) →
      (∀ B ∈ S.bufs, B.Holds S.C.mem ρ) →
      (v.W ρ).setWidth 8 = F w0 (M.mem u) (addr.eval (M.reg a) (M.mem a) fun _ => 0)) :
    SideSum M I S c D out len F := by
  apply sum_of_side sym decSound visitSound check calls visit F
  intro w0 N u k a b h0 hk seg frame x hx
  obtain ⟨addr, member, rfl⟩ := List.mem_map.mp hx
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem member
  have lenEq : vals.length = S.cells.length := by
    have h := values
    simp only [Spec.valOk, Bool.and_eq_true, beq_iff_eq] at h
    exact h.1
  have hZip : (S.cells[i], vals[i]'(lenEq ▸ hi)) ∈ S.cells.zip vals := by
    rw [List.mem_iff_getElem]
    refine ⟨i, by simp [List.length_zip, lenEq, hi], ?_⟩
    rw [List.getElem_zip]
  obtain ⟨ρ, hw, hu, rep, facts, path, bufs, written⟩ :=
    Spec.val_sound decSound check values seg.2.2 hZip
  have close := formula w0 N u k a ρ _ _ h0 hk frame hZip hw hu rep facts path bufs
  rw [← close, ← written]
  apply BitVec.eq_of_toNat_eq
  simp [read8, Machine.readLE]

namespace Side

/-- Execution of one visit, including the final visit. A checked progress
    result for a visit can be used here before reasoning about any full run. -/
def Progress {σ B : Type} (S : Side σ B) : Prop :=
  ∀ k s, S.Inv k s → k < S.N →
    Core.Reach S.step S.inD
      (fun t => (k + 1 < S.N ∧ S.Inv (k + 1) t) ∨ (k + 1 = S.N ∧ S.Exit t)) s

/-- For a deterministic machine it suffices to check a finite visit to
    the next head or the exit. This is the form produced by path progress. -/
theorem Progress.of_steps {σ B : Type} {S : Side σ B}
    (det : Core.Det S.step S.inD)
    (visit : ∀ k s, S.Inv k s → k < S.N → ∃ t,
      Core.Steps S.step S.inD s t ∧
        ((k + 1 < S.N ∧ S.Inv (k + 1) t) ∨ (k + 1 = S.N ∧ S.Exit t))) :
    S.Progress := by
  intro k s inv bound
  obtain ⟨t, steps, endOk⟩ := visit k s inv bound
  clear inv bound
  induction steps with
  | refl => exact .done endOk
  | step hd hs _ ih =>
    exact .step hd ⟨_, hs⟩ (fun _ h => (det _ _ _ hd hs h) ▸ ih endOk)

/-- The number of visits remaining decreases across each checked visit. -/
theorem Progress.reach_exit {σ B : Type} {S : Side σ B} (progress : S.Progress)
    {k : Nat} {s : σ} (inv : S.Inv k s) (remaining : k < S.N) :
    Core.Reach S.step S.inD S.Exit s := by
  apply Core.Reach.wf (measure (fun k => S.N - k)).wf
    (fun k s => k < S.N ∧ S.Inv k s) _ k s ⟨remaining, inv⟩
  intro i a ⟨hi, ha⟩
  refine Core.Reach.mono ?_ (progress i a ha hi)
  rintro b (⟨hn, hb⟩ | ⟨_, hb⟩)
  · exact Or.inr ⟨i + 1, ⟨hn, hb⟩, show S.N - (i + 1) < S.N - i by omega⟩
  · exact Or.inl hb

end Side

/-- Match a finished left run using the right execution from its loop head.
    The right execution can come from a typed guarantee or from ranked visits.
    The epilogue proof transfers observable agreement
    at the cuts to the final states. -/
theorem fastEquiv_of_sums {L R : Spec} {cL cR : Img} {DL DR : DomT} {out len : Tm}
    {FL FR : (Nat → Word) → (Word → Byte) → Word → Byte}
    {w0 : Nat → Word} {NL NR : Nat} {l r r0 l' : M.S}
    {Z : Word → Prop} {Obs : M.S → M.S → Prop}
    (sumL : SideSum M I L cL DL out len FL) (sumR : SideSum M I R cR DR out len FR)
    (positiveL : 0 < NL) (positiveR : 0 < NR)
    (invL : L.Inv M I w0 NL 0 l) (invR : R.Inv M I w0 NR 0 r)
    (enterR : Core.Reach (M.step cR) (M.inD DR) (· = r) r0)
    (execR : Core.Exec (M.step cR) (M.inD DR) (fun _ => True) r)
    (frameL : ∀ x, L.WZ I w0 x → Z x) (frameR : ∀ x, R.WZ I w0 x → Z x)
    (agree : ∀ x, ¬ Z x → M.mem l x = M.mem r x)
    (compare : ∀ x, (x - out.W (env0 w0)).toNat < (len.W (env0 w0)).toNat →
      FL w0 (M.mem l) x = FR w0 (M.mem r) x)
    (epilogue : ∀ a b f g, L.Exit M I w0 a → R.Exit M I w0 b →
      (∀ x, ¬ Z x → M.mem a x = M.mem b x) →
      Core.Steps (M.step cL) (M.inD DL) l a → Core.Steps (M.step cR) (M.inD DR) r b →
      Core.Run (M.step cL) (M.inD DL) a f → Core.Run (M.step cR) (M.inD DR) b g → Obs f g)
    (runL : Core.Run (M.step cL) (M.inD DL) l l') :
    ∃ r', Core.Run (M.step cR) (M.inD DR) r0 r' ∧ Obs l' r' := by
  obtain ⟨r', runR, _⟩ := execR.run
  obtain ⟨a, ea, sa, ta, fa, va⟩ := sumL w0 NL l l' positiveL invL runL
  obtain ⟨b, eb, sb, tb, fb, vb⟩ := sumR w0 NR r r' positiveR invR runR
  have outputAgree : ∀ x, ¬ Z x → M.mem a x = M.mem b x := by
    intro x hx
    by_cases output : (x - out.W (env0 w0)).toNat < (len.W (env0 w0)).toNat
    · rw [va x output, vb x output, compare x output]
    · rw [fa x output (fun h => hx (frameL x h)), fb x output (fun h => hx (frameR x h))]
      exact agree x hx
  have prepend {s : M.S} (h : Core.Reach (M.step cR) (M.inD DR) (· = r) s) :
      Core.Run (M.step cR) (M.inD DR) s r' := by
    induction h with
    | done e => exact e.symm ▸ runR
    | step hd existsStep _ ih =>
      obtain ⟨v, step⟩ := existsStep
      exact .step hd step (ih v step)
  exact ⟨r', prepend enterR, epilogue a b l' r' ea eb outputAgree sa sb ta tb⟩

end NoCompiler.Rel.Reorder
