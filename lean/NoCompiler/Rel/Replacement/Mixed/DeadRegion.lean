import NoCompiler.Rel.Replacement.Mixed.DeadEntry
import NoCompiler.Rel.Replacement.Mixed.DeadStack

/-!
# Dead registers with any region match

`simVSE`/`refineVSE` (`Mixed/DeadEntry.lean`) get the region's step from a region equivalence of
two codes in place (`RegionEqV`, the two images binding them, the candidate's words scanned). An
out-of-place or hot-patch candidate (the region a slot and a placement, the candidate's run going
through the original's own body on a fallback) has its region's step from other facts.
`RegionMatchV` is that step: from a reached entry of the region, the states agreeing as the dead
map allows there, every run of the original inside the region is matched by a run of the
candidate, the ends agreeing on the observed registers `V`. `simVSM`/`refineVSM` are
`simVSE`/`refineVSE` with it; the rest (CFI, H-miss, the dead map's steps outside the region,
H-exit, H-sys) is the same. `RegionMatchW` and `simWM`/`refineWM` do the same for `simW`/`refineW`
(`Mixed/DeadStack.lean`): a region leaving the bytes below its entry `sp` different, dead after
it.
-/

namespace NoCompiler.Rel.ReplaceMixed
open NoCompiler NoCompiler.Shared NoCompiler.Rel NoCompiler.Rel.Replace
open NoCompiler.Rel.RV64Mixed (Image Width Operation decodeFetched)
open NoCompiler.Rel.RV64MixedLower (isa)
open NoCompiler.Rel.Replace.Safe (FaultFreeS TermS exec_iff_safe_term)
open NoCompiler.Rel.ReplaceCtxRV64 (SysEnv stepOf regionDL regionDR outsAll)
open NoCompiler.Rel.ReplaceCongrRV64 (AgZ)

/-- **The region's step**: from a reached entry of `D` (at `e`, the precondition `Pr` holding),
    the candidate's state agreeing as the dead map allows at the entry, every run of the original
    inside `D` is matched by a run of the candidate inside `D`, the ends agreeing on `V`. -/
def RegionMatchV (E : SysEnv) (imgL imgR : Image) (P : Dom) (s0 : RV64Mixed.State) (D : Dom)
    (e : Word) (Pr : (Word → Prop) → NoCompiler.State → Prop) (V : RV64MixedLower.Reg → Bool)
    (Z : Word → Prop) (K : DeadMap) : Prop :=
  ∀ l r, ReachedM E imgL P s0 l → Entry D e l.integer → Pr Z l.integer →
    AgV (vAt K l.integer.pc) Z l r →
    ∀ l', Core.Run (stepM E imgL) (fun u => inDom D u.integer) l l' →
      ∃ r', Core.Run (stepM E imgR) (fun u => inDom D u.integer) r r' ∧ AgV V Z l' r'

section
variable {E : SysEnv} {imgL imgR : Image} {P : Dom} {s0 : RV64Mixed.State}

theorem simVSM {D : Dom} {e : Word} {Pr : (Word → Prop) → NoCompiler.State → Prop}
    {V : RV64MixedLower.Reg → Bool} {Z : Word → Prop} {K : DeadMap}
    (hreg : RegionMatchV E imgL imgR P s0 D e Pr V Z K)
    (hfetch : ∀ pc, ¬ D.mem pc → imgL.fetch pc = imgR.fetch pc)
    (hsub : ∀ pc, D.mem pc → P.mem pc)
    (hcfi : CfiHyp E imgL P s0 D e) (hentry : EntryHypE E imgL P s0 D e Pr Z)
    (hmiss : MissHypM E imgL P s0 D Z) (hstep : DeadStepHypOut E imgL P s0 D Z K)
    (hexit : ExitHyp E imgL P s0 D K V) (hsys : SysHypV E imgL imgR P s0 Z K) :
    Core.RelSim (stepM E imgL) (stepM E imgR) (inP P) (inP P)
      (InvV E imgL P s0 D e Z K) (InvV E imgL P s0 D e Z K) where
  dom l r h := by unfold inP inDom; rw [(agV_parts h.2.1).2.2.1, agV_pc h.2.1]
  final _ _ h _ := h
  seg l r hi hl := by
    obtain ⟨reach, ag, hat⟩ := hi
    rw [vSt_live hl.2] at ag
    by_cases hD : D.mem l.integer.pc
    · have hpc := hat hl.2 hD
      obtain ⟨hsp, hral, hrout, hp⟩ := hentry l reach hl hpc
      have heL : Entry D e l.integer := ⟨hpc, hl.2, hrout, hral, hsp⟩
      have hsubL : ∀ u, inDom D u.integer → inP P u := fun _ h => ⟨hsub _ h.1, h.2⟩
      refine ⟨fun u => inDom D u.integer, fun u => inDom D u.integer,
        ⟨hD, hl.2⟩, hsubL, hsubL, fun l' run => ?_⟩
      obtain ⟨r', hr', ag'⟩ := hreg l r reach heL hp ag l' run
      have hend := run_last run
      refine ⟨r', hr', reach.trans (run_steps hsubL run), agV_mono ?_ ag',
        fun hl' hD' => absurd ⟨hD', hl'⟩ hend⟩
      intro x hx
      unfold vSt at hx
      split at hx
      · next hlv =>
        obtain ⟨u, _, su, hu, stu⟩ := run_lastStep run ⟨hD, hl.2⟩
        have hnD : ¬ D.mem l'.integer.pc := fun h => hend ⟨h, hlv⟩
        exact vLe_sound (hexit u l' (reach.trans (steps_mono hsubL su)) hu.2 hu.1 stu hlv hnD) x hx
      · cases hx
    · refine ⟨(· = l), fun u => u = r ∧ ¬ stepM E imgR r r, rfl, fun _ h => h ▸ hl,
        fun _ h => ?_, fun l' run => ?_⟩
      · rw [h.1]; unfold inP inDom; rw [← (agV_parts ag).2.2.1, ← agV_pc ag]; exact hl
      obtain ⟨st, _⟩ := ReplaceUntypedRV64.run_eq_single run rfl
      have reach' : ReachedM E imgL P s0 l' := reach.trans (.step hl st (.refl _))
      have hr : ∃ r', stepM E imgR r r' ∧ AgV (vSt K l') Z l' r' := by
        by_cases hs : imgL.fetch l.integer.pc = some (.ordinary, 0x00000073)
        · exact hsys l r l' reach hl hs ag st
        · rcases st with sm | ⟨f, _, _⟩
          · cases hk : K.lookup l.integer.pc with
            | none =>
              rw [vAt_none hk] at ag
              obtain ⟨r', sr, ag'⟩ := step_congrM sm (hfetch _ hD) (hmiss l reach hl hD) ag
              exact ⟨r', stepM_of_step sr, agV_mono (fun _ _ => rfl) ag'⟩
            | some ks =>
              obtain ⟨r', sr, ag'⟩ := hstep l r l' reach hl hD (by rw [hk]; rfl) hs ag sm
              have hf : imgL.fetch r.integer.pc = imgR.fetch r.integer.pc := by
                rw [← agV_pc ag]; exact hfetch _ hD
              exact ⟨r', stepM_of_step (step_transfer sr hf), agV_mono (vSt_le K l') ag'⟩
          · exact absurd f hs
      obtain ⟨r', sr, ag'⟩ := hr
      exact ⟨r', single_right (stepM_det E imgR _) sr, reach', ag', hcfi.2 l l' reach hl hD st⟩

/-- **Whole-program refinement with dead registers and a region match**: `refineVSE` with the
    region's step given by `RegionMatchV`. -/
theorem refineVSM {D : Dom} {e : Word}
    {Pr : (Word → Prop) → NoCompiler.State → Prop}
    {V : RV64MixedLower.Reg → Bool} {Z : Word → Prop} {K : DeadMap}
    (hreg : RegionMatchV E imgL imgR P s0 D e Pr V Z K)
    (hfetch : ∀ pc, ¬ D.mem pc → imgL.fetch pc = imgR.fetch pc)
    (hsub : ∀ pc, D.mem pc → P.mem pc)
    {r0 : RV64Mixed.State} (ag0 : AgM Z s0 r0)
    (hsafe : FaultFreeS (stepM E imgL) (inP P) s0) (hterm : TermS (stepM E imgL) (inP P) s0)
    (hcfi : CfiHyp E imgL P s0 D e) (hentry : EntryHypE E imgL P s0 D e Pr Z)
    (hmiss : MissHypM E imgL P s0 D Z) (hstep : DeadStepHypOut E imgL P s0 D Z K)
    (hexit : ExitHyp E imgL P s0 D K V) (hsys : SysHypV E imgL imgR P s0 Z K) :
    Core.TotalRefine (stepM E imgL) (stepM E imgR) (inP P) (inP P)
      (InvV E imgL P s0 D e Z K) s0 r0 :=
  (simVSM hreg hfetch hsub hcfi hentry hmiss hstep hexit hsys).totalRefine
    (stepM_det E imgR _) ⟨.refl _, agV_mono (fun _ _ => rfl) ag0, hcfi.1⟩
    (exec_iff_safe_term.mpr ⟨hsafe, hterm⟩)

end


/-! ## Dead stack with any region match -/

/-- **The region's step with a stack zone**: as `RegionMatchV`, entered with every register
    agreeing (no dead register at the region's pcs), the ends agreeing on `V` and on memory but
    `Z` and the `N` bytes below the entry `sp` (`regionSegEqZ`'s form). -/
def RegionMatchW (E : SysEnv) (imgL imgR : Image) (P : Dom) (s0 : RV64Mixed.State) (D : Dom)
    (e : Word) (Pr : (Word → Prop) → NoCompiler.State → Prop) (V : RV64MixedLower.Reg → Bool)
    (N : Nat) (Z : Word → Prop) : Prop :=
  ∀ l r, ReachedM E imgL P s0 l → Entry D e l.integer → Pr Z l.integer → AgM Z l r →
    ∀ l', Core.Run (stepM E imgL) (fun u => inDom D u.integer) l l' →
      ∃ r', Core.Run (stepM E imgR) (fun u => inDom D u.integer) r r' ∧
        AgV V (fun x => Z x ∨ (Spec.stackRegion l.integer N).mem x) l' r'

section
variable {E : SysEnv} {imgL imgR : Image} {P : Dom} {s0 : RV64Mixed.State}

theorem simWM {D : Dom} {e : Word} {Pr : (Word → Prop) → NoCompiler.State → Prop}
    {V : RV64MixedLower.Reg → Bool} {N : Nat} {Z : Word → Prop} {K : DeadMap} {S : StackMap}
    (hreg : RegionMatchW E imgL imgR P s0 D e Pr V N Z)
    (hfetch : ∀ pc, ¬ D.mem pc → imgL.fetch pc = imgR.fetch pc)
    (hsub : ∀ pc, D.mem pc → P.mem pc)
    (hKD : ∀ pc, D.mem pc → K.lookup pc = none) (hSD : ∀ pc, D.mem pc → S.lookup pc = none)
    (hcfi : CfiHyp E imgL P s0 D e) (hentry : EntryHypE E imgL P s0 D e Pr Z)
    (hmiss : MissHypM E imgL P s0 D Z) (hstep : DeadWStepHyp E imgL P s0 Z K S)
    (hexit : ExitHyp E imgL P s0 D K V) (hexs : ExitStackHyp E imgL P s0 D e N S)
    (hsys : SysHypW E imgL imgR P s0 Z K S) :
    Core.RelSim (stepM E imgL) (stepM E imgR) (inP P) (inP P)
      (InvW E imgL P s0 D e Z K S) (InvW E imgL P s0 D e Z K S) where
  dom l r h := by unfold inP inDom; rw [(agV_parts h.2.1).2.2.1, agV_pc h.2.1]
  final _ _ h _ := h
  seg l r hi hl := by
    obtain ⟨reach, ag, hat⟩ := hi
    rw [vSt_live hl.2] at ag
    by_cases hD : D.mem l.integer.pc
    · have hpc := hat hl.2 hD
      rw [vAt_none (hKD _ hD)] at ag
      have ag0 : AgM Z l r := agV_zW_none (hSD _ hD) ag
      obtain ⟨hsp, hral, hrout, hp⟩ := hentry l reach hl hpc
      have heL : Entry D e l.integer := ⟨hpc, hl.2, hrout, hral, hsp⟩
      have hsubL : ∀ u, inDom D u.integer → inP P u := fun _ h => ⟨hsub _ h.1, h.2⟩
      refine ⟨fun u => inDom D u.integer, fun u => inDom D u.integer,
        ⟨hD, hl.2⟩, hsubL, hsubL, fun l' run => ?_⟩
      obtain ⟨r', hr', ag'⟩ := hreg l r reach heL hp ag0 l' run
      have hend := run_last run
      have hwin := hexs l l' reach hl hpc run
      have ag'' : AgV V (zW Z S l') l' r' :=
        agV_monoZ (fun x hx => hx.elim Or.inl (fun hz => Or.inr (hwin x hz))) ag'
      refine ⟨r', hr', reach.trans (run_steps hsubL run), agV_mono ?_ ag'',
        fun hl' hD' => absurd ⟨hD', hl'⟩ hend⟩
      intro x hx
      unfold vSt at hx
      split at hx
      · next hlv =>
        obtain ⟨u, _, su, hu, stu⟩ := run_lastStep run ⟨hD, hl.2⟩
        have hnD : ¬ D.mem l'.integer.pc := fun h => hend ⟨h, hlv⟩
        exact vLe_sound (hexit u l' (reach.trans (steps_mono hsubL su)) hu.2 hu.1 stu hlv hnD) x hx
      · cases hx
    · refine ⟨(· = l), fun u => u = r ∧ ¬ stepM E imgR r r, rfl, fun _ h => h ▸ hl,
        fun _ h => ?_, fun l' run => ?_⟩
      · rw [h.1]; unfold inP inDom; rw [← (agV_parts ag).2.2.1, ← agV_pc ag]; exact hl
      obtain ⟨st, _⟩ := ReplaceUntypedRV64.run_eq_single run rfl
      have reach' : ReachedM E imgL P s0 l' := reach.trans (.step hl st (.refl _))
      have hr : ∃ r', stepM E imgR r r' ∧ AgV (vSt K l') (zW Z S l') l' r' := by
        by_cases hs : imgL.fetch l.integer.pc = some (.ordinary, 0x00000073)
        · exact hsys l r l' reach hl hs ag st
        · rcases st with sm | ⟨f, _, _⟩
          · have hf : imgL.fetch r.integer.pc = imgR.fetch r.integer.pc := by
              rw [← agV_pc ag]; exact hfetch _ hD
            by_cases hm : ((K.lookup l.integer.pc).isSome || (S.lookup l.integer.pc).isSome) = true
            · obtain ⟨r', sr, ag'⟩ := hstep l r l' reach hl hm hs ag sm
              have sr' : RV64Mixed.Step imgR Perm.top r r' := by
                cases sr with
                | exec f d lv al run => exact .exec (hf ▸ f) d lv al run
              exact ⟨r', stepM_of_step sr', agV_mono (vSt_le K l') ag'⟩
            · have hk : K.lookup l.integer.pc = none := by
                cases h1 : K.lookup l.integer.pc
                · rfl
                · simp [h1] at hm
              have hsn : S.lookup l.integer.pc = none := by
                cases h1 : S.lookup l.integer.pc
                · rfl
                · simp [h1] at hm
              rw [vAt_none hk] at ag
              obtain ⟨r', sr, ag'⟩ :=
                step_congrM sm (hfetch _ hD) (hmiss l reach hl hD) (agV_zW_none hsn ag)
              exact ⟨r', stepM_of_step sr, agV_zW_of (agV_mono (fun _ _ => rfl) ag')⟩
          · exact absurd f hs
      obtain ⟨r', sr, ag'⟩ := hr
      exact ⟨r', single_right (stepM_det E imgR _) sr, reach', ag', hcfi.2 l l' reach hl hD st⟩

/-- **Whole-program refinement in place from a region equivalence with a stack zone**, the
    registers it does not observe and the zone dead after it. The results are equal but for
    memory in `Z` and the window, and the registers that may still differ. -/
theorem refineWM {D : Dom} {e : Word} {Pr : (Word → Prop) → NoCompiler.State → Prop}
    {V : RV64MixedLower.Reg → Bool} {N : Nat} {Z : Word → Prop} {K : DeadMap} {S : StackMap}
    (hreg : RegionMatchW E imgL imgR P s0 D e Pr V N Z)
    (hfetch : ∀ pc, ¬ D.mem pc → imgL.fetch pc = imgR.fetch pc)
    (hsub : ∀ pc, D.mem pc → P.mem pc)
    (hKD : ∀ pc, D.mem pc → K.lookup pc = none) (hSD : ∀ pc, D.mem pc → S.lookup pc = none)
    {r0 : RV64Mixed.State} (ag0 : AgM Z s0 r0)
    (hsafe : FaultFreeS (stepM E imgL) (inP P) s0) (hterm : TermS (stepM E imgL) (inP P) s0)
    (hcfi : CfiHyp E imgL P s0 D e) (hentry : EntryHypE E imgL P s0 D e Pr Z)
    (hmiss : MissHypM E imgL P s0 D Z) (hstep : DeadWStepHyp E imgL P s0 Z K S)
    (hexit : ExitHyp E imgL P s0 D K V) (hexs : ExitStackHyp E imgL P s0 D e N S)
    (hsys : SysHypW E imgL imgR P s0 Z K S) :
    Core.TotalRefine (stepM E imgL) (stepM E imgR) (inP P) (inP P)
      (InvW E imgL P s0 D e Z K S) s0 r0 :=
  (simWM hreg hfetch hsub hKD hSD hcfi hentry hmiss hstep hexit hexs hsys).totalRefine
    (stepM_det E imgR _) ⟨.refl _, agV_zW_of (agV_mono (fun _ _ => rfl) ag0), hcfi.1⟩
    (exec_iff_safe_term.mpr ⟨hsafe, hterm⟩)

end


/-! ## Several regions, each with a run domain

A region `g` is entered only at `g.e` in its *entry domain* `g.D`; its run stays in its *run
domain* `g.Dr ⊇ g.D`, which may contain other regions' entry domains: a function whose
equivalence covers the calls it makes to another replaced function (the conv patch's run, its
requant calls included). The run ends where it leaves `g.Dr`; every other region's entry domain
lies inside `g.Dr` or outside it (`NestedOk`), so the end is at every region's entry. -/

/-- A region with dead registers: entry domain `D`, run domain `Dr`, entry `e`, entry condition
    `Pr`, observed registers `V` at its end, and its step (`matchV`, `RegionMatchV`'s form over
    `Dr`). -/
structure SegV (E : SysEnv) (imgL imgR : Image) (P : Dom) (s0 : RV64Mixed.State)
    (Z : Word → Prop) (K : DeadMap) where
  D : Dom
  Dr : Dom
  e : Word
  Pr : (Word → Prop) → NoCompiler.State → Prop
  V : RV64MixedLower.Reg → Bool
  sub : ∀ pc, D.mem pc → Dr.mem pc
  matchV : ∀ l r, ReachedM E imgL P s0 l → Entry D e l.integer → Pr Z l.integer →
    AgV (vAt K l.integer.pc) Z l r →
    ∀ l', Core.Run (stepM E imgL) (fun u => inDom Dr u.integer) l l' →
      ∃ r', Core.Run (stepM E imgR) (fun u => inDom Dr u.integer) r r' ∧ AgV V Z l' r'

/-- The union of the regions' entry domains. -/
def unionDV {E : SysEnv} {imgL imgR : Image} {P : Dom} {s0 : RV64Mixed.State} {Z : Word → Prop}
    {K : DeadMap} (gs : List (SegV E imgL imgR P s0 Z K)) : Dom :=
  gs.flatMap (·.D)

theorem mem_unionDV {E : SysEnv} {imgL imgR : Image} {P : Dom} {s0 : RV64Mixed.State}
    {Z : Word → Prop} {K : DeadMap} {gs : List (SegV E imgL imgR P s0 Z K)} {pc : Word} :
    (unionDV gs).mem pc ↔ ∃ g ∈ gs, g.D.mem pc := by
  simp [unionDV, Dom.mem, List.any_flatMap]

/-- The regions' entry domains are pairwise disjoint (or the same region), and each region's run
    domain contains another's entry domain or misses it. -/
def NestedOk {E : SysEnv} {imgL imgR : Image} {P : Dom} {s0 : RV64Mixed.State} {Z : Word → Prop}
    {K : DeadMap} (gs : List (SegV E imgL imgR P s0 Z K)) : Prop :=
  (∀ g ∈ gs, ∀ h ∈ gs, h.D = g.D ∨ ∀ pc, g.D.mem pc → ¬ h.D.mem pc) ∧
  (∀ g ∈ gs, ∀ h ∈ gs, (∀ pc, h.D.mem pc → g.Dr.mem pc) ∨ ∀ pc, g.Dr.mem pc → ¬ h.D.mem pc)

/-- The relation at segment boundaries with several regions. -/
abbrev InvMV (E : SysEnv) (imgL : Image) (P : Dom) (s0 : RV64Mixed.State) {imgR : Image}
    (Z : Word → Prop) (K : DeadMap) (gs : List (SegV E imgL imgR P s0 Z K))
    (l r : RV64Mixed.State) : Prop :=
  ReachedM E imgL P s0 l ∧ AgV (vSt K l) Z l r ∧ ∀ g ∈ gs, AtEntry g.D g.e l

section
variable {E : SysEnv} {imgL imgR : Image} {P : Dom} {s0 : RV64Mixed.State}

/-- **The end of a run in `Dr` is at a region's entry** when `Dr` contains or misses the
    region's entry domain. -/
theorem atEntry_endR {Dr D : Dom} {e : Word}
    (hgh : (∀ pc, D.mem pc → Dr.mem pc) ∨ ∀ pc, Dr.mem pc → ¬ D.mem pc)
    (hcfi : CfiHyp E imgL P s0 D e) (hsub : ∀ pc, Dr.mem pc → P.mem pc) {u v : RV64Mixed.State}
    (run : Core.Run (stepM E imgL) (fun w => inDom Dr w.integer) u v)
    (reach : ReachedM E imgL P s0 u) (h0 : inDom Dr u.integer ∨ AtEntry D e u) :
    AtEntry D e v := by
  rcases hgh with hin | hout
  · have hend := run_last run
    intro hl hD
    exact absurd ⟨hin _ hD, hl⟩ hend
  · induction run with
    | done hn =>
      rcases h0 with h0 | h0
      · exact absurd h0 hn
      · exact h0
    | @step u u1 _ hi st _ ih =>
      have hu : inP P u := ⟨hsub _ hi.1, hi.2⟩
      refine ih (reach.trans (.step hu st (.refl _))) ?_
      by_cases h1 : inDom Dr u1.integer
      · exact .inl h1
      · exact .inr (hcfi.2 u u1 reach hu (hout _ hi.1) st)

/-- **Relational simulation with several dead-register regions.** -/
theorem simMV {Z : Word → Prop} {K : DeadMap} {gs : List (SegV E imgL imgR P s0 Z K)}
    (hok : NestedOk gs)
    (hfetch : ∀ pc, ¬ (unionDV gs).mem pc → imgL.fetch pc = imgR.fetch pc)
    (hsub : ∀ g ∈ gs, ∀ pc, g.Dr.mem pc → P.mem pc)
    (hcfi : ∀ g ∈ gs, CfiHyp E imgL P s0 g.D g.e)
    (hentry : ∀ g ∈ gs, EntryHypE E imgL P s0 g.D g.e g.Pr Z)
    (hmiss : MissHypM E imgL P s0 (unionDV gs) Z)
    (hstep : DeadStepHypOut E imgL P s0 (unionDV gs) Z K)
    (hexit : ∀ g ∈ gs, ExitHyp E imgL P s0 g.Dr K g.V) (hsys : SysHypV E imgL imgR P s0 Z K) :
    Core.RelSim (stepM E imgL) (stepM E imgR) (inP P) (inP P)
      (InvMV E imgL P s0 Z K gs) (InvMV E imgL P s0 Z K gs) where
  dom l r h := by unfold inP inDom; rw [(agV_parts h.2.1).2.2.1, agV_pc h.2.1]
  final _ _ h _ := h
  seg l r hi hl := by
    obtain ⟨reach, ag, hat⟩ := hi
    rw [vSt_live hl.2] at ag
    by_cases hU : (unionDV gs).mem l.integer.pc
    · obtain ⟨g, hg, hD⟩ := mem_unionDV.mp hU
      have hpc := hat g hg hl.2 hD
      obtain ⟨hsp, hral, hrout, hp⟩ := hentry g hg l reach hl hpc
      have heL : Entry g.D g.e l.integer := ⟨hpc, hl.2, hrout, hral, hsp⟩
      have hsubL : ∀ u, inDom g.Dr u.integer → inP P u := fun _ h => ⟨hsub g hg _ h.1, h.2⟩
      have hDr : inDom g.Dr l.integer := ⟨g.sub _ hD, hl.2⟩
      refine ⟨fun u => inDom g.Dr u.integer, fun u => inDom g.Dr u.integer,
        hDr, hsubL, hsubL, fun l' run => ?_⟩
      obtain ⟨r', hr', ag'⟩ := g.matchV l r reach heL hp ag l' run
      have hend := run_last run
      refine ⟨r', hr', reach.trans (run_steps hsubL run), agV_mono ?_ ag',
        fun h hh => atEntry_endR (hok.2 g hg h hh) (hcfi h hh) (hsub g hg) run reach (.inl hDr)⟩
      intro x hx
      unfold vSt at hx
      split at hx
      · next hlv =>
        obtain ⟨u, _, su, hu, stu⟩ := run_lastStep run hDr
        have hnD : ¬ g.Dr.mem l'.integer.pc := fun h => hend ⟨h, hlv⟩
        exact vLe_sound
          (hexit g hg u l' (reach.trans (steps_mono hsubL su)) hu.2 hu.1 stu hlv hnD) x hx
      · cases hx
    · refine ⟨(· = l), fun u => u = r ∧ ¬ stepM E imgR r r, rfl, fun _ h => h ▸ hl,
        fun _ h => ?_, fun l' run => ?_⟩
      · rw [h.1]; unfold inP inDom; rw [← (agV_parts ag).2.2.1, ← agV_pc ag]; exact hl
      obtain ⟨st, _⟩ := ReplaceUntypedRV64.run_eq_single run rfl
      have reach' : ReachedM E imgL P s0 l' := reach.trans (.step hl st (.refl _))
      have hr : ∃ r', stepM E imgR r r' ∧ AgV (vSt K l') Z l' r' := by
        by_cases hs : imgL.fetch l.integer.pc = some (.ordinary, 0x00000073)
        · exact hsys l r l' reach hl hs ag st
        · rcases st with sm | ⟨f, _, _⟩
          · cases hk : K.lookup l.integer.pc with
            | none =>
              rw [vAt_none hk] at ag
              obtain ⟨r', sr, ag'⟩ := step_congrM sm (hfetch _ hU) (hmiss l reach hl hU) ag
              exact ⟨r', stepM_of_step sr, agV_mono (fun _ _ => rfl) ag'⟩
            | some ks =>
              obtain ⟨r', sr, ag'⟩ := hstep l r l' reach hl hU (by rw [hk]; rfl) hs ag sm
              have hf : imgL.fetch r.integer.pc = imgR.fetch r.integer.pc := by
                rw [← agV_pc ag]; exact hfetch _ hU
              exact ⟨r', stepM_of_step (step_transfer sr hf), agV_mono (vSt_le K l') ag'⟩
          · exact absurd f hs
      obtain ⟨r', sr, ag'⟩ := hr
      have hD : ∀ h ∈ gs, ¬ h.D.mem l.integer.pc := fun h hh hm =>
        hU (mem_unionDV.mpr ⟨h, hh, hm⟩)
      exact ⟨r', single_right (stepM_det E imgR _) sr, reach', ag',
        fun h hh => (hcfi h hh).2 l l' reach hl (hD h hh) st⟩

/-- **Whole-program refinement with several dead-register regions.** -/
theorem refineMV {Z : Word → Prop} {K : DeadMap} {gs : List (SegV E imgL imgR P s0 Z K)}
    (hok : NestedOk gs)
    (hfetch : ∀ pc, ¬ (unionDV gs).mem pc → imgL.fetch pc = imgR.fetch pc)
    (hsub : ∀ g ∈ gs, ∀ pc, g.Dr.mem pc → P.mem pc)
    {r0 : RV64Mixed.State} (ag0 : AgM Z s0 r0)
    (hsafe : FaultFreeS (stepM E imgL) (inP P) s0) (hterm : TermS (stepM E imgL) (inP P) s0)
    (hcfi : ∀ g ∈ gs, CfiHyp E imgL P s0 g.D g.e)
    (hentry : ∀ g ∈ gs, EntryHypE E imgL P s0 g.D g.e g.Pr Z)
    (hmiss : MissHypM E imgL P s0 (unionDV gs) Z)
    (hstep : DeadStepHypOut E imgL P s0 (unionDV gs) Z K)
    (hexit : ∀ g ∈ gs, ExitHyp E imgL P s0 g.Dr K g.V) (hsys : SysHypV E imgL imgR P s0 Z K) :
    Core.TotalRefine (stepM E imgL) (stepM E imgR) (inP P) (inP P)
      (InvMV E imgL P s0 Z K gs) s0 r0 :=
  (simMV hok hfetch hsub hcfi hentry hmiss hstep hexit hsys).totalRefine
    (stepM_det E imgR _) ⟨.refl _, agV_mono (fun _ _ => rfl) ag0, fun g hg => (hcfi g hg).1⟩
    (exec_iff_safe_term.mpr ⟨hsafe, hterm⟩)

end

end NoCompiler.Rel.ReplaceMixed
