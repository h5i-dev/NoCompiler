import NoCompiler.Deployment.RV64.Liveness.DeadEntry
import NoCompiler.Deployment.RV64.Liveness.DeadStack
open NoCompiler.ISA.RV64
open NoCompiler.ISA.RV64.Rel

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

namespace NoCompiler.Deployment.RV64
open NoCompiler.Rel
open NoCompiler NoCompiler.Machine NoCompiler.Rel NoCompiler.Rel.Replacement
open NoCompiler.ISA.RV64.Mixed (Image Width Operation decodeFetched)
open NoCompiler.ISA.RV64.Lowering.Mixed (isa)
open NoCompiler.Rel.Replacement.Safe (FaultFreeS TermS exec_iff_safe_term)
open NoCompiler.ISA.RV64.Rel.Replacement.Context (SysEnv stepOf regionDL regionDR outsAll)
open NoCompiler.ISA.RV64.Rel.Replacement.Congr (AgZ)

/-- **The region's step**: from a reached entry of `D` (at `e`, the precondition `Pr` holding),
    the candidate's state agreeing as the dead map allows at the entry, every run of the original
    inside `D` is matched by a run of the candidate inside `D`, the ends agreeing on `V`. -/
def RegionMatchV (E : SysEnv) (imgL imgR : Image) (P : Dom) (s0 : NoCompiler.ISA.RV64.Mixed.State) (D : Dom)
    (e : Word) (Pr : (Word → Prop) → NoCompiler.ISA.RV64.State → Prop) (V : NoCompiler.ISA.RV64.Lowering.Mixed.Reg → Bool)
    (Z : Word → Prop) (K : DeadMap) : Prop :=
  ∀ l r, ReachedM E imgL P s0 l → Entry D e l.integer → Pr Z l.integer →
    AgV (vAt K l.integer.pc) Z l r →
    ∀ l', Core.Run (stepM E imgL) (fun u => inDom D u.integer) l l' →
      ∃ r', Core.Run (stepM E imgR) (fun u => inDom D u.integer) r r' ∧ AgV V Z l' r'

section
variable {E : SysEnv} {imgL imgR : Image} {P : Dom} {s0 : NoCompiler.ISA.RV64.Mixed.State}

theorem simVSM {D : Dom} {e : Word} {Pr : (Word → Prop) → NoCompiler.ISA.RV64.State → Prop}
    {V : NoCompiler.ISA.RV64.Lowering.Mixed.Reg → Bool} {Z : Word → Prop} {K : DeadMap}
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
      obtain ⟨st, _⟩ := NoCompiler.ISA.RV64.Rel.Replacement.Untyped.run_eq_single run rfl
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
    {Pr : (Word → Prop) → NoCompiler.ISA.RV64.State → Prop}
    {V : NoCompiler.ISA.RV64.Lowering.Mixed.Reg → Bool} {Z : Word → Prop} {K : DeadMap}
    (hreg : RegionMatchV E imgL imgR P s0 D e Pr V Z K)
    (hfetch : ∀ pc, ¬ D.mem pc → imgL.fetch pc = imgR.fetch pc)
    (hsub : ∀ pc, D.mem pc → P.mem pc)
    {r0 : NoCompiler.ISA.RV64.Mixed.State} (ag0 : AgM Z s0 r0)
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
def RegionMatchW (E : SysEnv) (imgL imgR : Image) (P : Dom) (s0 : NoCompiler.ISA.RV64.Mixed.State) (D : Dom)
    (e : Word) (Pr : (Word → Prop) → NoCompiler.ISA.RV64.State → Prop) (V : NoCompiler.ISA.RV64.Lowering.Mixed.Reg → Bool)
    (N : Nat) (Z : Word → Prop) : Prop :=
  ∀ l r, ReachedM E imgL P s0 l → Entry D e l.integer → Pr Z l.integer → AgM Z l r →
    ∀ l', Core.Run (stepM E imgL) (fun u => inDom D u.integer) l l' →
      ∃ r', Core.Run (stepM E imgR) (fun u => inDom D u.integer) r r' ∧
        AgV V (fun x => Z x ∨ (NoCompiler.ISA.RV64.Spec.stackRegion l.integer N).mem x) l' r'

section
variable {E : SysEnv} {imgL imgR : Image} {P : Dom} {s0 : NoCompiler.ISA.RV64.Mixed.State}

theorem simWM {D : Dom} {e : Word} {Pr : (Word → Prop) → NoCompiler.ISA.RV64.State → Prop}
    {V : NoCompiler.ISA.RV64.Lowering.Mixed.Reg → Bool} {N : Nat} {Z : Word → Prop} {K : DeadMap} {S : StackMap}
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
      obtain ⟨st, _⟩ := NoCompiler.ISA.RV64.Rel.Replacement.Untyped.run_eq_single run rfl
      have reach' : ReachedM E imgL P s0 l' := reach.trans (.step hl st (.refl _))
      have hr : ∃ r', stepM E imgR r r' ∧ AgV (vSt K l') (zW Z S l') l' r' := by
        by_cases hs : imgL.fetch l.integer.pc = some (.ordinary, 0x00000073)
        · exact hsys l r l' reach hl hs ag st
        · rcases st with sm | ⟨f, _, _⟩
          · have hf : imgL.fetch r.integer.pc = imgR.fetch r.integer.pc := by
              rw [← agV_pc ag]; exact hfetch _ hD
            by_cases hm : ((K.lookup l.integer.pc).isSome || (S.lookup l.integer.pc).isSome) = true
            · obtain ⟨r', sr, ag'⟩ := hstep l r l' reach hl hm hs ag sm
              have sr' : NoCompiler.ISA.RV64.Mixed.Step imgR Perm.top r r' := by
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
theorem refineWM {D : Dom} {e : Word} {Pr : (Word → Prop) → NoCompiler.ISA.RV64.State → Prop}
    {V : NoCompiler.ISA.RV64.Lowering.Mixed.Reg → Bool} {N : Nat} {Z : Word → Prop} {K : DeadMap} {S : StackMap}
    (hreg : RegionMatchW E imgL imgR P s0 D e Pr V N Z)
    (hfetch : ∀ pc, ¬ D.mem pc → imgL.fetch pc = imgR.fetch pc)
    (hsub : ∀ pc, D.mem pc → P.mem pc)
    (hKD : ∀ pc, D.mem pc → K.lookup pc = none) (hSD : ∀ pc, D.mem pc → S.lookup pc = none)
    {r0 : NoCompiler.ISA.RV64.Mixed.State} (ag0 : AgM Z s0 r0)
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
lies inside `g.Dr` or outside it (`NestedOk`), so the end is at every region's entry.

The relation at the boundaries is `DeadStack`'s (`InvW`): dead registers (`K`) and a dead stack
window (`S`). A region's step (`SegW.matchW`) goes from the relation at its entry to the
relation at its end; how a region gets it (its certificate's observed registers and H-exit, a
stack zone and H-exit-stack, a hot patch's fallback) is the region's own business. -/

/-- A region with dead registers and a dead stack: entry domain `D`, run domain `Dr`, entry `e`,
    entry condition `Pr`, and its step. -/
structure SegW (E : SysEnv) (imgL imgR : Image) (P : Dom) (s0 : NoCompiler.ISA.RV64.Mixed.State)
    (Z : Word → Prop) (K : DeadMap) (S : StackMap) where
  D : Dom
  Dr : Dom
  e : Word
  Pr : (Word → Prop) → NoCompiler.ISA.RV64.State → Prop
  sub : ∀ pc, D.mem pc → Dr.mem pc
  matchW : ∀ l r, ReachedM E imgL P s0 l → Entry D e l.integer → Pr Z l.integer →
    AgV (vAt K l.integer.pc) (zW Z S l) l r →
    ∀ l', Core.Run (stepM E imgL) (fun u => inDom Dr u.integer) l l' →
      ∃ r', Core.Run (stepM E imgR) (fun u => inDom Dr u.integer) r r' ∧
        AgV (vSt K l') (zW Z S l') l' r'

section
variable {E : SysEnv} {imgL imgR : Image} {P : Dom} {s0 : NoCompiler.ISA.RV64.Mixed.State} {Z : Word → Prop}
  {K : DeadMap} {S : StackMap}

/-- The union of the regions' entry domains. -/
def unionDW (gs : List (SegW E imgL imgR P s0 Z K S)) : Dom :=
  gs.flatMap (·.D)

theorem mem_unionDW {gs : List (SegW E imgL imgR P s0 Z K S)} {pc : Word} :
    (unionDW gs).mem pc ↔ ∃ g ∈ gs, g.D.mem pc := by
  simp [unionDW, Dom.mem, List.any_flatMap]

/-- The regions' entry domains are pairwise disjoint (or the same region), and each region's run
    domain contains another's entry domain or misses it. -/
def NestedOk (gs : List (SegW E imgL imgR P s0 Z K S)) : Prop :=
  (∀ g ∈ gs, ∀ h ∈ gs, h.D = g.D ∨ ∀ pc, g.D.mem pc → ¬ h.D.mem pc) ∧
  (∀ g ∈ gs, ∀ h ∈ gs, (∀ pc, h.D.mem pc → g.Dr.mem pc) ∨ ∀ pc, g.Dr.mem pc → ¬ h.D.mem pc)

variable (E imgL P s0 Z K S) in
/-- The relation at segment boundaries with several regions. -/
abbrev InvMW (gs : List (SegW E imgL imgR P s0 Z K S)) (l r : NoCompiler.ISA.RV64.Mixed.State) : Prop :=
  ReachedM E imgL P s0 l ∧ AgV (vSt K l) (zW Z S l) l r ∧ ∀ g ∈ gs, AtEntry g.D g.e l

/-- **An in-place region with dead registers at its entry** (`simVSE`'s region): the
    region equivalence of the two codes, the images binding them, the candidate's words scanned
    from the entry (`regionInOk`), no stack window at the entry, and H-exit. Its run domain is its
    entry domain. -/
def SegW.ofVSE {cL cR : Code} {D : Dom} {e : Word} {Pr : (Word → Prop) → NoCompiler.ISA.RV64.State → Prop}
    {V : NoCompiler.ISA.RV64.Lowering.Mixed.Reg → Bool} (h : RegionEqV cL cR D e Pr V)
    (hbL : bindB imgL cL = true) (hbR : bindB imgR cR = true)
    (hin : regionInOk imgR.fetch D K V = true) (he : D.mem e) (hSe : S.lookup e = none)
    (hsub : ∀ pc, D.mem pc → P.mem pc) (hexit : ExitHyp E imgL P s0 D K V) :
    SegW E imgL imgR P s0 Z K S where
  D := D
  Dr := D
  e := e
  Pr := Pr
  sub := fun _ h => h
  matchW l r reach heL hp ag l' run := by
    have hpc : l.integer.pc = e := heL.pc
    have hD : D.mem l.integer.pc := hpc ▸ he
    have hl2 : l.integer.exit = none := heL.live
    have ag1 : AgV (vAt K l.integer.pc) Z l r := agV_zW_none (by rw [hpc]; exact hSe) ag
    have hsubL : ∀ u, inDom D u.integer → inP P u := fun _ h => ⟨hsub _ h.1, h.2⟩
    obtain ⟨r0', hr0', ag0'⟩ := regionSegEq (E := E) h hbL hbR heL hp (agM_withRegs ag1) l' run
    have hpc0 : (withRegs r l).integer.pc = l.integer.pc := (agV_pc ag1).symm
    have hin0 : inDom D (withRegs r l).integer := (inDom_of_agV (agM_withRegs ag1)).mp ⟨hD, hl2⟩
    have ag0 : AgV (vAt K (withRegs r l).integer.pc) (fun _ => False) (withRegs r l) r := by
      rw [hpc0]; exact agV_withRegs ag1
    obtain ⟨r', hr', ag''⟩ := run_congrIn hin hr0' hin0 ag0
    have ag' := agV_trans_none ag0' ag''
    have hend := run_last run
    refine ⟨r', hr', agV_zW_of (agV_mono ?_ ag')⟩
    intro x hx
    unfold vSt at hx
    split at hx
    · next hlv =>
      obtain ⟨u, _, su, hu, stu⟩ := run_lastStep run ⟨hD, hl2⟩
      have hnD : ¬ D.mem l'.integer.pc := fun h => hend ⟨h, hlv⟩
      exact vLe_sound (hexit u l' (reach.trans (steps_mono hsubL su)) hu.2 hu.1 stu hlv hnD) x hx
    · cases hx

/-- **The end of a run in `Dr` is at a region's entry** when `Dr` contains or misses the
    region's entry domain. -/
theorem atEntry_endR {Dr D : Dom} {e : Word}
    (hgh : (∀ pc, D.mem pc → Dr.mem pc) ∨ ∀ pc, Dr.mem pc → ¬ D.mem pc)
    (hcfi : CfiHyp E imgL P s0 D e) (hsub : ∀ pc, Dr.mem pc → P.mem pc) {u v : NoCompiler.ISA.RV64.Mixed.State}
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

/-- **Relational simulation with several regions**, dead registers and a dead stack. The two
    images fetch the same at the original's reached states outside the regions (`hfetch`; a
    static fact, all pcs outside the regions, gives it: `refineMW`). -/
theorem simMW {gs : List (SegW E imgL imgR P s0 Z K S)} (hok : NestedOk gs)
    (hfetch : ∀ l, ReachedM E imgL P s0 l → inP P l → ¬ (unionDW gs).mem l.integer.pc →
      imgL.fetch l.integer.pc = imgR.fetch l.integer.pc)
    (hsub : ∀ g ∈ gs, ∀ pc, g.Dr.mem pc → P.mem pc)
    (hcfi : ∀ g ∈ gs, CfiHyp E imgL P s0 g.D g.e)
    (hentry : ∀ g ∈ gs, EntryHypE E imgL P s0 g.D g.e g.Pr Z)
    (hmiss : MissHypM E imgL P s0 (unionDW gs) Z) (hstep : DeadWStepHypO E imgL P s0 (unionDW gs) Z K S)
    (hsys : SysHypWO E imgL imgR P s0 (unionDW gs) Z K S) :
    Core.RelSim (stepM E imgL) (stepM E imgR) (inP P) (inP P)
      (InvMW E imgL P s0 Z K S gs) (InvMW E imgL P s0 Z K S gs) where
  dom l r h := by unfold inP inDom; rw [(agV_parts h.2.1).2.2.1, agV_pc h.2.1]
  final _ _ h _ := h
  seg l r hi hl := by
    obtain ⟨reach, ag, hat⟩ := hi
    rw [vSt_live hl.2] at ag
    by_cases hU : (unionDW gs).mem l.integer.pc
    · obtain ⟨g, hg, hD⟩ := mem_unionDW.mp hU
      have hpc := hat g hg hl.2 hD
      obtain ⟨hsp, hral, hrout, hp⟩ := hentry g hg l reach hl hpc
      have heL : Entry g.D g.e l.integer := ⟨hpc, hl.2, hrout, hral, hsp⟩
      have hsubL : ∀ u, inDom g.Dr u.integer → inP P u := fun _ h => ⟨hsub g hg _ h.1, h.2⟩
      have hDr : inDom g.Dr l.integer := ⟨g.sub _ hD, hl.2⟩
      refine ⟨fun u => inDom g.Dr u.integer, fun u => inDom g.Dr u.integer,
        hDr, hsubL, hsubL, fun l' run => ?_⟩
      obtain ⟨r', hr', ag'⟩ := g.matchW l r reach heL hp ag l' run
      exact ⟨r', hr', reach.trans (run_steps hsubL run), ag',
        fun h hh => atEntry_endR (hok.2 g hg h hh) (hcfi h hh) (hsub g hg) run reach (.inl hDr)⟩
    · have hD : ∀ h ∈ gs, ¬ h.D.mem l.integer.pc := fun h hh hm =>
        hU (mem_unionDW.mpr ⟨h, hh, hm⟩)
      refine ⟨(· = l), fun u => u = r ∧ ¬ stepM E imgR r r, rfl, fun _ h => h ▸ hl,
        fun _ h => ?_, fun l' run => ?_⟩
      · rw [h.1]; unfold inP inDom; rw [← (agV_parts ag).2.2.1, ← agV_pc ag]; exact hl
      obtain ⟨st, _⟩ := NoCompiler.ISA.RV64.Rel.Replacement.Untyped.run_eq_single run rfl
      have reach' : ReachedM E imgL P s0 l' := reach.trans (.step hl st (.refl _))
      have hr : ∃ r', stepM E imgR r r' ∧ AgV (vSt K l') (zW Z S l') l' r' := by
        by_cases hs : imgL.fetch l.integer.pc = some (.ordinary, 0x00000073)
        · exact hsys l r l' reach hl hU hs ag st
        · rcases st with sm | ⟨f, _, _⟩
          · have hf : imgL.fetch r.integer.pc = imgR.fetch r.integer.pc := by
              rw [← agV_pc ag]; exact hfetch l reach hl hU
            by_cases hm : ((K.lookup l.integer.pc).isSome || (S.lookup l.integer.pc).isSome) = true
            · obtain ⟨r', sr, ag'⟩ := hstep l r l' reach hl hU hm hs ag sm
              have sr' : NoCompiler.ISA.RV64.Mixed.Step imgR Perm.top r r' := by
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
                step_congrM sm (hfetch l reach hl hU) (hmiss l reach hl hU) (agV_zW_none hsn ag)
              exact ⟨r', stepM_of_step sr, agV_zW_of (agV_mono (fun _ _ => rfl) ag')⟩
          · exact absurd f hs
      obtain ⟨r', sr, ag'⟩ := hr
      exact ⟨r', single_right (stepM_det E imgR _) sr, reach', ag',
        fun h hh => (hcfi h hh).2 l l' reach hl (hD h hh) st⟩

/-- **Whole-program refinement with several regions**, dead registers and a dead stack. -/
theorem refineMW {gs : List (SegW E imgL imgR P s0 Z K S)} (hok : NestedOk gs)
    (hfetch : ∀ pc, ¬ (unionDW gs).mem pc → imgL.fetch pc = imgR.fetch pc)
    (hsub : ∀ g ∈ gs, ∀ pc, g.Dr.mem pc → P.mem pc)
    {r0 : NoCompiler.ISA.RV64.Mixed.State} (ag0 : AgM Z s0 r0)
    (hsafe : FaultFreeS (stepM E imgL) (inP P) s0) (hterm : TermS (stepM E imgL) (inP P) s0)
    (hcfi : ∀ g ∈ gs, CfiHyp E imgL P s0 g.D g.e)
    (hentry : ∀ g ∈ gs, EntryHypE E imgL P s0 g.D g.e g.Pr Z)
    (hmiss : MissHypM E imgL P s0 (unionDW gs) Z) (hstep : DeadWStepHyp E imgL P s0 Z K S)
    (hsys : SysHypW E imgL imgR P s0 Z K S) :
    Core.TotalRefine (stepM E imgL) (stepM E imgR) (inP P) (inP P)
      (InvMW E imgL P s0 Z K S gs) s0 r0 :=
  (simMW hok (fun _ _ _ h => hfetch _ h) hsub hcfi hentry hmiss hstep.out hsys.out).totalRefine
    (stepM_det E imgR _) ⟨.refl _, agV_zW_of (agV_mono (fun _ _ => rfl) ag0),
      fun g hg => (hcfi g hg).1⟩
    (exec_iff_safe_term.mpr ⟨hsafe, hterm⟩)


/-- **`refineMW` conditional on the original finishing** (no H-safe, no H-term). -/
theorem refineMW_cond {gs : List (SegW E imgL imgR P s0 Z K S)} (hok : NestedOk gs)
    (hfetch : ∀ pc, ¬ (unionDW gs).mem pc → imgL.fetch pc = imgR.fetch pc)
    (hsub : ∀ g ∈ gs, ∀ pc, g.Dr.mem pc → P.mem pc)
    {r0 : NoCompiler.ISA.RV64.Mixed.State} (ag0 : AgM Z s0 r0)
    (hcfi : ∀ g ∈ gs, CfiHyp E imgL P s0 g.D g.e)
    (hentry : ∀ g ∈ gs, EntryHypE E imgL P s0 g.D g.e g.Pr Z)
    (hmiss : MissHypM E imgL P s0 (unionDW gs) Z) (hstep : DeadWStepHypO E imgL P s0 (unionDW gs) Z K S)
    (hsys : SysHypWO E imgL imgR P s0 (unionDW gs) Z K S) :
    Core.CondTotalRefine (stepM E imgL) (stepM E imgR) (inP P) (inP P)
      (InvMW E imgL P s0 Z K S gs) s0 r0 :=
  (simMW hok (fun _ _ _ h => hfetch _ h) hsub hcfi hentry hmiss hstep hsys).condTotalRefine
    (stepM_det E imgR _) ⟨.refl _, agV_zW_of (agV_mono (fun _ _ => rfl) ag0),
      fun g hg => (hcfi g hg).1⟩

end

/-! ## Nested runs: the facts from a reached state inside a run domain

A region's run (in its run domain `Dr`) from a reached state `lk` is itself a process: the
states it reaches from `lk` inside `Dr` are reached from `s0` inside `P` (`Dr ⊆ P`). Every fact
about the original's reached states, stated for `(P, s0)`, holds for `(Dr, lk)`. So the regions a
run domain contains are handled by `simMW` over `(Dr, lk)` (`nested_match`): a hot patch's
fallback runs the original's body, its calls into another replaced region included. -/

section
variable {E : SysEnv} {imgL imgR : Image} {P Dr : Dom} {s0 lk : NoCompiler.ISA.RV64.Mixed.State}

theorem reached_sub (hk : ReachedM E imgL P s0 lk) (hsub : ∀ pc, Dr.mem pc → P.mem pc)
    {u : NoCompiler.ISA.RV64.Mixed.State} (h : ReachedM E imgL Dr lk u) : ReachedM E imgL P s0 u :=
  hk.trans (steps_mono (fun _ hu => ⟨hsub _ hu.1, hu.2⟩) h)

theorem inP_sub (hsub : ∀ pc, Dr.mem pc → P.mem pc) {u : NoCompiler.ISA.RV64.Mixed.State} (h : inP Dr u) :
    inP P u := ⟨hsub _ h.1, h.2⟩

theorem cfiHyp_sub {D : Dom} {e : Word} (hk : ReachedM E imgL P s0 lk)
    (hsub : ∀ pc, Dr.mem pc → P.mem pc) (h : CfiHyp E imgL P s0 D e) (h0 : AtEntry D e lk) :
    CfiHyp E imgL Dr lk D e :=
  ⟨h0, fun l l' r hl hD st => h.2 l l' (reached_sub hk hsub r) (inP_sub hsub hl) hD st⟩

theorem entryHypE_sub {D : Dom} {e : Word} {Pr : (Word → Prop) → NoCompiler.ISA.RV64.State → Prop}
    {Z : Word → Prop} (hk : ReachedM E imgL P s0 lk) (hsub : ∀ pc, Dr.mem pc → P.mem pc)
    (h : EntryHypE E imgL P s0 D e Pr Z) : EntryHypE E imgL Dr lk D e Pr Z :=
  fun l r hl hpc => h l (reached_sub hk hsub r) (inP_sub hsub hl) hpc

theorem missHypM_sub {D : Dom} {Z : Word → Prop} (hk : ReachedM E imgL P s0 lk)
    (hsub : ∀ pc, Dr.mem pc → P.mem pc) (h : MissHypM E imgL P s0 D Z) :
    MissHypM E imgL Dr lk D Z :=
  fun l r hl hD => h l (reached_sub hk hsub r) (inP_sub hsub hl) hD

theorem exitHyp_sub {D : Dom} {K : DeadMap} {V : NoCompiler.ISA.RV64.Lowering.Mixed.Reg → Bool}
    (hk : ReachedM E imgL P s0 lk) (hsub : ∀ pc, Dr.mem pc → P.mem pc)
    (h : ExitHyp E imgL P s0 D K V) : ExitHyp E imgL Dr lk D K V :=
  fun u l' r hu hD st hl' hD' => h u l' (reached_sub hk hsub r) hu hD st hl' hD'

theorem deadWStepHyp_sub {Z : Word → Prop} {K : DeadMap} {S : StackMap}
    (hk : ReachedM E imgL P s0 lk) (hsub : ∀ pc, Dr.mem pc → P.mem pc)
    (h : DeadWStepHyp E imgL P s0 Z K S) : DeadWStepHyp E imgL Dr lk Z K S :=
  fun l t l' r hl hm hs ag st => h l t l' (reached_sub hk hsub r) (inP_sub hsub hl) hm hs ag st

theorem sysHypW_sub {Z : Word → Prop} {K : DeadMap} {S : StackMap}
    (hk : ReachedM E imgL P s0 lk) (hsub : ∀ pc, Dr.mem pc → P.mem pc)
    (h : SysHypW E imgL imgR P s0 Z K S) : SysHypW E imgL imgR Dr lk Z K S :=
  fun l r l' rr hl hs ag st => h l r l' (reached_sub hk hsub rr) (inP_sub hsub hl) hs ag st

theorem deadWStepHypO_sub {D : Dom} {Z : Word → Prop} {K : DeadMap} {S : StackMap}
    (hk : ReachedM E imgL P s0 lk) (hsub : ∀ pc, Dr.mem pc → P.mem pc)
    (h : DeadWStepHypO E imgL P s0 D Z K S) : DeadWStepHypO E imgL Dr lk D Z K S :=
  fun l t l' r hl hn hm hs ag st =>
    h l t l' (reached_sub hk hsub r) (inP_sub hsub hl) hn hm hs ag st

theorem sysHypWO_sub {D : Dom} {Z : Word → Prop} {K : DeadMap} {S : StackMap}
    (hk : ReachedM E imgL P s0 lk) (hsub : ∀ pc, Dr.mem pc → P.mem pc)
    (h : SysHypWO E imgL imgR P s0 D Z K S) : SysHypWO E imgL imgR Dr lk D Z K S :=
  fun l r l' rr hl hn hs ag st => h l r l' (reached_sub hk hsub rr) (inP_sub hsub hl) hn hs ag st

/-- **A nested run**: from a pair related at `lk` (a reached state in the run domain `Dr`, at
    every nested region's entry), every finished run of the original inside `Dr` is matched by
    one of the candidate inside `Dr`, related at the end; the regions `gs` (for the process
    `(Dr, lk)`) are the replaced regions the run calls. -/
theorem nested_match {Z : Word → Prop} {K : DeadMap} {S : StackMap}
    {gs : List (SegW E imgL imgR Dr lk Z K S)} (hok : NestedOk gs)
    (hfetch : ∀ l, ReachedM E imgL Dr lk l → inP Dr l → ¬ (unionDW gs).mem l.integer.pc →
      imgL.fetch l.integer.pc = imgR.fetch l.integer.pc)
    (hsubg : ∀ g ∈ gs, ∀ pc, g.Dr.mem pc → Dr.mem pc)
    (hcfi : ∀ g ∈ gs, CfiHyp E imgL Dr lk g.D g.e)
    (hentry : ∀ g ∈ gs, EntryHypE E imgL Dr lk g.D g.e g.Pr Z)
    (hmiss : MissHypM E imgL Dr lk (unionDW gs) Z) (hstep : DeadWStepHypO E imgL Dr lk (unionDW gs) Z K S)
    (hsys : SysHypWO E imgL imgR Dr lk (unionDW gs) Z K S)
    {rk : NoCompiler.ISA.RV64.Mixed.State} (ag : AgV (vSt K lk) (zW Z S lk) lk rk) {l' : NoCompiler.ISA.RV64.Mixed.State}
    (run : Core.Run (stepM E imgL) (inP Dr) lk l') :
    ∃ r', Core.Run (stepM E imgR) (inP Dr) rk r' ∧ AgV (vSt K l') (zW Z S l') l' r' := by
  obtain ⟨r', run', inv⟩ := (simMW hok hfetch hsubg hcfi hentry hmiss hstep hsys).match_finished_run
    ⟨.refl _, ag, fun g hg => (hcfi g hg).1⟩ run
  exact ⟨r', run', inv.2.1⟩

end

/-! ## A hot patch whose fallback runs the original's body, nested regions included -/

theorem steps_run {σ : Type} {R : σ → σ → Prop} {D : σ → Prop} {a b c : σ}
    (st : Core.Steps R D a b) (run : Core.Run R D b c) : Core.Run R D a c := by
  induction st with
  | refl => exact run
  | step hin s _ ih => exact .step hin s (ih run)

section
variable {E : SysEnv} {imgL imgR : Image} {P : Dom} {s0 : NoCompiler.ISA.RV64.Mixed.State} {Z : Word → Prop}
  {K : DeadMap} {S : StackMap}

/-- **A hot-patched region.** The candidate's entry jumps to a patch that tests a guard. On
    `Guard`, the patch's fast path matches the original's run (`hfast`: the fast path's
    equivalence). On `¬ Guard`, the two runs reach a pair `(lk, rk)` related at the original's
    `lk` (`hfalse`: the guard's false branch and the displaced instructions, from the checker),
    and from there both run the original's body: `nested_match`, with the regions the body calls
    (`gsN lk`, for the process `(Dr, lk)`) and the facts they need. -/
def SegW.ofHotPatch (D Dr : Dom) (e : Word) (Pr : (Word → Prop) → NoCompiler.ISA.RV64.State → Prop)
    (Guard : NoCompiler.ISA.RV64.Mixed.State → Prop) (hDr : ∀ pc, D.mem pc → Dr.mem pc)
    (hfast : ∀ l r, ReachedM E imgL P s0 l → Entry D e l.integer → Pr Z l.integer → Guard l →
      AgV (vAt K l.integer.pc) (zW Z S l) l r →
      ∀ l', Core.Run (stepM E imgL) (fun u => inDom Dr u.integer) l l' →
        ∃ r', Core.Run (stepM E imgR) (fun u => inDom Dr u.integer) r r' ∧
          AgV (vSt K l') (zW Z S l') l' r')
    (hfalse : ∀ l r, ReachedM E imgL P s0 l → Entry D e l.integer → Pr Z l.integer → ¬ Guard l →
      AgV (vAt K l.integer.pc) (zW Z S l) l r →
      ∀ l', Core.Run (stepM E imgL) (fun u => inDom Dr u.integer) l l' →
        ∃ lk rk, Core.Run (stepM E imgL) (inP Dr) lk l' ∧
          Core.Steps (stepM E imgR) (fun u => inDom Dr u.integer) r rk ∧
          AgV (vSt K lk) (zW Z S lk) lk rk ∧
          ∃ gs : List (SegW E imgL imgR Dr lk Z K S), NestedOk gs ∧
            (∀ u, ReachedM E imgL Dr lk u → inP Dr u → ¬ (unionDW gs).mem u.integer.pc →
              imgL.fetch u.integer.pc = imgR.fetch u.integer.pc) ∧
            (∀ g ∈ gs, ∀ pc, g.Dr.mem pc → Dr.mem pc) ∧
            (∀ g ∈ gs, CfiHyp E imgL Dr lk g.D g.e) ∧
            (∀ g ∈ gs, EntryHypE E imgL Dr lk g.D g.e g.Pr Z) ∧
            MissHypM E imgL Dr lk (unionDW gs) Z ∧ DeadWStepHypO E imgL Dr lk (unionDW gs) Z K S ∧
            SysHypWO E imgL imgR Dr lk (unionDW gs) Z K S) :
    SegW E imgL imgR P s0 Z K S where
  D := D
  Dr := Dr
  e := e
  Pr := Pr
  sub := hDr
  matchW l r reach heL hp ag l' run := by
    by_cases hg : Guard l
    · exact hfast l r reach heL hp hg ag l' run
    · obtain ⟨lk, rk, runK, stR, agk, gs, hok, hf, hsubg, hcfi, hentry, hmiss, hstep, hsys⟩ :=
        hfalse l r reach heL hp hg ag l' run
      obtain ⟨r', runR, ag'⟩ :=
        nested_match hok hf hsubg hcfi hentry hmiss hstep hsys agk runK
      exact ⟨r', steps_run stR runR, ag'⟩

end

/-! ## An in-place region and a hot-patched region that calls it

The shape of person's requant + conv: the in-place region `q` (requant) is called from
everywhere, the hot-patched region `c` (conv) included; `c`'s run domain contains `q`. On the
fallback, the original's body runs in both images and its calls of `q` are `q`'s own region, for
the process `(Drc, lk)`. -/

section
variable {E : SysEnv} {imgL imgR : Image} {P : Dom} {s0 : NoCompiler.ISA.RV64.Mixed.State} {Z : Word → Prop}
  {K : DeadMap} {S : StackMap}

/-- **Whole-program refinement with an in-place region `q` and a hot-patched region `c` whose run
    domain contains `q`.** `hfastc`: the patch's fast path (on `Guard`). `hfalsec`: on `¬ Guard`,
    the pair the guard's false branch reaches (`lk` at `q`'s entry or outside it, the images
    fetching the same along the original's body outside `q`). The rest are the hypotheses of
    `refineMW` for the two regions (H-miss outside `q` only: the fallback runs `c`'s body). -/
theorem refine_inPlace_hotPatch
    {cL cR : Code} {Dq : Dom} {eq : Word} {Prq : (Word → Prop) → NoCompiler.ISA.RV64.State → Prop}
    {Vq : NoCompiler.ISA.RV64.Lowering.Mixed.Reg → Bool} (hq : RegionEqV cL cR Dq eq Prq Vq)
    (hbL : bindB imgL cL = true) (hbR : bindB imgR cR = true)
    (hinq : regionInOk imgR.fetch Dq K Vq = true) (heq : Dq.mem eq) (hSq : S.lookup eq = none)
    (hexitq : ExitHyp E imgL P s0 Dq K Vq)
    {Dc Drc : Dom} {ec : Word} {Prc : (Word → Prop) → NoCompiler.ISA.RV64.State → Prop}
    (Guard : NoCompiler.ISA.RV64.Mixed.State → Prop)
    (hDc : ∀ pc, Dc.mem pc → Drc.mem pc) (hDq : ∀ pc, Dq.mem pc → Drc.mem pc)
    (hdisj : ∀ pc, Dc.mem pc → ¬ Dq.mem pc)
    (hsubc : ∀ pc, Drc.mem pc → P.mem pc)
    (hfastc : ∀ l r, ReachedM E imgL P s0 l → Entry Dc ec l.integer → Prc Z l.integer → Guard l →
      AgV (vAt K l.integer.pc) (zW Z S l) l r →
      ∀ l', Core.Run (stepM E imgL) (fun u => inDom Drc u.integer) l l' →
        ∃ r', Core.Run (stepM E imgR) (fun u => inDom Drc u.integer) r r' ∧
          AgV (vSt K l') (zW Z S l') l' r')
    (hfalsec : ∀ l r, ReachedM E imgL P s0 l → Entry Dc ec l.integer → Prc Z l.integer →
      ¬ Guard l → AgV (vAt K l.integer.pc) (zW Z S l) l r →
      ∀ l', Core.Run (stepM E imgL) (fun u => inDom Drc u.integer) l l' →
        ∃ lk rk, Core.Run (stepM E imgL) (inP Drc) lk l' ∧
          Core.Steps (stepM E imgR) (fun u => inDom Drc u.integer) r rk ∧
          AgV (vSt K lk) (zW Z S lk) lk rk ∧ ReachedM E imgL P s0 lk ∧ AtEntry Dq eq lk ∧
          (∀ u, ReachedM E imgL Drc lk u → inP Drc u → ¬ Dq.mem u.integer.pc →
            imgL.fetch u.integer.pc = imgR.fetch u.integer.pc))
    (hfetch : ∀ pc, ¬ Dc.mem pc → ¬ Dq.mem pc → imgL.fetch pc = imgR.fetch pc)
    {r0 : NoCompiler.ISA.RV64.Mixed.State} (ag0 : AgM Z s0 r0)
    (hsafe : FaultFreeS (stepM E imgL) (inP P) s0) (hterm : TermS (stepM E imgL) (inP P) s0)
    (hcfiq : CfiHyp E imgL P s0 Dq eq) (hcfic : CfiHyp E imgL P s0 Dc ec)
    (hentryq : EntryHypE E imgL P s0 Dq eq Prq Z) (hentryc : EntryHypE E imgL P s0 Dc ec Prc Z)
    (hmiss : MissHypM E imgL P s0 Dq Z) (hstep : DeadWStepHyp E imgL P s0 Z K S)
    (hsys : SysHypW E imgL imgR P s0 Z K S) :
    ∃ gs : List (SegW E imgL imgR P s0 Z K S),
      Core.TotalRefine (stepM E imgL) (stepM E imgR) (inP P) (inP P)
        (InvMW E imgL P s0 Z K S gs) s0 r0 := by
  have hsubq : ∀ pc, Dq.mem pc → P.mem pc := fun pc h => hsubc pc (hDq pc h)
  let gq : SegW E imgL imgR P s0 Z K S := SegW.ofVSE hq hbL hbR hinq heq hSq hsubq hexitq
  let gc : SegW E imgL imgR P s0 Z K S :=
    SegW.ofHotPatch Dc Drc ec Prc Guard hDc hfastc (fun l r reach heL hp hg ag l' run => by
      obtain ⟨lk, rk, runK, stR, agk, reachk, hatk, hfk⟩ := hfalsec l r reach heL hp hg ag l' run
      let gq' : SegW E imgL imgR Drc lk Z K S :=
        SegW.ofVSE hq hbL hbR hinq heq hSq hDq (exitHyp_sub reachk hsubc hexitq)
      refine ⟨lk, rk, runK, stR, agk, [gq'], ?_, ?_, ?_, ?_, ?_, ?_, (deadWStepHyp_sub reachk hsubc hstep).out,
        (sysHypW_sub reachk hsubc hsys).out⟩
      · constructor
        · intro g hg h hh
          simp only [List.mem_singleton] at hg hh
          subst hg hh; exact .inl rfl
        · intro g hg h hh
          simp only [List.mem_singleton] at hg hh
          subst hg hh; exact .inl fun _ h => h
      · intro u ru hu hU
        exact hfk u ru hu (fun h => hU (mem_unionDW.mpr ⟨gq', List.mem_singleton_self _, h⟩))
      · intro g hg pc h
        simp only [List.mem_singleton] at hg
        subst hg; exact hDq pc h
      · intro g hg
        simp only [List.mem_singleton] at hg
        subst hg; exact cfiHyp_sub reachk hsubc hcfiq hatk
      · intro g hg
        simp only [List.mem_singleton] at hg
        subst hg; exact entryHypE_sub reachk hsubc hentryq
      · have hm := missHypM_sub reachk hsubc hmiss
        intro u ru hu hU
        exact hm u ru hu (fun h => hU (mem_unionDW.mpr ⟨gq', List.mem_singleton_self _, h⟩)))
  refine ⟨[gq, gc], refineMW ?_ ?_ ?_ ag0 hsafe hterm ?_ ?_ ?_ hstep hsys⟩
  · constructor
    · intro g hg h hh
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg hh
      rcases hg with rfl | rfl <;> rcases hh with rfl | rfl
      · exact .inl rfl
      · exact .inr fun pc h1 h2 => hdisj pc h2 h1
      · exact .inr fun pc h1 h2 => hdisj pc h1 h2
      · exact .inl rfl
    · intro g hg h hh
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg hh
      rcases hg with rfl | rfl <;> rcases hh with rfl | rfl
      · exact .inl fun _ h => h
      · exact .inr fun pc h1 h2 => hdisj pc h2 h1
      · exact .inl hDq
      · exact .inl hDc
  · intro pc hU
    refine hfetch pc (fun h => hU (mem_unionDW.mpr ⟨gc, by simp, h⟩))
      (fun h => hU (mem_unionDW.mpr ⟨gq, by simp, h⟩))
  · intro g hg pc h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl
    · exact hsubq pc h
    · exact hsubc pc h
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl
    · exact hcfiq
    · exact hcfic
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl
    · exact hentryq
    · exact hentryc
  · intro l reach hl hU
    exact hmiss l reach hl (fun h => hU (mem_unionDW.mpr ⟨gq, by simp, h⟩))


/-- **`refine_inPlace_hotPatch` conditional on the original finishing** (no H-safe, no H-term). -/
theorem refine_inPlace_hotPatch_cond
    {cL cR : Code} {Dq : Dom} {eq : Word} {Prq : (Word → Prop) → NoCompiler.ISA.RV64.State → Prop}
    {Vq : NoCompiler.ISA.RV64.Lowering.Mixed.Reg → Bool} (hq : RegionEqV cL cR Dq eq Prq Vq)
    (hbL : bindB imgL cL = true) (hbR : bindB imgR cR = true)
    (hinq : regionInOk imgR.fetch Dq K Vq = true) (heq : Dq.mem eq) (hSq : S.lookup eq = none)
    (hexitq : ExitHyp E imgL P s0 Dq K Vq)
    {Dc Drc : Dom} {ec : Word} {Prc : (Word → Prop) → NoCompiler.ISA.RV64.State → Prop}
    (Guard : NoCompiler.ISA.RV64.Mixed.State → Prop)
    (hDc : ∀ pc, Dc.mem pc → Drc.mem pc) (hDq : ∀ pc, Dq.mem pc → Drc.mem pc)
    (hdisj : ∀ pc, Dc.mem pc → ¬ Dq.mem pc)
    (hsubc : ∀ pc, Drc.mem pc → P.mem pc)
    (hfastc : ∀ l r, ReachedM E imgL P s0 l → Entry Dc ec l.integer → Prc Z l.integer → Guard l →
      AgV (vAt K l.integer.pc) (zW Z S l) l r →
      ∀ l', Core.Run (stepM E imgL) (fun u => inDom Drc u.integer) l l' →
        ∃ r', Core.Run (stepM E imgR) (fun u => inDom Drc u.integer) r r' ∧
          AgV (vSt K l') (zW Z S l') l' r')
    (hfalsec : ∀ l r, ReachedM E imgL P s0 l → Entry Dc ec l.integer → Prc Z l.integer →
      ¬ Guard l → AgV (vAt K l.integer.pc) (zW Z S l) l r →
      ∀ l', Core.Run (stepM E imgL) (fun u => inDom Drc u.integer) l l' →
        ∃ lk rk, Core.Run (stepM E imgL) (inP Drc) lk l' ∧
          Core.Steps (stepM E imgR) (fun u => inDom Drc u.integer) r rk ∧
          AgV (vSt K lk) (zW Z S lk) lk rk ∧ ReachedM E imgL P s0 lk ∧ AtEntry Dq eq lk ∧
          (∀ u, ReachedM E imgL Drc lk u → inP Drc u → ¬ Dq.mem u.integer.pc →
            imgL.fetch u.integer.pc = imgR.fetch u.integer.pc))
    (hfetch : ∀ pc, ¬ Dc.mem pc → ¬ Dq.mem pc → imgL.fetch pc = imgR.fetch pc)
    {r0 : NoCompiler.ISA.RV64.Mixed.State} (ag0 : AgM Z s0 r0)
    (hcfiq : CfiHyp E imgL P s0 Dq eq) (hcfic : CfiHyp E imgL P s0 Dc ec)
    (hentryq : EntryHypE E imgL P s0 Dq eq Prq Z) (hentryc : EntryHypE E imgL P s0 Dc ec Prc Z)
    (hmiss : MissHypM E imgL P s0 Dq Z) (hstep : DeadWStepHyp E imgL P s0 Z K S)
    (hsys : SysHypW E imgL imgR P s0 Z K S) :
    ∃ gs : List (SegW E imgL imgR P s0 Z K S),
      Core.CondTotalRefine (stepM E imgL) (stepM E imgR) (inP P) (inP P)
        (InvMW E imgL P s0 Z K S gs) s0 r0 := by
  have hsubq : ∀ pc, Dq.mem pc → P.mem pc := fun pc h => hsubc pc (hDq pc h)
  let gq : SegW E imgL imgR P s0 Z K S := SegW.ofVSE hq hbL hbR hinq heq hSq hsubq hexitq
  let gc : SegW E imgL imgR P s0 Z K S :=
    SegW.ofHotPatch Dc Drc ec Prc Guard hDc hfastc (fun l r reach heL hp hg ag l' run => by
      obtain ⟨lk, rk, runK, stR, agk, reachk, hatk, hfk⟩ := hfalsec l r reach heL hp hg ag l' run
      let gq' : SegW E imgL imgR Drc lk Z K S :=
        SegW.ofVSE hq hbL hbR hinq heq hSq hDq (exitHyp_sub reachk hsubc hexitq)
      refine ⟨lk, rk, runK, stR, agk, [gq'], ?_, ?_, ?_, ?_, ?_, ?_, (deadWStepHyp_sub reachk hsubc hstep).out,
        (sysHypW_sub reachk hsubc hsys).out⟩
      · constructor
        · intro g hg h hh
          simp only [List.mem_singleton] at hg hh
          subst hg hh; exact .inl rfl
        · intro g hg h hh
          simp only [List.mem_singleton] at hg hh
          subst hg hh; exact .inl fun _ h => h
      · intro u ru hu hU
        exact hfk u ru hu (fun h => hU (mem_unionDW.mpr ⟨gq', List.mem_singleton_self _, h⟩))
      · intro g hg pc h
        simp only [List.mem_singleton] at hg
        subst hg; exact hDq pc h
      · intro g hg
        simp only [List.mem_singleton] at hg
        subst hg; exact cfiHyp_sub reachk hsubc hcfiq hatk
      · intro g hg
        simp only [List.mem_singleton] at hg
        subst hg; exact entryHypE_sub reachk hsubc hentryq
      · have hm := missHypM_sub reachk hsubc hmiss
        intro u ru hu hU
        exact hm u ru hu (fun h => hU (mem_unionDW.mpr ⟨gq', List.mem_singleton_self _, h⟩)))
  refine ⟨[gq, gc], refineMW_cond ?_ ?_ ?_ ag0 ?_ ?_ ?_ hstep.out hsys.out⟩
  · constructor
    · intro g hg h hh
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg hh
      rcases hg with rfl | rfl <;> rcases hh with rfl | rfl
      · exact .inl rfl
      · exact .inr fun pc h1 h2 => hdisj pc h2 h1
      · exact .inr fun pc h1 h2 => hdisj pc h1 h2
      · exact .inl rfl
    · intro g hg h hh
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg hh
      rcases hg with rfl | rfl <;> rcases hh with rfl | rfl
      · exact .inl fun _ h => h
      · exact .inr fun pc h1 h2 => hdisj pc h2 h1
      · exact .inl hDq
      · exact .inl hDc
  · intro pc hU
    refine hfetch pc (fun h => hU (mem_unionDW.mpr ⟨gc, by simp, h⟩))
      (fun h => hU (mem_unionDW.mpr ⟨gq, by simp, h⟩))
  · intro g hg pc h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl
    · exact hsubq pc h
    · exact hsubc pc h
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl
    · exact hcfiq
    · exact hcfic
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl
    · exact hentryq
    · exact hentryc
  · intro l reach hl hU
    exact hmiss l reach hl (fun h => hU (mem_unionDW.mpr ⟨gq, by simp, h⟩))

end

/-! ## A hot-patched region alone

The tool's hot patch with a stack zone (`nocompiler proof export --modules --stack-zone N`, a candidate jumping to
`nc_fallback`): one hot-patched region `c`; the functions its body calls are the original's in both
images (a region they contain is composed afterwards, by `totalRefine_trans`, from its own
theorem on the patched file). -/

section
variable {E : SysEnv} {imgL imgR : Image} {P : Dom} {s0 : NoCompiler.ISA.RV64.Mixed.State} {Z : Word → Prop}
  {K : DeadMap} {S : StackMap}

/-- **Whole-program refinement with one hot-patched region.** `hfastc`: the patch's fast path (on
    `Guard`). `hfalsec`: on `¬ Guard`, the pair the guard's false branch reaches, the images
    fetching the same along the original's body from there. H-miss everywhere (`[]`): the
    fallback runs the original's body. -/
theorem refine_hotPatch
    {Dc Drc : Dom} {ec : Word} {Prc : (Word → Prop) → NoCompiler.ISA.RV64.State → Prop}
    (Guard : NoCompiler.ISA.RV64.Mixed.State → Prop)
    (hDc : ∀ pc, Dc.mem pc → Drc.mem pc) (hsubc : ∀ pc, Drc.mem pc → P.mem pc)
    (hfastc : ∀ l r, ReachedM E imgL P s0 l → Entry Dc ec l.integer → Prc Z l.integer → Guard l →
      AgV (vAt K l.integer.pc) (zW Z S l) l r →
      ∀ l', Core.Run (stepM E imgL) (fun u => inDom Drc u.integer) l l' →
        ∃ r', Core.Run (stepM E imgR) (fun u => inDom Drc u.integer) r r' ∧
          AgV (vSt K l') (zW Z S l') l' r')
    (hfalsec : ∀ l r, ReachedM E imgL P s0 l → Entry Dc ec l.integer → Prc Z l.integer →
      ¬ Guard l → AgV (vAt K l.integer.pc) (zW Z S l) l r →
      ∀ l', Core.Run (stepM E imgL) (fun u => inDom Drc u.integer) l l' →
        ∃ lk rk, Core.Run (stepM E imgL) (inP Drc) lk l' ∧
          Core.Steps (stepM E imgR) (fun u => inDom Drc u.integer) r rk ∧
          AgV (vSt K lk) (zW Z S lk) lk rk ∧ ReachedM E imgL P s0 lk ∧
          (∀ u, ReachedM E imgL Drc lk u → inP Drc u →
            imgL.fetch u.integer.pc = imgR.fetch u.integer.pc))
    (hfetch : ∀ pc, ¬ Dc.mem pc → imgL.fetch pc = imgR.fetch pc)
    {r0 : NoCompiler.ISA.RV64.Mixed.State} (ag0 : AgM Z s0 r0)
    (hsafe : FaultFreeS (stepM E imgL) (inP P) s0) (hterm : TermS (stepM E imgL) (inP P) s0)
    (hcfic : CfiHyp E imgL P s0 Dc ec) (hentryc : EntryHypE E imgL P s0 Dc ec Prc Z)
    (hmiss : MissHypM E imgL P s0 [] Z) (hstep : DeadWStepHyp E imgL P s0 Z K S)
    (hsys : SysHypW E imgL imgR P s0 Z K S) :
    ∃ gs : List (SegW E imgL imgR P s0 Z K S),
      Core.TotalRefine (stepM E imgL) (stepM E imgR) (inP P) (inP P)
        (InvMW E imgL P s0 Z K S gs) s0 r0 := by
  let gc : SegW E imgL imgR P s0 Z K S :=
    SegW.ofHotPatch Dc Drc ec Prc Guard hDc hfastc (fun l r reach heL hp hg ag l' run => by
      obtain ⟨lk, rk, runK, stR, agk, reachk, hfk⟩ := hfalsec l r reach heL hp hg ag l' run
      refine ⟨lk, rk, runK, stR, agk, [], ⟨by simp, by simp⟩, fun u ru hu _ => hfk u ru hu,
        by simp, by simp, by simp, ?_, (deadWStepHyp_sub reachk hsubc hstep).out,
        (sysHypW_sub reachk hsubc hsys).out⟩
      exact missHypM_sub reachk hsubc hmiss)
  refine ⟨[gc], refineMW ?_ ?_ ?_ ag0 hsafe hterm ?_ ?_ ?_ hstep hsys⟩
  · constructor
    · intro g hg h hh
      simp only [List.mem_singleton] at hg hh
      subst hg hh; exact .inl rfl
    · intro g hg h hh
      simp only [List.mem_singleton] at hg hh
      subst hg hh; exact .inl hDc
  · intro pc hU
    exact hfetch pc (fun h => hU (mem_unionDW.mpr ⟨gc, by simp, h⟩))
  · intro g hg pc h
    simp only [List.mem_singleton] at hg
    subst hg; exact hsubc pc h
  · intro g hg
    simp only [List.mem_singleton] at hg
    subst hg; exact hcfic
  · intro g hg
    simp only [List.mem_singleton] at hg
    subst hg; exact hentryc
  · intro l reach hl _
    exact hmiss l reach hl (by simp [Machine.Dom.mem])


/-- **`refine_hotPatch` conditional on the original finishing** (no H-safe, no H-term). -/
theorem refine_hotPatch_cond
    {Dc Drc : Dom} {ec : Word} {Prc : (Word → Prop) → NoCompiler.ISA.RV64.State → Prop}
    (Guard : NoCompiler.ISA.RV64.Mixed.State → Prop)
    (hDc : ∀ pc, Dc.mem pc → Drc.mem pc) (hsubc : ∀ pc, Drc.mem pc → P.mem pc)
    (hfastc : ∀ l r, ReachedM E imgL P s0 l → Entry Dc ec l.integer → Prc Z l.integer → Guard l →
      AgV (vAt K l.integer.pc) (zW Z S l) l r →
      ∀ l', Core.Run (stepM E imgL) (fun u => inDom Drc u.integer) l l' →
        ∃ r', Core.Run (stepM E imgR) (fun u => inDom Drc u.integer) r r' ∧
          AgV (vSt K l') (zW Z S l') l' r')
    (hfalsec : ∀ l r, ReachedM E imgL P s0 l → Entry Dc ec l.integer → Prc Z l.integer →
      ¬ Guard l → AgV (vAt K l.integer.pc) (zW Z S l) l r →
      ∀ l', Core.Run (stepM E imgL) (fun u => inDom Drc u.integer) l l' →
        ∃ lk rk, Core.Run (stepM E imgL) (inP Drc) lk l' ∧
          Core.Steps (stepM E imgR) (fun u => inDom Drc u.integer) r rk ∧
          AgV (vSt K lk) (zW Z S lk) lk rk ∧ ReachedM E imgL P s0 lk ∧
          (∀ u, ReachedM E imgL Drc lk u → inP Drc u →
            imgL.fetch u.integer.pc = imgR.fetch u.integer.pc))
    (hfetch : ∀ pc, ¬ Dc.mem pc → imgL.fetch pc = imgR.fetch pc)
    {r0 : NoCompiler.ISA.RV64.Mixed.State} (ag0 : AgM Z s0 r0)
    (hcfic : CfiHyp E imgL P s0 Dc ec) (hentryc : EntryHypE E imgL P s0 Dc ec Prc Z)
    (hmiss : MissHypM E imgL P s0 [] Z) (hstep : DeadWStepHyp E imgL P s0 Z K S)
    (hsys : SysHypW E imgL imgR P s0 Z K S) :
    ∃ gs : List (SegW E imgL imgR P s0 Z K S),
      Core.CondTotalRefine (stepM E imgL) (stepM E imgR) (inP P) (inP P)
        (InvMW E imgL P s0 Z K S gs) s0 r0 := by
  let gc : SegW E imgL imgR P s0 Z K S :=
    SegW.ofHotPatch Dc Drc ec Prc Guard hDc hfastc (fun l r reach heL hp hg ag l' run => by
      obtain ⟨lk, rk, runK, stR, agk, reachk, hfk⟩ := hfalsec l r reach heL hp hg ag l' run
      refine ⟨lk, rk, runK, stR, agk, [], ⟨by simp, by simp⟩, fun u ru hu _ => hfk u ru hu,
        by simp, by simp, by simp, ?_, (deadWStepHyp_sub reachk hsubc hstep).out,
        (sysHypW_sub reachk hsubc hsys).out⟩
      exact missHypM_sub reachk hsubc hmiss)
  refine ⟨[gc], refineMW_cond ?_ ?_ ?_ ag0 ?_ ?_ ?_ hstep.out hsys.out⟩
  · constructor
    · intro g hg h hh
      simp only [List.mem_singleton] at hg hh
      subst hg hh; exact .inl rfl
    · intro g hg h hh
      simp only [List.mem_singleton] at hg hh
      subst hg hh; exact .inl hDc
  · intro pc hU
    exact hfetch pc (fun h => hU (mem_unionDW.mpr ⟨gc, by simp, h⟩))
  · intro g hg pc h
    simp only [List.mem_singleton] at hg
    subst hg; exact hsubc pc h
  · intro g hg
    simp only [List.mem_singleton] at hg
    subst hg; exact hcfic
  · intro g hg
    simp only [List.mem_singleton] at hg
    subst hg; exact hentryc
  · intro l reach hl _
    exact hmiss l reach hl (by simp [Machine.Dom.mem])

end

end NoCompiler.Deployment.RV64
