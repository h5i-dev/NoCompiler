import NoCompiler.Rel.Replacement.Mixed.DeadEntry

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
H-exit, H-sys) is the same.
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

end NoCompiler.Rel.ReplaceMixed
