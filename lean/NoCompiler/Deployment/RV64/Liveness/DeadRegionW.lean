import NoCompiler.Deployment.RV64.Liveness.DeadRegion
import NoCompiler.Deployment.RV64.ControlFlow.RetIn
open NoCompiler.ISA.RV64
open NoCompiler.ISA.RV64.Rel

/-!
# An in-place region entered with a live stack window

`SegW.ofVSE` needs no stack window at the in-place region's entry (`S.lookup e = none`). A callee
entered from a caller whose frame holds a window (person's requant, called from conv's fast path)
has one there. It is harmless when the region's precondition does not depend on the zone (a
region that reads no memory) and the window at its entry stays a window at the end of each run
(`WinHyp`: the stack pointer kept, the window at the return point covering it). `SegW.ofVSEW`
runs the region equivalence with the window as part of the zone; `SegW.ofVSE'` takes either case
(`WinOkQ`), and `refine_inPlace_hotPatch_condW` is `refine_inPlace_hotPatch_cond` with it.
-/
namespace NoCompiler.Deployment.RV64
open NoCompiler.Rel
open NoCompiler NoCompiler.Machine NoCompiler.Rel NoCompiler.Rel.Replacement
open NoCompiler.ISA.RV64.Mixed (Image Width Operation decodeFetched)
open NoCompiler.ISA.RV64.Lowering.Mixed (isa)
open NoCompiler.Rel.Replacement.Safe (FaultFreeS TermS exec_iff_safe_term)
open NoCompiler.ISA.RV64.Rel.Replacement.Context (SysEnv stepOf regionDL regionDR outsAll)
open NoCompiler.ISA.RV64.Rel.Replacement.Congr (AgZ)

section
variable {E : SysEnv} {imgL imgR : Image} {P : Dom} {s0 : NoCompiler.ISA.RV64.Mixed.State} {Z : Word → Prop}
  {K : DeadMap} {S : StackMap}

variable (E imgL P s0 S) in
/-- **H-window**: the stack window at the region's entry is still a window at the end of each run
    of the region from a reached entry. -/
def WinHyp (D : Dom) (e : Word) : Prop :=
  ∀ l l', ReachedM E imgL P s0 l → Entry D e l.integer →
    Core.Run (stepM E imgL) (fun u => inDom D u.integer) l l' →
    ∀ x, inWin (wAt S e) (l.integer.reg Reg.sp) x →
      inWin (wAt S l'.integer.pc) (l'.integer.reg Reg.sp) x

variable (E imgL P s0 S) in
/-- The window at an in-place region's entry is harmless: there is none, or the region's
    precondition does not depend on the zone and H-window holds. -/
def WinOkQ (D : Dom) (e : Word) (Pr : (Word → Prop) → NoCompiler.ISA.RV64.State → Prop) : Prop :=
  S.lookup e = none ∨ ((∀ Z Z' s, Pr Z s → Pr Z' s) ∧ WinHyp E imgL P s0 S D e)

theorem winOkQ_sub {Dr : Dom} {lk : NoCompiler.ISA.RV64.Mixed.State} {D : Dom} {e : Word}
    {Pr : (Word → Prop) → NoCompiler.ISA.RV64.State → Prop}
    (hk : ReachedM E imgL P s0 lk) (hsub : ∀ pc, Dr.mem pc → P.mem pc)
    (h : WinOkQ E imgL P s0 S D e Pr) : WinOkQ E imgL Dr lk S D e Pr := by
  rcases h with h | ⟨hp, hw⟩
  · exact .inl h
  · exact .inr ⟨hp, fun l l' r he run x hx => hw l l' (reached_sub hk hsub r) he run x hx⟩

variable (E imgL P s0) in
/-- At a reached entry of the region, `ra` is 4-aligned and outside it (from H-entry). -/
def RaEntry (D : Dom) (e : Word) : Prop :=
  ∀ l, ReachedM E imgL P s0 l → Entry D e l.integer →
    aligned (l.integer.reg Reg.ra) 4 ∧ ¬ D.mem (l.integer.reg Reg.ra)

theorem raEntry_of_entryHypE {D : Dom} {e : Word} {Pr : (Word → Prop) → NoCompiler.ISA.RV64.State → Prop}
    (h : EntryHypE E imgL P s0 D e Pr Z) (hsub : ∀ pc, D.mem pc → P.mem pc) (he : D.mem e) :
    RaEntry E imgL P s0 D e := fun l reach heL => by
  obtain ⟨_, h2, h3, _⟩ := h l reach ⟨hsub _ (heL.pc ▸ he), heL.live⟩ heL.pc
  exact ⟨h2, h3⟩

/-- `SegW.ofVSE` with the candidate's run given as `InCongrE` (`inCongrE_of_regionInOk`, or
    `inCongrE_of_ret` for registers dead through its `ret`). -/
def SegW.ofVSEI {cL cR : Code} {D : Dom} {e : Word} {Pr : (Word → Prop) → NoCompiler.ISA.RV64.State → Prop}
    {V : NoCompiler.ISA.RV64.Lowering.Mixed.Reg → Bool} (h : RegionEqV cL cR D e Pr V)
    (hbL : bindB imgL cL = true) (hbR : bindB imgR cR = true)
    (hin : InCongrE E imgR D e K V) (hra : RaEntry E imgL P s0 D e) (he : D.mem e)
    (hSe : S.lookup e = none)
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
    obtain ⟨hra4, hraD⟩ := hra l reach heL
    obtain ⟨r', hr', ag''⟩ := hin hr0' hin0 (hpc0.trans hpc) hra4 hraD ag0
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

/-- **An in-place region entered with a live stack window**: the region equivalence at the zone
    with the entry's window, which stays a window at the run's end (H-window). -/
def SegW.ofVSEW {cL cR : Code} {D : Dom} {e : Word} {Pr : (Word → Prop) → NoCompiler.ISA.RV64.State → Prop}
    {V : NoCompiler.ISA.RV64.Lowering.Mixed.Reg → Bool} (h : RegionEqV cL cR D e Pr V)
    (hbL : bindB imgL cL = true) (hbR : bindB imgR cR = true)
    (hin : InCongrE E imgR D e K V) (hra : RaEntry E imgL P s0 D e) (he : D.mem e)
    (hPr : ∀ Z Z' s, Pr Z s → Pr Z' s) (hwin : WinHyp E imgL P s0 S D e)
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
    have hsubL : ∀ u, inDom D u.integer → inP P u := fun _ h => ⟨hsub _ h.1, h.2⟩
    obtain ⟨r0', hr0', ag0'⟩ :=
      regionSegEq (E := E) (Z := zW Z S l) h hbL hbR heL (hPr _ _ _ hp) (agM_withRegs ag) l' run
    have hpc0 : (withRegs r l).integer.pc = l.integer.pc := (agV_pc ag).symm
    have hin0 : inDom D (withRegs r l).integer := (inDom_of_agV (agM_withRegs ag)).mp ⟨hD, hl2⟩
    have ag0 : AgV (vAt K (withRegs r l).integer.pc) (fun _ => False) (withRegs r l) r := by
      rw [hpc0]; exact agV_withRegs ag
    obtain ⟨hra4, hraD⟩ := hra l reach heL
    obtain ⟨r', hr', ag''⟩ := hin hr0' hin0 (hpc0.trans hpc) hra4 hraD ag0
    have ag' := agV_trans_none ag0' ag''
    have hend := run_last run
    refine ⟨r', hr', agV_monoZ ?incl (agV_mono ?vle ag')⟩
    case incl =>
      intro x hx
      rcases hx with hz | hw
      · exact Or.inl hz
      · refine Or.inr (hwin l l' reach heL run x ?_)
        rw [← hpc]; exact hw
    case vle =>
      intro x hx
      unfold vSt at hx
      split at hx
      · next hlv =>
        obtain ⟨u, _, su, hu, stu⟩ := run_lastStep run ⟨hD, hl2⟩
        have hnD : ¬ D.mem l'.integer.pc := fun h => hend ⟨h, hlv⟩
        exact vLe_sound (hexit u l' (reach.trans (steps_mono hsubL su)) hu.2 hu.1 stu hlv hnD) x hx
      · cases hx

/-- An in-place region whose entry window is harmless (`WinOkQ`). -/
def SegW.ofVSE' {cL cR : Code} {D : Dom} {e : Word} {Pr : (Word → Prop) → NoCompiler.ISA.RV64.State → Prop}
    {V : NoCompiler.ISA.RV64.Lowering.Mixed.Reg → Bool} (h : RegionEqV cL cR D e Pr V)
    (hbL : bindB imgL cL = true) (hbR : bindB imgR cR = true)
    (hin : InCongrE E imgR D e K V) (hra : RaEntry E imgL P s0 D e) (he : D.mem e)
    (hw : WinOkQ E imgL P s0 S D e Pr)
    (hsub : ∀ pc, D.mem pc → P.mem pc) (hexit : ExitHyp E imgL P s0 D K V) :
    SegW E imgL imgR P s0 Z K S where
  D := D
  Dr := D
  e := e
  Pr := Pr
  sub := fun _ h => h
  matchW l r reach heL hp ag l' run := by
    rcases hw with hSe | ⟨hPr, hwin⟩
    · exact (SegW.ofVSEI (Z := Z) h hbL hbR hin hra he hSe hsub hexit).matchW l r reach heL hp ag
        l' run
    · exact (SegW.ofVSEW (Z := Z) h hbL hbR hin hra he hPr hwin hsub hexit).matchW l r reach heL hp
        ag l' run

/-- **`refine_inPlace_hotPatch` conditional on the original finishing** (no H-safe, no H-term). -/
theorem refine_inPlace_hotPatch_condW
    {cL cR : Code} {Dq : Dom} {eq : Word} {Prq : (Word → Prop) → NoCompiler.ISA.RV64.State → Prop}
    {Vq : NoCompiler.ISA.RV64.Lowering.Mixed.Reg → Bool} (hq : RegionEqV cL cR Dq eq Prq Vq)
    (hbL : bindB imgL cL = true) (hbR : bindB imgR cR = true)
    (hinq : InCongrE E imgR Dq eq K Vq) (heq : Dq.mem eq) (hwq : WinOkQ E imgL P s0 S Dq eq Prq)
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
    (hmiss : MissHypM E imgL P s0 Dq Z) (hstep : DeadWStepHypO E imgL P s0 Dq Z K S)
    (hsys : SysHypWO E imgL imgR P s0 Dq Z K S) :
    ∃ gs : List (SegW E imgL imgR P s0 Z K S),
      Core.CondTotalRefine (stepM E imgL) (stepM E imgR) (inP P) (inP P)
        (InvMW E imgL P s0 Z K S gs) s0 r0 := by
  have hsubq : ∀ pc, Dq.mem pc → P.mem pc := fun pc h => hsubc pc (hDq pc h)
  let gq : SegW E imgL imgR P s0 Z K S :=
    SegW.ofVSE' hq hbL hbR hinq (raEntry_of_entryHypE hentryq hsubq heq) heq hwq hsubq hexitq
  let gc : SegW E imgL imgR P s0 Z K S :=
    SegW.ofHotPatch Dc Drc ec Prc Guard hDc hfastc (fun l r reach heL hp hg ag l' run => by
      obtain ⟨lk, rk, runK, stR, agk, reachk, hatk, hfk⟩ := hfalsec l r reach heL hp hg ag l' run
      let gq' : SegW E imgL imgR Drc lk Z K S :=
        SegW.ofVSE' hq hbL hbR hinq
          (raEntry_of_entryHypE (entryHypE_sub reachk hsubc hentryq) hDq heq) heq
          (winOkQ_sub reachk hsubc hwq) hDq (exitHyp_sub reachk hsubc hexitq)
      refine ⟨lk, rk, runK, stR, agk, [gq'], ?_, ?_, ?_, ?_, ?_, ?_, (deadWStepHypO_sub reachk hsubc hstep).mono
          (fun _ h => mem_unionDW.mpr ⟨gq', List.mem_singleton_self _, h⟩),
        (sysHypWO_sub reachk hsubc hsys).mono
          (fun _ h => mem_unionDW.mpr ⟨gq', List.mem_singleton_self _, h⟩)⟩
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
  have hU : ∀ pc, Dq.mem pc → (unionDW [gq, gc]).mem pc :=
    fun _ h => mem_unionDW.mpr ⟨gq, List.mem_cons_self .., h⟩
  refine ⟨[gq, gc], refineMW_cond ?_ ?_ ?_ ag0 ?_ ?_ ?_ (hstep.mono hU) (hsys.mono hU)⟩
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

end NoCompiler.Deployment.RV64
