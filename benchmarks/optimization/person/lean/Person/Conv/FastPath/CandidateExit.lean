import Person.Conv.FastPath.CandidateBody
import Person.Conv.FastPath.PatchEnd
import Person.Conv.Guard.Read
import Person.Conv.Code
open NoCompiler.ISA.RV64
open NoCompiler.ISA.RV64.Rel

/-! # The candidate terminates (`hexR`)

From conv's entry `ec` of the final image: the jump to the patch (`0x10e000`), the patch and the
guard run loop-free to the body's call (`ConvGuard.patch_end`), the body returns by its own typing
and the patch's epilogue returns to conv's caller (`Person.Conv.FastPath.CandidateBody.body_reach`). -/

namespace Person.Conv.FastPath.CandidateExit
open NoCompiler NoCompiler.Machine NoCompiler.Typed NoCompiler.ISA.RV64.Typed NoCompiler.Rel NoCompiler.Rel.Replacement NoCompiler.Logic
open NoCompiler.Deployment.RV64
open NoCompiler.ISA.RV64.Rel.Replacement.Context (stepOf)
open Person.ConvHot (Drc ec)
open Person.Conv.FinalImage (cRcF)
open Person.Conv.FastPath.CandidatePre (σL σB shift)
open Person.ConvGuard (codeI DI eI runTrI EndFacts Hyp Guard)

theorem ec_jump : Person.Conv.Run.HasI cRcF ec [.jal 0 0x80c18#21] :=
  Person.Conv.FastPath.CandidateBody.hasI_of_check (by native_decide)
theorem ec_sub : Dom.sub ([(ec, 4 * 1)] : Dom) Drc := Dom.sub_of_subB (by native_decide)

/-- `codeI` is `cRcF` on `DI ⊆ Drc`, with no `ecall`. -/
theorem agI : ∀ t, inDom DI t → Drc.mem t.pc ∧ cRcF.instr t.pc = codeI.instr t.pc ∧
    codeI.instr t.pc ≠ some .ecall := by
  intro t ht
  have hsub : DI.sub Drc := Dom.sub_of_subB (by native_decide)
  have he := Person.Conv.Code.instrEqDom_sound (c := cRcF) (c' := codeI) (D := DI) (by native_decide) t ht
  refine ⟨hsub _ ht.1, he, fun h => ?_⟩
  exact noEcall_bindB Person.Conv.FinalImage.bindR Drc t ⟨hsub _ ht.1, ht.2⟩ (he.trans h)

/-- The patch's entry facts at the patch's entry, from the guard's facts. -/
theorem runPre {s : State} (hh : Hyp s) (hg : Guard s) (hsp : aligned (s.reg Reg.sp) 16)
    (hra : aligned (s.reg Reg.ra) 4) : runTrI.Pre s := by
  intro f hf
  change f ∈ Person.ConvGuard.hypT ++ [Person.ConvGuard.alignedT, .bnot Person.ConvGuard.okZeroT,
    Person.ConvGuard.spAlT, Person.ConvGuard.raAlT] ++ Person.ConvGuard.ptrAlT at hf
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with ((hf | rfl | rfl | rfl | rfl) | hf)
  · exact hh f hf
  · exact hg.1
  · simp [Tm.B, Tm.eval, V.B]; exact hg.2
  · exact Person.ConvGuard.spAl_B hsp
  · exact Person.ConvGuard.raAl_B hra
  · exact Person.ConvGuard.ptrAl_B hg.1 f hf

/-- The patch's saved `ra` (at the body's `sp + 24`, inside conv's frame) is not writable by the
    body: above its stack region, and inside the region conv's capabilities miss. -/
theorem keep_saved (T : TokEnv) {ι : Val} {F : TokFp} {s u : State}
    (hlay : ∀ c ∈ σL.entryCaps, ∀ x, c.fp ι F x → ¬ (NoCompiler.ISA.RV64.Spec.stackRegion s 2384).mem x)
    (hspLo : 2384 ≤ (s.reg Reg.sp).toNat) (husp : u.reg Reg.sp = s.reg Reg.sp + (0#64 - 96#64)) :
    ∀ i, i < 8 → ¬ ((σB.spec T).perm (shift ι, F) u).writable (u.reg 2 + 24#64 + BitVec.ofNat 64 i) := by
  intro i hi ⟨r, hr, hm⟩
  have hu2 : u.reg 2 = s.reg Reg.sp + (0#64 - 96#64) := husp
  simp only [NoCompiler.ISA.RV64.Spec.perm, Sig.spec, List.mem_append, List.mem_singleton] at hr
  rcases hr with hr | rfl
  · simp only [Sig.writeRegions, List.mem_flatMap, List.mem_filter, Person.Conv.FastPath.CandidatePre.caps_eq] at hr
    obtain ⟨c, ⟨hc, hex⟩, hrc⟩ := hr
    have hne : c ≠ Person.Conv.FastPath.CandidatePre.cSA := by
      rintro rfl; rw [Person.Conv.FastPath.CandidatePre.cSA_excl] at hex; cases hex
    have hfp : c.fp (shift ι) F (u.reg 2 + 24#64 + BitVec.ofNat 64 i) := ⟨r, hrc, hm⟩
    refine hlay c hc _ ((Person.Conv.FastPath.CandidatePre.other_congr T hc hne).1 _ |>.mpr hfp) ?_
    simp only [NoCompiler.ISA.RV64.Spec.stackRegion, Machine.Region.mem, hu2]
    bv_omega
  · simp only [NoCompiler.ISA.RV64.Spec.stackRegion, Machine.Region.mem, Person.Conv.FastPath.CandidatePre.stackB] at hm
    have : u.reg Reg.sp = u.reg 2 := rfl
    rw [this, hu2] at hm
    bv_omega

/-- **The candidate terminates** from a start `s` equal to conv's entry `l` but for `Z` (below
    `0x10f000`), with conv's typed entry facts at `l`, the guard's facts and the guard true, and
    the environment's layout: conv's caller at `0x8be18`, `sp` high, and conv's capabilities
    outside the 2384 bytes below `sp` (the candidate's frame). -/
theorem exitR (T : TokEnv) {ι : Val} {F : TokFp} {Z : Word → Prop} {l s : State}
    (he : Entry Drc ec l) (hh : Hyp l) (hg : Guard l) (hZ : ∀ y, Z y → y.toNat < 0x10f000)
    (ag : NoCompiler.ISA.RV64.Rel.Replacement.Congr.AgZ Z l s) (hra : l.reg Reg.ra = 0x8be18#64)
    (hhigh : Person.ConvGuard.SpHigh l) (hpre : σL.Pre T ι F l)
    (hrd : ∀ c ∈ σL.entryCaps, ∀ x, c.fp ι F x → ¬ Z x)
    (hlay : ∀ c ∈ σL.entryCaps, ∀ x, c.fp ι F x → ¬ (NoCompiler.ISA.RV64.Spec.stackRegion l 2384).mem x)
    (hspLo : 2384 ≤ (l.reg Reg.sp).toNat) (hspHi : (l.reg Reg.sp).toNat ≤ 2 ^ 60) :
    Core.Exec (stepOf cRcF) (inDom Drc) (fun _ => True) s := by
  -- the start: `l`'s registers, pc and liveness; its memory outside `Z`
  have hreg : ∀ r, l.reg r = s.reg r := fun r => by simpa [NoCompiler.ISA.RV64.Lowering.view] using ag.reg r rfl
  have hmem : ∀ x, ¬ Z x → l.mem x = s.mem x := fun x hx => by
    simpa [NoCompiler.ISA.RV64.Lowering.view] using ag.mem x hx
  have hpc : s.pc = ec := by
    have := ag.pc; simp [NoCompiler.ISA.RV64.Lowering.view] at this; rw [← this]; exact he.pc
  have hlive : s.exit = none := by
    have := ag.aux; simp [NoCompiler.ISA.RV64.Lowering.view] at this; rw [← this.2.2]; exact he.live
  have hpreS : σL.Pre T ι F s := Person.Conv.FastPath.CandidatePre.pre_agz T hpre hrd ag
  obtain ⟨hhS, hgiff⟩ := Person.ConvGuard.guard_reads hreg
    (fun y hy => hmem y fun hz => by have := hZ y hz; omega) hhigh hh
  have hgS : Guard s := hgiff.mp hg
  have hsp : s.reg Reg.sp = l.reg Reg.sp := (hreg _).symm
  have hraS : s.reg Reg.ra = 0x8be18#64 := (hreg _).symm.trans hra
  have hlayS : ∀ c ∈ σL.entryCaps, ∀ x, c.fp ι F x → ¬ (NoCompiler.ISA.RV64.Spec.stackRegion s 2384).mem x := by
    intro c hc x hx; have := hlay c hc x hx; simpa [NoCompiler.ISA.RV64.Spec.stackRegion, hsp] using this
  -- the run, as a `Reach` of the top-permission step out of `Drc`
  suffices hR : Reach cRcF Perm.top Drc (fun t => ¬ inDom Drc t) s from
    Core.Reach.mono (fun _ h => ⟨h, trivial⟩) (reach_iff_core_live.mp hR)
  -- `j 0x10e000`
  refine Person.Conv.Run.stepAt (k := 0) ec_jump ec_sub (by decide) (by decide) (by simp [hpc])
    hlive (NoCompiler.ISA.RV64.Rel.Lowered.instrOk_top _ _ (by decide)) ?_
  simp only [List.getElem_cons_zero, exec, Person.Conv.Run.setReg_zero, jumpTo, hpc]
  simp only [show ec + (0x80c18#21).signExtend 64 = eI by decide, show aligned eI 4 by decide,
    ite_true, NoCompiler.ISA.RV64.Reach.opt_some]
  -- the patch and the guard, to the body's call
  have hal : aligned (s.reg Reg.sp) 16 := hsp ▸ he.sp
  obtain ⟨u, run, ef⟩ := Person.ConvGuard.patch_end (s := s.setPc eI) rfl hlive
    (by simp [NoCompiler.ISA.RV64.State.setPc, NoCompiler.ISA.RV64.State.reg] at hraS ⊢; rw [hraS]; decide)
    (by simp [NoCompiler.ISA.RV64.State.setPc, NoCompiler.ISA.RV64.State.reg] at hraS ⊢; rw [hraS]; decide)
    (runPre hhS hgS hal (by show aligned (s.reg Reg.ra) 4; rw [hraS]; decide))
  refine Person.Conv.FastPath.CandidateBody.reach_of_run agI (run_iff_core.mp run) ?_
  -- the body, and the patch's epilogue
  have husp : u.reg Reg.sp = s.reg Reg.sp + (0#64 - 96#64) := ef.sp
  obtain ⟨hD8, hD, hOD, hOD2⟩ := Person.Conv.FastPath.CandidatePre.guard_iota T hpreS hgS
  have hspLoS : 2384 ≤ (s.reg Reg.sp).toNat := hsp ▸ hspLo
  have hspHiS : (s.reg Reg.sp).toNat ≤ 2 ^ 60 := hsp ▸ hspHi
  refine Person.Conv.FastPath.CandidateBody.body_reach T (ι := shift ι) (F := F) ⟨ef.pc, ef.live, ?_, ?_, ?_⟩
    (Person.Conv.FastPath.CandidatePre.pre_body T hpreS hlayS hspLoS hspHiS hD8 hD hOD hOD2 husp ef.args ef.frame
      (fun k hk => by rw [husp]; exact ef.stackArgs k hk))
    ef.ra ?_ (keep_saved T hlayS hspLoS husp)
  · rw [show u.reg Reg.ra = 0x10e078#64 from ef.ra]; exact Person.Conv.FastPath.CandidateBody.ret_out
  · rw [show u.reg Reg.ra = 0x10e078#64 from ef.ra]; decide
  · rw [husp]; unfold aligned at hal ⊢; bv_omega
  · have := ef.savedRa
    change loadVal .ld u.mem (s.reg Reg.sp + (0#64 - 96#64) + 24#64) = s.reg Reg.ra at this
    rw [show u.reg 2 = s.reg Reg.sp + (0#64 - 96#64) from husp, this]; exact hraS

end Person.Conv.FastPath.CandidateExit
