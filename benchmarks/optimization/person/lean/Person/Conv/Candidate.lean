import Person.Conv.FastPath.CandidateExit
import Person.Conv.Compose
open NoCompiler.ISA.RV64
open NoCompiler.ISA.RV64.Rel

/-! # The candidate terminates, for any caller

`Person.Conv.FastPath.CandidateExit.exitR` with conv's caller fixed at person's call site (`ra = 0x8be18`)
replaced by what the LP64 contract of `Person.Conv.Contract` gives at any call: the return address
outside the function's code (`Drc`) and 4-aligned (both in `Entry Drc ec`). The proofs are those
of `Person.Conv.FastPath.CandidateBody.epi_return` / `body_reach` and `Person.Conv.FastPath.CandidateExit.exitR`, with the concrete return
address a variable. -/

namespace Person.Conv.Candidate
open NoCompiler NoCompiler.Machine NoCompiler.Typed NoCompiler.Rel NoCompiler.Rel.Replacement NoCompiler.Logic
open NoCompiler.Deployment.RV64
open NoCompiler.ISA.RV64.Rel.Replacement.Context (stepOf)
open Person.ConvHot (Drc ec)
open Person.Conv.FinalImage (cRcF)
open Person.Conv.FastPath.CandidatePre (σL σB shift)
open Person.ConvGuard (codeI DI eI runTrI EndFacts Hyp Guard)
open Person.Conv.FastPath.CandidateBody (epi epi_has epi_sub DmB meetsB subB reach_widen reach_of_run)

/-- The patch's epilogue returns to the saved link `R`, whatever it is (4-aligned). -/
theorem epi_return {v : State} {R : Word} (hpc : v.pc = 0x10e078#64) (hlive : v.exit = none)
    (hal : aligned (v.reg 2 + 24#64) 8) (hRa : aligned R 4)
    (hra : loadVal .ld v.mem (v.reg 2 + 24#64) = R) :
    Reach cRcF Perm.top Drc (fun t => t.pc = R ∧ t.exit = none ∧
      t.reg 2 = v.reg 2 + 96 ∧ t.mem = v.mem) v := by
  have h := epi_has
  have hea : ea v 2 24#12 = v.reg 2 + 24#64 := by simp [ea]
  refine Person.Conv.Run.stepAt (k := 0) h epi_sub (by decide) (by decide) (by simp [hpc])
    hlive (NoCompiler.ISA.RV64.Rel.Lowered.instrOk_top _ _ (by decide)) ?_
  simp only [epi, List.getElem_cons_zero, exec, hea, LdOp.width, hal, ite_true, NoCompiler.ISA.RV64.Reach.opt_some]
  refine Person.Conv.Run.stepAt (k := 1) h epi_sub (by decide) (by decide)
    (by simp [NoCompiler.ISA.RV64.State.setPc, NoCompiler.ISA.RV64.State.setReg, hpc]) (by simp [NoCompiler.ISA.RV64.State.setPc, NoCompiler.ISA.RV64.State.setReg, hlive])
    (NoCompiler.ISA.RV64.Rel.Lowered.instrOk_top _ _ (by decide)) ?_
  simp only [epi, List.getElem_cons_succ, List.getElem_cons_zero, exec, NoCompiler.ISA.RV64.Reach.opt_some]
  refine Person.Conv.Run.stepAt (k := 2) h epi_sub (by decide) (by decide)
    (by simp [NoCompiler.ISA.RV64.State.setPc, NoCompiler.ISA.RV64.State.setReg, hpc]) (by simp [NoCompiler.ISA.RV64.State.setPc, NoCompiler.ISA.RV64.State.setReg, hlive])
    (NoCompiler.ISA.RV64.Rel.Lowered.instrOk_top _ _ (by decide)) ?_
  simp only [epi, List.getElem_cons_succ, List.getElem_cons_zero, exec, jumpTo]
  have hra' : loadVal .ld v.mem (v.regs 2 + 24#64) = R := by simpa [NoCompiler.ISA.RV64.State.reg] using hra
  simp (config := { decide := true }) only [NoCompiler.ISA.RV64.State.reg, NoCompiler.ISA.RV64.State.setReg, NoCompiler.ISA.RV64.State.setPc, NoCompiler.ISA.RV64.State.upd, hra',
    ite_false, ite_true]
  have address : (R + (0#12).signExtend 64) &&& ~~~1 = R := by
    rw [show (0#12 : BitVec 12).signExtend 64 = 0#64 by decide, BitVec.add_zero]
    exact NoCompiler.ISA.RV64.Typed.and_not_one_of_aligned _ hRa
  simp only [address, hRa, ite_true, NoCompiler.ISA.RV64.Reach.opt_some]
  exact Core.Reach.done ⟨rfl, hlive, rfl, rfl⟩

theorem epi_reach {v : State} {R : Word} (hpc : v.pc = 0x10e078#64) (hlive : v.exit = none)
    (hal : aligned (v.reg 2 + 24#64) 8) (hRa : aligned R 4) (hRo : ¬ Drc.mem R)
    (hra : loadVal .ld v.mem (v.reg 2 + 24#64) = R) :
    Reach cRcF Perm.top Drc (fun t => ¬ inDom Drc t) v :=
  (epi_return hpc hlive hal hRa hra).mono fun t h => by
    intro inside
    exact hRo (h.1 ▸ inside.1)

/-- `Person.Conv.FastPath.CandidateBody.body_reach` for a saved link `R` outside `Drc`. -/
theorem body_reach (T : TokEnv) {ι : Val} {F : TokFp} {u : State} {R : Word}
    (he : Entry DmB 0x10e2e0#64 u) (hpre : σB.Pre T ι F u) (hra : u.reg Reg.ra = 0x10e078#64)
    (hRa : aligned R 4) (hRo : ¬ Drc.mem R)
    (hsaved : loadVal .ld u.mem (u.reg 2 + 24#64) = R)
    (hkeep : ∀ i, i < 8 → ¬ ((σB.spec T).perm (ι, F) u).writable (u.reg 2 + 24#64 + BitVec.ofNat 64 i)) :
    Reach cRcF Perm.top Drc (fun t => ¬ inDom Drc t) u := by
  have hx := (meetsB T).frame (ι, F) u he hpre
  refine Core.Reach.trans (reach_widen subB hx) ?_
  rintro v ⟨_, hdone, hmem⟩
  rcases hdone with ⟨hlive, hpc, hpres, _⟩ | ⟨hexit, _⟩
  · have hsp : v.reg 2 = u.reg 2 := hpres 2 (by decide)
    refine epi_reach (by rw [hpc, hra]) hlive ?_ hRa hRo ?_
    · rw [hsp]
      have h16 : aligned (u.reg 2) 16 := he.sp
      have h8 : aligned (u.reg 2) 8 := by unfold aligned at *; omega
      exact Person.Conv.Run.aligned_add (o := 24) h8 (by decide) (by decide)
    · rw [hsp, ← hsaved]
      exact NoCompiler.Rel.Reorder.loadVal_congr .ld _ fun i hi => hmem _ (hkeep i hi)
  · exact .done fun ⟨_, hl⟩ => hexit hl

theorem di_drc : DI.sub Drc := Dom.sub_of_subB (by native_decide)

/-- The entry jump `j 0x10e000` at conv's entry. -/
theorem jal_at_ec : cRcF.instr ec = some (.jal 0 0x80c18#21) := by
  have h := Person.Conv.FastPath.CandidateExit.ec_jump 0 (by decide)
  simpa using h

/-- The entry jump's step, in any code with that instruction at `ec`. -/
theorem jump_step {c : Code} (hi : c.instr ec = some (.jal 0 0x80c18#21)) {s : State}
    (hpc : s.pc = ec) (hlive : s.exit = none) : stepOf c s (s.setPc eI) := by
  refine .exec hlive (by rw [hpc]; exact hi) (NoCompiler.ISA.RV64.Rel.Lowered.instrOk_top _ _ (by decide)) ?_
  simp only [exec, Person.Conv.Run.setReg_zero, jumpTo, hpc]
  simp only [show ec + (0x80c18#21).signExtend 64 = eI by decide, show aligned eI 4 by decide,
    ite_true]

theorem det_of_noEcall {c : Code} {D : Dom} (hne : ∀ u, inDom D u → c.instr u.pc ≠ some .ecall) :
    Core.Det (stepOf c) (inDom D) := by
  intro s a b hin ha hb
  cases ha with
  | exec _ hi _ he =>
    cases hb with
    | exec _ hi' _ he' => rw [hi] at hi'; cases hi'; rw [he] at he'; cases he'; rfl
    | sys _ hi' _ _ => exact absurd hi' (hne s hin)
  | sys _ hi _ _ => exact absurd hi (hne s hin)

theorem noEcallR : ∀ u, inDom Drc u → cRcF.instr u.pc ≠ some .ecall :=
  NoCompiler.ISA.RV64.Rel.Replacement.Context.noEcallDom_sound (by native_decide)

/-- From conv's entry with the guard true, the candidate passes the jump, the patch and the guard
    to the body's entry `u` (`EndFacts`). -/
theorem to_body {s : State} (he : Entry Drc ec s) (hh : Hyp s) (hg : Guard s) :
    ∃ u, Core.Steps (stepOf cRcF) (inDom Drc) s u ∧ EndFacts s u := by
  have hRo : ¬ Drc.mem (s.reg Reg.ra) := he.ret
  obtain ⟨u, run, ef⟩ := Person.ConvGuard.patch_end (s := s.setPc eI) rfl he.live
    (by simp only [NoCompiler.ISA.RV64.State.setPc, NoCompiler.ISA.RV64.State.reg] at hRo ⊢; exact fun h => hRo (di_drc _ h))
    (by simpa [NoCompiler.ISA.RV64.State.setPc, NoCompiler.ISA.RV64.State.reg] using he.retAligned)
    (Person.Conv.FastPath.CandidateExit.runPre hh hg he.sp he.retAligned)
  have patchSteps : Core.Steps (stepOf cRcF) (inDom Drc) (s.setPc eI) u := by
    have r := run_iff_core.mp run
    clear ef run
    generalize s.setPc eI = s0 at r ⊢
    induction r with
    | done _ => exact .refl _
    | step hin st _ ih =>
      obtain ⟨hD, hc, _⟩ := Person.Conv.FastPath.CandidateExit.agI _ hin
      exact .step ⟨hD, hin.2⟩ (Person.Conv.Compose.step_code hc.symm st) ih
  have hin : inDom Drc s := ⟨by rw [he.pc]; exact Person.ConvHot.dc_drc _ (by decide), he.live⟩
  exact ⟨u, .step hin (jump_step jal_at_ec he.pc he.live) patchSteps,
    ⟨ef.pc, ef.live, ef.ra, ef.sp, ef.args, ef.frame, ef.stackArgs, ef.savedRa⟩⟩

/-- **The candidate terminates** from conv's entry, for any caller: `Person.Conv.FastPath.CandidateExit.exitR` without
    `ra = 0x8be18` (the entry's return address is outside `Drc` and aligned, `Entry`). -/
theorem exitR (T : TokEnv) {ι : Val} {F : TokFp} {Z : Word → Prop} {l s : State}
    (he : Entry Drc ec l) (hh : Hyp l) (hg : Guard l) (hZ : ∀ y, Z y → y.toNat < 0x10f000)
    (ag : NoCompiler.ISA.RV64.Rel.Replacement.Congr.AgZ Z l s)
    (hhigh : Person.ConvGuard.SpHigh l) (hpre : σL.Pre T ι F l)
    (hrd : ∀ c ∈ σL.entryCaps, ∀ x, c.fp ι F x → ¬ Z x)
    (hlay : ∀ c ∈ σL.entryCaps, ∀ x, c.fp ι F x → ¬ (NoCompiler.ISA.RV64.Spec.stackRegion l 2384).mem x)
    (hspLo : 2384 ≤ (l.reg Reg.sp).toNat) (hspHi : (l.reg Reg.sp).toNat ≤ 2 ^ 60) :
    Core.Exec (stepOf cRcF) (inDom Drc) (fun _ => True) s := by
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
  have hraS : s.reg Reg.ra = l.reg Reg.ra := (hreg _).symm
  have hRo : ¬ Drc.mem (s.reg Reg.ra) := hraS ▸ he.ret
  have hRa : aligned (s.reg Reg.ra) 4 := hraS ▸ he.retAligned
  have hlayS : ∀ c ∈ σL.entryCaps, ∀ x, c.fp ι F x → ¬ (NoCompiler.ISA.RV64.Spec.stackRegion s 2384).mem x := by
    intro c hc x hx; have := hlay c hc x hx; simpa [NoCompiler.ISA.RV64.Spec.stackRegion, hsp] using this
  suffices hR : Reach cRcF Perm.top Drc (fun t => ¬ inDom Drc t) s from
    Core.Reach.mono (fun _ h => ⟨h, trivial⟩) (reach_iff_core_live.mp hR)
  refine Person.Conv.Run.stepAt (k := 0) Person.Conv.FastPath.CandidateExit.ec_jump Person.Conv.FastPath.CandidateExit.ec_sub
    (by decide) (by decide) (by simp [hpc]) hlive (NoCompiler.ISA.RV64.Rel.Lowered.instrOk_top _ _ (by decide)) ?_
  simp only [List.getElem_cons_zero, exec, Person.Conv.Run.setReg_zero, jumpTo, hpc]
  simp only [show ec + (0x80c18#21).signExtend 64 = eI by decide, show aligned eI 4 by decide,
    ite_true, NoCompiler.ISA.RV64.Reach.opt_some]
  have hal : aligned (s.reg Reg.sp) 16 := hsp ▸ he.sp
  obtain ⟨u, run, ef⟩ := Person.ConvGuard.patch_end (s := s.setPc eI) rfl hlive
    (by simp only [NoCompiler.ISA.RV64.State.setPc, NoCompiler.ISA.RV64.State.reg] at hRo ⊢; exact fun h => hRo (di_drc _ h))
    (by simpa [NoCompiler.ISA.RV64.State.setPc, NoCompiler.ISA.RV64.State.reg] using hRa)
    (Person.Conv.FastPath.CandidateExit.runPre hhS hgS hal hRa)
  refine reach_of_run Person.Conv.FastPath.CandidateExit.agI (run_iff_core.mp run) ?_
  have husp : u.reg Reg.sp = s.reg Reg.sp + (0#64 - 96#64) := ef.sp
  obtain ⟨hD8, hD, hOD, hOD2⟩ := Person.Conv.FastPath.CandidatePre.guard_iota T hpreS hgS
  have hspLoS : 2384 ≤ (s.reg Reg.sp).toNat := hsp ▸ hspLo
  have hspHiS : (s.reg Reg.sp).toNat ≤ 2 ^ 60 := hsp ▸ hspHi
  refine body_reach T (ι := shift ι) (F := F) ⟨ef.pc, ef.live, ?_, ?_, ?_⟩
    (Person.Conv.FastPath.CandidatePre.pre_body T hpreS hlayS hspLoS hspHiS hD8 hD hOD hOD2 husp ef.args ef.frame
      (fun k hk => by rw [husp]; exact ef.stackArgs k hk))
    ef.ra hRa hRo ?_ (Person.Conv.FastPath.CandidateExit.keep_saved T hlayS hspLoS husp)
  · rw [show u.reg Reg.ra = 0x10e078#64 from ef.ra]; exact Person.Conv.FastPath.CandidateBody.ret_out
  · rw [show u.reg Reg.ra = 0x10e078#64 from ef.ra]; decide
  · rw [husp]; unfold aligned at hal ⊢; bv_omega
  · have := ef.savedRa
    change loadVal .ld u.mem (s.reg Reg.sp + (0#64 - 96#64) + 24#64) = s.reg Reg.ra at this
    rw [show u.reg 2 = s.reg Reg.sp + (0#64 - 96#64) from husp, this]

#print axioms exitR

end Person.Conv.Candidate
