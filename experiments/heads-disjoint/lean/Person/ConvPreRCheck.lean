import Person.ConvPreR
import Person.ConvE2E
import Person.Conv.FinalImage
import NoCompiler.Rel.Reorder.Prelude
open NoCompiler.ISA.RV64
open NoCompiler.ISA.RV64.Rel

/-! The candidate's entry and packing prelude, composed over the final image. -/
namespace Person.ConvReorder
open NoCompiler NoCompiler.Rel NoCompiler.Rel.Gen NoCompiler.ISA.RV64.Rel.Gen NoCompiler.Rel.Reorder
open Person.ConvHot (Drc)
open Person.Conv.FinalImage (cRcF)
open Person.Fast.PairCellRightSegment (spec)

local notation "mach" => NoCompiler.ISA.RV64.Rel.Lowered.machU Person.RqContract.u
local notation "stepR" => NoCompiler.ISA.RV64.Rel.Replacement.Context.stepOf cRcF

/-- Save words are expressed relative to the block's `sp`, which is 2384
bytes below the entry `sp` used by `BCI.keepR`. -/
private def savedFact (k : Tm × Tm) : Tm :=
  match k.1 with
  | .rop .sub (.var 2) (.lit c) =>
    eqT (.ld .ld preRS.preC.memL (.rop .add (.var 2) (.lit (2384#64 - c)))) k.2
  | _ => .blit false

private def entryExit : Cut := { preRS.preC with
  facts := preRS.preC.facts ++ BCI.keepR.map savedFact }

private def savedRegs : List Reg := [8, 9, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27]

private def savePins : List (Reg × Tm) :=
  savedRegs.map fun r => (r, .var r.val)

/-- The entry stage pins the callee-saved registers needed by the additional
exit facts. -/
def preRBWithSaves : Spec := { preRB with
  C := { preRB.C with regsL := preRB.C.regsL ++ savePins, regsR := preRB.C.regsR ++ savePins }
  exitC := some entryExit }

private theorem pins_sound {w0 : Nat → Word} {s : State}
    (savedValues : ∀ k ∈ BCI.keepR, k.2.W (env0 w0) = k.2.W (Gen.entryEnv (M := NoCompiler.ISA.RV64.Rel.Lowered.mach) s)) :
    ∀ r ∈ savedRegs, s.reg r = w0 r.val := by
  have checked : savedRegs.all
      (fun r => BCI.keepR.any fun k => k.2 == .var r.val) = true := by decide +kernel
  intro r member
  obtain ⟨k, hk, hv⟩ := List.any_eq_true.mp (List.all_eq_true.mp checked r member)
  have same := savedValues k hk
  rw [beq_iff_eq.mp hv, Tm.W_var, Tm.W_var] at same
  change w0 r.val = Gen.regN (M := NoCompiler.ISA.RV64.Rel.Lowered.mach) s r.val at same
  unfold Gen.regN at same
  simp only [ite_eq_left r.isLt] at same
  change w0 r.val = Rel.regN s r.val at same
  simpa [Rel.regN, r.isLt] using same.symm

private theorem preRBWithSaves_inv {s : State} {w0 : Nat → Word}
    (values : ∀ r ∈ savedRegs, s.reg r = w0 r.val)
    (entry : preRB.Inv mach NoCompiler.ISA.RV64.Rel.Lowered.isa w0 1 0 s) :
    preRBWithSaves.Inv mach NoCompiler.ISA.RV64.Rel.Lowered.isa w0 1 0 s := by
  obtain ⟨ρ, cut, ret, funs, regs, rank, bound, buffer⟩ := entry
  have pins : ∀ q ∈ savePins, (NoCompiler.ISA.RV64.Rel.Lowered.machU Person.RqContract.u).reg s q.1.val = q.2.W ρ := by
    intro q hq
    obtain ⟨r, member, rfl⟩ := List.mem_map.mp hq
    simp only [Tm.W_var]
    change Rel.regN s r.val = ρ.w r.val
    rw [regs _ r.isLt]
    simpa [Rel.regN, r.isLt] using values r member
  refine ⟨ρ, ?_, ret, funs, regs, rank, bound, buffer⟩
  obtain ⟨pcL, pcR, liveL, liveR, auxL, auxR, regL, regR, memL, memR, facts⟩ := cut
  refine ⟨pcL, pcR, liveL, liveR, auxL, auxR, ?_, ?_, memL, memR, facts⟩
  · intro q hq
    rcases List.mem_append.mp hq with h | h
    · exact regL q h
    · exact pins q h
  · intro q hq
    rcases List.mem_append.mp hq with h | h
    · exact regR q h
    · exact pins q h

private theorem savedFact_shape (k : Tm × Tm) (hk : k ∈ BCI.keepR) :
    ∃ c : Word, k.1 = .rop .sub (.var 2) (.lit c) := by
  have checked : Person.ConvE2E.keptShape BCI.keepR = true := by decide +kernel
  unfold Person.ConvE2E.keptShape at checked
  have h := List.all_eq_true.mp checked k hk
  split at h
  · rename_i c shape
    exact ⟨c, shape⟩
  · cases h

/-- A checked entry exit supplies the actual save words and the packing
prelude's original invariant. -/
theorem preR_entry_of_check {decEntry : Path → Tm → Option Bool} (entrySound : DecSound decEntry)
    (entryCheck : preRBWithSaves.check NoCompiler.ISA.RV64.Rel.Lowered.isa decEntry cRcF Drc = true)
    {w0 : Nat → Word} {s sf : State} {n : Nat} (wb : WB s w0)
    (savedValues : ∀ k ∈ BCI.keepR, k.2.W (env0 w0) = k.2.W (Gen.entryEnv (M := NoCompiler.ISA.RV64.Rel.Lowered.mach) s))
    (entry : preRB.Inv mach NoCompiler.ISA.RV64.Rel.Lowered.isa w0 1 0 s)
    (run : Core.Run.N stepR (inDom Drc) n s sf) :
    ∃ u k, k < n ∧ Core.Run.N stepR (inDom Drc) k u sf ∧
      Core.Steps stepR (inDom Drc) s u ∧
      (∀ x, ¬ preRB.WZ NoCompiler.ISA.RV64.Rel.Lowered.isa w0 x → u.mem x = s.mem x) ∧
      preRS.Inv mach NoCompiler.ISA.RV64.Rel.Lowered.isa w0 1 0 u ∧ Person.ConvE2E.KeptR s u := by
  have calls : CallsOk mach NoCompiler.ISA.RV64.Rel.Lowered.isa.ra (preRBWithSaves.cfg NoCompiler.ISA.RV64.Rel.Lowered.isa cRcF Drc) := by
    intro call member
    change call ∈ [] at member
    simp at member
  obtain ⟨u, k, hk, suffix, steps, frame, -, -, done⟩ :=
    spec_seg (NoCompiler.ISA.RV64.Rel.Lowered.symU Person.RqContract.u) entrySound entryCheck calls w0 1 0 s n sf
      (preRBWithSaves_inv (pins_sound savedValues) entry) (by decide) run
  obtain ⟨-, -, exits⟩ := done rfl
  obtain ⟨ρ, cut, ufun, regs, bufs⟩ := exits entryExit rfl
  have original : CutHolds (M := mach) NoCompiler.ISA.RV64.Rel.Lowered.isa.ra preRS.preC ρ (ρ.w NoCompiler.ISA.RV64.Rel.Lowered.isa.ra) u u :=
    ⟨cut.1, cut.2.1, cut.2.2.1, cut.2.2.2.1, cut.2.2.2.2.1,
      cut.2.2.2.2.2.1, cut.2.2.2.2.2.2.1, cut.2.2.2.2.2.2.2.1,
      cut.2.2.2.2.2.2.2.2.1, cut.2.2.2.2.2.2.2.2.2.1,
      fun f hf => cut.2.2.2.2.2.2.2.2.2.2 f (List.mem_append_left _ hf)⟩
  have ret : (NoCompiler.ISA.RV64.Rel.Lowered.machU Person.RqContract.u).retOk (ρ.w NoCompiler.ISA.RV64.Rel.Lowered.isa.ra) := by
    obtain ⟨ρs, -, hret, -, hws, -⟩ := entry
    rw [regs _ (NoCompiler.ISA.RV64.Rel.Lowered.symU Person.RqContract.u).ra_lt,
      ← hws _ (NoCompiler.ISA.RV64.Rel.Lowered.symU Person.RqContract.u).ra_lt]
    exact hret
  refine ⟨u, k, hk, suffix, steps, fun x hx => frame x (by simp [Spec.addrs, preRBWithSaves, preRB]) hx,
    Spec.inv_of_preC (S := preRS) (by decide +kernel) rfl (by decide) (by decide)
      original ret ufun regs bufs, ?_⟩
  intro arg member
  obtain ⟨c, shape⟩ := savedFact_shape arg member
  have pred := cut.2.2.2.2.2.2.2.2.2.2 (savedFact arg)
    (List.mem_append_right _ (List.mem_map_of_mem member))
  unfold savedFact at pred
  rw [shape] at pred
  change (eqT (.ld .ld preRS.preC.memL (.rop .add (.var 2) (.lit (2384#64 - c)))) arg.2).B ρ = true at pred
  rw [NoCompiler.Rel.Reorder.eqT_B, beq_iff_eq, Tm.W_ld, Tm.W_rop, Tm.W_var, Tm.W_lit, evalR] at pred
  have memory : u.mem = preRS.preC.memL.M ρ := original.2.2.2.2.2.2.2.2.1
  have sp : ρ.w 2 = (Gen.entryEnv (M := NoCompiler.ISA.RV64.Rel.Lowered.mach) s).w 2 - 2384#64 := by
    rw [regs 2 (by decide)]
    exact wb.1
  have addr : ρ.w 2 + (2384#64 - c) = arg.1.W (Gen.entryEnv (M := NoCompiler.ISA.RV64.Rel.Lowered.mach) s) := by
    rw [sp, shape, Tm.W_rop, Tm.W_var, Tm.W_lit]
    change _ = (Gen.entryEnv (M := NoCompiler.ISA.RV64.Rel.Lowered.mach) s).w 2 - c
    bv_omega
  have pure : Reorder.Tm.pure 32 arg.2 = true := by
    have chk : BCI.keepR.all (fun k => Reorder.Tm.pure 32 k.2) = true := by decide +kernel
    exact List.all_eq_true.mp chk arg member
  have val : arg.2.W ρ = arg.2.W (env0 w0) := by
    unfold Tm.W
    rw [pure_eval (ρ := ρ) (ρ' := env0 w0) regs arg.2 pure]
  rw [← memory, addr, val, savedValues _ member] at pred
  have result := congrArg BitVec.toNat pred
  rwa [show loadVal .ld u.mem (arg.1.W (Gen.entryEnv (M := NoCompiler.ISA.RV64.Rel.Lowered.mach) s)) =
    BitVec.ofNat 64 (readLE u.mem (arg.1.W (Gen.entryEnv (M := NoCompiler.ISA.RV64.Rel.Lowered.mach) s)) 8) from rfl,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Machine.readLE_lt _ _ 8)] at result

/-- The first stage writes the saved registers. The packing phase's zone ends
at the lowest save slot and therefore preserves all of these words. -/
theorem preRS_kept {s u v : State} {w0 : Nat → Word} (wb : WB s w0)
    (saved : Person.ConvE2E.KeptR s u)
    (frame : ∀ x, ¬ preRS.WZ NoCompiler.ISA.RV64.Rel.Lowered.isa w0 x → v.mem x = u.mem x) :
    Person.ConvE2E.KeptR s v := by
  have apart : (BCI.keepR.all fun k => outZoneT (bindT BCI.bind 2)
      preRS.wz preRS.wzh k.1 8) = true := by decide +kernel
  exact Person.ConvE2E.kept_stable
    (Out := preRS.WZ NoCompiler.ISA.RV64.Rel.Lowered.isa w0) (fun k hk x hx hw => by
      have h := outZoneT_sound (List.all_eq_true.1 apart k hk)
        (Gen.entryEnv (M := NoCompiler.ISA.RV64.Rel.Lowered.mach) s) hx
      unfold Spec.WZ at hw
      rw [Person.ConvE2E.sp_of_WB wb] at hw
      exact h hw) saved frame

/-- After the candidate's entry and packing phases, the remaining run starts
at rank zero. The endpoint memory frame retains both phases' write bounds. -/
theorem preR_head_of_checks {decEntry decPack : Path → Tm → Option Bool}
    (entrySound : DecSound decEntry) (packSound : DecSound decPack)
    (entryCheck : preRBWithSaves.check NoCompiler.ISA.RV64.Rel.Lowered.isa decEntry cRcF Drc = true)
    (packCheck : preRS.check NoCompiler.ISA.RV64.Rel.Lowered.isa decPack cRcF Drc = true)
    {w0 : Nat → Word} {s sf : State} {n : Nat} (wb : WB s w0)
    (savedValues : ∀ k ∈ BCI.keepR, k.2.W (env0 w0) = k.2.W (Gen.entryEnv (M := NoCompiler.ISA.RV64.Rel.Lowered.mach) s))
    (entry : preRB.Inv mach NoCompiler.ISA.RV64.Rel.Lowered.isa w0 1 0 s)
    (run : Core.Run.N stepR (inDom Drc) n s sf) :
    ∃ v m N, m < n ∧ Core.Run.N stepR (inDom Drc) m v sf ∧
      Core.Steps stepR (inDom Drc) s v ∧
      (∀ x, ¬ spec.Z NoCompiler.ISA.RV64.Rel.Lowered.isa w0 x → v.mem x = s.mem x) ∧
      0 < N ∧ spec.Inv mach NoCompiler.ISA.RV64.Rel.Lowered.isa w0 N 0 v ∧ Person.ConvE2E.KeptR s v := by
  have packCalls : CallsOk mach NoCompiler.ISA.RV64.Rel.Lowered.isa.ra (preRS.cfg NoCompiler.ISA.RV64.Rel.Lowered.isa cRcF Drc) := by
    intro call member
    change call ∈ [] at member
    simp at member
  obtain ⟨u, k, hk, suffix, firstSteps, entryFrame, pack, saved⟩ :=
    preR_entry_of_check entrySound entryCheck wb savedValues entry run
  obtain ⟨v, m, N, hm, tail, packing, packFrame, countdown, head⟩ :=
    prelude_head (P := preRS) (S := spec) (NoCompiler.ISA.RV64.Rel.Lowered.symU Person.RqContract.u) packSound packCheck packCalls
      rfl rfl rfl (by decide +kernel) rfl (by decide) (by decide) w0 pack suffix
  refine ⟨v, m, N, Nat.lt_trans hm hk, tail, firstSteps.trans packing, ?_, countdown, head, preRS_kept wb saved packFrame⟩
  intro x outside
  exact (packFrame x (fun h => outside (zoneR_mono
    (by decide : preRS.wz ≤ spec.zone) (by decide : preRS.wzh ≤ spec.zoneHi)
    (by decide : spec.zone + spec.zoneHi < 2 ^ 64) h))).trans (entryFrame x outside)

end Person.ConvReorder

namespace Person.Fast.PairCellRightSegment
open NoCompiler NoCompiler.Rel NoCompiler.Rel.Gen NoCompiler.ISA.RV64.Rel.Gen NoCompiler.Rel.Reorder

/-- Every state represented by this right nest has the second output-cell
pointer below the stack. -/
theorem lane1_reg_below_sp {v : State} {w0 : Nat → Word} {N k : Nat}
    (inv : spec.Inv (NoCompiler.ISA.RV64.Rel.Lowered.machU Person.RqContract.u) NoCompiler.ISA.RV64.Rel.Lowered.isa w0 N k v) :
    (v.reg 23).toNat < (v.reg 2).toNat := by
  obtain ⟨ρ, cut, -, -, -, -⟩ := inv
  have facts : Person.Fast.PairCellRightFrame.path.Holds ρ := by
    apply factsPath_holds
    exact cut.2.2.2.2.2.2.2.2.2.2
  have dest := cut.2.2.2.2.2.2.1
    (23, .rop .add
      (.rop .add (.rop .add (.var 29) (.rop .mul (.var 40) (.var 30)))
        (.rop .mul (.lit 2) (.var 39))) (.lit 1)) (by decide +kernel)
  change v.reg 23 = _ at dest
  have sp := cut.2.2.2.2.2.2.1 (2, .var 2) (by decide +kernel)
  change v.reg 2 = ρ.w 2 at sp
  have below := Person.Fast.PairCellRightFrame.storeAddr_below_sp facts (1 : Fin 2)
  rw [dest, sp]
  simp only [PairCellRightFrame.storeAddr, PairCellRightFrame.evenStore, Tm.W_rop,
    Tm.W_var, Tm.W_lit, evalR] at below ⊢
  change (ρ.w 29 + 2#64 * ρ.w 39 + ρ.w 40 * ρ.w 30 + 1#64).toNat < _ at below
  change (ρ.w 29 + ρ.w 40 * ρ.w 30 + 2#64 * ρ.w 39 + 1#64).toNat < _
  have reorder : ρ.w 29 + ρ.w 40 * ρ.w 30 + 2#64 * ρ.w 39 =
      ρ.w 29 + 2#64 * ρ.w 39 + ρ.w 40 * ρ.w 30 := by ac_rfl
  rw [reorder]
  exact below

end Person.Fast.PairCellRightSegment

namespace Person.ConvReorder
open NoCompiler NoCompiler.Rel NoCompiler.Rel.Gen NoCompiler.ISA.RV64.Rel.Gen NoCompiler.Rel.Reorder

/-- The entry cut requires the output range to end below the block frame.
The typed layout instead requires disjointness from the frame. -/
theorem preRB_output_geometry {s : State} {w0 : Nat → Word}
    (entry : preRB.Inv (NoCompiler.ISA.RV64.Rel.Lowered.machU Person.RqContract.u) NoCompiler.ISA.RV64.Rel.Lowered.isa w0 1 0 s) :
    let sp := s.reg 2
    let inputShape := s.reg 13
    let outputShape := loadVal .ld s.mem (sp + 8#64)
    let output := loadVal .ld s.mem (sp + 16#64)
    let height := loadVal .lw s.mem (inputShape + 8#64)
    let width := loadVal .lw s.mem (inputShape + 12#64)
    let channels := loadVal .lw s.mem (outputShape + 16#64)
    (output + height * width * channels).toNat ≤ (sp - 2384#64).toNat := by
  obtain ⟨ρ, cut, -, -, -, -⟩ := entry
  have regs := cut.2.2.2.2.2.2.1
  have facts := cut.2.2.2.2.2.2.2.2.2.2
  have memory : s.mem = ρ.m 1 := cut.2.2.2.2.2.2.2.2.1
  have sp := regs (2, .rop .add (.var 2) (.lit 2384)) (by decide +kernel)
  have inShape := regs (13, .var 37) (by decide +kernel)
  change s.reg 2 = ρ.w 2 + 2384#64 at sp
  change s.reg 13 = ρ.w 37 at inShape
  have sp' : ρ.w 2 = s.reg 2 - 2384#64 := by bv_omega
  have outputFact := facts (.br .beq (.ld .ld (.mvar 1) (.rop .add (.var 2) (.lit 0x960))) (.var 29))
    (by decide +kernel)
  have hFact := facts (.br .beq (.ld .lw (.mvar 1) (.rop .add (.var 37) (.lit 8))) (.var 3))
    (by decide +kernel)
  have wFact := facts (.br .beq (.ld .lw (.mvar 1) (.rop .add (.var 37) (.lit 12))) (.var 4))
    (by decide +kernel)
  have channelsFact := facts (.br .beq (.ld .lw (.mvar 1) (.rop .add
      (.ld .ld (.mvar 1) (.rop .add (.var 2) (.lit 0x958))) (.lit 0x10))) (.var 30))
    (by decide +kernel)
  simp only [Tm.B_br, Tm.W_ld, Tm.M_mvar, Tm.W_rop, Tm.W_var, Tm.W_lit, evalR, evalBr,
    beq_iff_eq, ← memory, sp', ← inShape] at outputFact hFact wFact channelsFact
  have address16 : s.reg 2 - 2384#64 + 0x960#64 = s.reg 2 + 16#64 := by bv_omega
  have address8 : s.reg 2 - 2384#64 + 0x958#64 = s.reg 2 + 8#64 := by bv_omega
  change loadVal .ld s.mem (s.reg 2 - 2384#64 + 0x960#64) = ρ.w 29 at outputFact
  change loadVal .lw s.mem (s.reg 13 + 8#64) = ρ.w 3 at hFact
  change loadVal .lw s.mem (s.reg 13 + 12#64) = ρ.w 4 at wFact
  change loadVal .lw s.mem (loadVal .ld s.mem (s.reg 2 - 2384#64 + 0x958#64) + 16#64) =
    ρ.w 30 at channelsFact
  rw [address16] at outputFact
  rw [address8] at channelsFact
  have below := facts (.bnot (.br .bltu (.var 2) (.rop .add (.var 29)
    (.rop .mul (.rop .mul (.var 3) (.var 4)) (.var 30))))) (by decide +kernel)
  simp only [Tm.B_bnot, Tm.B_br, Tm.W_rop, Tm.W_var, evalR, evalBr,
    Bool.not_eq_true', BitVec.ult] at below
  exact (by
    dsimp only
    rw [outputFact, hFact, wFact, channelsFact, ← sp']
    exact Nat.le_of_not_gt (of_decide_eq_false below))

end Person.ConvReorder
