import Person.Conv.Original.Exit
import Person.Program.Caller.Provenance
import Person.Conv.FastPath.CandidateExit
open NoCompiler.ISA.RV64.Rel

/-! Apply the checked convolution contracts to the actual two saved words of
its caller. This establishes the frame through the convolution itself and
keeps the older ConvEval prefix as a separate interval. -/
namespace Person.Program.Caller.ConvFrame
open NoCompiler NoCompiler.Rel NoCompiler.Typed NoCompiler.ISA.RV64.Typed NoCompiler.Logic
open Person.Conv.FastPath.CandidatePre (σL σB shift)
open Person.ConvHot (Drc ec)
open Person.Conv.FinalImage (cLc cRcF)
open Person.Program.Caller.Provenance

set_option maxRecDepth 12000
set_option maxHeartbeats 2500000

/-- The output extent in the existing typed convolution valuation. -/
def output (ι : Val) : Region := ⟨BitVec.ofInt 64 (ι 10), (ι 18).toNat⟩

private theorem originalWrites (ι : Val) (F : TokFp) :
    σL.writeRegions ι F = [output ι] := by
  simp [σL, Person.Conv.FinalImage.σL, Export.conv_orig_rq_typed.sig_conv_orig, Sig.writeRegions,
    Sig.entryCaps, Cap.exclusive, Cap.regions, BytesCap.region, output,
    Constr.eval, IExpr.eval]

private theorem bodyWrites (ι : Val) (F : TokFp) :
    σB.writeRegions (shift ι) F = [output ι] := by
  rw [show σB.writeRegions (shift ι) F = σL.writeRegions (shift ι) F by
    unfold Sig.writeRegions
    rw [Person.Conv.FastPath.CandidatePre.caps_eq],
    originalWrites]
  have h0 := Person.Conv.FastPath.CandidatePre.shift_other (ι := ι) (x := 10) (by decide)
  have h1 := Person.Conv.FastPath.CandidatePre.shift_other (ι := ι) (x := 18) (by decide)
  simp only [output, h0, h1]

/-- Placement below the convolution stack also excludes the caller's
sixteen-byte save window. The bounds are natural-address bounds. -/
theorem output_misses_save_window {s : State} {ι : Val}
    (below : (output ι).base.toNat + (output ι).size ≤ (s.reg 2).toNat)
    (top : (s.reg 2).toNat + 320 ≤ 2 ^ 64) :
    ∀ i < 16, ¬ (output ι).mem (s.reg 2 + 304 + BitVec.ofNat 64 i) := by
  intro i hi within
  let addr := s.reg 2 + 304 + BitVec.ofNat 64 i
  have b304 : (s.reg 2).toNat + 304 < 2 ^ 64 := by omega
  have bi : i < 2 ^ 64 := by omega
  have bai : (s.reg 2).toNat + 304 + i < 2 ^ 64 := by omega
  have addrNat : addr.toNat = (s.reg 2).toNat + 304 + i := by
    have n304 : (304 : Word).toNat = 304 := by decide
    simp only [addr, BitVec.toNat_add, n304, BitVec.toNat_ofNat, Nat.mod_eq_of_lt bi,
      Nat.mod_eq_of_lt b304, Nat.mod_eq_of_lt bai]
  have order : (output ι).base ≤ addr := BitVec.le_def.mpr (by rw [addrNat]; omega)
  change (addr - (output ι).base).toNat < (output ι).size at within
  rw [BitVec.toNat_sub_of_le order, addrNat] at within
  omega

/-- The original convolution restores the caller stack pointer and preserves
the ConvEval slots using its checked permission, for every actual run. -/
theorem original_preserves_window (T : TokEnv) {ι : Val} {F : TokFp} {s t : State}
    (entry : Entry Drc ec s) (pre : σL.Pre T ι F s)
    (outputDisjoint : ∀ i < 16, ¬ (output ι).mem (s.reg 2 + 304 + BitVec.ofNat 64 i))
    (run : Core.Run (NoCompiler.ISA.RV64.Rel.Replacement.Context.stepOf cLc) (inDom Drc) s t)
    (live : t.exit = none) :
    t.pc = s.reg 1 ∧ t.reg 2 = s.reg 2 ∧
      ∀ i < 16, t.mem (s.reg 2 + 304 + BitVec.ofNat 64 i) =
        s.mem (s.reg 2 + 304 + BitVec.ofNat 64 i) := by
  have typed := Person.Conv.Original.Exit.execDone T (a := (ι, F)) entry pre
  let P := (σL.spec T).perm (ι, F) s
  have checkedFrame : Core.Exec (Step cLc P) (inDom Drc) (fun v =>
      (σL.spec T).Done (ι, F) s v ∧ ∀ x, ¬ P.writable x → v.mem x = s.mem x) s :=
    Core.Reach.mono (fun _ ⟨⟨outside, done⟩, frame⟩ => ⟨outside, done, frame⟩)
      (reach_iff_core_live.mp (Reach.frame (reach_iff_core_live.mpr typed)))
  have post := Core.Exec.run_all (fun _ _ _ a b => a.restrict b) checkedFrame t run
  rcases post with ⟨returned | exited, frame⟩
  · refine ⟨returned.2.1, returned.2.2.1 2 (by decide), ?_⟩
    intro i hi
    apply frame
    rintro ⟨r, writable, hit⟩
    change r ∈ σL.writeRegions ι F ++ [Spec.stackRegion s σL.stack] at writable
    rcases List.mem_append.mp writable with hr | hr
    · rw [originalWrites] at hr
      obtain rfl := List.mem_singleton.mp hr
      exact outputDisjoint i hi hit
    · obtain rfl := List.mem_singleton.mp hr
      rw [Person.Conv.FastPath.CandidatePre.stackL] at hit
      change (s.reg 2 + 304 + BitVec.ofNat 64 i - (s.reg 2 - 352)).toNat < 352 at hit
      have small : (BitVec.ofNat 64 i).toNat < 16 := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2 ^ 64)]
        exact hi
      bv_omega
  · exact (exited.1 live).elim

/-- The patch and its checked body preserve the ConvEval slots through the
body's return. The patch saves its own link below, in its separate frame. -/
theorem candidate_body_preserves_window (T : TokEnv) {ι : Val} {F : TokFp} {s u t : State}
    (patch : Person.ConvGuard.EndFacts s u)
    (entry : Entry Person.Conv.FastPath.CandidateBody.DmB 0x10e2e0 u) (pre : σB.Pre T (shift ι) F u)
    (outputDisjoint : ∀ i < 16, ¬ (output ι).mem (s.reg 2 + 304 + BitVec.ofNat 64 i))
    (run : Core.Run (NoCompiler.ISA.RV64.Rel.Replacement.Context.stepOf cRcF) (inDom Person.Conv.FastPath.CandidateBody.DmB) u t)
    (live : t.exit = none) :
    t.pc = 0x10e078 ∧ t.reg 2 = s.reg 2 - 96 ∧
      ∀ i < 16, t.mem (s.reg 2 + 304 + BitVec.ofNat 64 i) =
        s.mem (s.reg 2 + 304 + BitVec.ofNat 64 i) := by
  have typed := (Person.Conv.FastPath.CandidateBody.meetsB T).frame (shift ι, F) u entry pre
  have post := Core.Exec.run_all (fun _ _ _ a b => a.restrict b)
    (exec_iff_core_live.mp typed) t run
  rcases post with ⟨returned | exited, frame⟩
  · have sp : u.reg 2 = s.reg 2 - 96 := by
      have h := patch.sp
      change u.reg 2 = s.reg 2 + (0#64 - 96#64) at h
      bv_omega
    have link : u.reg 1 = 0x10e078 := patch.ra
    refine ⟨returned.2.1.trans link, (returned.2.2.1 2 (by decide)).trans sp, ?_⟩
    intro i hi
    have small : (BitVec.ofNat 64 i).toNat < 16 := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2 ^ 64)]
      exact hi
    have bodyFrame := frame (s.reg 2 + 304 + BitVec.ofNat 64 i) (by
      rintro ⟨r, writable, hit⟩
      change r ∈ σB.writeRegions (shift ι) F ++ [Spec.stackRegion u σB.stack] at writable
      rcases List.mem_append.mp writable with hr | hr
      · rw [bodyWrites] at hr
        obtain rfl := List.mem_singleton.mp hr
        exact outputDisjoint i hi hit
      · obtain rfl := List.mem_singleton.mp hr
        rw [Person.Conv.FastPath.CandidatePre.stackB] at hit
        change (s.reg 2 + 304 + BitVec.ofNat 64 i - (u.reg 2 - 2288)).toNat < 2288 at hit
        rw [sp] at hit
        bv_omega)
    apply bodyFrame.trans
    apply patch.frame
    change ¬ (s.reg 2 + 304 + BitVec.ofNat 64 i - (s.reg 2 - 112)).toNat < 112
    bv_omega
  · exact (exited.1 live).elim

/-- From the patch handoff, every finished candidate run returns through
the patch epilogue with the original ConvEval stack and saved words. -/
theorem candidate_preserves_window (T : TokEnv) {ι : Val} {F : TokFp} {s u t : State}
    (patch : Person.ConvGuard.EndFacts s u)
    (entry : Entry Person.Conv.FastPath.CandidateBody.DmB 0x10e2e0 u) (pre : σB.Pre T (shift ι) F u)
    (originalLink : s.reg 1 = 0x8be18)
    (layout : ∀ c ∈ σL.entryCaps, ∀ x, c.fp ι F x → ¬ (Spec.stackRegion s 2384).mem x)
    (stackLow : 2384 ≤ (s.reg 2).toNat)
    (outputDisjoint : ∀ i < 16, ¬ (output ι).mem (s.reg 2 + 304 + BitVec.ofNat 64 i))
    (run : Core.Run (NoCompiler.ISA.RV64.Rel.Replacement.Context.stepOf cRcF) (inDom Drc) u t)
    (live : t.exit = none) :
    t.pc = 0x8be18 ∧ t.reg 2 = s.reg 2 ∧
      ∀ i < 16, t.mem (s.reg 2 + 304 + BitVec.ofNat 64 i) =
        s.mem (s.reg 2 + 304 + BitVec.ofNat 64 i) := by
  obtain ⟨_, counted⟩ := run.toN
  have sub : ∀ x, inDom Person.Conv.FastPath.CandidateBody.DmB x → inDom Drc x :=
    fun x h => ⟨Person.Conv.FastPath.CandidateBody.subB x.pc h.1, h.2⟩
  obtain ⟨v, _, body, tail, _, _⟩ := counted.split sub
  have vLive : v.exit = none := by
    cases tail with
    | done _ => exact live
    | step inside _ _ => exact inside.2
  have checked := (Person.Conv.FastPath.CandidateBody.meetsB T).frame (shift ι, F) u entry pre
  have post := Core.Exec.run_all (fun _ _ _ a b => a.restrict b) (exec_iff_core_live.mp checked) v body
  rcases post with ⟨returned | exited, bodyFrame⟩
  · have origSaved : loadVal .ld u.mem (u.reg 2 + 24#64) = 0x8be18 := by
      have x := patch.savedRa
      have base : u.reg 2 = s.reg 2 + (0#64 - 96#64) := patch.sp
      change loadVal .ld u.mem (s.reg 2 + (0#64 - 96#64) + 24#64) = s.reg 1 at x
      rw [base, x, originalLink]
    have vSp : v.reg 2 = u.reg 2 := returned.2.2.1 2 (by decide)
    have alignedSave : aligned (v.reg 2 + 24#64) 8 := by
      rw [vSp]
      have a16 : aligned (u.reg 2) 16 := entry.sp
      have a8 : aligned (u.reg 2) 8 := by unfold aligned at *; omega
      exact Person.Conv.Run.aligned_add (o := 24) a8 (by decide) (by decide)
    have saved : loadVal .ld v.mem (v.reg 2 + 24#64) = 0x8be18 := by
      rw [vSp, ← origSaved]
      apply NoCompiler.Rel.loadVal_congr .ld
      apply Machine.readLE_congr
      intro i hi
      exact bodyFrame _ (Person.Conv.FastPath.CandidateExit.keep_saved T layout stackLow patch.sp i hi)
    have vPc : v.pc = 0x10e078 := returned.2.1.trans patch.ra
    have epi := Person.Conv.FastPath.CandidateBody.epi_return vPc vLive alignedSave saved
    have checkedEpi : Core.Exec (NoCompiler.ISA.RV64.Rel.Replacement.Context.stepOf cRcF) (inDom Drc)
        (fun w => w.pc = 0x8be18 ∧ w.reg 2 = v.reg 2 + 96 ∧ w.mem = v.mem) v := by
      apply Core.Reach.mono _ (reach_iff_core_live.mp epi)
      intro w hw
      refine ⟨?_, hw.1, hw.2.2.1, hw.2.2.2⟩
      intro inside
      exact (by decide +kernel : ¬ Drc.mem 0x8be18) (hw.1 ▸ inside.1)
    obtain ⟨pc, sp, mem⟩ := Core.Exec.run_all (fun _ _ _ _ a => a) checkedEpi t (Core.Run.ofN tail)
    obtain ⟨_, vBase, frame⟩ := candidate_body_preserves_window T patch entry pre outputDisjoint body vLive
    exact ⟨pc, sp.trans (by rw [vBase]; bv_omega), fun i hi => (congrFun mem _).trans (frame i hi)⟩
  · exact (exited.1 vLive).elim

/-- The setup and typed original convolution transport the actual saved
caller words into the shared ConvEval epilogue. Only the earlier ConvEval
prefix still supplies an external frame. -/
theorem original_caller_restored (T : TokEnv) {ι : Val} {F : TokFp}
    {caller saved setup s t restored : State}
    (save : SavedConv caller saved) (prefixSP : setup.reg 2 = saved.reg 2)
    (prefixFrame : ∀ i < 16, setup.mem (saved.reg 2 + 304 + BitVec.ofNat 64 i) =
      saved.mem (saved.reg 2 + 304 + BitVec.ofNat 64 i))
    (called : HotCall setup s) (entry : Entry Drc ec s) (pre : σL.Pre T ι F s)
    (outputDisjoint : ∀ i < 16, ¬ (output ι).mem (s.reg 2 + 304 + BitVec.ofNat 64 i))
    (run : Core.Run (NoCompiler.ISA.RV64.Rel.Replacement.Context.stepOf cLc) (inDom Drc) s t)
    (live : t.exit = none) (pop : RestoredConv t restored) :
    restored.reg 1 = caller.reg 1 ∧ restored.reg 8 = caller.reg 8 ∧ restored.reg 2 = caller.reg 2 := by
  have sameSP : s.reg 2 = saved.reg 2 := called.sp.trans prefixSP
  obtain ⟨_, sp, frame⟩ := original_preserves_window T entry pre outputDisjoint run live
  refine restored_from_saved save (sp.trans sameSP) ?_ pop
  intro i hi
  calc
    t.mem (saved.reg 2 + 304 + BitVec.ofNat 64 i) =
        t.mem (s.reg 2 + 304 + BitVec.ofNat 64 i) := by rw [sameSP]
    _ = s.mem (s.reg 2 + 304 + BitVec.ofNat 64 i) := frame i hi
    _ = s.mem (setup.reg 2 + 304 + BitVec.ofNat 64 i) := by rw [called.sp]
    _ = setup.mem (setup.reg 2 + 304 + BitVec.ofNat 64 i) := called.frame i hi
    _ = setup.mem (saved.reg 2 + 304 + BitVec.ofNat 64 i) := by rw [prefixSP]
    _ = saved.mem (saved.reg 2 + 304 + BitVec.ofNat 64 i) := prefixFrame i hi

#print axioms original_preserves_window
#print axioms candidate_body_preserves_window
#print axioms candidate_preserves_window
#print axioms original_caller_restored

end Person.Program.Caller.ConvFrame
