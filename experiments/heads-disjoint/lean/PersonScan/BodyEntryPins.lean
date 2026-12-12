import PersonScan.TypedPackLinux
import Person.Fast.FirstCellInputs
import Person.Fast.FirstCellEnv
open NoCompiler.ISA.RV64
open NoCompiler.ISA.RV64.Rel

/-! Transport the checked saved words back through setup and the
candidate's outer patch frame to the common convolution entry. -/
namespace Person.Program.Linux
open NoCompiler NoCompiler.Rel NoCompiler.Typed
open Person.Fast.FirstCellInputs (blockWords)

private theorem saved_stack_argument {s u : State}
    (setupSP : u.reg 2 = s.reg 2 - 2288)
    (frame : ∀ x, ¬ (NoCompiler.ISA.RV64.Spec.stackRegion s 2288).mem x → u.mem x = s.mem x) :
    loadVal .ld u.mem (u.reg 2 + 2304#64) = loadVal .ld s.mem (s.reg 2 + 16#64) := by
  have address : u.reg 2 + 2304#64 = s.reg 2 + 16#64 := by
    rw [setupSP]
    bv_omega
  rw [address]
  apply NoCompiler.Rel.loadVal_congr .ld
  apply Machine.readLE_congr
  intro i hi
  apply frame
  change ¬ (s.reg 2 + 16#64 + BitVec.ofNat 64 i - (s.reg 2 - 2288#64)).toNat < 2288
  have a : s.reg 2 + 16#64 + BitVec.ofNat 64 i - (s.reg 2 - 2288#64) =
      2304#64 + BitVec.ofNat 64 i := by bv_omega
  rw [a, BitVec.toNat_add, BitVec.toNat_ofNat]
  change ¬ (2304 + i % 2 ^ 64) % 2 ^ 64 < 2288
  have small : i < 8 := hi
  rw [Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
  omega

/-- The multiplier, shift, input and output pointers saved at the first
pack cut come from the actual patch and setup on the final ELF. -/
theorem candidate_saved_pointers {s entry v : State}
    (origin : CandidateBodyOrigin entry v) (pc : v.pc = 0x10e4a4#64)
    (patch : Person.ConvGuard.EndFacts s entry) :
    ∃ ρ t, Person.Conv.FastPath.Prelude.InitialMap.Ready ρ t ∧ Person.Conv.FastPath.Prelude.InitialMap.RankZero ρ t v ∧
      t.reg 2 = blockWords s 2 ∧
      loadVal .ld t.mem (t.reg 2 + 32) = blockWords s 11 ∧
      loadVal .ld t.mem (t.reg 2 + 40) = blockWords s 12 ∧
      loadVal .ld t.mem (t.reg 2 + 48) = blockWords s 14 ∧
      loadVal .ld t.mem (t.reg 2 + 80) = blockWords s 29 + 1 := by
  rcases origin with ⟨u, ρ, t, ready, rank, setupSP, packSP, args, frame, values⟩ | alternate
  · have patchSP : entry.reg 2 = s.reg 2 + (0#64 - 96#64) := patch.sp
    have stack : t.reg 2 = blockWords s 2 := by
      change t.reg 2 = s.reg 2 - 2384#64
      rw [packSP, setupSP, patchSP]
      bv_omega
    have multiplier := (args 1 (by decide)).trans (patch.args 1 (by decide))
    have shifts := (args 2 (by decide)).trans (patch.args 2 (by decide))
    have input := (args 4 (by decide)).trans (patch.args 4 (by decide))
    have output := saved_stack_argument setupSP frame
    have patchOutput := patch.stackArgs 16 (by decide)
    change loadVal .ld entry.mem (s.reg 2 + (0#64 - 96#64) + 16#64) =
      Person.ConvGuard.outP s at patchOutput
    rw [← patchSP] at patchOutput
    refine ⟨ρ, t, ready, rank, stack, values.multiplier.trans multiplier,
      values.shift.trans shifts, values.input.trans input, ?_⟩
    exact values.oddOutput.trans (congrArg (· + 1) (output.trans patchOutput))
  · rcases alternate with ended | skipped
    · rw [pc] at ended
      contradiction
    · rw [pc] at skipped
      contradiction

/-- The first-cell bias and parameter registers are the original
call arguments, as certified by the body, map, and suffix replays. -/
theorem candidate_parameter_pins {s entry v : State} {T : TokEnv} {ι : Val} {F : TokFp}
    (origin : CandidateBodyOrigin entry v) (pc : v.pc = 0x10e4a4#64)
    (patch : Person.ConvGuard.EndFacts s entry)
    (pre : Person.Conv.FastPath.CandidatePre.σL.Pre T ι F s)
    (layout : ∀ c ∈ Person.Conv.FastPath.CandidatePre.σL.entryCaps, ∀ x, c.fp ι F x →
      ¬ (NoCompiler.ISA.RV64.Spec.stackRegion s 2384).mem x)
    (stackLo : 2384 ≤ (s.reg 2).toNat)
    (stackHi : (s.reg 2).toNat ≤ 0x1000000000000000) :
    v.reg 24 = blockWords s 17 ∧ v.reg 25 = blockWords s 13 ∧
      v.reg 27 = blockWords s 15 ∧ v.reg 9 = blockWords s 10 := by
  rcases origin with ⟨u, ρ, t, ready, rank, setupSP, packSP, args, frame, values⟩ | alternate
  · have patchSP : entry.reg 2 = s.reg 2 + (0#64 - 96#64) := patch.sp
    have sp : u.reg 2 = s.reg 2 - 2384#64 := by rw [setupSP, patchSP]; bv_omega
    have nowrap : (u.reg 2).toNat + 136 < 2 ^ 64 := by
      rw [sp, BitVec.toNat_sub_of_le (by apply BitVec.le_def.mpr; exact stackLo)]
      simp only [BitVec.toNat_ofNat]
      omega
    have params : u.reg 10 = s.reg 10 := (args 0 (by decide)).trans (patch.args 0 (by decide))
    have atEntry : ∀ x, ¬ (NoCompiler.ISA.RV64.Spec.stackRegion s 2384).mem x → u.mem x = s.mem x := by
      apply candidate_frame_from_patch patch
      intro x hx
      exact frame x (fun hit => hx ⟨_, by simp, hit⟩)
    have bounded (q : Nat × Word) (hq : q ∈ Person.Fast.PackSlots.parameterOffsets) : q.2.toNat + 4 ≤ 48 := by
      simp only [Person.Fast.PackSlots.parameterOffsets, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl <;> decide
    have outside (q : Nat × Word) (hq : q ∈ Person.Fast.PackSlots.parameterOffsets) (i : Nat)
        (hi : i < 4) :
        ¬ (NoCompiler.ISA.RV64.Spec.stackRegion s 2384).mem (s.reg 10 + q.2 + BitVec.ofNat 64 i) := by
      have h := (Person.Fast.FirstCellInputs.argument_bytes_outside pre layout q.2.toNat i).1
        (by have := bounded q hq; omega)
      simpa only [BitVec.ofNat_toNat, BitVec.setWidth_eq] using h
    have param (q : Nat × Word) (hq : q ∈ Person.Fast.PackSlots.parameterOffsets) :
        Rel.regN t q.1 = loadVal .lw s.mem (s.reg 10 + q.2) := by
      have saved := values.parameters nowrap (by
        intro p hp i hi
        dsimp only
        rw [params]
        let x := s.reg 10 + p.2 + BitVec.ofNat 64 i
        change x.toNat < (u.reg 2).toNat ∨ (u.reg 2).toNat + 136 ≤ x.toNat
        by_cases less : x.toNat < (u.reg 2).toNat
        · exact Or.inl less
        · right
          have h := outside p hp i hi
          change ¬ (x - (s.reg 2 - 2384#64)).toNat < 2384 at h
          rw [← sp, BitVec.toNat_sub_of_le (BitVec.le_def.mpr (Nat.le_of_not_gt less))] at h
          omega) q hq
      rw [params] at saved
      refine saved.trans (NoCompiler.Rel.loadVal_congr .lw ?_)
      exact Machine.readLE_congr (fun i hi => atEntry _ (outside q hq i hi))
    have biasAddr : u.reg 2 + 2288#64 = entry.reg 2 := by rw [setupSP]; bv_omega
    have biasLoad : loadVal .ld u.mem (entry.reg 2) = loadVal .ld entry.mem (entry.reg 2) := by
      apply NoCompiler.Rel.loadVal_congr .ld
      apply Machine.readLE_congr
      intro i hi
      apply frame
      change ¬ (entry.reg 2 + BitVec.ofNat 64 i - (entry.reg 2 - 2288#64)).toNat < 2288
      have h : (entry.reg 2 + BitVec.ofNat 64 i - (entry.reg 2 - 2288#64)) =
          BitVec.ofNat 64 (2288 + i) := by rw [BitVec.ofNat_add]; bv_omega
      rw [h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have : i < 8 := hi; omega)]
      omega
    have bias := patch.stackArgs 0 (by decide)
    change loadVal .ld entry.mem (s.reg 2 + (0#64 - 96#64) + 0#64) =
      loadVal .ld s.mem (s.reg 2 + 0#64) at bias
    rw [BitVec.add_zero, BitVec.add_zero, ← patchSP] at bias
    exact ⟨(rank.keptArgs (24, 44) (by decide)).trans
      (values.bias.trans (by
        change loadVal .ld u.mem (u.reg 2 + 2288#64) = loadVal .ld s.mem (s.reg 2)
        rw [biasAddr]
        exact biasLoad.trans bias)),
      (rank.keptArgs (25, 45) (by decide)).trans (param (25, 28) (by decide)),
      (rank.keptArgs (27, 46) (by decide)).trans (param (27, 40) (by decide)),
      (rank.keptArgs (9, 37) (by decide)).trans (param (9, 44) (by decide))⟩
  · rcases alternate with ended | skipped
    · rw [pc] at ended
      contradiction
    · rw [pc] at skipped
      contradiction

private theorem signed_word_of_small (x : BitVec 32) (small : x.toNat < 2 ^ 31) :
    x.signExtend 64 = BitVec.ofNat 64 x.toNat := by
  have msb : x.msb = false := BitVec.msb_eq_false_iff_two_mul_lt.mpr (by omega)
  rw [BitVec.signExtend_eq_setWidth_of_msb_false msb]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]

private theorem chunk_eval (a : BitVec 32) (ρ : Rel.Env) (ha : a ≤ 256#32) :
    (Person.Fast.PackEntryInputs.chunkTerm (.lit (a.setWidth 64))).W ρ =
      (a >>> 3).signExtend 64 := by
  change evalShW .sraiw (evalRW .addw
    (evalShW .srliw (evalShW .sraiw (a.setWidth 64) 31) 29 + a.setWidth 64) 0) 3 = _
  simp only [evalShW, evalRW, w32]
  bv_decide

/-- The successful concrete body path supplies the full shared-word
binding for the right rank-zero cut. -/
theorem candidate_entry_values {s entry v : State} {T : TokEnv} {ι : Val} {F : TokFp}
    (origin : CandidateBodyOrigin entry v) (pc : v.pc = 0x10e4a4#64)
    (patch : Person.ConvGuard.EndFacts s entry)
    (pre : Person.Conv.FastPath.CandidatePre.σL.Pre T ι F s) (guard : Person.ConvGuard.Guard s)
    (layout : ∀ c ∈ Person.Conv.FastPath.CandidatePre.σL.entryCaps, ∀ x, c.fp ι F x →
      ¬ (NoCompiler.ISA.RV64.Spec.stackRegion s 2384).mem x)
    (stackLo : 2384 ≤ (s.reg 2).toNat)
    (stackHi : (s.reg 2).toNat ≤ 0x1000000000000000) :
    ∃ ρ t, Person.Conv.FastPath.Prelude.InitialMap.Ready ρ t ∧ Person.Conv.FastPath.Prelude.InitialMap.RankZero ρ t v ∧
      Person.Fast.FirstCellEnv.EntryValues (blockWords s) t v ρ ∧
      v.reg 20 = blockWords s 3 * blockWords s 4 ∧
      loadVal .ld v.mem (v.reg 2 + 112#64) = BitVec.ofNat 64 (Person.ConvGuard.D s / 8) := by
  obtain ⟨bias, param1, param2, param3⟩ :=
    candidate_parameter_pins origin pc patch pre layout stackLo stackHi
  rcases origin with ⟨u, ρ, t, ready, rank, setupSP, packSP, args, frame, values⟩ | alternate
  · have patchSP : entry.reg 2 = s.reg 2 + (0#64 - 96#64) := patch.sp
    have sp : u.reg 2 = s.reg 2 - 2384#64 := by rw [setupSP, patchSP]; bv_omega
    have st : t.reg 2 = blockWords s 2 := packSP.trans sp
    have high : u.reg 2 < 0x1000000000000000 := by
      apply BitVec.lt_def.mpr
      have fit : 2384#64 ≤ s.reg 2 := BitVec.le_def.mpr (by exact stackLo)
      rw [sp, BitVec.toNat_sub_of_le fit]
      change (s.reg 2).toNat - 2384 < 0x1000000000000000
      omega
    have shape : u.reg 13 = s.reg 13 := (args 3 (by decide)).trans (patch.args 3 (by decide))
    have filterShape : u.reg 15 = s.reg 15 := (args 5 (by decide)).trans (patch.args 5 (by decide))
    have input := (args 4 (by decide)).trans (patch.args 4 (by decide))
    have mult := (args 1 (by decide)).trans (patch.args 1 (by decide))
    have shift := (args 2 (by decide)).trans (patch.args 2 (by decide))
    have filter := (args 6 (by decide)).trans (patch.args 6 (by decide))
    have atEntry : ∀ x, ¬ (NoCompiler.ISA.RV64.Spec.stackRegion s 2384).mem x → u.mem x = s.mem x := by
      apply candidate_frame_from_patch patch
      intro x hx
      exact frame x (fun hit => hx ⟨_, by simp, hit⟩)
    have shapeApart (off i : Nat) (width : off + i < 24) :
        ¬ (NoCompiler.ISA.RV64.Spec.stackRegion s 2384).mem
          (s.reg 13 + BitVec.ofNat 64 off + BitVec.ofNat 64 i) :=
      (Person.Fast.FirstCellInputs.argument_bytes_outside pre layout off i).2.1 width
    obtain ⟨savedFilter, savedDepth, savedChunks, savedPixels⟩ := values.scalars high (by
      intro off member i hi
      dsimp only
      rw [shape]
      let x := s.reg 13 + off + BitVec.ofNat 64 i
      change x.toNat < (u.reg 2).toNat ∨ (u.reg 2).toNat + 136 ≤ x.toNat
      by_cases less : x.toNat < (u.reg 2).toNat
      · exact Or.inl less
      · right
        have small : off.toNat + i < 24 := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at member
          rcases member with rfl | rfl | rfl
          · change 8 + i < 24; omega
          · change 12 + i < 24; omega
          · change 16 + i < 24; omega
        have h := shapeApart off.toNat i small
        simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq] at h
        change ¬ (x - (s.reg 2 - 2384#64)).toNat < 2384 at h
        rw [← sp, BitVec.toNat_sub_of_le (BitVec.le_def.mpr (Nat.le_of_not_gt less))] at h
        omega)
    have depthRead : loadVal .lw u.mem (u.reg 13 + 16#64) =
        loadVal .lw s.mem (s.reg 13 + 16#64) := by
      rw [shape]
      apply NoCompiler.Rel.loadVal_congr .lw
      apply Machine.readLE_congr
      intro i hi
      exact atEntry _ (shapeApart 16 i (by have : i < 4 := hi; omega))
    have chanRead : loadVal .lw u.mem (u.reg 15 + 4#64) =
        loadVal .lw s.mem (s.reg 15 + 4#64) := by
      rw [filterShape]
      apply NoCompiler.Rel.loadVal_congr .lw
      apply Machine.readLE_congr
      intro i hi
      exact atEntry _ ((Person.Fast.FirstCellInputs.argument_bytes_outside pre layout 4 i).2.2
        (by have : i < 4 := hi; omega))
    have ⟨_, hBound, _, wBound, _, d, _, _, od, _⟩ := (Person.ConvGuard.spec_of_guard s guard).bounds
    have depth : t.reg 26 = blockWords s 31 := by
      change t.reg 26 = BitVec.ofNat 64 (Person.ConvGuard.D s)
      change t.reg 26 = loadVal .lw u.mem (u.reg 13 + 16#64) at savedDepth
      rw [savedDepth, depthRead, Person.ConvGuard.lw_eq]
      exact signed_word_of_small _ (by change Person.ConvGuard.D s < 2 ^ 31; omega)
    have channels : loadVal .ld t.mem (t.reg 2 + 128#64) = blockWords s 30 := by
      change loadVal .ld t.mem (t.reg 2 + 128#64) = BitVec.ofNat 64 (Person.ConvGuard.OD s)
      have h : loadVal .ld t.mem (t.reg 2 + 128#64) =
          loadVal .lw u.mem (u.reg 15 + 4#64) := values.channels
      rw [h, chanRead, Person.ConvGuard.lw_eq]
      exact signed_word_of_small _ (by change Person.ConvGuard.OD s < 2 ^ 31; omega)
    have readShape (off : Nat) (fits : off + 4 ≤ 24) (op : LdOp) (width : op.width = 4) :
        loadVal op u.mem (u.reg 13 + BitVec.ofNat 64 off) =
          loadVal op s.mem (s.reg 13 + BitVec.ofNat 64 off) := by
      rw [shape]
      apply NoCompiler.Rel.loadVal_congr op
      apply Machine.readLE_congr
      intro i hi
      exact atEntry _ (shapeApart off i (by rw [width] at hi; omega))
    have dw := readShape 16 (by decide) .lwu rfl
    have hw := readShape 8 (by decide) .lw rfl
    have ww := readShape 12 (by decide) .lw rfl
    have product : v.reg 20 = blockWords s 3 * blockWords s 4 := by
      rw [rank.remainingPixels, values.pixels, savedPixels]
      change evalRW .mulw (loadVal .lw u.mem (u.reg 13 + BitVec.ofNat 64 12))
        (loadVal .lw u.mem (u.reg 13 + BitVec.ofNat 64 8)) =
        BitVec.ofNat 64 (Person.ConvGuard.H s) * BitVec.ofNat 64 (Person.ConvGuard.W s)
      rw [ww, hw, Person.ConvGuard.lw_eq, Person.ConvGuard.lw_eq]
      let a := Person.ConvGuard.r32 s.mem (s.reg 13 + 8#64)
      let b := Person.ConvGuard.r32 s.mem (s.reg 13 + 12#64)
      change evalRW .mulw (b.signExtend 64) (a.signExtend 64) =
        BitVec.ofNat 64 a.toNat * BitVec.ofNat 64 b.toNat
      have ha : a.toNat ≤ 128 := hBound
      have hb : b.toNat ≤ 128 := wBound
      have hab := Nat.mul_le_mul ha hb
      have natAB : (b * a).toNat = a.toNat * b.toNat := by
        rw [BitVec.toNat_mul, Nat.mul_comm, Nat.mod_eq_of_lt (by omega)]
      have extension : evalRW .mulw (b.signExtend 64) (a.signExtend 64) = (b * a).signExtend 64 := by
        simp only [evalRW, w32, Rel.Reorder.setWidth_signExtend32]
      rw [extension, signed_word_of_small _ (by rw [natAB]; omega), natAB, BitVec.ofNat_mul]
    have chunks : loadVal .ld v.mem (v.reg 2 + 112#64) =
        BitVec.ofNat 64 (Person.ConvGuard.D s / 8) := by
      have chunk := rank.chunks
      change loadVal .ld v.mem (v.reg 2 + 112#64) =
        loadVal .ld t.mem (t.reg 2 + 112#64) at chunk
      change loadVal .ld t.mem (t.reg 2 + 112#64) = _ at savedChunks
      rw [chunk, savedChunks]
      change (Person.Fast.PackEntryInputs.chunkTerm
        (.lit (loadVal .lwu u.mem (u.reg 13 + BitVec.ofNat 64 16)))).W (entryEnv u) = _
      rw [dw, Person.ConvGuard.lwu_eq]
      let a := Person.ConvGuard.r32 s.mem (s.reg 13 + 16#64)
      change (Person.Fast.PackEntryInputs.chunkTerm (.lit (a.setWidth 64))).W (entryEnv u) =
        BitVec.ofNat 64 (a.toNat / 8)
      have ha : a ≤ 256#32 := BitVec.le_def.mpr d
      have eq := chunk_eval a (entryEnv u) ha
      rw [eq, signed_word_of_small _ (by
        rw [BitVec.toNat_ushiftRight]
        have h := BitVec.le_def.mp ha
        omega), BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    obtain ⟨count, dep, filt⟩ := Person.Fast.PackSlots.ready_arguments ready
    have out := saved_stack_argument setupSP frame
    have arg := patch.stackArgs 16 (by decide)
    change loadVal .ld entry.mem (s.reg 2 + (0#64 - 96#64) + 16#64) =
      Person.ConvGuard.outP s at arg
    rw [← patchSP] at arg
    exact ⟨ρ, t, ready, rank, ⟨st.symm.trans rank.sp.symm,
      values.input.trans input,
      values.oddOutput.trans (congrArg (· + 1) (out.trans arg)),
      values.shift.trans shift, values.multiplier.trans mult, bias, param1, param2, param3,
      dep.symm.trans depth, values.depth.trans (count.trans (dep.symm.trans depth)),
      values.twoDepth.trans (congrArg (2 * ·) depth),
      values.pixels.symm.trans rank.remainingPixels.symm, channels,
      filt.symm.trans (savedFilter.trans filter)⟩, product, chunks⟩
  · rcases alternate with ended | skipped
    · rw [pc] at ended
      contradiction
    · rw [pc] at skipped
      contradiction

#print axioms candidate_entry_values

#print axioms candidate_parameter_pins
#print axioms candidate_saved_pointers
end Person.Program.Linux
