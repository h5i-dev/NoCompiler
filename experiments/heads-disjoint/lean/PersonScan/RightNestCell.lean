import PersonScan.FirstMapCell
import Person.Fast.RightCellFilter
import Person.Fast.RightDotValues
open NoCompiler.ISA.RV64
open NoCompiler.ISA.RV64.Rel

/-! Bind the concrete two-output replay to the disjoint recurrent cut. -/
namespace Person.Program.Linux
open NoCompiler NoCompiler.Rel NoCompiler.Rel.Reorder NoCompiler.Deployment.Linux
open Person.Fast
open Person.ConvNest (c0R c1R)
open Person.Conv.FastPath.Right.OutputZoneRows (coordinateFacts gapFacts cells_outside_of_gaps)

/-- The source cut witness shared by the replay and the buffer frame. -/
structure RightCutAt (ρ : Env) (N k : Nat) (s : State) : Prop where
  cut : Gen.CutHolds (M := PairCellReorder.mach) NoCompiler.ISA.RV64.Rel.Lowered.isa.ra
    rightNestSpec.C ρ (ρ.w NoCompiler.ISA.RV64.Rel.Lowered.isa.ra) s s
  link : PairCellReorder.mach.retOk (ρ.w NoCompiler.ISA.RV64.Rel.Lowered.isa.ra)
  uf : ρ.u = PairCellReorder.mach.uf
  rank : (rightNestSpec.rank.eval (Rel.regN s) s.mem ρ.w).toNat = k
  count : (rightNestSpec.N.eval (Rel.regN s) s.mem ρ.w).toNat = N

theorem right_nest_cell {w : Nat → Word} {N k : Nat} {s : State}
    (inv : rightNestSpec.Inv PairCellReorder.mach NoCompiler.ISA.RV64.Rel.Lowered.isa w N k s)
    (ra : aligned (s.reg 1) 4) (sp : aligned (s.reg 2) 16) :
    ∃ ρ : Env, (∀ j, j < 32 → ρ.w j = w j) ∧
      (factsPath coordinateFacts).Holds ρ ∧
      (∀ f ∈ OperandGapFacts.facts, f.B ρ = true) ∧
      (2384 ≤ (c0R.W ρ - ρ.w 2).toNat ∧ 2384 ≤ (c1R.W ρ - ρ.w 2).toNat) ∧
      (ρ.w 31).toNat ≤ 256 ∧
      s.reg 23 - 1#64 = c0R.W ρ ∧ s.reg 23 = c1R.W ρ ∧
      s.mem = rightNestSpec.C.memL.M ρ ∧ PairCellRightSegment.bufferInv.Holds 1 ρ ∧
      s.reg 2 = ρ.w 2 ∧ (ρ.w 31).toNat = 8 * (ρ.w 42).toNat ∧
      RightCellReplay.Prefix s (fun f => PackDot.DotAtReturn s f (ρ.w 42).toNat) ∧
      RightCellReplay.Prefix s (fun u =>
        RightCellReplay.PairFinished s u ∧ RightCellReplay.Advance.Registers s u) ∧
      RightCutAt ρ N k s := by
  obtain ⟨ρ, cut, link, uf, shared, rank, total, buffer⟩ := inv
  have facts := cut.2.2.2.2.2.2.2.2.2.2
  have regs := cut.2.2.2.2.2.2.1
  have odd : s.reg 23 = c1R.W ρ := regs (23, c1R) (by decide +kernel)
  have even : s.reg 23 - 1#64 = c0R.W ρ := by
    rw [odd]
    simp only [c0R, c1R, Tm.W_rop, Tm.W_lit, evalR]
    bv_omega
  have rev : (factsPath rightNestFacts).Holds ρ := factsPath_holds facts
  have coord : (factsPath coordinateFacts).Holds ρ := by
    intro q hq
    exact rev q (List.contains_iff_mem.mp (List.all_eq_true.mp
      (show (factsPath coordinateFacts).all ((factsPath rightNestFacts).contains ·) = true by
        decide +kernel) q hq))
  have gaps (f : Tm) (hf : f ∈ OperandGapFacts.facts) := facts f (List.mem_append_right _ hf)
  have cutMem : s.mem = rightNestSpec.C.memL.M ρ := cut.2.2.2.2.2.2.2.2.1
  -- The symbolic stack slots can obscure the base memory. Use the cut's
  -- slot projection for offset 112 instead of asserting base-memory equality.
  have alignSP : s.reg 2 = ρ.w 2 := regs (2, .var 2) (by decide +kernel)
  have count : loadVal .ld s.mem (s.reg 2 + 112#64) = ρ.w 42 := by
    rw [alignSP, cutMem]
    let t := Tm.ld .ld rightNestSpec.C.memL (.rop .add (.var 2) (.lit 112))
    change t.W ρ = ρ.w 42
    rw [← norm_W ρ t]
    have normalized : norm t = .var 42 := by decide +kernel
    rw [normalized]
    rfl
  have positive := facts (.bnot (.br .bltu (.var 42) (.lit 1))) (by decide +kernel)
  have bounded := facts (.bnot (.br .bltu (.lit 32) (.var 42))) (by decide +kernel)
  change (!decide ((ρ.w 42).toNat < 1)) = true at positive
  simp only [Bool.not_eq_true'] at positive
  change (!decide (32 < (ρ.w 42).toNat)) = true at bounded
  have fits : (ρ.w 42).toNat < 2 ^ 32 := by
    simp only [Bool.not_eq_true'] at bounded
    have hi : ¬ 32 < (ρ.w 42).toNat := of_decide_eq_false bounded
    omega
  have count' : loadVal .ld s.mem (s.reg 2 + 112#64) = BitVec.ofNat 64 (ρ.w 42).toNat := by
    simpa only [BitVec.ofNat_toNat, BitVec.setWidth_eq] using count
  have pos : 0 < (ρ.w 42).toNat := Nat.le_of_not_gt (of_decide_eq_false positive)
  have took : RightCellReplay.Prefix s (fun u =>
      RightCellReplay.PairFinished s u ∧ RightCellReplay.Advance.Registers s u) :=
    @RightCellReplay.pair_progress_from_head s _ cut.1 cut.2.2.1 ra sp
      pos fits count'
  have holds := buffer PairCellRightSegment.bufferInv (by
    change PairCellRightSegment.bufferInv ∈ [PairCellRightSegment.bufferInv]
    exact List.mem_cons_self)
  have gap : (factsPath gapFacts).Holds ρ := by
    intro q hq
    exact rev q (List.contains_iff_mem.mp (List.all_eq_true.mp
      (show (factsPath gapFacts).all ((factsPath rightNestFacts).contains ·) = true by
        decide +kernel) q hq))
  have dim := facts (.bnot (.br .bltu (.lit 256) (.var 31))) (by decide +kernel)
  change (!decide (256 < (ρ.w 31).toNat)) = true at dim
  simp only [Bool.not_eq_true'] at dim
  have depth := facts (.br .beq (.var 31) (.rop .mul (.lit 8) (.var 42))) (by decide +kernel)
  have chunks : (ρ.w 31).toNat = 8 * (ρ.w 42).toNat := by
    simp only [Tm.B_br, Tm.W_var, Tm.W_rop, Tm.W_lit, evalR, evalBr, beq_iff_eq] at depth
    rw [depth, BitVec.toNat_mul]
    change (8 * (ρ.w 42).toNat) % 2 ^ 64 = _
    exact Nat.mod_eq_of_lt (by omega)
  have dot : RightCellReplay.Prefix s (fun f => PackDot.DotAtReturn s f (ρ.w 42).toNat) :=
    @PackDot.dot_at_return s _ cut.1 cut.2.2.1 ra sp pos fits count'
  exact ⟨ρ, shared, coord, gaps, cells_outside_of_gaps coord gap,
    Nat.le_of_not_gt (of_decide_eq_false dim), even, odd, cutMem, holds, alignSP, chunks, dot, took, ⟨cut, link, uf, rank, total⟩⟩


private theorem cut_memory_outside_scratch {ρ : Env} {x : Word}
    (outside : ¬ (zoneR (ρ.w 2) 0 136).mem x) :
    rightNestSpec.C.memL.M ρ x = ρ.m 1 x := by
  have checks : (stores rightNestSpec.C.memL).all
      (fun p => inZoneH NoCompiler.ISA.RV64.Rel.Lowered.isa 0 136 p.1 p.2) = true := by decide +kernel
  rw [M_of_not_stores]
  · rfl
  · intro p member
    exact Nat.le_of_not_gt (fun hit =>
      outside (inZoneH_sound NoCompiler.ISA.RV64.Rel.Lowered.isa ρ (List.all_eq_true.mp checks p member) hit))

/-- Transfer the symbolic buffer to the actual concrete memory at the
cut. The synthetic slot stores occupy scratch. The packed words and
the filter operands miss that scratch footprint. -/
theorem right_buffer_in_actual_memory {s : State} {ρ : Env}
    (memory : s.mem = rightNestSpec.C.memL.M ρ)
    (holds : PairCellRightSegment.bufferInv.Holds 1 ρ)
    (coords : (factsPath coordinateFacts).Holds ρ)
    (gaps : ∀ f ∈ OperandGapFacts.facts, f.B ρ = true)
    (filterFrame : ∀ x, (RightCellFilter.filterRegion ρ).mem x →
      ¬ (zoneR (ρ.w 2) 0 2384).mem x)
    (cells : 2384 ≤ (c0R.W ρ - ρ.w 2).toNat ∧ 2384 ≤ (c1R.W ρ - ρ.w 2).toNat)
    (depth : (ρ.w 31).toNat ≤ 256) :
    PairCellRightSegment.bufferInv.Holds 1 {ρ with m := fun _ => s.mem} := by
  intro i hi
  change i < ρ.w 31 at hi
  have byte := BitVec.lt_def.mp hi
  have low := (RightCellFilter.lane_outside_cell_writes (0 : Fin 2) coords gaps filterFrame depth byte).1
  have high := (RightCellFilter.lane_outside_cell_writes (1 : Fin 2) coords gaps filterFrame depth byte).1
  change ¬ (zoneR (ρ.w 2) 0 136).mem (ρ.w 16 + (2#64 * ρ.w 39 + 0#64) * ρ.w 31 + i) at low
  change ¬ (zoneR (ρ.w 2) 0 136).mem (ρ.w 16 + (2#64 * ρ.w 39 + 1#64) * ρ.w 31 + i) at high
  simp only [BitVec.add_zero] at low
  simp only [BitVec.add_mul, BitVec.one_mul, ← BitVec.add_assoc] at high
  have equality (x : Word) (h : ¬ (zoneR (ρ.w 2) 0 136).mem x) : s.mem x = ρ.m 1 x := by
    rw [memory]
    exact cut_memory_outside_scratch h
  have word : loadVal .ld s.mem (ρ.w 2 + 136#64 + 8#64 * i) =
      loadVal .ld (ρ.m 1) (ρ.w 2 + 136#64 + 8#64 * i) := by
    apply NoCompiler.Rel.loadVal_congr
    apply Machine.readLE_congr
    intro j hj
    exact equality _ (FirstCellLayout.packed_byte_separated_of_cells cells
      (Nat.lt_of_lt_of_le byte depth) hj).1
  have packed := holds i hi
  change loadVal .ld (ρ.m 1) (ρ.w 2 + 136#64 + 8#64 * i) =
    ((loadVal .lb (ρ.m 1) (ρ.w 16 + (2#64 * ρ.w 39) * ρ.w 31 + ρ.w 31 + i)) <<< 24) +
    loadVal .lb (ρ.m 1) (ρ.w 16 + (2#64 * ρ.w 39) * ρ.w 31 + i) at packed
  change loadVal .ld s.mem (ρ.w 2 + 136#64 + 8#64 * i) =
    ((loadVal .lb s.mem (ρ.w 16 + (2#64 * ρ.w 39) * ρ.w 31 + ρ.w 31 + i)) <<< 24) +
    loadVal .lb s.mem (ρ.w 16 + (2#64 * ρ.w 39) * ρ.w 31 + i)
  rw [word, packed]
  simp only [loadVal, Machine.readLE, equality _ low, equality _ high]


/-- A same-pair visit leaves the cut's saved slots intact. Rebuilding its
symbolic memory over the actual post-state therefore reproduces that memory. -/
theorem right_visit_cut_memory {ρ : Env} {s u : State}
    (memory : s.mem = rightNestSpec.C.memL.M ρ)
    (even : s.reg 23 - 1#64 = c0R.W ρ) (odd : s.reg 23 = c1R.W ρ)
    (cells : 2384 ≤ (c0R.W ρ - ρ.w 2).toNat ∧ 2384 ≤ (c1R.W ρ - ρ.w 2).toNat)
    (visit : RightCellReplay.PairFinished s u) :
    rightNestSpec.C.memL.M {ρ with m := fun _ => u.mem} = u.mem := by
  let slots := rightNestSpec.C.slotsL
  let next := {ρ with m := fun _ => u.mem}
  have checks : slots.all (fun q => inZoneH NoCompiler.ISA.RV64.Rel.Lowered.isa 0 136 q.1 q.2.1) = true := by
    decide +kernel
  have pure : slots.all (fun q => Tm.pure 64 q.1 && Tm.pure 64 q.2.2) = true := by
    decide +kernel
  have words {q : Tm × Nat × Tm} (member : q ∈ slots) :
      q.1.W next = q.1.W ρ ∧ q.2.2.W next = q.2.2.W ρ := by
    have tested := List.all_eq_true.mp pure q member
    simp only [Bool.and_eq_true] at tested
    obtain ⟨addr, value⟩ := tested
    exact ⟨congrArg V.W (pure_eval (ρ := next) (ρ' := ρ) (fun _ _ => rfl) q.1 addr),
      congrArg V.W (pure_eval (ρ := next) (ρ' := ρ) (fun _ _ => rfl) q.2.2 value)⟩
  have eval : ∀ ss : List (Tm × Nat × Tm), (∀ q ∈ ss, q ∈ slots) →
      stM next ss u.mem = stM ρ ss u.mem := by
    intro ss
    induction ss with
    | nil => intro _; rfl
    | cons q qs ih =>
        intro hs
        have word := words (hs q (by simp))
        simp only [Reorder.stM, List.foldr_cons] at ih ⊢
        rw [word.1, word.2, ih (fun t ht => hs t (List.mem_cons_of_mem _ ht))]
  change (cutMem slots rightNestSpec.C.mem).M next = _
  rw [cutMem_M, show next.m rightNestSpec.C.mem = u.mem from rfl, eval slots (fun _ h => h)]
  funext x
  by_cases hit : Covers ρ slots x
  · obtain ⟨q, member, within⟩ := hit
    have scratch := inZoneH_sound NoCompiler.ISA.RV64.Rel.Lowered.isa ρ (List.all_eq_true.mp checks q member) within
    change (x - (ρ.w 2 - (0 : Word))).toNat < 0 + 136 at scratch
    have offset : ρ.w 2 - (0 : Word) = ρ.w 2 := BitVec.sub_zero _
    rw [offset, Nat.zero_add] at scratch
    have outsideEven : x ≠ s.reg 23 - 1#64 := by
      intro eq
      rw [eq, even] at scratch
      omega
    have outsideOdd : x ≠ s.reg 23 := by
      intro eq
      rw [eq, odd] at scratch
      omega
    rw [stM_cov u.mem (ρ.m rightNestSpec.C.mem) (x := x) slots ⟨q, member, within⟩]
    have old := congrFun memory x
    change s.mem x = (cutMem slots rightNestSpec.C.mem).M ρ x at old
    rw [cutMem_M] at old
    exact old.symm.trans (visit.2 x outsideEven outsideOdd).symm
  · exact stM_out slots hit

/-- Consume the exact right visit from the recurrent invariant. When
the next cut keeps the pair and pack coordinates, the real post-state
memory satisfies the packed-buffer invariant for those coordinates. -/
theorem right_visit_preserves_buffer {entry s : State} {N k : Nat}
    {T : Typed.TokEnv} {ι : Typed.Val} {F : Typed.TokFp}
    (inv : rightNestSpec.Inv PairCellReorder.mach NoCompiler.ISA.RV64.Rel.Lowered.isa
      (FirstCellInputs.blockWords entry) N k s)
    (pre : Person.Conv.FastPath.CandidatePre.σL.Pre T ι F entry) (guard : Person.ConvGuard.Guard entry)
    (layout : ∀ c ∈ Person.Conv.FastPath.CandidatePre.σL.entryCaps, ∀ x, c.fp ι F x →
      ¬ (NoCompiler.ISA.RV64.Spec.stackRegion entry 2384).mem x)
    (ra : aligned (s.reg 1) 4) (sp : aligned (s.reg 2) 16) :
    ∃ ρ : Env, (∀ j, j < 32 → ρ.w j = FirstCellInputs.blockWords entry j) ∧
      RightCutAt ρ N k s ∧
      (2384 ≤ (c0R.W ρ - ρ.w 2).toNat ∧ 2384 ≤ (c1R.W ρ - ρ.w 2).toNat) ∧
      RightCellReplay.Prefix s (fun u => RightCellReplay.PairFinished s u ∧
        RightCellReplay.Advance.Registers s u ∧
        ∀ next : Env, next.m 1 = u.mem →
          next.w 2 = ρ.w 2 → next.w 16 = ρ.w 16 →
          next.w 31 = ρ.w 31 → next.w 39 = ρ.w 39 →
          PairCellRightSegment.bufferInv.Holds 1 next) := by
  obtain ⟨ρ, shared, coords, gaps, cells, depth, even, odd, memory, holds, _, _, _, replay, atCut⟩ :=
    right_nest_cell inv ra sp
  have frame := RightCellFilter.frame_of_entry pre guard layout shared
  let active := {ρ with m := fun _ => s.mem}
  have concrete := right_buffer_in_actual_memory memory holds coords gaps frame cells depth
  have actualCoords : (factsPath coordinateFacts).Holds active := by
    apply factsPath_holds
    intro f member
    have pure := List.all_eq_true.mp
      (show coordinateFacts.all (Tm.pure 64) = true by decide +kernel) f member
    unfold Tm.B
    rw [← pure_eval (ρ := ρ) (ρ' := active) (fun _ _ => rfl) f pure]
    exact Person.ConvNest.fact_of coords member
  have actualGaps := OperandGapFacts.stable (a := ρ) (b := active) (fun _ _ => rfl) gaps
  have actualCells : 2384 ≤ (c0R.W active - active.w 2).toNat ∧
      2384 ≤ (c1R.W active - active.w 2).toNat := by
    simpa only [c0R, c1R, Tm.W_rop, Tm.W_var, Tm.W_lit, evalR, active] using cells
  refine ⟨ρ, shared, atCut, cells, ?_⟩
  intro n finish run
  obtain ⟨u, m, ⟨visit, registers⟩, took, less, tail⟩ := replay run
  refine ⟨u, m, ⟨visit, registers, ?_⟩, took, less, tail⟩
  intro next memAfter stack filter size pair
  exact RightCellFilter.preserve_buffer (ρ := active)
    visit even odd actualCoords actualGaps frame actualCells depth rfl memAfter stack filter size pair concrete


/-- Apply the checked repeat to the exact Linux image using the existing
permission and executable-access bridge. -/
theorem right_visit_process {OS : Type} {model : Model OS} {choose : Selector OS}
    {entry finish : State} {r : Config OS} {N k n : Nat}
    {T : Typed.TokEnv} {ι : Typed.Val} {F : Typed.TokFp}
    (inv : rightNestSpec.Inv PairCellReorder.mach NoCompiler.ISA.RV64.Rel.Lowered.isa
      (FirstCellInputs.blockWords entry) N k r.cpu.integer)
    (pre : Person.Conv.FastPath.CandidatePre.σL.Pre T ι F entry) (guard : Person.ConvGuard.Guard entry)
    (layout : ∀ c ∈ Person.Conv.FastPath.CandidatePre.σL.entryCaps, ∀ x, c.fp ι F x →
      ¬ (NoCompiler.ISA.RV64.Spec.stackRegion entry 2384).mem x)
    (ra : aligned (r.cpu.integer.reg 1) 4) (sp : aligned (r.cpu.integer.reg 2) 16)
    (run : Core.Run.N (NoCompiler.ISA.RV64.Rel.Replacement.Context.stepOf Person.Conv.FinalImage.cRcF) (inDom Person.ConvHot.Drc)
      n r.cpu.integer finish)
    (access : ReplayAccess Person.Conv.FinalImage.cRcF Person.ConvHot.Drc
      model.permissions model.executable r) :
    ∃ (u : Config OS) (m : Nat) (ρ : Env),
      (∀ j, j < 32 → ρ.w j = FirstCellInputs.blockWords entry j) ∧
      Core.Steps (Execution.step (machine model Person.ConvHot.imgR choose)) Execution.running
        (.current r) (.current u) ∧
      Core.Run.N (NoCompiler.ISA.RV64.Rel.Replacement.Context.stepOf Person.Conv.FinalImage.cRcF) (inDom Person.ConvHot.Drc)
        m u.cpu.integer finish ∧ m < n ∧
      RightCellReplay.PairFinished r.cpu.integer u.cpu.integer ∧
      (∀ next : Env, next.m 1 = u.cpu.integer.mem →
        next.w 2 = ρ.w 2 → next.w 16 = ρ.w 16 →
        next.w 31 = ρ.w 31 → next.w 39 = ρ.w 39 →
        PairCellRightSegment.bufferInv.Holds 1 next) := by
  obtain ⟨ρ, shared, _, _, replay⟩ := right_visit_preserves_buffer inv pre guard layout ra sp
  obtain ⟨u, m, ⟨post, _, keep⟩, steps, progress, tail⟩ := replay run
  exact ⟨{r with cpu := {r.cpu with integer := u}}, m, ρ, shared,
    lift_bound_steps Person.Conv.FinalImage.bindR steps access, tail, progress, post, keep⟩


/-- The exact repeated dot returns the two scalar accumulators from
the same in-process filter and input memory as the recurrent cut. -/
theorem right_nest_dot_values {entry s : State} {N k : Nat}
    {T : Typed.TokEnv} {ι : Typed.Val} {F : Typed.TokFp}
    (inv : rightNestSpec.Inv PairCellReorder.mach NoCompiler.ISA.RV64.Rel.Lowered.isa
      (FirstCellInputs.blockWords entry) N k s)
    (pre : Person.Conv.FastPath.CandidatePre.σL.Pre T ι F entry) (guard : Person.ConvGuard.Guard entry)
    (layout : ∀ c ∈ Person.Conv.FastPath.CandidatePre.σL.entryCaps, ∀ x, c.fp ι F x →
      ¬ (NoCompiler.ISA.RV64.Spec.stackRegion entry 2384).mem x)
    (ra : aligned (s.reg 1) 4) (sp : aligned (s.reg 2) 16) :
    ∃ ρ : Env, (∀ j, j < 32 → ρ.w j = FirstCellInputs.blockWords entry j) ∧
      RightCellReplay.Prefix s (fun f =>
        PackDot.DotAtReturn s f (ρ.w 42).toNat ∧
        ((f.reg 10 <<< 40).sshiftRight 40).setWidth 32 =
          Person.Conv.FastPath.Compare.accL (ρ.w 31).toNat (RightDotValues.filterLane ρ s 0) (RightDotValues.inputBytes s) ∧
        ((f.reg 10 - (f.reg 10 <<< 40).sshiftRight 40) >>> 24).setWidth 32 =
          Person.Conv.FastPath.Compare.accL (ρ.w 31).toNat (RightDotValues.filterLane ρ s 1) (RightDotValues.inputBytes s)) := by
  obtain ⟨ρ, shared, coords, gaps, cells, depth, _, _, memory, holds, stack, chunks, dot, _, _⟩ :=
    right_nest_cell inv ra sp
  have frame := RightCellFilter.frame_of_entry pre guard layout shared
  have packed := right_buffer_in_actual_memory memory holds coords gaps frame cells depth
  refine ⟨ρ, shared, ?_⟩
  intro n finish run
  obtain ⟨f, m, post, took, less, tail⟩ := dot run
  have lanes := RightDotValues.scalar_lanes post stack rfl chunks depth packed
  rw [← chunks] at lanes
  exact ⟨f, m, ⟨post, lanes⟩, took, less, tail⟩

end Person.Program.Linux
