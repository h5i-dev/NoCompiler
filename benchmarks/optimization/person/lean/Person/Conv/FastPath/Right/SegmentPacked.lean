import Person.Conv.FastPath.Right.SegmentFrame
open NoCompiler.ISA.RV64

/-! # R's explored segment: the packed words across a visit

At the candidate cut the recorded dot jump computes the packed fold (`packed_at_cut`,
`packed_at_state`); the next cut keeps the packed invariant on the same channel pair
(`preserve_same_pair`), after a repacking map (`preserve_after_map`) and at a pair transition
(`preserve_next_pair`). -/

namespace Person.Fast.PairCellRightSegment
open NoCompiler NoCompiler.Rel NoCompiler.Rel.Gen NoCompiler.ISA.RV64.Rel.Gen NoCompiler.Rel.Reorder
open NoCompiler.ISA.RV64.Rel.Replacement.Context (domSubAll_sub)
open Person.Conv.FastPath.Right.Check (certSpec)
open Person.Generated.Replay.Right (replayCode)
set_option maxRecDepth 200000

open Person.ConvNest Person.Conv.FastPath.Compare in
/-- At the candidate cut, the recorded dot jump computes the packed fold
from the current buffer invariant and input bytes. -/
theorem packed_at_cut {e : End} (checked : dotEntryOk e = true) {ρ : Env}
    (headFacts : Person.Fast.PairCellRightFrame.path.Holds ρ)
    (path : e.2.1.Holds ρ) (jumps : ∀ r ∈ e.2.2, r.1.Fact r.2.1 r.2.2 ρ)
    (holds : bufferInv.Holds spec.C.mem ρ) {m : Word → Byte}
    (mem : ∀ a, a.toNat < (ρ.w 2).toNat → ρ.m 1 a = m a) :
    ρ.w (fb 0) = accR (ρ.w 42).toNat
      (fW m (ρ.w 16) (ρ.w 31).toNat (2 * (ρ.w 39).toNat))
      (fW m (ρ.w 16) (ρ.w 31).toNat (2 * (ρ.w 39).toNat + 1))
      (xIn m (ρ.w 14) (ρ.w 31).toNat (ρ.w 40).toNat) := by
  have f (t : Tm) (member : t ∈ Person.Fast.PairCellRightFrame.cutFacts) :=
    fact_of headFacts member
  have d8 := f (.br .beq (.var 31) (.rop .mul (.lit 8) (.var 42))) (by native_decide)
  have count := f (.bnot (.br .bltu (.lit 32) (.var 42))) (by native_decide)
  simp only [Tm.B_br, Tm.W_rop, Tm.W_var, Tm.W_lit, evalBr, evalR, beq_iff_eq] at d8
  simp only [Tm.B_bnot, Tm.B_br, Tm.W_var, Tm.W_lit, evalBr, BitVec.ult, Bool.not_eq_true'] at count
  have n32 : (ρ.w 42).toNat ≤ 32 := Nat.le_of_not_gt (of_decide_eq_false count)
  have depth : (ρ.w 31).toNat = 8 * (ρ.w 42).toNat := by
    rw [d8, BitVec.toNat_mul]
    exact Nat.mod_eq_of_lt (by change 8 * (ρ.w 42).toNat < 2 ^ 64; omega)
  have head : P0R.Holds ρ := by
    have sub : P0R.all (fun q => Person.Fast.PairCellRightFrame.path.contains q) = true := by native_decide
    intro q hq
    exact headFacts q (List.contains_iff_mem.mp (List.all_eq_true.mp sub q hq))
  obtain ⟨pixel, pair, channel, _, dimensions, h, w, _, outputStack, stack⟩ := headR head
  have outputOrder := f (.bnot (.br .bltu
    (.rop .add (.var 29) (.rop .mul (.rop .mul (.var 3) (.var 4)) (.var 30))) (.var 29))) (by native_decide)
  simp only [Tm.B_bnot, Tm.B_br, Tm.W_rop, Tm.W_var, evalBr, evalR, BitVec.ult, Bool.not_eq_true'] at outputOrder
  have noWrap := Person.NestArith.nowrap (BitVec.le_def.mpr
    (Nat.le_of_not_gt (of_decide_eq_false outputOrder)))
  rw [(offR head).2.2.1] at noWrap
  rw [Nat.mod_eq_of_lt noWrap] at outputStack
  let len := Tm.rop .mul (.rop .mul (.var 3) (.var 4)) (.var 31)
  have inputOrder := f (.bnot (.br .bltu (.rop .add (.var 14) len) (.var 14))) (by native_decide)
  have inputOutput := f (.bnot (.br .bltu (.var 29) (.rop .add (.var 14) len))) (by native_decide)
  simp only [len, Tm.B_bnot, Tm.B_br, Tm.W_rop, Tm.W_var, evalBr, evalR, BitVec.ult,
    Bool.not_eq_true'] at inputOrder inputOutput
  have fromInput : ρ.w 14 ≤ ρ.w 14 + ρ.w 3 * ρ.w 4 * ρ.w 31 :=
    BitVec.le_def.mpr (Nat.le_of_not_gt (of_decide_eq_false inputOrder))
  have toOutput : ρ.w 14 + ρ.w 3 * ρ.w 4 * ρ.w 31 ≤ ρ.w 29 :=
    BitVec.le_def.mpr (Nat.le_of_not_gt (of_decide_eq_false inputOutput))
  have hD : ρ.w 31 ≤ 256#64 := BitVec.le_def.mpr (by change (ρ.w 31).toNat ≤ 256; omega)
  have pixelBound : (ρ.w 40).toNat < (ρ.w 3).toNat * (ρ.w 4).toNat := by
    rw [dimensions, BitVec.toNat_mul, Nat.mod_eq_of_lt] at pixel
    · exact pixel
    · have bound := Nat.mul_le_mul h w
      omega
  have inputBelow (i : Nat) (hi : i < 8 * (ρ.w 42).toNat) :
      (ρ.w 14 + ρ.w 40 * ρ.w 31 + BitVec.ofNat 64 i).toNat < (ρ.w 2).toNat := by
    have off := Person.NestArith.rowR pixelBound (x := i) (OD := (ρ.w 31).toNat) (by omega)
    obtain ⟨addr, below⟩ := Person.NestArith.below fromInput toOutput
      (k := (ρ.w 40).toNat * (ρ.w 31).toNat + i) (by
        rw [prod3_small (BitVec.le_def.mpr h) (BitVec.le_def.mpr w) hD]
        exact off)
    rw [BitVec.ofNat_add, BitVec.ofNat_mul, BitVec.ofNat_toNat, BitVec.ofNat_toNat, ← BitVec.add_assoc]
      at addr
    simp only [BitVec.setWidth_eq] at addr
    rw [addr]
    omega
  have packed := packed_from_end checked path jumps stack n32 (packed_values holds depth) inputBelow
  rw [packed]
  unfold accR
  apply Person.Conv.FastPath.Folds.bsum_congr
  intro t ht
  apply Person.Conv.FastPath.Folds.bsum_congr
  intro j hj
  have index : 8 * t + j < 8 * (ρ.w 42).toNat := by omega
  have inAddr : ρ.w 14 + BitVec.ofNat 64 ((ρ.w 40).toNat * (ρ.w 31).toNat + (8 * t + j)) =
      ρ.w 14 + ρ.w 40 * ρ.w 31 + BitVec.ofNat 64 (8 * t + j) := by
    rw [BitVec.ofNat_add, BitVec.ofNat_mul, BitVec.ofNat_toNat, BitVec.ofNat_toNat, ← BitVec.add_assoc]
    simp only [BitVec.setWidth_eq]
  have filter (b : Nat) (hb : b ≤ 1) :
      fW (ρ.m 1) (ρ.w 16) (ρ.w 31).toNat (2 * (ρ.w 39).toNat + b) (8 * t + j) =
        fW m (ρ.w 16) (ρ.w 31).toNat (2 * (ρ.w 39).toNat + b) (8 * t + j) := by
    unfold fW sb
    congr 1
    apply mem
    let c := BitVec.ofNat 64 (2 * (ρ.w 39).toNat + b)
    let i := BitVec.ofNat 64 (8 * t + j)
    have cNat : c.toNat = 2 * (ρ.w 39).toNat + b :=
      Nat.mod_eq_of_lt (by omega)
    have iNat : i.toNat = 8 * t + j :=
      Nat.mod_eq_of_lt (by omega)
    have below := filter_address_below headFacts
      (i := i) (channel := c) (by rw [iNat]; omega) (by rw [cNat]; omega)
    rw [BitVec.ofNat_add, BitVec.ofNat_mul, BitVec.ofNat_toNat, BitVec.setWidth_eq, ← BitVec.add_assoc]
    change (ρ.w 16 + c * ρ.w 31 + i).toNat < (ρ.w 2).toNat
    exact Nat.lt_of_lt_of_le below (by omega)
  have f0 := filter 0 (by decide)
  rw [Nat.add_zero] at f0
  rw [f0, filter 1 (by decide)]
  unfold xIn sb
  rw [inAddr]
  dsimp only
  rw [mem _ (inputBelow _ index)]

open Person.Conv.FastPath.Compare in
/-- The packed result in the machine state represented by the explored cut. -/
theorem packed_at_state {e : End} (checked : dotEntryOk e = true) {ρ : Env} {v : State}
    {w0 : Nat → Word} (regs : ∀ i, i < 32 → ρ.w i = w0 i)
    (start : Rep (NoCompiler.ISA.RV64.Rel.Lowered.machU Person.RqContract.u) NoCompiler.ISA.RV64.Rel.Lowered.isa.ra ρ spec.start v)
    (headFacts : Person.Fast.PairCellRightFrame.path.Holds ρ)
    (path : e.2.1.Holds ρ) (jumps : ∀ r ∈ e.2.2, r.1.Fact r.2.1 r.2.2 ρ)
    (holds : ∀ B ∈ spec.bufs, B.Holds spec.C.mem ρ) :
    ρ.w (fb 0) = accR (ρ.w 42).toNat
      (fW v.mem (w0 16) (w0 31).toNat (2 * (ρ.w 39).toNat))
      (fW v.mem (w0 16) (w0 31).toNat (2 * (ρ.w 39).toNat + 1))
      (xIn v.mem (w0 14) (w0 31).toNat (ρ.w 40).toNat) := by
  rw [← regs 16 (by decide), ← regs 31 (by decide), ← regs 14 (by decide)]
  apply packed_at_cut checked headFacts path jumps (holds bufferInv (by change bufferInv ∈ [bufferInv]; simp))
  intro x below
  have h : Person.ConvNest.P0R.Holds ρ := by
    have sub : Person.ConvNest.P0R.all
        (fun q => Person.Fast.PairCellRightFrame.path.contains q) = true := by native_decide
    intro q hq
    exact headFacts q (List.contains_iff_mem.mp (List.all_eq_true.mp sub q hq))
  have stack := (Person.ConvNest.headR h).2.2.2.2.2.2.2.2.2
  have stackTerm : stackSt 2384 spec.start.mem = some 1 := by native_decide
  have startMem : v.mem = spec.start.mem.M ρ := start.2.2.2.2.1
  rw [startMem, stackSt_M below (by omega) stackTerm]

/-- The checked endpoint theorem covers scratch and the two output cells. -/
private def suffixWrites (ρ : Env) (x : Word) : Prop :=
  (zoneR (ρ.w NoCompiler.ISA.RV64.Rel.Lowered.isa.sp) 0 136).mem x ∨ ∃ c ∈ cells, c.W ρ = x

private theorem outsideSuffix {ρ : Env} {x : Word}
    (safe : ¬ (zoneR (ρ.w NoCompiler.ISA.RV64.Rel.Lowered.isa.sp) 0 136).mem x ∧ ∀ c ∈ cells, c.W ρ ≠ x) :
    ¬ suffixWrites ρ x := by
  rintro (scratch | ⟨c, hc, hit⟩)
  · exact safe.1 scratch
  · exact safe.2 c hc hit

private theorem suffixFrame {ρ : Env} {before after : Mem}
    (checked : ∀ x, ¬ (zoneR (ρ.w NoCompiler.ISA.RV64.Rel.Lowered.isa.sp) 0 136).mem x →
      (∀ c ∈ cells, c.W ρ ≠ x) → after x = before x) :
    NoCompiler.Machine.MemoryFrameOn (suffixWrites ρ) before after :=
  fun x outside => checked x (fun hit => outside (.inl hit))
    (fun c hc hit => outside (.inr ⟨c, hc, hit⟩))

private def packedWordAt (addr lo hi : Word) (mem : Mem) : Prop :=
  loadVal .ld mem addr = (loadVal .lb mem hi <<< 24) + loadVal .lb mem lo

private theorem transportPackedWord {ρ : Env} {before after : Mem} {addr lo hi : Word}
    (frame : NoCompiler.Machine.MemoryFrameOn (suffixWrites ρ) before after)
    (word : ∀ j < 8, ¬ suffixWrites ρ (addr + BitVec.ofNat 64 j))
    (low : ¬ suffixWrites ρ lo) (high : ¬ suffixWrites ρ hi)
    (packed : packedWordAt addr lo hi before) :
    packedWordAt addr lo hi after := by
  let reads (x : Word) := (∃ j < 8, x = addr + BitVec.ofNat 64 j) ∨ x = lo ∨ x = hi
  have locality : NoCompiler.Machine.ReadsOnlyOn reads (packedWordAt addr lo hi) := by
    intro m m' agree old
    have contents : loadVal .ld m' addr = loadVal .ld m addr :=
      NoCompiler.Rel.loadVal_congr .ld
        (Machine.readLE_congr (fun j hj => agree _ (.inl ⟨j, hj, rfl⟩)))
    have loByte := agree lo (.inr (.inl rfl))
    have hiByte := agree hi (.inr (.inr rfl))
    unfold packedWordAt at old ⊢
    simp only [Person.ConvNest.lb_val] at old ⊢
    rwa [contents, loByte, hiByte]
  refine NoCompiler.Machine.MemoryFrameOn.transport (reads := reads) (writes := suffixWrites ρ)
    (before := before) (after := after) (P := packedWordAt addr lo hi) frame locality ?_ packed
  intro x hx
  rcases hx with (⟨j, hj, rfl⟩ | rfl | rfl)
  · exact word j hj
  · exact low
  · exact high

private theorem filterPairHigh (filter pair depth i : Word) :
    filter + (2#64 * pair) * depth + depth + i =
      filter + (2#64 * pair + 1#64) * depth + i := by
  simp [BitVec.add_mul, BitVec.add_assoc]

/-- The actual next cut preserves the packed invariant on a visit which
does not advance the channel pair. -/
theorem preserve_same_pair {e : End} (he : e ∈ ends) (noMap : mapRecs e.2.2 = [])
    {ρ : Env} (headFacts : Person.Fast.PairCellRightFrame.path.Holds ρ)
    (path : e.2.1.Holds ρ) (old : bufferInv.Holds spec.C.mem ρ) :
    bufferInv.Holds spec.C.mem
      (ρ.cutUsing (pin spec.C [] e.1 e.1) (spec.C.memories e.1 e.1)) := by
  let next := ρ.cutUsing (pin spec.C [] e.1 e.1) (spec.C.memories e.1 e.1)
  have keep (k : Nat) (h : k ∉ spec.C.vars) : next.w k = ρ.w k := by
    simp [next, Env.cutUsing, pin_none h]
  have sp := keep 2 (by decide)
  have filter := keep 16 (by decide)
  have depth := keep 31 (by decide)
  have channel := channel_without_map he noMap ρ
  have memory : next.m spec.C.mem = e.1.mem.M ρ := by
    rw [memE_M]
    rfl
  have head : Person.ConvNest.P0R.Holds ρ := by
    have sub : Person.ConvNest.P0R.all
        (fun q => Person.Fast.PairCellRightFrame.path.contains q) = true := by native_decide
    intro q hq
    exact headFacts q (List.contains_iff_mem.mp (List.all_eq_true.mp sub q hq))
  obtain ⟨_, hj, _, _, _, _, _, _, _, _⟩ := Person.ConvNest.headR head
  have dim := Person.ConvNest.fact_of headFacts (show Tm.bnot (.br .bltu (.lit 256) (.var 31)) ∈
      Person.Fast.PairCellRightFrame.cutFacts by native_decide)
  simp only [Tm.B_bnot, Tm.B_br, Tm.W_var, Tm.W_lit, evalBr,
    Bool.not_eq_true', BitVec.ult] at dim
  have dimBound : (ρ.w 31).toNat ≤ 256 := Nat.le_of_not_gt (of_decide_eq_false dim)
  have frame : NoCompiler.Machine.MemoryFrameOn (suffixWrites ρ) (ρ.m 1) (next.m spec.C.mem) :=
    suffixFrame fun _ scratch outputs => by
      rw [memory]
      exact frame_without_map he noMap path scratch outputs
  intro i hi
  have index : i.toNat < (ρ.w 31).toNat := by
    change i < next.w 31 at hi
    rw [depth] at hi
    exact BitVec.lt_def.mp hi
  have safeFilter (b : Nat) (hb : b ≤ 1) :
      ¬ suffixWrites ρ (ρ.w 16 + (2#64 * ρ.w 39 + BitVec.ofNat 64 b) * ρ.w 31 + i) := by
    apply outsideSuffix (below_output_separated headFacts (filter_address_below headFacts index ?_))
    rw [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
    change ((2 * (ρ.w 39).toNat) % 2 ^ 64 + b % 2 ^ 64) % 2 ^ 64 < _
    rw [Nat.mod_eq_of_lt (by omega : 2 * (ρ.w 39).toNat < 2 ^ 64),
      Nat.mod_eq_of_lt (a := b) (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  have safeLow : ¬ suffixWrites ρ (ρ.w 16 + (2#64 * ρ.w 39) * ρ.w 31 + i) := by
    simpa only [BitVec.add_zero] using safeFilter 0 (by decide)
  have safeHigh : ¬ suffixWrites ρ (ρ.w 16 + (2#64 * ρ.w 39) * ρ.w 31 + ρ.w 31 + i) := by
    rw [filterPairHigh]
    exact safeFilter 1 (by decide)
  change packedWordAt (next.w 2 + 136#64 + 8 * i)
    (next.w 16 + (2#64 * next.w 39) * next.w 31 + i)
    (next.w 16 + (2#64 * next.w 39) * next.w 31 + next.w 31 + i) (next.m spec.C.mem)
  rw [sp, filter, channel, depth]
  exact transportPackedWord frame
    (fun j hj => outsideSuffix (packed_byte_separated headFacts
      (Nat.lt_of_lt_of_le index dimBound) hj)) safeLow safeHigh (old i (BitVec.lt_def.mpr index))

/-- A repacking path uses the fresh memory produced by the map. The
ordinary stores after the jump preserve its packed words. -/
theorem preserve_after_map {e : End} (he : e ∈ ends) {J : MapSpec} {d : Nat} {head : Rel.Side}
    {ρ next : Env} {B : BufInv} (path : e.2.1.Holds ρ) (packed : J.Fact d head ρ)
    (memoryBase : Rel.base e.1.mem = .mvar (fb d))
    (nextMemory : next.m spec.C.mem = e.1.mem.M ρ)
    (base : B.base.W next = J.base.W (J.bEnv head ρ))
    (count : B.N.W next = J.NN (J.bEnv head ρ))
    (contents : ∀ i, i < B.N.W next →
      B.Hv next i = J.H (J.bEnv head ρ) (J.k0.W (J.bEnv head ρ) + i))
    (headFacts : Person.Fast.PairCellRightFrame.path.Holds ρ)
    (bufferAddress : B.base.W next = ρ.w 2 + 136#64)
    (depthBound : (B.N.W next).toNat ≤ 256) :
    B.Holds spec.C.mem next := by
  intro i hi
  have frame (j : Nat) (hj : j < 8) :
      next.m spec.C.mem (B.base.W next + 8 * i + BitVec.ofNat 64 j) =
      ρ.m (fb d) (B.base.W next + 8 * i + BitVec.ofNat 64 j) := by
    rw [nextMemory]
    have hlt := Nat.lt_of_lt_of_le (BitVec.lt_def.mp hi) depthBound
    obtain ⟨scratch, outputs⟩ := packed_byte_separated headFacts hlt hj
    rw [bufferAddress]
    have h := ordinary_frame he path scratch outputs
    rw [memoryBase, Tm.M_mvar] at h
    exact h
  rw [NoCompiler.Rel.loadVal_congr .ld (Machine.readLE_congr frame), base, contents i hi]
  exact MapSpec.Mem.loadWord J packed.1 (count ▸ hi)

/-- Preserve the freshly packed words at a channel-pair transition. -/
theorem preserve_next_pair {e : End} (he : e ∈ ends) {J : MapSpec} {d : Nat} {head : Rel.Side}
    (oneMap : mapRecs e.2.2 = [(J, d, head)]) {ρ : Env}
    (facts : Person.Fast.PairCellRightFrame.path.Holds ρ) (path : e.2.1.Holds ρ)
    (stable : J.stable d head = true) (packed : J.Fact d head ρ) :
    bufferInv.Holds spec.C.mem
      (ρ.cutUsing (pin spec.C [] e.1 e.1) (spec.C.memories e.1 e.1)) := by
  have shape := (footprint_at he).2
  unfold mapFootprint at shape
  rw [oneMap] at shape
  simp only [mapGeometry, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
    Bool.not_eq_true', bne_iff_ne, List.contains_iff_mem] at shape
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨arena, cv⟩, fresh⟩, counter⟩, advances⟩, base⟩, bound⟩, address⟩, value⟩, memIndex⟩ := shape
  let next := ρ.cutUsing (pin spec.C [] e.1 e.1) (spec.C.memories e.1 e.1)
  have keep (k : Nat) (h : k ∉ spec.C.vars) : next.w k = ρ.w k := by
    simp [next, Env.cutUsing, pin_none h]
  have sp := keep 2 (by decide)
  have filter := keep 16 (by decide)
  have depth := keep 31 (by decide)
  have channel : next.w 39 = ρ.w 39 + 1#64 := by
    have checked := (footprint_at he).1.2
    unfold channelBinding at checked
    rw [oneMap] at checked
    have pinEq : pin spec.C [] e.1 e.1 39 = some (.rop .add (.var 39) (.lit 1)) :=
      beq_iff_eq.mp checked
    simp [next, Env.cutUsing, pinEq, evalR]
  have memory : next.m spec.C.mem = e.1.mem.M ρ := by
    rw [memE_M]
    rfl
  have normEq (t u : Tm) (h : norm t = norm u) (env : Env) : t.W env = u.W env := by
    rw [← norm_W env t, ← norm_W env u, h]
  have boundEq (env : Env) : ((J.inst d head repackIndex).bound).W env = env.w 31 := by
    rw [← norm_W, bound, Tm.W_var]
  have baseEq : J.base.W (J.bEnv head ρ) = ρ.w 2 + 136#64 := by
    rw [← (J.stable_parts stable ρ).1]
    exact normEq _ _ base ρ
  have headR : Person.ConvNest.P0R.Holds ρ := by
    have sub : Person.ConvNest.P0R.all
        (fun q => Person.Fast.PairCellRightFrame.path.contains q) = true := by native_decide
    intro q hq
    exact facts q (List.contains_iff_mem.mp (List.all_eq_true.mp sub q hq))
  obtain ⟨_, hj, _, even, _, _, _, od, outSp, stack⟩ := Person.ConvNest.headR headR
  have limit := Person.ConvNest.fact_of facts (show Tm.bnot (.br .bltu (.lit 256) (.var 31)) ∈
    Person.Fast.PairCellRightFrame.cutFacts by native_decide)
  have ordered := Person.ConvNest.fact_of facts (show Tm.bnot (.br .bltu
      (.rop .add (.var 29) (.rop .mul (.rop .mul (.var 3) (.var 4)) (.var 30))) (.var 29)) ∈
      Person.Fast.PairCellRightFrame.cutFacts by native_decide)
  simp only [Tm.B_bnot, Tm.B_br, Tm.W_var, Tm.W_rop, Tm.W_lit, evalBr, evalR,
    Bool.not_eq_true', BitVec.ult] at limit ordered
  have dim : (ρ.w 31).toNat ≤ 256 := Nat.le_of_not_gt (of_decide_eq_false limit)
  have noWrap := Person.NestArith.nowrap (BitVec.le_def.mpr
    (Nat.le_of_not_gt (of_decide_eq_false ordered)))
  rw [(Person.ConvNest.offR headR).2.2.1] at noWrap
  rw [Nat.mod_eq_of_lt noWrap] at outSp
  have guard := path _ advances
  change (norm nextChannelTest).B ρ = true at guard
  rw [norm_B] at guard
  simp only [nextChannelTest, Tm.B_br, Tm.W_rop, Tm.W_var, Tm.W_lit, evalBr, evalR,
    BitVec.slt_eq_decide, decide_eq_true_eq] at guard
  have pairNat : (2#64 * (ρ.w 39 + 1#64)).toNat = 2 * (ρ.w 39).toNat + 2 := by
    rw [BitVec.mul_add, BitVec.toNat_add, BitVec.toNat_mul]
    change ((2 * (ρ.w 39).toNat) % 2 ^ 64 + 2) % 2 ^ 64 = _
    rw [Nat.mod_eq_of_lt (by omega : 2 * (ρ.w 39).toNat < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
  have signed (a : Word) (small : a.toNat ≤ 256) : a.toInt = a.toNat := by
    rw [BitVec.toInt_eq_toNat_cond]
    split <;> omega
  have two : 2#64 * (ρ.w 39 + 1#64) = 2#64 * ρ.w 39 + 2#64 := by
    simp [BitVec.mul_add]
  change (2#64 * ρ.w 39 + 2#64).toInt < (ρ.w 30).toInt at guard
  rw [← two] at guard
  rw [signed _ (by rw [pairNat]; omega), signed _ od] at guard
  have half := (Person.NestArith.srlw_half _ od even).2
  have channelBound (b : Nat) (hb : b ≤ 1) :
      (2#64 * (ρ.w 39 + 1#64) + BitVec.ofNat 64 b).toNat < (ρ.w 30).toNat := by
    rw [BitVec.toNat_add, pairNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := b) (by omega),
      Nat.mod_eq_of_lt (by omega)]
    omega
  have mapBelow (x : Word) (hx : x.toNat < (ρ.w 29).toNat) :
      ρ.m (fb d) x = head.mem.M ρ x := by
    rw [← (J.stable_parts stable ρ).2]
    apply packed.1.1
    have baseNat : (ρ.w 2 + 136#64).toNat = (ρ.w 2).toNat + 136 := by
      rw [BitVec.toNat_add]
      change ((ρ.w 2).toNat + 136) % 2 ^ 64 = _
      exact Nat.mod_eq_of_lt (by omega)
    rw [baseEq, BitVec.toNat_sub, baseNat, Nat.mod_eq_of_lt (by omega)]
    have countEq := boundEq ρ
    change (J.subT head (.rop .sub J.N J.k0)).W ρ = ρ.w 31 at countEq
    rw [(J.stable_parts stable ρ).1] at countEq
    change J.NN (J.bEnv head ρ) = ρ.w 31 at countEq
    rw [countEq]
    omega
  intro i hi
  have index : i.toNat < (ρ.w 31).toNat := by
    change i < next.w 31 at hi
    rw [depth] at hi
    exact BitVec.lt_def.mp hi
  have fromMap := MapSpec.inst_ok stable cv (by simpa using fresh)
    (Ne.symm counter) packed i
  unfold BInst.Ok at fromMap
  rw [boundEq] at fromMap
  have eq := fromMap (by simpa [Env.setW, repackIndex] using index)
  have addr := normEq _ _ address (ρ.setW repackIndex i)
  have val := normEq _ _ value (ρ.setW repackIndex i)
  rw [addr, val] at eq
  have headMem := (setW_agree (ρ := ρ) (x := i) (Nat.le_refl repackIndex)).M head.mem memIndex
  simp only [repackedWord, Tm.W_rop, Tm.W_sh, Tm.W_ld] at eq
  rw [headMem] at eq
  simp only [repackedAddress, MapSpec.inst, Tm.W_rop,
    Tm.W_lit, Tm.W_var, evalR, evalSh, Env.setW, repackIndex, Nat.reduceEqDiff,
    ite_true, ite_false] at eq
  have frame : NoCompiler.Machine.MemoryFrameOn (suffixWrites ρ) (ρ.m (fb d)) (next.m spec.C.mem) :=
    suffixFrame fun _ scratch outputs => by
      rw [memory]
      have same := ordinary_frame he path scratch outputs
      rw [arena, Tm.M_mvar] at same
      exact same
  have lowAddr :
      ρ.w 16 + 2#64 * ρ.w 31 + 2#64 * ρ.w 39 * ρ.w 31 + i =
        ρ.w 16 + (2#64 * (ρ.w 39 + 1#64)) * ρ.w 31 + i := by
    simp only [BitVec.mul_add, BitVec.mul_one, BitVec.add_mul]
    ac_rfl
  have highAddr :
      ρ.w 16 + 2#64 * ρ.w 31 + 2#64 * ρ.w 39 * ρ.w 31 + (ρ.w 31 + i) =
        ρ.w 16 + (2#64 * (ρ.w 39 + 1#64) + BitVec.ofNat 64 1) * ρ.w 31 + i := by
    simp only [BitVec.mul_add, BitVec.mul_one, BitVec.add_mul]
    change _ = ρ.w 16 + (2#64 * ρ.w 39 * ρ.w 31 + 2#64 * ρ.w 31 + 1#64 * ρ.w 31) + i
    rw [BitVec.one_mul]
    ac_rfl
  simp only [Person.ConvNest.lb_val] at eq
  change _ = (BitVec.signExtend 64
      (head.mem.M ρ (ρ.w 16 + 2#64 * ρ.w 31 + 2#64 * ρ.w 39 * ρ.w 31 + (ρ.w 31 + i))) <<< 24) +
    BitVec.signExtend 64
      (head.mem.M ρ (ρ.w 16 + 2#64 * ρ.w 31 + 2#64 * ρ.w 39 * ρ.w 31 + i)) at eq
  rw [lowAddr, highAddr] at eq
  have lowBelow := filter_address_below facts index (channelBound 0 (by decide))
  have highBelow := filter_address_below facts index (channelBound 1 (by decide))
  have lowBelow' : (ρ.w 16 + (2#64 * (ρ.w 39 + 1#64)) * ρ.w 31 + i).toNat <
      (ρ.w 29).toNat := by
    simpa only [BitVec.add_zero] using lowBelow
  have highBelow' : (ρ.w 16 + (2#64 * (ρ.w 39 + 1#64)) * ρ.w 31 + ρ.w 31 + i).toNat <
      (ρ.w 29).toNat := by
    rw [filterPairHigh]
    exact highBelow
  have freshWord : packedWordAt (ρ.w 2 + 136#64 + 8 * i)
      (ρ.w 16 + (2#64 * (ρ.w 39 + 1#64)) * ρ.w 31 + i)
      (ρ.w 16 + (2#64 * (ρ.w 39 + 1#64)) * ρ.w 31 + ρ.w 31 + i) (ρ.m (fb d)) := by
    unfold packedWordAt
    simp only [Person.ConvNest.lb_val]
    rw [mapBelow _ lowBelow', mapBelow _ highBelow', filterPairHigh]
    exact eq
  change packedWordAt (next.w 2 + 136#64 + 8 * i)
    (next.w 16 + (2#64 * next.w 39) * next.w 31 + i)
    (next.w 16 + (2#64 * next.w 39) * next.w 31 + next.w 31 + i) (next.m spec.C.mem)
  rw [sp, filter, depth, channel]
  exact transportPackedWord frame
    (fun j hj => outsideSuffix (packed_byte_separated facts (Nat.lt_of_lt_of_le index dim) hj))
    (outsideSuffix (below_output_separated facts lowBelow'))
    (outsideSuffix (below_output_separated facts highBelow')) freshWord

end Person.Fast.PairCellRightSegment
