import PersonScan.RightNestRank
import PersonScan.RightVisitFrame
open NoCompiler.ISA.RV64

/-! Reconstruction of the right cut within the current channel pair. -/
namespace Person.Program.Linux

open NoCompiler NoCompiler.Rel NoCompiler.Rel.Reorder
open Person.Fast

def nextPixelEnv (ρ : Env) (u : State) : Env :=
  {ρ with w := fun i => if i = 40 then ρ.w 40 + 1 else ρ.w i, m := fun _ => u.mem}

private def pixelBound : Tm := .br .bltu (.var 40) (.var 41)

private theorem otherFacts :
    rightNestFacts.all (fun f => (f == pixelBound) || (f.pure' && !f.occ 40)) =
      true := by decide +kernel

private theorem next_pixel_eval {ρ : Env} {u : State} {f : Tm}
    (pure : f.pure' = true) (absent : f.occ 40 = false) :
    f.eval (nextPixelEnv ρ u) = f.eval ρ := by
  apply Tm.eval_congr_pure f pure
  intro i occurs
  have ne : i ≠ 40 := by
    intro eq
    subst i
    rw [absent] at occurs
    exact Bool.noConfusion occurs
  exact ite_eq_right ne

theorem next_pixel_facts {ρ : Env} {u : State}
    (old : ∀ f ∈ rightNestFacts, f.B ρ = true)
    (bound : (ρ.w 40 + 1#64).toNat < (ρ.w 41).toNat) :
    ∀ f ∈ rightNestFacts, f.B (nextPixelEnv ρ u) = true := by
  intro f member
  have stable := List.all_eq_true.mp otherFacts f member
  simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at stable
  rcases stable with rfl | ⟨pure, absent⟩
  · change decide ((ρ.w 40 + 1#64).toNat < (ρ.w 41).toNat) = true
    exact decide_eq_true bound
  · exact (congrArg V.B (next_pixel_eval (u := u) pure absent)).trans (old f member)

/-- Updating the pixel coordinate changes none of the saved slot addresses
or values. Reuse the checked saved-slot reconstruction on actual post-memory. -/
theorem next_pixel_memory {ρ : Env} {s u : State}
    (memory : s.mem = rightNestSpec.C.memL.M ρ)
    (even : s.reg 23 - 1#64 = Person.ConvNest.c0R.W ρ)
    (odd : s.reg 23 = Person.ConvNest.c1R.W ρ)
    (cells : 2384 ≤ (Person.ConvNest.c0R.W ρ - ρ.w 2).toNat ∧
      2384 ≤ (Person.ConvNest.c1R.W ρ - ρ.w 2).toNat)
    (visit : RightCellReplay.PairFinished s u) :
    rightNestSpec.C.memL.M (nextPixelEnv ρ u) = u.mem := by
  let slots := rightNestSpec.C.slotsL
  let base := {ρ with m := fun _ => u.mem}
  have checks : slots.all (fun q =>
      (q.1.pure' && !q.1.occ 40) && (q.2.2.pure' && !q.2.2.occ 40)) = true :=
    by decide +kernel
  have same : ∀ ss : List (Tm × Nat × Tm), (∀ q ∈ ss, q ∈ slots) →
      stM (nextPixelEnv ρ u) ss u.mem = stM base ss u.mem := by
    intro ss
    induction ss with
    | nil => intro _; rfl
    | cons q qs ih =>
      intro sub
      have pins := List.all_eq_true.mp checks q (sub q (by simp))
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at pins
      have addr : q.1.W (nextPixelEnv ρ u) = q.1.W base :=
        (congrArg V.W (next_pixel_eval (u := u) pins.1.1 pins.1.2)).trans
          (congrArg V.W (Tm.eval_congr_pure (ρ := ρ) (ρ' := base) q.1 pins.1.1 (fun _ _ => rfl)))
      have value : q.2.2.W (nextPixelEnv ρ u) = q.2.2.W base :=
        (congrArg V.W (next_pixel_eval (u := u) pins.2.1 pins.2.2)).trans
          (congrArg V.W (Tm.eval_congr_pure (ρ := ρ) (ρ' := base) q.2.2 pins.2.1 (fun _ _ => rfl)))
      simp only [Reorder.stM, List.foldr_cons] at ih ⊢
      rw [addr, value, ih (fun q h => sub q (List.mem_cons_of_mem _ h))]
  have saved := right_visit_cut_memory memory even odd cells visit
  exact (show (cutMem slots rightNestSpec.C.mem).M (nextPixelEnv ρ u) =
    (cutMem slots rightNestSpec.C.mem).M base by
      rw [cutMem_M, cutMem_M]
      exact same slots (fun _ h => h)).trans saved

private def remaining : Tm := .rop .sub (.var 41) (.var 40)
private def inputAt : Tm := .rop .add (.var 14) (.rop .mul (.var 40) (.var 31))
private def outputAt : Tm := .rop .add
  (.rop .add (.rop .add (.var 29) (.rop .mul (.var 40) (.var 30)))
    (.rop .mul (.lit 2) (.var 39))) (.lit 1)

private theorem reg_rows : rightNestSpec.C.regsL.all (fun q =>
    ((q.1.val == 20 && q.2 == remaining) ||
     (q.1.val == 21 && q.2 == inputAt) ||
     (q.1.val == 23 && q.2 == outputAt)) ||
    (RightCellReplay.Advance.unchanged.contains q.1.val && q.2.pure' && !q.2.occ 40)) =
      true := by decide +kernel

/-- The countdown and two pointers advance by one pixel. All other cut
register equations transport directly. -/
theorem next_pixel_regs {ρ : Env} {s u : State}
    (old : ∀ q ∈ rightNestSpec.C.regsL, Rel.regN s q.1.val = q.2.W ρ)
    (visit : RightCellReplay.PairFinished s u) (regs : RightCellReplay.Advance.Registers s u)
    (oddAdvance : u.reg 23 = s.reg 23 + ρ.w 30) :
    ∀ q ∈ rightNestSpec.C.regsL, Rel.regN u q.1.val = q.2.W (nextPixelEnv ρ u) := by
  intro q member
  have rows := List.all_eq_true.mp reg_rows q member
  simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq,
    List.contains_iff_mem] at rows
  have value := old q member
  rcases rows with ((⟨reg, term⟩ | ⟨reg, term⟩) | ⟨reg, term⟩) | ⟨⟨keep, pure⟩, absent⟩
  · rw [reg, term] at value ⊢
    change s.reg 20 = ρ.w 41 - ρ.w 40 at value
    change u.reg 20 = ρ.w 41 - (ρ.w 40 + 1)
    rw [visit.1.2, value]
    bv_omega
  · rw [reg, term] at value ⊢
    have depth := old (26, .var 31) (by decide +kernel)
    change s.reg 26 = ρ.w 31 at depth
    change s.reg 21 = ρ.w 14 + ρ.w 40 * ρ.w 31 at value
    change u.reg 21 = ρ.w 14 + (ρ.w 40 + 1#64) * ρ.w 31
    rw [regs.2.1, value, depth, BitVec.add_mul, BitVec.one_mul, BitVec.add_assoc]
  · rw [reg, term] at value ⊢
    change s.reg 23 = ρ.w 29 + ρ.w 40 * ρ.w 30 + 2 * ρ.w 39 + 1 at value
    change u.reg 23 = ρ.w 29 + (ρ.w 40 + 1#64) * ρ.w 30 + 2 * ρ.w 39 + 1
    rw [oddAdvance, value, BitVec.add_mul, BitVec.one_mul]
    generalize ρ.w 40 * ρ.w 30 = x
    generalize 2#64 * ρ.w 39 = y
    bv_omega
  · exact (regs.1 _ keep).trans (value.trans
      (congrArg V.W (next_pixel_eval (u := u) pure absent)).symm)

/-- Rebuild the next pixel invariant from one checked visit with the same
channel pair. The buffer premise is the preservation projection of that
visit, instantiated with the updated valuation. -/
theorem next_pixel_inv {ρ : Env} {w : Nat → Word} {N k : Nat} {s u : State}
    (cut : Gen.CutHolds (M := PairCellReorder.mach) NoCompiler.ISA.RV64.Rel.Lowered.isa.ra
      rightNestSpec.C ρ (ρ.w NoCompiler.ISA.RV64.Rel.Lowered.isa.ra) s s)
    (ra : PairCellReorder.mach.retOk (ρ.w NoCompiler.ISA.RV64.Rel.Lowered.isa.ra))
    (uf : ρ.u = PairCellReorder.mach.uf)
    (shared : ∀ i, i < 32 → ρ.w i = w i)
    (rank : (rightNestSpec.rank.eval (Rel.regN s) s.mem ρ.w).toNat = k)
    (count : (rightNestSpec.N.eval (Rel.regN s) s.mem ρ.w).toNat = N)
    (visit : RightCellReplay.PairFinished s u) (regs : RightCellReplay.Advance.Registers s u)
    (pc : u.pc = 0x10e4a4) (live : u.exit = none) (nonzero : u.reg 20 ≠ 0)
    (cells : 2384 ≤ (Person.ConvNest.c0R.W ρ - ρ.w 2).toNat ∧
      2384 ≤ (Person.ConvNest.c1R.W ρ - ρ.w 2).toNat)
    (buffer : PairCellRightSegment.bufferInv.Holds 1 (nextPixelEnv ρ u)) :
    rightNestSpec.Inv PairCellReorder.mach NoCompiler.ISA.RV64.Rel.Lowered.isa w N (k + 1) u := by
  let next := nextPixelEnv ρ u
  have oldRegs := cut.2.2.2.2.2.2.1
  have oldMem : s.mem = rightNestSpec.C.memL.M ρ := cut.2.2.2.2.2.2.2.2.1
  have oldFacts := cut.2.2.2.2.2.2.2.2.2.2
  have oldSP : s.reg 2 = ρ.w 2 := oldRegs (2, .var 2) (by decide +kernel)
  have odd : s.reg 23 = Person.ConvNest.c1R.W ρ := oldRegs (23, Person.ConvNest.c1R) (by decide +kernel)
  have even : s.reg 23 - 1#64 = Person.ConvNest.c0R.W ρ := by
    rw [odd]
    simp only [Person.ConvNest.c0R, Person.ConvNest.c1R, Tm.W_rop, Tm.W_lit, evalR]
    bv_omega
  have newMem := next_pixel_memory oldMem even odd cells visit
  let channelSlot : Tm := .ld .ld rightNestSpec.C.memL (.rop .add (.var 2) (.lit 128))
  have channelNorm : norm channelSlot = .var 30 := by decide +kernel
  have channel (r : Env) : channelSlot.W r = r.w 30 := by
    rw [← norm_W r channelSlot, channelNorm]
    rfl
  have oldChannels : loadVal .ld s.mem (s.reg 2 + 128) = ρ.w 30 := by
    rw [oldSP, oldMem]
    exact channel ρ
  have oddAdvance := right_visit_stride (s := s) (u := u) visit regs
    (by rw [even, oldSP]; exact cells.1) (by rw [odd, oldSP]; exact cells.2)
  rw [oldChannels] at oddAdvance
  have newRegs := next_pixel_regs oldRegs visit regs oddAdvance
  have newSP : u.reg 2 = next.w 2 := newRegs (2, .var 2) (by decide +kernel)
  have newChannels : loadVal .ld u.mem (u.reg 2 + 128) = ρ.w 30 := by
    rw [newSP, ← newMem]
    exact channel next
  have boundBefore := oldFacts pixelBound (by decide +kernel)
  change decide ((ρ.w 40).toNat < (ρ.w 41).toNat) = true at boundBefore
  have less : (ρ.w 40).toNat < (ρ.w 41).toNat := of_decide_eq_true boundBefore
  have oldCount : s.reg 20 = ρ.w 41 - ρ.w 40 := oldRegs (20, remaining) (by decide +kernel)
  have successor : (ρ.w 40 + 1#64).toNat < (ρ.w 41).toNat := by
    rw [BitVec.toNat_add]
    change ((ρ.w 40).toNat + 1) % 2 ^ 64 < (ρ.w 41).toNat
    rw [Nat.mod_eq_of_lt (by omega)]
    have unequal : (ρ.w 40).toNat + 1 ≠ (ρ.w 41).toNat := by
      intro eq
      apply nonzero
      rw [visit.1.2, oldCount]
      have words : ρ.w 41 = ρ.w 40 + 1#64 := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_add]
        change (ρ.w 41).toNat = ((ρ.w 40).toNat + 1) % 2 ^ 64
        rw [Nat.mod_eq_of_lt (by omega), eq]
      rw [words]
      bv_omega
    omega
  have newCut : Gen.CutHolds (M := PairCellReorder.mach) NoCompiler.ISA.RV64.Rel.Lowered.isa.ra
      rightNestSpec.C next (next.w NoCompiler.ISA.RV64.Rel.Lowered.isa.ra) u u :=
    ⟨pc, pc, live, live, trivial, trivial, newRegs, newRegs, newMem.symm, newMem.symm,
      next_pixel_facts oldFacts successor⟩
  have nextRank : (rightNestSpec.rank.eval (Rel.regN u) u.mem next.w).toNat = k + 1 := by
    change (ρ.w 39 * ρ.w 41 + ρ.w 41 + 0xffffffffffffffff#64 * u.reg 20).toNat = k + 1
    exact right_same_pair_rank_at (ρ := ρ) (s := s) (u := u) cut rank visit
  have nextCount : (rightNestSpec.N.eval (Rel.regN u) u.mem next.w).toNat = N := by
    change (evalRW .srlw (loadVal .ld u.mem (u.reg 2 + 128)) 1#64 * ρ.w 41).toNat = N
    change (evalRW .srlw (loadVal .ld s.mem (s.reg 2 + 128)) 1#64 * ρ.w 41).toNat = N at count
    rw [newChannels]
    simpa only [oldChannels] using count
  refine ⟨next, newCut, ra, uf, ?_, nextRank, nextCount, ?_⟩
  · intro i hi
    change (if i = 40 then ρ.w 40 + 1 else ρ.w i) = w i
    rw [ite_eq_right (by omega : i ≠ 40)]
    exact shared i hi
  · intro b member
    change b ∈ [PairCellRightSegment.bufferInv] at member
    cases List.mem_singleton.mp member
    exact buffer

end Person.Program.Linux
