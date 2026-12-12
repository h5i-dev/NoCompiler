import Person.Fast.RightCellReplay
open NoCompiler.ISA.RV64
open NoCompiler.ISA.RV64.Rel

/-! The pair visit ends at the pair boundary exactly when the pixel countdown
reaches zero. `RightCellReplay.PairFinished` keeps the endpoint and the
countdown separately; here the checked branch at 0x10e4a0 links them. -/

set_option maxRecDepth 60000
set_option maxHeartbeats 1200000

namespace PersonScan.RightPair
open NoCompiler NoCompiler.Rel NoCompiler.Rel.Gen NoCompiler.ISA.RV64.Rel.Gen
open Person.Fast Person.Fast.RightCellReplay
open Person.Fast.PersonFullUse Person.Fast.PersonEndpointUse
open Person.Conv.FinalImage (cRcF)
open Person.ConvHot (Drc)

private def countdown : Tm := .rop .add (.var 20) (.lit 0xffffffffffffffff)
private def zeroTest : Tm := .br .beq countdown (.lit 0)

private def resultByte : Tm :=
  .rop .min (.rop .max (.rwop .addw (.var 10) (.var 25)) (.var 27)) (.var 9)

private theorem branchChecked : Advance.outcomes.all (fun o =>
    o.2.any (fun p => norm p.1 == norm zeroTest && p.2 == (o.1.pc == some 0x10e3b4))) = true := by
  decide +kernel

private theorem effectsRegs : Advance.outcomes.all (fun o =>
    (Advance.unchanged.all (fun r => norm (get o.1 r) == .var r)) &&
    (norm (get o.1 21) == norm (.rop .add (.var 21) (.var 26))) &&
    (get o.1 1 == .var 1) &&
    (norm (get o.1 23) == norm
      (.rop .add (.var 23) (.ld .ld o.1.mem (.rop .add (.var 2) (.lit 128)))))) =
    true := by decide +kernel

private theorem bounded : Advance.unchanged.all (fun r => decide (r < 32)) = true := by decide

private theorem effects : Advance.outcomes.all (fun o =>
    (o.1.pc == some 0x10e4a4 || o.1.pc == some 0x10e3b4) &&
    (norm (get o.1 20) == norm countdown) &&
    (norm o.1.mem == norm (.st 1 (.mvar 0) (.var 23) resultByte))) = true := by
  decide +kernel

/-- The endpoint is the pair boundary iff the countdown is zero. -/
def Branch (u : State) : Prop := u.pc = 0x10e3b4 ↔ u.reg 20 = 0#64

theorem writes_odd_branch {s finish : State} {n : Nat}
    (pc : s.pc = 0x10e480) (live : s.exit = none) (link : aligned (s.reg 1) 4)
    (run : Core.Run.N (NoCompiler.ISA.RV64.Rel.Replacement.Context.stepOf cRcF) (inDom Drc) n s finish) :
    ∃ u m, (Advance.OddPost s u ∧ Branch u) ∧
      Core.Steps (NoCompiler.ISA.RV64.Rel.Replacement.Context.stepOf cRcF) (inDom Drc) s u ∧
      Core.Run.N (NoCompiler.ISA.RV64.Rel.Replacement.Context.stepOf cRcF) (inDom Drc) m u finish ∧ m < n := by
  have rep := Gen.entrySide_rep (M := mach cRcF) 1 s Advance.entry pc live trivial
  refine applyPlan (Post := fun u => Advance.OddPost s u ∧ Branch u) Advance.linked
    Advance.accepted rep link (by simp [Advance.seed, factsPath, Path.Holds]) run ?_
  intro o member path u hu
  change o ∈ Advance.outcomes at member
  have pins := List.all_eq_true.mp effects o member
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at pins
  obtain ⟨⟨endpoint, counter⟩, store⟩ := pins
  let ρ := Gen.entryEnv (M := mach cRcF) s
  have count := hu.2.2.1 20 (by decide)
  have eq := congrArg (Tm.W ρ) counter
  rw [norm_W, norm_W] at eq
  rw [eq] at count
  have count0 : u.reg 20 = countdown.W ρ := count
  change u.reg 20 = s.reg 20 + 0xffffffffffffffff#64 at count
  have memory : u.mem = o.1.mem.M ρ := hu.2.2.2.2.1
  have eq := congrArg (Tm.M ρ) store
  rw [show (norm o.1.mem).M ρ = o.1.mem.M ρ from congrArg V.M (norm_eval ρ _),
    show (norm (.st 1 (.mvar 0) (.var 23) resultByte)).M ρ =
      (Tm.st 1 (.mvar 0) (.var 23) resultByte).M ρ from congrArg V.M (norm_eval ρ _)] at eq
  have pins := List.all_eq_true.mp effectsRegs o member
  simp only [Bool.and_eq_true, beq_iff_eq] at pins
  have word (r : Nat) (hr : r < 32) {t : Tm}
      (eq : norm (get o.1 r) = norm t) : Rel.regN u r = t.W ρ := by
    have hw := hu.2.2.1 r hr
    change Rel.regN u r = (get o.1 r).W ρ at hw
    have term := congrArg (Tm.W ρ) eq
    rw [norm_W, norm_W] at term
    exact hw.trans term
  have registers : Advance.Registers s u := by
    refine ⟨?_, word 21 (by decide) pins.1.1.2, ?_, hu.2.1, ?_⟩
    · intro r member
      have hr := of_decide_eq_true (List.all_eq_true.mp bounded r member)
      have pin := beq_iff_eq.mp (List.all_eq_true.mp pins.1.1.1 r member)
      have h := word r hr (t := .var r) (pin.trans (by rfl))
      change Rel.regN u r = Gen.regN (M := mach cRcF) s r at h
      unfold Gen.regN at h
      simp only [ite_eq_left hr] at h
      exact h
    · have h := word 23 (by decide) pins.2
      change u.reg 23 = s.reg 23 + loadVal .ld (o.1.mem.M ρ) (s.reg 2 + 128) at h
      rw [← memory] at h
      exact h
    · have keep := hu.2.2.1 1 (by decide)
      rw [pins.1.2] at keep
      change u.reg 1 = s.reg 1 at keep
      exact keep.symm ▸ link
  have post : Advance.OddPost s u :=
    ⟨endpoint.elim (fun h => .inl (pc_of_output hu h)) (fun h => .inr (pc_of_output hu h)),
      (count.trans (by bv_omega)), memory.trans eq, registers⟩
  refine ⟨post, ?_⟩
  obtain ⟨p, inPath, test⟩ := List.any_eq_true.mp (List.all_eq_true.mp branchChecked o member)
  simp only [Bool.and_eq_true, beq_iff_eq] at test
  have holds := path p inPath
  rw [← norm_B ρ p.1, test.1, norm_B, test.2] at holds
  have test0 : zeroTest.B ρ = evalBr .beq (countdown.W ρ) ((Tm.lit 0).W ρ) := Tm.B_br _ _ _ _
  rw [test0, ← count0] at holds
  change (u.reg 20 == 0#64) = (o.1.pc == some 0x10e3b4) at holds
  rcases endpoint with h | h
  · have upc := pc_of_output hu h
    rw [h, (by decide : ((some 0x10e4a4 : Option Word) == some 0x10e3b4) = false)] at holds
    change NoCompiler.ISA.RV64.State.pc u = 0x10e3b4 ↔ NoCompiler.ISA.RV64.State.reg u 20 = 0#64
    rw [upc]
    constructor
    · intro e; cases e
    · intro z; rw [z] at holds; exact absurd holds (by decide)
  · have upc := pc_of_output hu h
    rw [h, (by decide : ((some 0x10e3b4 : Option Word) == some 0x10e3b4) = true)] at holds
    change NoCompiler.ISA.RV64.State.pc u = 0x10e3b4 ↔ NoCompiler.ISA.RV64.State.reg u 20 = 0#64
    rw [upc]
    exact ⟨fun _ => beq_iff_eq.mp holds, fun _ => rfl⟩

private theorem requant_reg23' {s u : State} (h : RequantPost s u) : u.reg 23 = s.reg 23 := by
  exact h.2.2.2 23 (by decide)

private theorem requant_reg20' {s u : State} (h : RequantPost s u) : u.reg 20 = s.reg 20 := by
  exact h.2.2.2 20 (by decide)

private theorem requant_carried' {s u : State} (h : RequantPost s u)
    (r : Reg) (member : r ∈ PackDot.carried) : u.reg r = s.reg r := by
  have absent := List.all_eq_true.mp
    (show PackDot.carried.all (fun r => (Person.RqContract.callR0.outs.lookup r.val).isNone) =
      true by decide +kernel) r member
  have pin := h.2.2.2 r.val r.isLt
  cases found : Person.RqContract.callR0.outs.lookup r.val with
  | none =>
    rw [found] at pin
    simpa only [Rel.regN, r.isLt, dite_true] using pin
  | some _ => simp [found] at absent

private theorem finish_byte_outside' {m : Word → Byte} {a x : Word} {v : Nat}
    (outside : x ≠ a) : Machine.writeLE m a v 1 x = m x := by
  apply Machine.writeLE_other
  bv_omega

private theorem advance_transport' {s d u : State}
    (regs : Advance.Registers d u) (output : d.reg 23 = s.reg 23)
    (kept : ∀ r ∈ PackDot.carried, d.reg r = s.reg r) :
    Advance.Registers s u := by
  refine ⟨?_, ?_, ?_, regs.2.2.2⟩
  · intro r member
    have bound := of_decide_eq_true (List.all_eq_true.mp
      (show Advance.unchanged.all (fun i => decide (i < 32)) = true by decide) r member)
    let i : Reg := ⟨r, bound⟩
    have member' : i ∈ PackDot.carried := by
      have h := List.all_eq_true.mp
        (show Advance.unchanged.all (fun j =>
          PackDot.carried.any (fun i => i.val == j)) = true by decide +kernel) r member
      obtain ⟨j, hj, eq⟩ := List.any_eq_true.mp h
      have same : i = j := Fin.ext (beq_iff_eq.mp eq).symm
      exact same.symm ▸ hj
    exact (regs.1 r member).trans (by simpa only [Rel.regN, bound, dite_true] using kept i member')
  · rw [regs.2.1, kept 21 (by decide), kept 26 (by decide)]
  · rw [regs.2.2.1, output, kept 2 (by decide)]

theorem finish_pair_branch {s : State} (pc : s.pc = 0x10e4b8) (live : s.exit = none)
    (link : aligned (s.reg 1) 4) :
    Prefix s (fun u => (PairFinished s u ∧ Advance.Registers s u) ∧ Branch u) := by
  intro n finish run
  obtain ⟨a, nA, ⟨pcA, linkA, liveA, memA, outA, pixelsA, regsA⟩, pathA, ltA, tailA⟩ :=
    even_requant pc live link run
  obtain ⟨b, nB, postB, pathB, ltB, tailB⟩ :=
    requant_return pcA liveA (linkA.symm ▸ (by decide : aligned (0x10e4f4 : Word) 4)) tailA
  have outB := (requant_reg23' postB).trans outA
  have raB : b.reg 1 = a.reg 1 := postB.2.2.2 1 (by decide)
  obtain ⟨c, nC, ⟨pcC, linkC, liveC, memC, outC, pixelsC, regsC⟩, pathC, ltC, tailC⟩ :=
    odd_requant (postB.1.trans linkA) postB.2.1
      ((raB.trans linkA).symm ▸ (by decide : aligned (0x10e4f4 : Word) 4)) tailB
  obtain ⟨d, nD, postD, pathD, ltD, tailD⟩ :=
    requant_return pcC liveC (linkC.symm ▸ (by decide : aligned (0x10e480 : Word) 4)) tailC
  have outD := (requant_reg23' postD).trans (outC.trans outB)
  have raD : d.reg 1 = c.reg 1 := postD.2.2.2 1 (by decide)
  obtain ⟨u, m, ⟨⟨pcU, pixelsU, memU, regsU⟩, branch⟩, took, tail, less⟩ :=
    writes_odd_branch (postD.1.trans linkC) postD.2.1
      ((raD.trans linkC).symm ▸ (by decide : aligned (0x10e480 : Word) 4)) tailD
  have pixelsD := (requant_reg20' postD).trans
    (pixelsC.trans ((requant_reg20' postB).trans pixelsA))
  rw [pixelsD] at pixelsU
  have regsD : ∀ r ∈ PackDot.carried, d.reg r = s.reg r := by
    intro r member
    exact (requant_carried' postD r member).trans ((regsC r member).trans
      ((requant_carried' postB r member).trans (regsA r member)))
  refine ⟨u, m, ⟨⟨⟨⟨pcU, pixelsU⟩, ?_⟩, advance_transport' regsU outD regsD⟩, branch⟩, pathA.trans (pathB.trans (pathC.trans (pathD.trans took))), by omega, tail⟩
  intro x even odd
  rw [memU, outD, finish_byte_outside' odd, postD.2.2.1, memC, outB,
    finish_byte_outside' even, postB.2.2.1, memA]


theorem pair_branch_from_head {s : State} {chunks : Nat}
    (pc : s.pc = 0x10e4a4) (live : s.exit = none) (ra : aligned (s.reg 1) 4)
    (sp : aligned (s.reg 2) 16) (positive : 0 < chunks) (bound : chunks < 2 ^ 32)
    (count : loadVal .ld s.mem (s.reg 2 + 112) = BitVec.ofNat 64 chunks) :
    Prefix s (fun u => (PairFinished s u ∧ Advance.Registers s u) ∧ Branch u) := by
  intro n finish run
  obtain ⟨d, m, ⟨dotPc, dotLive, dotLink, dotMem, dotOut, dotPixels, _, dotRegs⟩, dotSteps, dotShorter, afterDot⟩ :=
    PackDot.dot_at_return pc live ra sp positive bound count run
  obtain ⟨u, k, ⟨⟨⟨⟨atNext, pixels⟩, frame⟩, regs⟩, branch⟩, cells, progress, tail⟩ :=
    finish_pair_branch dotPc dotLive (dotLink.symm ▸ (by decide : aligned (0x10e4b8 : Word) 4)) afterDot
  rw [dotPixels] at pixels
  refine ⟨u, k, ⟨⟨⟨⟨atNext, pixels⟩, ?_⟩, advance_transport' regs dotOut dotRegs⟩, branch⟩, dotSteps.trans cells, Nat.lt_trans progress dotShorter, tail⟩
  intro x even odd
  exact (frame x (dotOut.symm ▸ even) (dotOut.symm ▸ odd)).trans (congrFun dotMem x)

end PersonScan.RightPair
