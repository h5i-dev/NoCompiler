import Person.Fast.RightRepackEntry
open NoCompiler.ISA.RV64

namespace Person.Fast.RightCellReplay.NextPair

open NoCompiler NoCompiler.Rel NoCompiler.Rel.Gen NoCompiler.ISA.RV64.Rel.Gen NoCompiler.Rel.Reorder
open PersonFullUse PersonEndpointUse
open Person.Conv.FinalImage (cRcF)

private def loadSlot (off : Word) : Tm :=
  .ld .ld (.mvar 0) (.rop .add (.var 2) (.lit off))

private def pairTest : Tm :=
  .br .blt (.rop .add (loadSlot 88) (.lit 2)) (loadSlot 128)

private def depthTest : Tm := .br .blt (.lit 0) (.var 26)

private def scratchStore (m : Tm) (offset : Word) : Tm :=
  .st 8 m (.rop .add (.var 2) (.lit offset))
    (.rop .add (loadSlot offset) (.lit 2))

private def packMem : Tm := scratchStore (scratchStore (.mvar 0) 80) 88

private theorem packPins : outcomes.all (fun o =>
    ((o.1.pc == some 0x10e518) && o.2.contains (pairTest, false)) ||
    ((o.1.pc == some 0x10e418) && o.2.contains (depthTest, false)) ||
    ((o.1.pc == some 0x10e3f0) &&
      (get o.1 1 == .var 1) && (get o.1 2 == .var 2) &&
      (norm (get o.1 10) == norm (.rop .add (.var 2) (.lit 136))) &&
      (norm (get o.1 11) == norm (loadSlot 24)) &&
      (norm (get o.1 12) == norm (.rop .add (loadSlot 72) (loadSlot 56))) &&
      (norm (get o.1 16) == norm (.rop .add (loadSlot 72) (loadSlot 56))) &&
      (get o.1 26 == .var 26) && (norm o.1.mem == norm packMem))) = true := by
  decide +kernel

private theorem pair_test (s : State) :
    pairTest.B (Gen.entryEnv (M := mach cRcF) s) = pairRemains s := by
  simp only [pairTest, loadSlot, Tm.B_br, Tm.W_ld, Tm.W_rop, Tm.W_var, Tm.W_lit,
    Tm.M_mvar, evalR, evalBr, pairRemains]
  rfl

private theorem depth_test (s : State) :
    depthTest.B (Gen.entryEnv (M := mach cRcF) s) = (0#64).slt (s.reg 26) := by
  simp only [depthTest, Tm.B_br, Tm.W_var, Tm.W_lit, evalBr]
  rfl

structure PackArguments (s t : State) : Prop where
  pc : t.pc = 0x10e3f0
  live : t.exit = none
  link : t.reg 1 = s.reg 1
  stack : t.reg 2 = s.reg 2
  buffer : t.reg 10 = s.reg 2 + 136#64
  count : t.reg 11 = loadVal .ld s.mem (s.reg 2 + 24#64)
  filterBase : t.reg 16 =
    loadVal .ld s.mem (s.reg 2 + 72#64) + loadVal .ld s.mem (s.reg 2 + 56#64)
  filterArg : t.reg 12 = t.reg 16
  depth : t.reg 26 = s.reg 26
  memory : t.mem =
    Machine.writeLE (Machine.writeLE s.mem (s.reg 2 + 80#64)
      (loadVal .ld s.mem (s.reg 2 + 80#64) + 2#64).toNat 8) (s.reg 2 + 88#64)
      (loadVal .ld s.mem (s.reg 2 + 88#64) + 2#64).toNat 8

/-- The continuing pair edge computes the actual next filter row before
entering the same pack MapSpec as the first pair. -/
theorem pack_arguments {s : State} (pc : s.pc = 0x10e3b4) (live : s.exit = none)
    (ra : aligned (s.reg 1) 4) (depth : (0#64).slt (s.reg 26) = true)
    (more : pairRemains s = true) : Prefix s (PackArguments s) := by
  intro n finish run
  have rep := Gen.entrySide_rep (M := mach cRcF) 1 s entry pc live trivial
  obtain ⟨t, m, args, steps, tail, less⟩ :=
    applyPlan (Post := PackArguments s) linked accepted rep ra
      (by simp [seed, factsPath, Path.Holds]) run (by
      intro o member path t ht
      have pins := List.all_eq_true.mp packPins o member
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at pins
      rcases pins with (⟨_, exhausted⟩ | ⟨_, noDepth⟩) | packed
      · have fact : pairTest.B (Gen.entryEnv (M := mach cRcF) s) = false :=
          path (pairTest, false) exhausted
        rw [pair_test, more] at fact
        cases fact
      · have fact : depthTest.B (Gen.entryEnv (M := mach cRcF) s) = false :=
          path (depthTest, false) noDepth
        rw [depth_test, depth] at fact
        cases fact
      · obtain ⟨⟨⟨⟨⟨⟨⟨⟨atPack, link⟩, stack⟩, buf⟩, count⟩, arg⟩, filter⟩, keptDepth⟩, mem⟩ := packed
        let ρ := Gen.entryEnv (M := mach cRcF) s
        have interpret (r : Nat) (hr : r < 32) {v : Tm}
            (eq : norm (get o.1 r) = norm v) : Rel.regN t r = v.W ρ := by
          have bound := ht.2.2.1 r hr
          change Rel.regN t r = (get o.1 r).W ρ at bound
          have terms := congrArg (Tm.W ρ) eq
          rw [norm_W, norm_W] at terms
          exact bound.trans terms
        have argV := interpret 12 (by decide) arg
        have filterV := interpret 16 (by decide) filter
        have memory : t.mem = o.1.mem.M ρ := ht.2.2.2.2.1
        have effect := congrArg (Tm.M ρ) mem
        rw [show (norm o.1.mem).M ρ = o.1.mem.M ρ from congrArg V.M (norm_eval ρ _),
          show (norm packMem).M ρ = packMem.M ρ from congrArg V.M (norm_eval ρ _)] at effect
        exact ⟨pc_of_output ht atPack, ht.2.1,
          interpret 1 (by decide) (congrArg norm link),
          interpret 2 (by decide) (congrArg norm stack),
          interpret 10 (by decide) buf, interpret 11 (by decide) count,
          filterV, argV.trans filterV.symm,
          interpret 26 (by decide) (congrArg norm keptDepth), memory.trans effect⟩)
  exact ⟨t, m, args, steps, less, tail⟩

end Person.Fast.RightCellReplay.NextPair
