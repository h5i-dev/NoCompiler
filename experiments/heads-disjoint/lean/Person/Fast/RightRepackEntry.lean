import Person.Fast.RightCellReplay
open NoCompiler.ISA.RV64

/-! Select the next pair's pack loop or the convolution epilogue from
the linked replay's exact slot loads and signed branch guards. -/
namespace Person.Fast.RightCellReplay.NextPair
open NoCompiler NoCompiler.Rel NoCompiler.Rel.Gen NoCompiler.ISA.RV64.Rel.Gen NoCompiler.Rel.Reorder
open PersonFullUse PersonEndpointUse
open Person.Conv.FinalImage (cRcF)

private def slot (off : Word) : Tm := .ld .ld (.mvar 0) (.rop .add (.var 2) (.lit off))

private def hasPair : Tm := .br .blt (.rop .add (slot 88) (.lit 2)) (slot 128)
private def hasDepth : Tm := .br .blt (.lit 0) (.var 26)

private theorem endpoints : outcomes.all (fun o =>
    (((o.1.pc == some 0x10e518) && o.2.contains (hasPair, false)) ||
      ((o.1.pc == some 0x10e418) && o.2.contains (hasDepth, false)) ||
      ((o.1.pc == some 0x10e3f0) && o.2.contains (hasPair, true))) &&
      (get o.1 2 == .var 2) && (base o.1.mem == .mvar 0) &&
      (stores o.1.mem).all (fun p => inZoneH NoCompiler.ISA.RV64.Rel.Lowered.isa 0 136 p.1 p.2)) = true := by
  decide +kernel

def pairRemains (s : State) : Bool :=
  (loadVal .ld s.mem (s.reg 2 + 88#64) + 2#64).slt (loadVal .ld s.mem (s.reg 2 + 128#64))

private theorem eval_pair (s : State) :
    hasPair.B (Gen.entryEnv (M := mach cRcF) s) = pairRemains s := by
  simp only [hasPair, slot, Tm.B_br, Tm.W_ld, Tm.W_var, Tm.W_lit,
    Tm.W_rop, Tm.M_mvar, evalBr, evalR, pairRemains]
  rfl

private theorem eval_depth (s : State) :
    hasDepth.B (Gen.entryEnv (M := mach cRcF) s) = (0#64).slt (s.reg 26) := by
  simp only [hasDepth, Tm.B_br, Tm.W_lit, Tm.W_var, evalBr]
  rfl

def NextPairPost (s u : State) : Prop :=
  u.pc = (if pairRemains s then 0x10e3f0 else 0x10e518) ∧ u.exit = none ∧
    u.reg 2 = s.reg 2 ∧
  ∀ x, ¬ (zoneR (s.reg 2) 0 136).mem x → u.mem x = s.mem x

private theorem checked_endpoint {s : State} (depth : (0#64).slt (s.reg 26) = true)
    {o : Side × Path} (mem : o ∈ outcomes)
    (path : o.2.Holds (Gen.entryEnv (M := mach cRcF) s))
    {u : State} (rep : Rep (mach cRcF) 1 (Gen.entryEnv (M := mach cRcF) s) o.1 u) :
    NextPairPost s u := by
  have pins := List.all_eq_true.mp endpoints o mem
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, List.contains_iff_mem] at pins
  obtain ⟨⟨⟨ends, stack⟩, baseMem⟩, frame⟩ := pins
  refine ⟨?_, rep.2.1, ?_, ?_⟩
  · rcases ends with (⟨ret, guard⟩ | ⟨_, guard⟩) | ⟨pack, guard⟩
    · have exhausted : hasPair.B (Gen.entryEnv (M := mach cRcF) s) = false := path (hasPair, false) guard
      rw [eval_pair] at exhausted
      rw [exhausted]
      exact pc_of_output rep ret
    · have nonpositive : hasDepth.B (Gen.entryEnv (M := mach cRcF) s) = false := path (hasDepth, false) guard
      rw [eval_depth, depth] at nonpositive
      cases nonpositive
    · have remaining : hasPair.B (Gen.entryEnv (M := mach cRcF) s) = true := path (hasPair, true) guard
      rw [eval_pair] at remaining
      rw [remaining]
      exact pc_of_output rep pack
  · have pin := rep.2.2.1 2 (by decide)
    rw [stack] at pin
    exact pin
  · intro x outside
    let ρ := Gen.entryEnv (M := mach cRcF) s
    have memory : u.mem = o.1.mem.M ρ := rep.2.2.2.2.1
    rw [memory, M_of_not_stores, baseMem]
    · rfl
    · intro p member
      exact Nat.le_of_not_gt (fun hit =>
        outside (inZoneH_sound NoCompiler.ISA.RV64.Rel.Lowered.isa ρ (List.all_eq_true.mp frame p member) hit))

theorem repack_or_exit {s : State} (pc : s.pc = 0x10e3b4) (live : s.exit = none)
    (link : aligned (s.reg 1) 4) (depth : (0#64).slt (s.reg 26) = true) :
    Prefix s (NextPairPost s) := by
  intro n finish run
  have start := Gen.entrySide_rep (M := mach cRcF) 1 s entry pc live trivial
  obtain ⟨u, m, post, took, tail, shorter⟩ := applyPlan (Post := NextPairPost s)
    linked accepted start link (by simp [seed, factsPath, Path.Holds]) run
      (fun _ mem path _ rep => checked_endpoint depth mem path rep)
  exact ⟨u, m, post, took, shorter, tail⟩

end Person.Fast.RightCellReplay.NextPair
