import Person.Fast.LeftCellReplay
open NoCompiler.ISA.RV64
open NoCompiler.ISA.RV64.Rel

/-! Use the original certificate's checked inner sum directly on the
concrete dot entry. The count and accumulator are the physical registers
established by the preceding replay. -/
namespace Person.Fast.LeftCellReplay
open NoCompiler NoCompiler.Rel NoCompiler.Rel.Gen NoCompiler.ISA.RV64.Rel.Gen NoCompiler.Rel.Reorder
open Person.Conv.FinalImage (cLc)
open Person.ConvHot (Drc)

private def dotSpec : SumSpec := L.replaySpec.jumps[0]'(by decide +kernel)

private theorem dotChecked : dotSpec.check NoCompiler.ISA.RV64.Rel.Lowered.isa L.sumDec cLc Drc = true :=
  List.all_eq_true.mp L.sumCheck _ (List.getElem_mem (by decide +kernel))

private theorem dotDecSound : DecSound L.sumDec :=
  decN_sound (decTabN_sound (L.updatesValid.append (L.transitionsValid.append L.countersValid)) lookup_sound)

private def dotWords (s : State) (base : Nat → Word) : Nat → Word
  | 32 => 0
  | 33 => s.reg 10
  | 34 => s.reg 1
  | 35 => s.reg 31
  | 36 => s.reg 22
  | 37 => s.reg 26
  | 39 => s.reg 2
  | 40 => s.reg 28
  | 41 => s.reg 11
  | 42 => s.reg 8
  | 43 => s.reg 20
  | 44 => s.reg 19
  | 45 => s.reg 24
  | 46 => s.reg 25
  | j => base j

private def dotEnv (s : State) (w : Nat → Word) : Env :=
  ⟨dotWords s w, fun _ _ => 0, fun _ => s.mem, PairCellReorder.mach.uf⟩

private theorem dotWords_base {s : State} {w : Nat → Word} {j : Nat} (hj : j < 32) :
    dotWords s w j = w j := by
  unfold dotWords
  split <;> first | omega | rfl

private theorem dotInvariant {s : State} {w : Nat → Word}
    (pc : s.pc = 0x8d794) (live : s.exit = none)
    (count : s.reg 21 = s.reg 22) (positive : 0#64 < s.reg 22) (link : aligned (w 1) 4) :
    dotSpec.Inv PairCellReorder.mach NoCompiler.ISA.RV64.Rel.Lowered.isa w (dotEnv s w) 0 (s.reg 10) s := by
  let ρ := dotEnv s w
  have regs : ∀ q ∈ dotSpec.C.regsL, Rel.regN s q.1.val = q.2.W ρ := by
    intro q member
    change q ∈ [(1, .rop .add (.var 34) (.var 32)), (31, .rop .add (.var 35) (.var 32)),
      (21, .rop .sub (.var 36) (.var 32)), (22, .var 36), (26, .var 37), (10, .var 33),
      (2, .var 39), (28, .var 40), (11, .var 41), (8, .var 42), (20, .var 43),
      (19, .var 44), (24, .var 45), (25, .var 46)] at member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      simp (config := {decide := true}) only [Tm.W_rop, Tm.W_var, evalR, ρ, dotEnv, dotWords,
        Rel.regN, dite_true, show (0 : Word) = 0#64 by rfl, BitVec.add_zero, BitVec.sub_zero, count]
  have facts : ∀ f ∈ dotSpec.C.facts, f.B ρ = true := by
    intro f member
    change f ∈ [.br .bltu (.var 32) (.var 36)] at member
    cases List.mem_singleton.mp member
    exact BitVec.lt_def.mp positive |> decide_eq_true
  have cut : CutHolds (M := PairCellReorder.mach) NoCompiler.ISA.RV64.Rel.Lowered.isa.ra dotSpec.C ρ
      (ρ.w NoCompiler.ISA.RV64.Rel.Lowered.isa.ra) s s :=
    ⟨pc, pc, live, live, trivial, trivial, regs, regs, rfl, rfl, facts⟩
  exact ⟨ρ, cut, link, rfl, fun _ => dotWords_base, rfl, rfl, fun _ _ => rfl, rfl⟩

def scalarFold (s : State) : Word :=
  wfold (evalRW .addw) (s.reg 10)
    (fun i => evalRW .mulw
      (evalRW .addw (s.reg 26) (loadVal .lb s.mem (s.reg 1 + BitVec.ofNat 64 i)))
      (loadVal .lb s.mem (s.reg 31 + BitVec.ofNat 64 i))) (s.reg 22).toNat

/-- Execute the certified original dot to its linked exit using the
physical input and filter pointers, with the original memory intact. -/
theorem dot_result {s finish : State} {n : Nat}
    (pc : s.pc = 0x8d794) (live : s.exit = none)
    (count : s.reg 21 = s.reg 22) (positive : 0#64 < s.reg 22)
    (run : Core.Run.N (NoCompiler.ISA.RV64.Rel.Replacement.Context.stepOf cLc) (inDom Drc) n s finish) :
    ∃ u m, (u.pc = 0x8d7b8 ∧ u.exit = none ∧ u.mem = s.mem ∧ u.reg 10 = scalarFold s) ∧
      Core.Steps (NoCompiler.ISA.RV64.Rel.Replacement.Context.stepOf cLc) (inDom Drc) s u ∧
      Core.Run.N (NoCompiler.ISA.RV64.Rel.Replacement.Context.stepOf cLc) (inDom Drc) m u finish ∧ m < n := by
  let w : Nat → Word := fun _ => 0
  let ρ := dotEnv s w
  have inv := dotInvariant (w := w) pc live count positive (by decide)
  have bound : (0 : Word) < dotSpec.N.W ρ := positive
  have countNat : (s.reg 22).toNat = (dotSpec.N.W ρ).toNat - (0 : Word).toNat := by
    change (s.reg 22).toNat = (s.reg 22).toNat - 0
    simp
  obtain ⟨u, m, shorter, tail, took, ρ', out, _, _, _, acc, _, memory⟩ :=
    sum_sound (NoCompiler.ISA.RV64.Rel.Lowered.symU Person.RqContract.u) dotDecSound dotChecked w ρ rfl
      (fun _ => dotWords_base) _ 0 (s.reg 10) s n finish countNat bound inv run
  have outReg : u.reg 10 = ρ'.w 38 :=
    out.2.2.2.2.2.2.1 (10, .var 38) (by decide +kernel)
  have result : u.reg 10 = scalarFold s := by
    rw [outReg]
    have terms : (fun i : Nat => dotSpec.G ρ (0#64 + BitVec.ofNat 64 i)) =
      (fun i : Nat => evalRW .mulw
        (evalRW .addw (s.reg 26) (loadVal .lb s.mem (s.reg 1 + BitVec.ofNat 64 i)))
        (loadVal .lb s.mem (s.reg 31 + BitVec.ofNat 64 i))) := by
      funext i
      rw [BitVec.zero_add]
      rfl
    change ρ'.w 38 = wfold (evalRW .addw) (s.reg 10)
      (fun i : Nat => dotSpec.G ρ (0#64 + BitVec.ofNat 64 i)) (s.reg 22).toNat at acc
    rw [terms] at acc
    exact acc
  exact ⟨u, m, ⟨out.1, out.2.2.1, memory, result⟩, took, tail, shorter⟩


/-- At an original output-cell head, the recurrent cut provides the
positive depth, and the linked prefix supplies the initial accumulator
and the two actual pointers for the certified sum. -/
theorem dot_result_from_cell {w : Nat → Word} {N k n : Nat} {s finish : State}
    (inv : DisjointLeftVisit.spec.Inv PairCellReorder.mach NoCompiler.ISA.RV64.Rel.Lowered.isa w N k s)
    (link : aligned (s.reg 1) 4)
    (run : Core.Run.N (NoCompiler.ISA.RV64.Rel.Replacement.Context.stepOf cLc) (inDom Drc) n s finish) :
    ∃ d u m, DotStart s d ∧
      (u.pc = 0x8d7b8 ∧ u.exit = none ∧ u.mem = d.mem ∧ u.reg 10 = scalarFold d) ∧
      Core.Steps (NoCompiler.ISA.RV64.Rel.Replacement.Context.stepOf cLc) (inDom Drc) s u ∧
      Core.Run.N (NoCompiler.ISA.RV64.Rel.Replacement.Context.stepOf cLc) (inDom Drc) m u finish ∧ m < n := by
  have positive : 0#64 < s.reg 22 := by
    obtain ⟨ρ, cut, _⟩ := inv
    have depth : s.reg 22 = ρ.w 31 :=
      cut.2.2.2.2.2.2.1 (22, .var 31) (by decide +kernel)
    have fact := cut.2.2.2.2.2.2.2.2.2.2
      (.bnot (.br .bltu (.var 31) (.lit 8))) (by decide +kernel)
    change (!decide ((ρ.w 31).toNat < 8)) = true at fact
    simp only [Bool.not_eq_true'] at fact
    have lower : 8 ≤ (ρ.w 31).toNat := Nat.le_of_not_gt (of_decide_eq_false fact)
    rw [depth]
    exact BitVec.lt_def.mpr (by change 0 < (ρ.w 31).toNat; omega)
  obtain ⟨d, m, head, beginDot, tail, shorter⟩ := dot_start_of_inv inv link run
  have length : 0#64 < d.reg 22 := head.2.1.2.2.1.symm ▸ positive
  obtain ⟨u, j, result, dot, rest, progress⟩ :=
    dot_result head.1.1 head.1.2 head.2.1.2.1 length tail
  exact ⟨d, u, j, head, result, beginDot.trans dot, rest, Nat.lt_trans progress shorter⟩


open Person.Conv.FastPath.Compare in
/-- Match the actual scalar accumulator format used by the paired
candidate lane values. The source pointers are those installed by the
original replay at the dot entry. -/
theorem dot_accumulator_from_cell {w : Nat → Word} {N k n : Nat} {s finish : State}
    (inv : DisjointLeftVisit.spec.Inv PairCellReorder.mach NoCompiler.ISA.RV64.Rel.Lowered.isa w N k s)
    (link : aligned (s.reg 1) 4)
    (run : Core.Run.N (NoCompiler.ISA.RV64.Rel.Replacement.Context.stepOf cLc) (inDom Drc) n s finish) :
    ∃ d u m, DotStart s d ∧ u.pc = 0x8d7b8 ∧ u.exit = none ∧ u.mem = d.mem ∧
      (u.reg 10).setWidth 32 =
        accL (d.reg 22).toNat
          (fun i => sb d.mem (d.reg 31 + BitVec.ofNat 64 i))
          (fun i => sb d.mem (d.reg 1 + BitVec.ofNat 64 i) + 128) ∧
      Core.Steps (NoCompiler.ISA.RV64.Rel.Replacement.Context.stepOf cLc) (inDom Drc) s u ∧
      Core.Run.N (NoCompiler.ISA.RV64.Rel.Replacement.Context.stepOf cLc) (inDom Drc) m u finish ∧ m < n := by
  have startScale : s.reg 26 = 128#64 := by
    obtain ⟨_, cut, _⟩ := inv
    exact cut.2.2.2.2.2.2.1 (26, .lit 128) (by decide +kernel)
  obtain ⟨d, u, m, head, ⟨pc, live, mem, result⟩, steps, tail, smaller⟩ :=
    dot_result_from_cell inv link run
  have scale := head.2.1.2.2.2.trans startScale
  refine ⟨d, u, m, head, pc, live, mem, ?_, steps, tail, smaller⟩
  rw [result, scalarFold, scale, head.2.1.1, Person.Conv.FastPath.Folds.wfold_addw]
  simp only [BitVec.setWidth_zero, BitVec.zero_add, Person.ConvNest.lb_val,
    Person.Conv.FastPath.Folds.term_lo, accL, sb]

end Person.Fast.LeftCellReplay
