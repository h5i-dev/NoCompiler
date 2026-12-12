import NoCompiler.Tactic.SegmentVC
import NoCompiler.ISA.RV64.Rel.Composition.CallObs
import NoCompiler.Core.Composition
import NoCompiler.ISA.RV64.Rel.Replacement.Context
open NoCompiler.ISA.RV64
open NoCompiler.ISA.RV64.Rel

/-! Two scalar countdown iterations match one wide iteration. The entry count is
    positive and even. The observed result is the updated accumulator, memory,
    trace, and the common fallthrough address. -/
namespace Examples.AsyncLoop
open NoCompiler NoCompiler.Rel

def left : Code := ⟨0x3000, #[0xfff58593, 0x00150513, 0xfe059ce3]⟩
def right : Code := ⟨0x3000, #[0xffe58593, 0x00250513, 0xfe059ce3]⟩

abbrev head : Word := 0x3000
abbrev exit : Word := 0x300c
abbrev D : Dom := [(head, 12)]

private def cuts (visits : Nat) : List (Word × Nat) := [(head, visits), (exit, 1)]

private def position (n : Nat) : Word := if n = 0 then exit else head

private structure Boundary (n : Nat) (s : State) : Prop where
  pc : s.pc = position n
  count : s.reg 11 = BitVec.ofNat 64 (2 * n)
  bound : 2 * n < 2 ^ 64
  live : s.exit = none
  alignedRA : aligned (s.reg 1) 4

private structure Advance (n : Nat) (s u : State) : Prop where
  boundary : Boundary n u
  acc : u.reg 10 = s.reg 10 + 2
  mem : u.mem = s.mem
  trace : u.trace = s.trace

private def minusTwo : Word := 0xfffffffffffffffe

private theorem next_count {s : State} {n : Nat} (b : Boundary (n + 1) s) :
    s.reg 11 + minusTwo = BitVec.ofNat 64 (2 * n) := by
  rw [b.count]
  unfold minusTwo
  bv_omega

private theorem advance {s u : State} {n : Nat}
    (b : Boundary (n + 1) s) (live : u.exit = none) (ra : u.reg 1 = s.reg 1)
    (count : u.reg 11 = s.reg 11 + minusTwo) (acc : u.reg 10 = s.reg 10 + 2)
    (mem : u.mem = s.mem) (trace : u.trace = s.trace)
    (pc : u.pc = if u.reg 11 = 0 then exit else head) : Advance n s u := by
  have bound : 2 * n < 2 ^ 64 := by have := b.bound; omega
  have count := count.trans (next_count b)
  have empty : u.reg 11 = 0 ↔ n = 0 := by
    rw [count]
    constructor
    · intro hz
      have h := congrArg BitVec.toNat hz
      change (2 * n) % (2 ^ 64) = 0 at h
      rw [Nat.mod_eq_of_lt bound] at h
      omega
    · rintro rfl
      rfl
  have nextPC : u.pc = position n := by
    by_cases hz : n = 0
    · exact (pc.trans (ite_eq_left (empty.mpr hz))).trans (ite_eq_left hz).symm
    · exact (pc.trans (ite_eq_right (fun h => hz (empty.mp h)))).trans (ite_eq_right hz).symm
  exact ⟨⟨nextPC, count, bound, live, ra.symm ▸ b.alignedRA⟩,
    acc, mem, trace⟩

private abbrev Inside (s : State) := D.mem s.pc

private theorem deterministic {c : Code} (noSys : NoCompiler.ISA.RV64.Rel.Replacement.Context.noEcallDomB c D = true) :
    Core.Det (Step c Perm.top) Inside := by
  intro s u v inside su sv
  cases su with
  | exec _ hi _ hx => exact (step_det_top hi hx sv).symm
  | sys live hi _ _ => exact (NoCompiler.ISA.RV64.Rel.Replacement.Context.noEcallDom_sound noSys s ⟨inside, live⟩ hi).elim

private abbrev Suffix (c : Code) (s f : State) :=
  ∃ len, Gen.RunN (M := traceMach s.trace) c D len s f

private structure Related (lf rf : State) (n : Nat) (l r : State) : Prop where
  leftBoundary : Boundary n l
  rightBoundary : Boundary n r
  acc : l.reg 10 = r.reg 10
  mem : l.mem = r.mem
  trace : l.trace = r.trace
  leftRun : Suffix left l lf
  rightRun : Suffix right r rf

private theorem no_early_exit {n : Nat} {s : State} (boundary : Boundary (n + 1) s)
    (ended : s.reg 11 + 0xffffffffffffffff#64 = 0) : False := by
  have one : s.reg 11 = 1 := by bv_omega
  have eq := congrArg BitVec.toNat (boundary.count.symm.trans one)
  change (2 * (n + 1)) % (2 ^ 64) = 1 at eq
  rw [Nat.mod_eq_of_lt boundary.bound] at eq
  omega

private theorem left_vcs {n : Nat} {s : State} (boundary : Boundary (n + 1) s) :
    SegmentVC [1, 10, 11] ((exploreSegment left D (cuts 2) 6 head).getD []) s (Advance n s) := by
  segment_vcs
  · have nz : u.reg 11 ≠ 0 := fun h => b0 (r2.symm.trans h)
    exact advance boundary live r0 r2 r1 mem trace (pc.trans (ite_eq_right nz).symm)
  · have z : u.reg 11 = 0 := r2.trans b0
    exact advance boundary live r0 r2 r1 mem trace (pc.trans (ite_eq_left z).symm)
  · exact (no_early_exit boundary b0).elim

private theorem right_vcs {n : Nat} {s : State} (boundary : Boundary (n + 1) s) :
    SegmentVC [1, 10, 11] ((exploreSegment right D (cuts 1) 6 head).getD []) s (Advance n s) := by
  segment_vcs
  · have nz : u.reg 11 ≠ 0 := fun h => b0 (r2.symm.trans h)
    exact advance boundary live r0 r2 r1 mem trace (pc.trans (ite_eq_right nz).symm)
  · have z : u.reg 11 = 0 := r2.trans b0
    exact advance boundary live r0 r2 r1 mem trace (pc.trans (ite_eq_left z).symm)

private theorem iteration {lf rf : State} (n : Nat) (l r : State)
    (h : Related lf rf (n + 1) l r) :
    ∃ l' r', Reach left Perm.top D (· = l') l ∧
      Reach right Perm.top D (· = r') r ∧ Related lf rf n l' r' := by
  obtain ⟨_, lrun⟩ := h.leftRun
  obtain ⟨_, rrun⟩ := h.rightRun
  have lpc : l.pc = head := by simpa [position] using h.leftBoundary.pc
  have rpc : r.pc = head := by simpa [position] using h.rightBoundary.pc
  obtain ⟨l', r', _, _, ⟨la, ra⟩, lp, rp, _, _, lr, rr⟩ :=
    consume_pair (LeftPost := Advance n l) (Relation := fun l' r' => Advance n l l' ∧ Advance n r r')
      (cutsL := cuts 2) (cutsR := cuts 1) (fuelL := 6) (fuelR := 6)
      [1, 10, 11] [1, 10, 11] (by decide) (by decide)
      lpc rpc h.leftBoundary.live h.rightBoundary.live
      h.leftBoundary.alignedRA h.rightBoundary.alignedRA lrun rrun
      (left_vcs h.leftBoundary)
      (fun l' la => SegmentVC.mono (right_vcs h.rightBoundary) (fun _ ra => ⟨la, ra⟩))
  exact ⟨l', r', lp.reach_eq (deterministic (by decide)), rp.reach_eq (deterministic (by decide)),
    la.boundary, ra.boundary, la.acc.trans (by rw [h.acc, ← ra.acc]),
    la.mem.trans (h.mem.trans ra.mem.symm), la.trace.trans (h.trace.trans ra.trace.symm), ⟨_, lr⟩, ⟨_, rr⟩⟩

private theorem countdown_total (c : Code) (stride : Nat) (positive : 0 < stride)
    (dec inc : BitVec 12)
    (decValue : dec.signExtend 64 = -BitVec.ofNat 64 stride)
    (first : c.instr head = some (.iop .addi 11 11 dec))
    (second : c.instr 0x3004 = some (.iop .addi 10 10 inc))
    (third : c.instr 0x3008 = some (.branch .bne 11 0 0x1ff8#13)) :
    ∀ n s, s.pc = position n → s.exit = none → s.reg 11 = BitVec.ofNat 64 (stride * n) →
      stride * n < 2 ^ 64 → Exec c Perm.top D (fun u => u.pc = exit) s := by
  intro n
  induction n with
  | zero =>
    intro s pc _ _ _
    have pc' : s.pc = exit := pc
    exact .done ⟨Or.inl (pc' ▸ (by decide : ¬ D.mem exit)), pc'⟩
  | succ n ih =>
    intro s pc live count bound
    have atHead : s.pc = head := by simpa [position] using pc
    let leftCount := BitVec.ofNat 64 (stride * n)
    have decrement : s.reg 11 + dec.signExtend 64 = leftCount := by
      rw [count, decValue, Nat.mul_succ]
      dsimp [leftCount]
      bv_omega
    let u := (s.setReg 11 leftCount).setPc 0x3004
    let v := (u.setReg 10 (u.reg 10 + inc.signExtend 64)).setPc 0x3008
    have hi : D.mem s.pc := atHead ▸ (by decide : D.mem head)
    refine NoCompiler.ISA.RV64.Reach.exec_step (i := .iop .addi 11 11 dec) hi live (atHead ▸ first) trivial ?_
    have step1 : NoCompiler.ISA.RV64.exec (.iop .addi 11 11 dec) s = some u := by
      simp only [NoCompiler.ISA.RV64.exec, evalI, decrement, atHead]
      rfl
    rw [step1, NoCompiler.ISA.RV64.Reach.opt_some]
    refine NoCompiler.ISA.RV64.Reach.exec_step (s := u) (i := .iop .addi 10 10 inc)
      (show D.mem 0x3004 from by decide) live second trivial ?_
    have step2 : NoCompiler.ISA.RV64.exec (.iop .addi 10 10 inc) u = some v := by
      simp only [NoCompiler.ISA.RV64.exec, evalI]
      rfl
    rw [step2, NoCompiler.ISA.RV64.Reach.opt_some]
    refine NoCompiler.ISA.RV64.Reach.exec_step (s := v) (i := .branch .bne 11 0 0x1ff8#13)
      (show D.mem 0x3008 from by decide) live third trivial ?_
    have count' : v.reg 11 = leftCount := by simp [v, u]
    have smaller : stride * n < 2 ^ 64 := by rw [Nat.mul_succ] at bound; omega
    have zero : leftCount = 0 ↔ n = 0 := by
      constructor
      · intro eq
        have hn := congrArg BitVec.toNat eq
        change (stride * n) % (2 ^ 64) = 0 at hn
        rw [Nat.mod_eq_of_lt smaller] at hn
        exact (Nat.mul_eq_zero.mp hn).resolve_left (Nat.ne_of_gt positive)
      · rintro rfl
        simp [leftCount]
    let w := v.setPc (position n)
    have step3 : NoCompiler.ISA.RV64.exec (.branch .bne 11 0 0x1ff8#13) v = some w := by
      have vpc : v.pc = 0x3008 := rfl
      by_cases hz : n = 0
      · simp [NoCompiler.ISA.RV64.exec, evalBr, count', zero.mpr hz, w, position, hz, vpc]
      · have hn : leftCount ≠ 0#64 := fun h => hz (zero.mp h)
        simp [NoCompiler.ISA.RV64.exec, evalBr, count', hn, w, position, hz, vpc, jumpTo,
          show aligned 0x3000#64 4 from by decide]
    rw [step3, NoCompiler.ISA.RV64.Reach.opt_some]
    exact ih w rfl live count' smaller

def EvenInput (s : State) : Prop :=
  ∃ n : Nat, 2 * (n + 1) < 2 ^ 64 ∧ s.reg 11 = BitVec.ofNat 64 (2 * (n + 1))

/-- Both regions safely reach their fallthrough on every admitted input. -/
theorem loop_total {s : State} (pc : s.pc = head) (live : s.exit = none) (pre : EvenInput s) :
    Exec left Perm.top D (fun u => u.pc = exit) s ∧
      Exec right Perm.top D (fun u => u.pc = exit) (s.setPc head) := by
  obtain ⟨n, bound, count⟩ := pre
  have positive : 2 * (n + 1) ≠ 0 := by omega
  refine ⟨?_, ?_⟩
  · apply countdown_total left 1 (by decide) 0xfff 1 (by decide) (by decide) (by decide) (by decide)
      (2 * (n + 1)) s
    · simp [position, positive, pc]
    · exact live
    · simpa using count
    · simpa using bound
  · exact countdown_total right 2 (by decide) 0xffe 2 (by decide) (by decide) (by decide) (by decide)
      (n + 1) (s.setPc head) (by simp [position]) live count bound

/-- On positive even inputs, the scalar and wide loops have the same observable exit. -/
theorem loop_equiv : PartialEquiv left D head right D head
    EvenInput ⟨[10], 0⟩ := by
  intro s lf rf pc entry ⟨n, bound, count⟩ runL runR
  have l : Boundary (n + 1) s :=
    ⟨by simpa [position] using pc, count, bound, entry.live, entry.retAligned⟩
  have r : Boundary (n + 1) (s.setPc head) :=
    ⟨by simp [position], count, bound, entry.live, entry.retAligned⟩
  have linked : Related lf rf (n + 1) s (s.setPc head) :=
    ⟨l, r, rfl, rfl, rfl, (run_gen (tr := s.trace) runL).toN, (run_gen (tr := s.trace) runR).toN⟩
  obtain ⟨u, v, _, _, done⟩ := Core.pairedLoop (Related lf rf) iteration (n + 1) s (s.setPc head) linked
  have upc : u.pc = exit := done.leftBoundary.pc
  have vpc : v.pc = exit := done.rightBoundary.pc
  obtain ⟨_, ru⟩ := done.leftRun
  obtain ⟨_, rv⟩ := done.rightRun
  have eqL := ru.final (fun h => (by decide : ¬ D.mem exit) (upc ▸ h.1))
  have eqR := rv.final (fun h => (by decide : ¬ D.mem exit) (vpc ▸ h.1))
  subst lf
  subst rf
  refine ⟨upc.trans vpc.symm, done.leftBoundary.live.trans done.rightBoundary.live.symm, done.trace, ?_, ?_⟩
  · intro r hr
    have e := List.mem_singleton.mp hr
    subst r
    exact done.acc
  · intro x _
    exact congrFun done.mem x

end Examples.AsyncLoop
