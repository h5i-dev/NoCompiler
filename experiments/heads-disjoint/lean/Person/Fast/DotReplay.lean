import Person.Fast.DotPlans
import Person.Conv.FastPath.PairDot
import Person.Conv.FastPath.BodyMeets
import Person.Conv.FastPath.Folds
import Person.Conv.FastPath.Left.Accumulator
open NoCompiler.ISA.RV64
open NoCompiler.ISA.RV64.Rel

set_option maxHeartbeats 3000000
set_option maxRecDepth 10000

namespace PersonDotReplay
open NoCompiler NoCompiler.Rel NoCompiler.Rel.Gen NoCompiler.ISA.RV64.Rel.Gen NoCompiler.Typed
open Person.Fast Person.Fast.PersonFullUse Person.Fast.PersonEndpointUse
open Person.Conv.FastPath.PairDot (Inv Done pd pd8)
open Person.Conv.FinalImage (cRcF)
open Export.conv_body_rq_typed (fn_nc_pair_dot)

abbrev fn := fn_nc_pair_dot
abbrev D : Dom := [(fn.entry, 4 * fn.size)]
abbrev M := mach cRcF
abbrev ObsM := NoCompiler.ISA.RV64.Rel.Lowered.machU Person.RqContract.u
abbrev step := NoCompiler.ISA.RV64.Rel.Replacement.Context.stepOf cRcF
abbrev RunN := Core.Run.N step (inDom D)
abbrev Run := Core.Run step (inDom D)

private theorem entryMatches : ∀ p w, DotEntry.code.fetch p = some w → cRcF.fetch p = some w :=
  PersonFinalMatches.rightMatched (by decide +kernel) (by decide) (by decide)
private theorem chunkMatches : ∀ p w, DotChunk.code.fetch p = some w → cRcF.fetch p = some w :=
  PersonFinalMatches.rightMatched (by decide +kernel) (by decide) (by decide)
private theorem returnMatches : ∀ p w, DotReturn.code.fetch p = some w → cRcF.fetch p = some w :=
  PersonFinalMatches.rightMatched (by decide +kernel) (by decide) (by decide)

private def initial (r : Nat) : Tm := .var r
private def keeps (changed : List Nat) (side : Side) : Bool :=
  (List.range 32).all fun r => changed.contains r || Gen.get side r == initial r

private theorem evalReg {s u : State} {side : Side}
    (rep : Rep ObsM 1 (Gen.entryEnv (M := ObsM) s) side u) (r : Reg) :
    (Gen.get side r.val).W (Gen.entryEnv (M := ObsM) s) = u.reg r := by
  have h := rep.get r.isLt
  change _ = NoCompiler.Rel.regN u r.val at h
  simpa only [NoCompiler.Rel.regN, r.isLt, dite_true] using h

private theorem readEntry (s : State) (r : Reg) :
    (Gen.entryEnv (M := ObsM) s).w r.val = s.reg r := by
  simp only [Gen.entryEnv, Gen.regN, r.isLt, ite_true]
  change NoCompiler.Rel.regN s r.val = s.reg r
  simp only [NoCompiler.Rel.regN, r.isLt, dite_true]

private theorem read10 (s : State) : (Gen.entryEnv (M := ObsM) s).w 10 = s.reg 10 := readEntry s 10
private theorem read11 (s : State) : (Gen.entryEnv (M := ObsM) s).w 11 = s.reg 11 := readEntry s 11
private theorem read12 (s : State) : (Gen.entryEnv (M := ObsM) s).w 12 = s.reg 12 := readEntry s 12
private theorem read13 (s : State) : (Gen.entryEnv (M := ObsM) s).w 13 = s.reg 13 := readEntry s 13

private theorem keeps_sound {changed : List Nat} {s u : State} {side : Side}
    (ck : keeps changed side = true)
    (rep : Rep ObsM 1 (Gen.entryEnv (M := ObsM) s) side u)
    (r : Reg) (outside : r.val ∉ changed) : u.reg r = s.reg r := by
  have h := List.all_eq_true.mp ck r.val (List.mem_range.mpr r.isLt)
  have term : Gen.get side r.val = initial r.val := by
    simpa [List.contains_iff_mem, outside] using h
  rw [← evalReg rep r, term]
  exact readEntry s r

private theorem keeps_mem {s u : State} {side : Side}
    (rep : Rep ObsM 1 (Gen.entryEnv (M := ObsM) s) side u)
    (h : side.mem = .mvar 0) : u.mem = s.mem := by
  have eq := rep.2.2.2.2.1
  rw [h] at eq
  exact eq

private def advance (r : Nat) (k : Word) : Tm := .rop .add (.var r) (.lit k)
private def load (op : LdOp) (r : Nat) (off : Nat) : Tm :=
  .ld op (.mvar 0) (advance r (BitVec.ofNat 64 off))
private def chunkTerm : Tm :=
  (List.range 8).foldl (fun acc i => .rop .add acc
    (.rop .mul (load .ld 11 (8*i)) (.rop .add (load .lb 10 i) (.lit 128)))) (.var 13)
private def counterZero : Tm := .br .beq (advance 12 0xffffffffffffffff#64) (.lit 0)

private def chunkOuts :=
  (play DotChunk.code D DotChunk.cuts DotChunk.fuel DotChunk.entry [] DotChunk.tree).getD []

private theorem chunkChecked :
    (play DotChunk.code D DotChunk.cuts DotChunk.fuel DotChunk.entry [] DotChunk.tree).isSome = true :=
  by decide +kernel

private def shapeOK (o : Side × Path) : Bool :=
    o.1.mem == .mvar 0 && keeps [10, 11, 12, 13, 14, 15] o.1 &&
    Gen.get o.1 10 == advance 10 8 && Gen.get o.1 11 == advance 11 64 &&
    Gen.get o.1 12 == advance 12 0xffffffffffffffff#64 && norm (Gen.get o.1 13) == norm chunkTerm &&
    ((o.1.pc == some 0x10e55c && o.2.contains (counterZero, false)) ||
     (o.1.pc == some 0x10e60c && o.2.contains (counterZero, true)))

private theorem chunkShape : chunkOuts.all shapeOK = true := by decide +kernel

private theorem chunkValue {M0 : Mem} {R : Reg → Word} {x w : Word}
    {j n : Nat} {s : State} (h : Inv 0x10e558 x w n M0 R j s) :
    (norm chunkTerm).W (Gen.entryEnv (M := ObsM) s) = pd M0 x w (8*(j+1)) := by
  rw [norm_W, pd8]
  simp only [chunkTerm, List.range_succ, List.range_zero, List.foldl_append, List.foldl_cons,
    List.foldl_nil, load, advance, Tm.W_rop, Tm.W_ld, Tm.M_mvar, Tm.W_var, Tm.W_lit, evalR,
    read10, read11, read13, show (Gen.entryEnv (M := ObsM) s).m 0 = s.mem from rfl, h.mem, h.r10, h.r11, h.r13]
  simp only [Nat.reduceMul, Nat.mul_zero, BitVec.ofNat_add, BitVec.ofNat_eq_ofNat, BitVec.add_assoc, BitVec.add_zero]

private theorem addChunk (k j : Nat) :
    BitVec.ofNat 64 (k*j) + BitVec.ofNat 64 k = BitVec.ofNat 64 (k*(j+1)) := by
  rw [Nat.mul_add, Nat.mul_one, BitVec.ofNat_add]

private structure ChunkEnd (M0 : Mem) (R : Reg → Word) (x w : Word)
    (j n : Nat) (u : State) : Prop where
  live : u.exit = none
  mem : u.mem = M0
  r10 : u.reg 10 = x + BitVec.ofNat 64 (8*(j+1))
  r11 : u.reg 11 = w + BitVec.ofNat 64 (64*(j+1))
  r12 : u.reg 12 = BitVec.ofNat 64 (n-(j+1))
  r13 : u.reg 13 = pd M0 x w (8*(j+1))
  frame : ∀ r : Reg, r ≠ 10 → r ≠ 11 → r ≠ 12 → r ≠ 13 → r ≠ 14 → r ≠ 15 → u.reg r = R r
  branch :
    (u.pc = 0x10e55c ∧ ((BitVec.ofNat 64 (n-(j+1))) == (0 : Word)) = false) ∨
    (u.pc = 0x10e60c ∧ ((BitVec.ofNat 64 (n-(j+1))) == (0 : Word)) = true)

private theorem knownPC {s u : State} {side : Side} {pc : Word}
    (rep : Rep ObsM 1 (Gen.entryEnv (M := ObsM) s) side u) (atPC : side.pc = some pc) :
    u.pc = pc := by
  have h := rep.1
  rw [atPC] at h
  exact h

private theorem chunkRegs {M0 : Mem} {R : Reg → Word} {x w : Word} {j n : Nat} {s u : State}
    (hj : j < n) (h : Inv 0x10e558 x w n M0 R j s)
    {side : Side} (hr : Rep ObsM 1 (Gen.entryEnv (M := ObsM) s) side u)
    (q10 : Gen.get side 10 = advance 10 8) (q11 : Gen.get side 11 = advance 11 64)
    (q12 : Gen.get side 12 = advance 12 0xffffffffffffffff#64) :
    u.reg 10 = x + BitVec.ofNat 64 (8*(j+1)) ∧
    u.reg 11 = w + BitVec.ofNat 64 (64*(j+1)) ∧
    u.reg 12 = BitVec.ofNat 64 (n-(j+1)) := by
  have next10 := (evalReg hr 10).symm
  have next11 := (evalReg hr 11).symm
  have next12 := (evalReg hr 12).symm
  change u.reg 10 = (Gen.get side 10).W (Gen.entryEnv (M := ObsM) s) at next10
  change u.reg 11 = (Gen.get side 11).W (Gen.entryEnv (M := ObsM) s) at next11
  change u.reg 12 = (Gen.get side 12).W (Gen.entryEnv (M := ObsM) s) at next12
  simp only [q10, q11, q12, advance, Tm.W_rop, Tm.W_var, Tm.W_lit, evalR,
    read10, read11, read12, h.r10, h.r11, h.r12] at next10 next11 next12
  change u.reg 10 = x + BitVec.ofNat 64 (8*j) + BitVec.ofNat 64 8 at next10
  change u.reg 11 = w + BitVec.ofNat 64 (64*j) + BitVec.ofNat 64 64 at next11
  change u.reg 12 = BitVec.ofNat 64 (n-j) + 0xffffffffffffffff#64 at next12
  rw [BitVec.add_assoc, addChunk 8 j] at next10
  rw [BitVec.add_assoc, addChunk 64 j] at next11
  rw [Person.Conv.FastPath.PairDot.dec n j hj] at next12
  exact ⟨next10, next11, next12⟩

private theorem chunkAcc {M0 : Mem} {R : Reg → Word} {x w : Word} {j n : Nat} {s u : State}
    (h : Inv 0x10e558 x w n M0 R j s)
    {side : Side} (hr : Rep ObsM 1 (Gen.entryEnv (M := ObsM) s) side u)
    (q13 : norm (Gen.get side 13) = norm chunkTerm) :
    u.reg 13 = pd M0 x w (8*(j+1)) := by
  let ρ := Gen.entryEnv (M := ObsM) s
  have next13 : u.reg 13 = pd M0 x w (8*(j+1)) :=
    (evalReg hr 13).symm.trans ((norm_W ρ (Gen.get side 13)).symm.trans
      ((congrArg (Tm.W ρ) q13).trans (chunkValue h)))
  exact next13

private theorem chunkFrame {M0 : Mem} {R : Reg → Word} {x w : Word} {j n : Nat} {s u : State}
    (h : Inv 0x10e558 x w n M0 R j s)
    {side : Side} (hr : Rep ObsM 1 (Gen.entryEnv (M := ObsM) s) side u)
    (keep : keeps [10, 11, 12, 13, 14, 15] side = true)
    (r : Reg) (h10 : r ≠ 10) (h11 : r ≠ 11) (h12 : r ≠ 12)
    (h13 : r ≠ 13) (h14 : r ≠ 14) (h15 : r ≠ 15) : u.reg r = R r := by
  have out : r.val ∉ [10, 11, 12, 13, 14, 15] := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    exact fun q => q.elim (fun e => h10 (Fin.ext e)) (fun q =>
      q.elim (fun e => h11 (Fin.ext e)) (fun q =>
      q.elim (fun e => h12 (Fin.ext e)) (fun q =>
      q.elim (fun e => h13 (Fin.ext e)) (fun q =>
      q.elim (fun e => h14 (Fin.ext e)) (fun e => h15 (Fin.ext e))))))
  exact (keeps_sound keep hr r out).trans (h.frame r h10 h11 h12 h13 h14 h15)

private theorem branchEval (ρ : Rel.Env) (r : Nat) (d z : Word) :
    (Tm.br .beq (advance r d) (.lit z)).B ρ = (ρ.w r + d == z) := by
  simp only [advance, Tm.B_br, Tm.W_rop, Tm.W_var, Tm.W_lit, evalR, evalBr]

private theorem counter_eval (s : State) :
    counterZero.B (Gen.entryEnv (M := ObsM) s) =
      (s.reg 12 + 0xffffffffffffffff#64 == (0 : Word)) :=
  (branchEval (Gen.entryEnv (M := ObsM) s) 12 0xffffffffffffffff#64 0).trans
    (congrArg (fun v : Word => v + 0xffffffffffffffff#64 == (0 : Word)) (read12 s))

private theorem chunkCount {M0 : Mem} {R : Reg → Word} {x w : Word}
    {j n : Nat} {s : State} {P : Path} (hj : j < n) (h : Inv 0x10e558 x w n M0 R j s)
    (path : P.Holds (Gen.entryEnv (M := ObsM) s)) (b : Bool)
    (member : (counterZero, b) ∈ P) : ((BitVec.ofNat 64 (n-(j+1))) == (0 : Word)) = b := by
  have stepCount : s.reg 12 + 0xffffffffffffffff#64 = BitVec.ofNat 64 (n-(j+1)) :=
    (congrArg (fun v : Word => v + 0xffffffffffffffff#64) h.r12).trans
      (Person.Conv.FastPath.PairDot.dec n j hj)
  have fact : (s.reg 12 + 0xffffffffffffffff#64 == (0 : Word)) = b :=
    (counter_eval s).symm.trans (path (counterZero, b) member)
  exact (congrArg (fun v : Word => v == 0) stepCount).symm.trans fact


private theorem chunkVC {M0 : Mem} {R : Reg → Word} {x w : Word} {j n : Nat} {s : State}
    (hj : j < n) (h : Inv 0x10e558 x w n M0 R j s) :
    ∀ o, shapeOK o = true → o.2.Holds (Gen.entryEnv (M := ObsM) s) →
      ∀ u, Rep ObsM 1 (Gen.entryEnv (M := ObsM) s) o.1 u → ChunkEnd M0 R x w j n u := by
  intro o shape path u hr
  unfold shapeOK at shape
  obtain ⟨check, branches⟩ := Bool.and_eq_true_iff.mp shape
  obtain ⟨check, t13⟩ := Bool.and_eq_true_iff.mp check
  obtain ⟨check, t12⟩ := Bool.and_eq_true_iff.mp check
  obtain ⟨check, t11⟩ := Bool.and_eq_true_iff.mp check
  obtain ⟨check, t10⟩ := Bool.and_eq_true_iff.mp check
  obtain ⟨memory, keep⟩ := Bool.and_eq_true_iff.mp check
  have hm := beq_iff_eq.mp memory
  have q10 := beq_iff_eq.mp t10
  have q11 := beq_iff_eq.mp t11
  have q12 := beq_iff_eq.mp t12
  have q13 := beq_iff_eq.mp t13
  obtain ⟨next10, next11, next12⟩ := chunkRegs hj h hr q10 q11 q12
  refine ⟨hr.2.1, (keeps_mem hr hm).trans h.mem, next10, next11, next12, chunkAcc h hr q13, chunkFrame h hr keep, ?_⟩
  rcases Bool.or_eq_true_iff.mp branches with taken | fall
  · obtain ⟨pc, nz⟩ := Bool.and_eq_true_iff.mp taken
    exact Or.inl ⟨knownPC hr (beq_iff_eq.mp pc), chunkCount hj h path false (List.contains_iff_mem.mp nz)⟩
  · obtain ⟨pc, zero⟩ := Bool.and_eq_true_iff.mp fall
    exact Or.inr ⟨knownPC hr (beq_iff_eq.mp pc), chunkCount hj h path true (List.contains_iff_mem.mp zero)⟩

theorem replay_chunk {M0 : Mem} {R : Reg → Word} {x w : Word}
    {j n k : Nat} {s sf : State} (hj : j < n) (hn : n < 2^32)
    (h : Inv 0x10e558 x w n M0 R j s) (ra : aligned (s.reg 1) 4)
    (run : RunN k s sf) :
    ∃ u m, ((j+1 < n ∧ Inv 0x10e558 x w n M0 R (j+1) u) ∨
        (j+1 = n ∧ Done 0x10e558 x w n M0 R u)) ∧
      Core.Steps step (inDom D) s u ∧ RunN m u sf ∧ m < k := by
  have rep := Gen.entrySide_rep (M := M) 1 s DotChunk.entry h.pc h.live trivial
  obtain ⟨u, m, result, took, rest, lt⟩ :=
    applyPlan chunkMatches chunkChecked rep ra (by simp [Path.Holds]) run (fun o ho => chunkVC hj h o (List.all_eq_true.mp chunkShape o ho))
  refine ⟨u, m, ?_, took, rest, lt⟩
  rcases result.branch with ⟨pc, nz⟩ | ⟨pc, zero⟩
  · have more : j + 1 < n := by
      by_cases he : j + 1 < n
      · exact he
      · rw [show n-(j+1) = 0 by omega] at nz
        contradiction
    exact Or.inl ⟨more, pc, result.live, result.mem, result.r10, result.r11,
      result.r12, result.r13, result.frame⟩
  · have hz := congrArg BitVec.toNat (beq_iff_eq.mp zero)
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hz
    have eq : j + 1 = n := by change n - (j+1) = 0 at hz; omega
    exact Or.inr ⟨eq, pc, result.live, result.mem, eq ▸ result.r13, result.frame⟩

private def entryOuts :=
  (play DotEntry.code D DotEntry.cuts DotEntry.fuel DotEntry.entry [] DotEntry.tree).getD []
private theorem entryChecked :
    (play DotEntry.code D DotEntry.cuts DotEntry.fuel DotEntry.entry [] DotEntry.tree).isSome = true :=
  by decide +kernel
private theorem entryShape : entryOuts.all (fun o =>
    o.1.pc == some 0x10e55c && o.1.mem == .mvar 0 &&
      keeps [13] o.1 && Gen.get o.1 13 == .lit 0) = true := by decide +kernel

private theorem replayEntry {s sf : State} {n k : Nat}
    (entry : Entry D fn.entry s) (count : s.reg 12 = BitVec.ofNat 64 n) (run : RunN k s sf) :
    ∃ u m, Inv 0x10e558 (s.reg 10) (s.reg 11) n s.mem s.reg 0 u ∧
      Core.Steps step (inDom D) s u ∧ RunN m u sf ∧ m < k := by
  have rep := Gen.entrySide_rep (M := M) 1 s DotEntry.entry entry.pc entry.live trivial
  refine applyPlan entryMatches entryChecked rep entry.retAligned (by simp [Path.Holds]) run ?_
  intro o ho _ u hr
  have shape := List.all_eq_true.mp entryShape o ho
  simp only [Bool.and_eq_true, beq_iff_eq] at shape
  obtain ⟨⟨⟨pc, mem⟩, keep⟩, zero⟩ := shape
  have r13 := (evalReg hr 13).symm
  change u.reg 13 = (Gen.get o.1 13).W (Gen.entryEnv (M := M) s) at r13
  rw [zero] at r13
  refine ⟨pc_of_output hr pc, hr.2.1, keeps_mem hr mem, ?_, ?_, ?_, r13, ?_⟩
  · simpa using keeps_sound keep hr 10 (by decide)
  · simpa using keeps_sound keep hr 11 (by decide)
  · simpa using (keeps_sound keep hr 12 (by decide)).trans count
  · intro r _ _ _ h13 _ _
    exact keeps_sound keep hr r (fun h => h13 (Fin.ext (List.mem_singleton.mp h)))

private def returnOuts :=
  (play DotReturn.code D DotReturn.cuts DotReturn.fuel DotReturn.entry [] DotReturn.tree).getD []
private theorem returnChecked :
    (play DotReturn.code D DotReturn.cuts DotReturn.fuel DotReturn.entry [] DotReturn.tree).isSome = true :=
  by decide +kernel
private theorem returnShape : returnOuts.all (fun o =>
    o.1.pc == none && o.1.mem == .mvar 0 &&
      keeps [10] o.1 && Gen.get o.1 10 == .var 13) = true := by decide +kernel

/-- The same observable return as the existing permission-level pair_dot proof. -/
def Result (s : State) (n : Nat) (f : State) : Prop :=
  f.pc = s.reg 1 ∧ f.exit = none ∧ f.mem = s.mem ∧
    f.reg 10 = pd s.mem (s.reg 10) (s.reg 11) (8*n) ∧
    ∀ r : Reg, r ≠ 10 → r ≠ 11 → r ≠ 12 → r ≠ 13 → r ≠ 14 → r ≠ 15 → f.reg r = s.reg r

private theorem replayReturn {s u sf : State} {n k : Nat} (entry : Entry D fn.entry s)
    (done : Done 0x10e558 (s.reg 10) (s.reg 11) n s.mem s.reg u) (run : RunN k u sf) :
    Result s n sf := by
  have link := done.frame 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have rep := Gen.entrySide_rep (M := M) 1 u DotReturn.entry done.pc done.live trivial
  have ra : aligned (u.reg 1) 4 := link ▸ entry.retAligned
  have post := applyPlan (Post := Result s n) returnMatches returnChecked rep ra
    (by simp [Path.Holds]) run (by
      intro o ho _ v hr
      have shape := List.all_eq_true.mp returnShape o ho
      simp only [Bool.and_eq_true, beq_iff_eq] at shape
      obtain ⟨⟨⟨pc, mem⟩, keep⟩, value⟩ := shape
      have vp := hr.1
      rw [pc] at vp
      have vpc : v.pc = u.reg 1 := vp
      have r10 := (evalReg hr 10).symm
      change v.reg 10 = (Gen.get o.1 10).W (Gen.entryEnv (M := M) u) at r10
      rw [value] at r10
      refine ⟨vpc.trans link, hr.2.1, (keeps_mem hr mem).trans done.mem, ?_, ?_⟩
      · change v.reg 10 = (Gen.entryEnv (M := ObsM) u).w 13 at r10
        exact r10.trans ((read13 u).trans done.r13)
      · intro r h10 h11 h12 h13 h14 h15
        exact (keeps_sound keep hr r (fun h => h10 (Fin.ext (List.mem_singleton.mp h)))).trans
          (done.frame r h10 h11 h12 h13 h14 h15))
  obtain ⟨v, _, actual, _, tail, _⟩ := post
  have eq := tail.final (fun h => entry.ret (actual.1 ▸ h.1))
  exact eq.symm ▸ actual

private theorem finish {s u sf : State} {n j k : Nat} (entry : Entry D fn.entry s)
    (hn : n < 2^32) (hj : j < n)
    (inv : Inv 0x10e558 (s.reg 10) (s.reg 11) n s.mem s.reg j u)
    (run : RunN k u sf) : Result s n sf := by
  have link := inv.frame 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have ra : aligned (u.reg 1) 4 := link ▸ entry.retAligned
  obtain ⟨v, m, ⟨more, loop⟩ | ⟨_, done⟩, _, rest, progress⟩ := replay_chunk hj hn inv ra run
  · exact finish entry hn more loop rest
  · exact replayReturn entry done rest
termination_by k

theorem replay_run {s sf : State} {n : Nat} (entry : Entry D fn.entry s)
    (positive : 0 < n) (bound : n < 2^32) (count : s.reg 12 = BitVec.ofNat 64 n)
    (run : Run s sf) : Result s n sf := by
  obtain ⟨k, counted⟩ := run.toN
  obtain ⟨_, _, inv, _, tail, _⟩ := replayEntry entry count counted
  exact finish entry bound positive inv tail

open Person.Conv.FastPath.Compare
open NoCompiler.Rel.Reorder (wfold wfold_add)

private theorem pdFold (m : Mem) (src weights : Word) (n : Nat) :
    pd m src weights (8*n) =
      wfold (· + ·) 0 (fun k => bsum 8 fun i =>
        loadVal .ld m (weights + BitVec.ofNat 64 (8*(8*k+i))) *
          ((m (src + BitVec.ofNat 64 (8*k+i))).signExtend 64 + 128#64)) n := by
  let item := fun i : Nat =>
    loadVal .ld m (weights + BitVec.ofNat 64 (8*i)) *
      ((m (src + BitVec.ofNat 64 i)).signExtend 64 + 128#64)
  have flat : ∀ j, pd m src weights j = bsum j item := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih => simp only [pd, bsum, ih, item, Person.ConvNest.lb_val]
  rw [flat, bsum_group, wfold_add, Person.Conv.FastPath.Folds.wsum_bsum]
  exact (BitVec.zero_add _).symm

theorem packedValue (s : State) (n : Nat) (f0 f1 : Nat → Int)
    (packed : ∀ i < 8*n, loadVal .ld s.mem (s.reg 11 + BitVec.ofNat 64 (8*i)) =
      BitVec.ofInt 64 (f1 i * 2^24 + f0 i)) :
    pd s.mem (s.reg 10) (s.reg 11) (8*n) =
      accR n f0 f1 (fun i => (s.mem (s.reg 10 + BitVec.ofNat 64 i)).toInt + 128) := by
  rw [pdFold]
  exact Person.Conv.FastPath.Folds.accR_fold _ _ n f0 f1 _
    (fun k hk i hi => packed (8*k+i) (by omega)) (fun _ _ _ _ => rfl)

#print axioms replay_run
#print axioms packedValue

end PersonDotReplay
