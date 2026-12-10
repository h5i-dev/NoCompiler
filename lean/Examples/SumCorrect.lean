import NoCompiler.Rel.Composition.Refinement
import NoCompiler.Typed.Checker.Soundness
import NoCompiler.Tactic.Safe
import NoCompiler.Rel.Composition.Point

/-!
# Functional correctness of a checked function

`sum` (clang, RV64) adds the `n` 64-bit words at `ρ`:

```
        li   a2, 0              # 0x1000
        beqz a1, done           # 0x1004
loop:   ld   a3, 0(a0)          # 0x1008
        add  a2, a3, a2         # 0x100c
        addi a1, a1, -1         # 0x1010
        addi a0, a0, 8          # 0x1014
        bnez a1, loop           # 0x1018
done:   mv   a0, a2             # 0x101c
        ret                     # 0x1020
```

* `sum_safe`: the type checker accepts it, so it meets its signature (`Meets`): every run from an
  entry the signature admits is memory safe, terminates, and returns with the callee-saved
  registers. The signature says nothing about the value returned.
* `sum_correct`: the value returned is the sum of the words, modulo 2^64. Proved by hand on top of
  `sum_safe`: the checker supplies safety, termination and the point types. Symbolic segments
  connect the Lean predicates at the loop head and epilogue to the machine code.
-/
open NoCompiler NoCompiler.Typed

namespace Examples.SumCorrect

/-! ## The function and its signature (as in `TypedTests/Sum.lean`) -/

def code : Code := ⟨0x1000#64, #[0x00000613#32, 0x00058c63#32, 0x00053683#32, 0x00c68633#32,
  0xfff58593#32, 0x00850513#32, 0xfe0598e3#32, 0x00060513#32, 0x00008067#32]⟩

-- variables: n = 0, ρ = 1, m = 2 (loop), result r = 26, entry values of the kept registers 10–25
def n : IExpr := .var 0
def ρ : IExpr := .var 1
def m : IExpr := .var 2
def regVar : List (Reg × Var) := keptRegs.zipIdx.map fun (r, i) => (r, 10 + i)
def kept : List (Reg × IExpr) := regVar.map fun (r, x) => (r, .var x)

def cap : HCap := ⟨0, ⟨.tt, .bytes ⟨ρ, n.smul 8, .ro, false, []⟩⟩, some 0⟩

/-- `sum(ρ, n)`: `ρ ↦ bytes[8n] ro`, `ρ` 8-aligned; returns some integer in `a0`. -/
def sig : Sig where
  params := [0, 1]
  inRegs := [(10, ρ), (11, n)]
  borrow := [{ cap := cap.cap, outFields := [] }]
  pre := .dvd 8 ρ
  outVars := [26]
  outRegs := [(10, .var 26)]

def entryTy : STy := { regs := kept ++ [(10, ρ), (11, n)], facts := [.dvd 8 ρ], caps := [cap] }
def headTy : STy :=
  ⟨⟨kept ++ [(10, (ρ.add (n.smul 8)).sub (m.smul 8)), (11, m)], [.dvd 8 ρ, .le (.lit 1) m, .le m n]⟩,
    [cap], [], 0, .search, []⟩

def fn : Fn where
  sig := sig
  entry := 0x1000#64
  size := 9
  regVar := regVar
  loops := [{ head := 2, last := 6, vars := [2], meas := m }]
  fresh := 30
  types := [
    (0, entryTy),
    (1, { entryTy with regs := (12, .lit 0) :: entryTy.regs }),
    (2, headTy), (3, headTy), (4, headTy),
    (5, { headTy with regs := kept ++ [(10, (ρ.add (n.smul 8)).sub (m.smul 8)), (11, m.sub (.lit 1))] }),
    (6, { headTy with regs := kept ++ [(10, ((ρ.add (n.smul 8)).sub (m.smul 8)).add (.lit 8)),
                                      (11, m.sub (.lit 1))] }),
    (7, { regs := kept, facts := [], caps := [cap] }),
    (8, { regs := kept ++ [(10, .var 27)], facts := [], caps := [cap] })]

/-- The code region of `sum`. -/
abbrev D : Dom := [(fn.entry, 4 * fn.size)]

/-! ## Safety and termination: from the checker -/

theorem fn_checked : fn.check code = true := by decide

/-- **`sum` meets its signature** (memory safety, termination, callee-saved registers), for every
    meaning of tokens. -/
theorem sum_safe (T : TokEnv) : Meets code D fn.entry T sig := by
  nocompiler_safe fn

/-! ## Functional refinement at cutpoints -/

/-- The sum of the first `k` words at `p` in memory `mem`, in 64-bit arithmetic (mod 2^64). -/
def sumTo (mem : Word → Byte) (p : Word) : Nat → Word
  | 0 => 0
  | k + 1 => read64 mem (p + BitVec.ofNat 64 (8 * k)) + sumTo mem p k

/-- `sumTo` is the sum of the words as numbers, modulo 2^64. -/
theorem sumTo_toNat (mem : Word → Byte) (p : Word) (k : Nat) :
    (sumTo mem p k).toNat =
      ((List.range k).map fun i => (read64 mem (p + BitVec.ofNat 64 (8 * i))).toNat).sum % 2 ^ 64 := by
  induction k with
  | zero => simp [sumTo]
  | succ k ih =>
    rw [sumTo, BitVec.toNat_add, ih, List.range_succ, List.map_append, List.sum_append]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
    omega

section
variable (s0 : State)

/-- The loop state after `k` words: `a0` at the next word, `a1` the words left, `a2` the sum. -/
def At (k : Nat) (u : State) : Prop :=
  u.reg 10 = s0.reg 10 + BitVec.ofNat 64 (8 * k) ∧ u.reg 11 = s0.reg 11 - BitVec.ofNat 64 k ∧
    u.reg 12 = sumTo s0.mem (s0.reg 10) k

end

open Rel

/-- The loop-head type implies that there is a word left to consume. -/
private theorem head_nonzero {T : TokEnv} {a : Val × TokFp} {s0 u : State}
    (point : Rel.PtInv fn T a s0 u) (pc : u.pc = 0x1008#64) (live : u.exit = none) :
    u.reg 11 ≠ 0 := by
  let nonzero : Rel.Tm := .bnot (.br .beq (.hv false 11) (.lit 0))
  have checked : Rel.uniCheck false fn 0x1008#64 [nonzero] = true := by decide
  have fact := Rel.uniCheck_sound checked (Rel.check_struct fn_checked) point pc live
    nonzero (List.mem_singleton_self _)
  simpa [nonzero, Rel.Tm.B, Rel.Tm.eval, Rel.uniEnv, Rel.regN, Rel.V.B, Rel.V.W, evalBr] using fact


private def cuts : List (Word × Nat) := [(0x1008, 1), (0x101c, 1)]

private def paths (pc : Word) : List (Side × Path) :=
  (exploreSegment code D cuts 5 pc).getD []

private theorem paths_checked {pc : Word}
    (ok : (exploreSegment code D cuts 5 pc).isSome) :
    exploreSegment code D cuts 5 pc = some (paths pc) := by
  unfold paths
  cases h : exploreSegment code D cuts 5 pc with
  | none => simp [h] at ok
  | some => rfl

private def Result (s0 u : State) : Prop :=
  u.reg 10 = sumTo s0.mem (s0.reg 10) (s0.reg 11).toNat

/-- The two internal cutpoints: the next iteration, or the epilogue with the completed sum. -/
private def Cut (s0 u : State) : Prop :=
  u.exit = none ∧ u.reg 1 = s0.reg 1 ∧ u.mem = s0.mem ∧
    ((u.pc = 0x1008#64 ∧ ∃ k, k ≤ (s0.reg 11).toNat ∧ At s0 k u) ∨
     (u.pc = 0x101c#64 ∧ ∃ k, k = (s0.reg 11).toNat ∧
       u.reg 12 = sumTo s0.mem (s0.reg 10) k))

/-- The components of a symbolic path used by the functional proof. -/
private structure Observation where
  pc : Option Word
  ra : Tm
  ptr : Tm
  count : Tm
  acc : Tm
  mem : Tm
  path : Path
  deriving DecidableEq

private def observe (o : Side × Path) : Observation :=
  ⟨o.1.pc, o.1.get 1, o.1.get 10, o.1.get 11, o.1.get 12, o.1.mem, o.2⟩

private structure Observation.Holds (o : Observation) (s u : State) : Prop where
  pc : match o.pc with | some pc => u.pc = pc | none => u.pc = s.reg 1
  live : u.exit = none
  ra : u.reg 1 = o.ra.W (entryEnv s)
  ptr : u.reg 10 = o.ptr.W (entryEnv s)
  count : u.reg 11 = o.count.W (entryEnv s)
  acc : u.reg 12 = o.acc.W (entryEnv s)
  mem : u.mem = o.mem.M (entryEnv s)
  path : o.path.Holds (entryEnv s)

private theorem check_paths {pc : Word} {expected : List Observation} {s : State}
    {Post : State → Prop} (checked : (paths pc).map observe = expected)
    (prove : ∀ o ∈ expected, ∀ u, o.Holds s u → Post u)
    (o : Side × Path) (ho : o ∈ paths pc) (cond : o.2.Holds (entryEnv s))
    (u : State) (rep : o.1.Rep (entryEnv s) s.trace u) : Post u := by
  apply prove (observe o) (checked ▸ List.mem_map_of_mem ho) u
  exact ⟨rep.1, rep.2.1, rep.2.2.2.1 1, rep.2.2.2.1 10,
    rep.2.2.2.1 11, rep.2.2.2.1 12, rep.2.2.2.2, cond⟩

private def zeroTest (t : Tm) : Tm := .br .beq t (.lit 0)

private theorem entry_paths (s : State) :
    ∀ o ∈ paths 0x1000, o.2.Holds (entryEnv s) → ∀ u,
      o.1.Rep (entryEnv s) s.trace u → Cut s u := by
  let out (pc : Word) (zero : Bool) : Observation :=
    ⟨some pc, .var 1, .var 10, .var 11, .lit 0, .mvar 0, [(zeroTest (.var 11), zero)]⟩
  refine check_paths (pc := 0x1000) (s := s) (Post := Cut s)
    (expected := [out 0x101c true, out 0x1008 false]) (by decide) ?_
  intro o ho u rep
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
  obtain eq | eq := ho <;> subst o <;> obtain ⟨pc, live, ra, ptr, count, acc, mem, cond⟩ := rep
  · have hz := cond (zeroTest (.var 11), true) (List.mem_singleton_self _)
    change (s.reg 11 == 0) = true at hz
    change u.reg 12 = 0 at acc
    have eq : 0 = (s.reg 11).toNat := by simp [beq_iff_eq.mp hz]
    exact ⟨live, ra, mem, Or.inr ⟨pc, 0, eq, acc⟩⟩
  · change u.reg 10 = s.reg 10 at ptr
    change u.reg 11 = s.reg 11 at count
    change u.reg 12 = 0 at acc
    exact ⟨live, ra, mem, Or.inl ⟨pc, 0, Nat.zero_le _,
      by simp [At, sumTo, ptr, count, acc]⟩⟩

private theorem loop_values {s0 s u : State} {k : Nat}
    (atHead : At s0 k s) (mem : s.mem = s0.mem)
    (ptr : u.reg 10 = s.reg 10 + 8) (count : u.reg 11 = s.reg 11 + 0xffffffffffffffff#64)
    (acc : u.reg 12 = s.reg 12 + read64 s.mem (s.reg 10)) : At s0 (k + 1) u := by
  obtain ⟨a10, a11, a12⟩ := atHead
  refine ⟨?_, ?_, ?_⟩
  · rw [ptr, a10]
    bv_omega
  · rw [count, a11]
    bv_omega
  · rw [acc, a12, a10, mem, sumTo, BitVec.add_comm]

private theorem count_exhausted {num : Word} {k : Nat} (hk : k < num.toNat)
    (zero : num - BitVec.ofNat 64 (k + 1) = 0) : k + 1 = num.toNat := by
  have eq : BitVec.ofNat 64 (k + 1) = num := by bv_omega
  have bound : k + 1 < 2 ^ 64 := Nat.lt_of_le_of_lt hk num.isLt
  simpa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt bound] using congrArg BitVec.toNat eq

private def loopCount : Tm := .rop .add (.var 11) (.lit 0xffffffffffffffff#64)

private def loopOut (pc : Word) (zero : Bool) : Observation :=
  ⟨some pc, .var 1, .rop .add (.var 10) (.lit 8), loopCount,
    .rop .add (.var 12) (.ld .ld (.mvar 0) (.var 10)), .mvar 0, [(zeroTest loopCount, zero)]⟩

private theorem loop_checked :
    (paths 0x1008).map observe = [loopOut 0x1008 false, loopOut 0x101c true] := rfl

private theorem loop_post {s0 u : State} {k : Nat} (hk : k < (s0.reg 11).toNat)
    (next : At s0 (k + 1) u) (live : u.exit = none)
    (ra : u.reg 1 = s0.reg 1) (mem : u.mem = s0.mem)
    (branch : u.pc = 0x1008#64 ∨ (u.pc = 0x101c#64 ∧ u.reg 11 = 0)) : Cut s0 u := by
  refine ⟨live, ra, mem, ?_⟩
  rcases branch with pc | ⟨pc, zero⟩
  · exact Or.inl ⟨pc, k + 1, hk, next⟩
  · have complete := count_exhausted (num := s0.reg 11) (k := k) hk (next.2.1.symm.trans zero)
    exact Or.inr ⟨pc, k + 1, complete, next.2.2⟩

private theorem zeroTest_eval (env : Rel.Env) (t : Tm) :
    (zeroTest t).B env = (t.W env == 0) := rfl

private theorem loopCount_eval (s : State) :
    loopCount.W (entryEnv s) = s.reg 11 + 0xffffffffffffffff#64 := rfl

private theorem loop_paths {s0 s : State} {k : Nat} (hk : k < (s0.reg 11).toNat)
    (atHead : At s0 k s) (ra : s.reg 1 = s0.reg 1) (mem : s.mem = s0.mem) :
    ∀ o ∈ paths 0x1008, o.2.Holds (entryEnv s) → ∀ u,
      o.1.Rep (entryEnv s) s.trace u → Cut s0 u := by
  refine check_paths (pc := 0x1008) (s := s) (Post := Cut s0)
    (expected := [loopOut 0x1008 false, loopOut 0x101c true]) loop_checked ?_
  intro o ho u rep
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
  rcases ho with rfl | rfl
  all_goals
    have ra' : u.reg 1 = s.reg 1 := rep.ra
    have ptr : u.reg 10 = s.reg 10 + 8 := rep.ptr
    have count : u.reg 11 = s.reg 11 + 0xffffffffffffffff#64 := rep.count
    have acc : u.reg 12 = s.reg 12 + read64 s.mem (s.reg 10) := rep.acc
    have mem' : u.mem = s.mem := rep.mem
    have next := loop_values (s0 := s0) (s := s) (u := u) (k := k) atHead mem ptr count acc
    refine loop_post (s0 := s0) (u := u) (k := k) hk next rep.live (ra'.trans ra) (mem'.trans mem) ?_
  · have pc : u.pc = 0x1008#64 := rep.pc
    exact Or.inl pc
  · have pc : u.pc = 0x101c#64 := rep.pc
    have cond : Path.Holds (entryEnv s) [(zeroTest loopCount, true)] := rep.path
    have hz : (zeroTest loopCount).B (entryEnv s) = true :=
      cond (zeroTest loopCount, true) (List.mem_singleton_self _)
    rw [zeroTest_eval, loopCount_eval] at hz
    have countZero : u.reg 11 = 0 := count.trans (beq_iff_eq.mp hz)
    exact Or.inr ⟨pc, countZero⟩

private theorem return_path {s0 s : State}
    (acc : s.reg 12 = sumTo s0.mem (s0.reg 10) (s0.reg 11).toNat) :
    ∀ o ∈ paths 0x101c, o.2.Holds (entryEnv s) → ∀ u,
      o.1.Rep (entryEnv s) s.trace u → u.pc = s.reg 1 ∧ Result s0 u := by
  refine check_paths (pc := 0x101c) (s := s) (Post := fun u => u.pc = s.reg 1 ∧ Result s0 u)
    (expected := [⟨none, .var 1, .var 12, .var 11, .var 12, .mvar 0, []⟩]) (by decide) ?_
  intro o ho u rep
  have eq := List.mem_singleton.mp ho
  subst o
  have value : u.reg 10 = s.reg 12 := rep.ptr
  exact ⟨rep.pc, value.trans acc⟩

/-- **`sum` returns the sum of its `n` words, modulo 2^64**, on every run from an entry its
    signature admits; safety, termination and the rest of `Done` come from `sum_safe`. -/
theorem sum_correct (T : TokEnv) (a : Val × TokFp) (s0 : State) (he : Entry D fn.entry s0)
    (hpre : (sig.spec T).pre a s0) :
    Exec code ((sig.spec T).perm a s0) D
      (fun s => (sig.spec T).Done a s0 s ∧
        s.reg 10 = sumTo s0.mem (s0.reg 10) (s0.reg 11).toNat) s0 := by
  apply (sum_safe T a s0 he hpre).refine_of_run
  intro sf run
  obtain ⟨len, run⟩ := (run_gen (tr := s0.trace) run).toN
  have points := pointsHold_of_check fn_checked rfl rfl
    (fun k hk => fn.pcOf_mem (check_struct fn_checked) hk) he hpre
  have finish : ∀ len u, Steps code D s0 u → Cut s0 u →
      Gen.RunN (M := traceMach u.trace) code D len u sf → Result s0 sf := by
    intro len
    induction len using Nat.strongRecOn with
    | ind len ih =>
      intro u history cut rest
      obtain ⟨live, ra, mem, next⟩ := cut
      have alignedRA : aligned (u.reg 1) 4 := ra ▸ he.retAligned
      rcases next with ⟨pc, k, hk, atHead⟩ | ⟨pc, k, complete, acc⟩
      · have lt : k < (s0.reg 11).toNat := by
          refine Nat.lt_of_le_of_ne hk (fun eq => head_nonzero (points u history) pc live ?_)
          simp [atHead.2.1, eq, BitVec.ofNat_toNat]
        obtain ⟨v, remaining, post, path, smaller, suffix⟩ :=
          segment_refine (cuts := cuts) (fuel := 5) (paths_checked (pc := 0x1008) (by decide)) pc live alignedRA rest
            (fun o ho cond v _ rep => loop_paths (s0 := s0) (s := u) (k := k) lt atHead ra mem o ho cond v rep)
        exact ih remaining smaller v (history.trans path) post suffix
      · subst k
        obtain ⟨v, _, ⟨ret, result⟩, _, _, suffix⟩ :=
          segment_refine (cuts := cuts) (fuel := 5) (paths_checked (pc := 0x101c) (by decide)) pc live alignedRA rest
            (fun o ho cond v _ rep => return_path (s0 := s0) (s := u) acc o ho cond v rep)
        have endOfRun : sf = v := suffix.final (fun inside => he.ret (ret.trans ra ▸ inside.1))
        exact endOfRun.symm ▸ result
  obtain ⟨u, remaining, post, path, _, suffix⟩ :=
    segment_refine (cuts := cuts) (fuel := 5) (paths_checked (pc := 0x1000) (by decide)) he.pc he.live he.retAligned run
      (fun o ho cond _ _ rep => entry_paths s0 o ho cond _ rep)
  exact finish remaining u path post suffix

/-- The same as a statement about numbers: `a0` is `Σ_{i<n} mem[ρ + 8i]` modulo 2^64. -/
theorem sum_correct_nat (T : TokEnv) (a : Val × TokFp) (s0 : State) (he : Entry D fn.entry s0)
    (hpre : (sig.spec T).pre a s0) :
    Exec code ((sig.spec T).perm a s0) D
      (fun s => (s.reg 10).toNat = ((List.range (s0.reg 11).toNat).map fun i =>
        (read64 s0.mem (s0.reg 10 + BitVec.ofNat 64 (8 * i))).toNat).sum % 2 ^ 64) s0 :=
  Exec.mono (fun _ h => by rw [h.2, sumTo_toNat]) (sum_correct T a s0 he hpre)

end Examples.SumCorrect
