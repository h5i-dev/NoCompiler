import NoCompiler.Tactic.SegmentVC
import NoCompiler.ISA.RV64.Typed.Checker.Soundness
import NoCompiler.Tactic.Safe
import NoCompiler.ISA.RV64.Rel.Composition.Point
open NoCompiler.ISA.RV64
open NoCompiler.ISA.RV64.Rel

open NoCompiler.Logic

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
open NoCompiler NoCompiler.Typed NoCompiler.ISA.RV64.Typed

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

private def cuts : List (Word × Nat) := [(0x1008, 1), (0x101c, 1)]

private def Result (s0 u : State) : Prop :=
  u.reg 10 = sumTo s0.mem (s0.reg 10) (s0.reg 11).toNat

private def Cut (s0 u : State) : Prop :=
  u.exit = none ∧ u.reg 1 = s0.reg 1 ∧ u.mem = s0.mem ∧
    ((u.pc = 0x1008#64 ∧ ∃ k, k ≤ (s0.reg 11).toNat ∧ At s0 k u) ∨
     (u.pc = 0x101c#64 ∧ u.reg 12 = sumTo s0.mem (s0.reg 10) (s0.reg 11).toNat))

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

/-- **`sum` returns the sum of its `n` words, modulo 2^64**, on every run from an entry its
    signature admits; safety, termination and the rest of `Done` come from `sum_safe`. -/
theorem sum_correct (T : TokEnv) (a : Val × TokFp) (s0 : State) (he : Entry D fn.entry s0)
    (hpre : (sig.spec T).pre a s0) :
    Exec code ((sig.spec T).perm a s0) D
      (fun s => (sig.spec T).Done a s0 s ∧
        s.reg 10 = sumTo s0.mem (s0.reg 10) (s0.reg 11).toNat) s0 := by
  have points := pointsHold_of_check fn_checked rfl rfl
    (fun k hk => fn.pcOf_mem (check_struct fn_checked) hk) he hpre
  apply (sum_safe T a s0 he hpre).refine_cutpoints (Inv := fun u => u = s0 ∨ Cut s0 u)
    (Or.inl rfl)
  intro s sf len history atCut run
  rcases atCut with rfl | ⟨slive, sra, smem, head | finish⟩
  · obtain ⟨v, remaining, post, path, smaller, suffix⟩ :=
      consume_segment (Post := Cut s) (cuts := cuts) (fuel := 5)
        [1, 10, 11, 12] (by decide) he.pc he.live he.retAligned run (by
          segment_vcs
          · refine ⟨live, r0, mem, Or.inr ⟨pc, ?_⟩⟩
            have zero : s.reg 11 = 0 := b0
            rw [zero]
            exact r3
          · exact ⟨live, r0, mem, Or.inl ⟨pc, 0, Nat.zero_le _,
              by simp [At, sumTo, r1, r2, r3]⟩⟩)
    exact Or.inr ⟨v, remaining, path, Or.inr post, smaller, suffix⟩
  · obtain ⟨spc, k, hk, atHead⟩ := head
    have seed := pointSeed_of_point points history (check_struct fn_checked) spc slive
      (side := false) (entry := Tm.var)
      (facts := [.br .bltu (.lit 0) (.hv false 11)]) (by decide) (by decide)
      (by simp [tmVars])
    obtain ⟨v, remaining, post, path, smaller, suffix⟩ :=
      consume_seeded (Post := Cut s0) (cuts := cuts) (fuel := 5)
        [1, 10, 11, 12] (by decide) spc slive (sra ▸ he.retAligned) seed run (by
          segment_vcs
          all_goals
            have lt : k < (s0.reg 11).toNat := by
              refine Nat.lt_of_le_of_ne hk (fun eq => b1 ?_)
              simp [atHead.2.1, eq, BitVec.ofNat_toNat]
            have updated := loop_values atHead smem r1 r2 r3
            refine ⟨live, r0.trans sra, mem.trans smem, ?_⟩
          · exact Or.inl ⟨pc, k + 1, lt, updated⟩
          · have done := count_exhausted lt (updated.2.1.symm.trans (r2.trans b0))
            have value := updated.2.2
            rw [done] at value
            exact Or.inr ⟨pc, value⟩)
    exact Or.inr ⟨v, remaining, path, Or.inr post, smaller, suffix⟩
  · obtain ⟨spc, acc⟩ := finish
    obtain ⟨v, _, ⟨ret, result⟩, _, _, suffix⟩ :=
      consume_segment (Post := fun u => u.pc = s.reg 1 ∧ Result s0 u)
        (cuts := cuts) (fuel := 5) [10] (by decide)
        spc slive (sra ▸ he.retAligned) run (by
          segment_vcs
          exact ⟨pc, r0.trans acc⟩)
    have eq : sf = v := suffix.final (fun inside => he.ret (ret.trans sra ▸ inside.1))
    exact Or.inl (eq.symm ▸ result)

/-- The same as a statement about numbers: `a0` is `Σ_{i<n} mem[ρ + 8i]` modulo 2^64. -/
theorem sum_correct_nat (T : TokEnv) (a : Val × TokFp) (s0 : State) (he : Entry D fn.entry s0)
    (hpre : (sig.spec T).pre a s0) :
    Exec code ((sig.spec T).perm a s0) D
      (fun s => (s.reg 10).toNat = ((List.range (s0.reg 11).toNat).map fun i =>
        (read64 s0.mem (s0.reg 10 + BitVec.ofNat 64 (8 * i))).toNat).sum % 2 ^ 64) s0 :=
  NoCompiler.ISA.RV64.Exec.mono (fun _ h => by rw [h.2, sumTo_toNat]) (sum_correct T a s0 he hpre)

end Examples.SumCorrect
