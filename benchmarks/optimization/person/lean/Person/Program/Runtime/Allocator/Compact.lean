import Person.Program.Runtime.Allocator.Bins
import NoCompiler.Machine.Bytes

namespace Person.Program.Linux.TLSBoot
open NoCompiler NoCompiler.Rel NoCompiler.Deployment.Linux

/-- Only memory evolves inside the repeated bin stores. Each pair uses
the counter at that iteration. -/
def binsMemory : Nat → Word → NoCompiler.Deployment.Linux.Mem → NoCompiler.Deployment.Linux.Mem
  | 0, _, mem => mem
  | n + 1, base, mem =>
    binsMemory n (base + 16)
      (Machine.writeLE (Machine.writeLE mem (base + 24) base.toNat 8) (base + 16) base.toNat 8)

/-- The iterator changes only the contiguous bin-link range. -/
theorem binsMemory_frame (n : Nat) (base : Word) (mem : NoCompiler.Deployment.Linux.Mem) (p : Word)
    (outside : 16 * n ≤ (p - (base + 16)).toNat) :
    binsMemory n base mem p = mem p := by
  induction n generalizing base mem with
  | zero => rfl
  | succ n ih =>
    let range : Region := ⟨base + 16, 16 * (n + 1)⟩
    have invisible : ¬ range.mem p := Nat.not_lt_of_ge outside
    have inside24 : range.covers (base + 24) 8 := by
      unfold range Machine.Region.covers
      have eq : base + 24 - (base + 16) = (8 : Word) := by
        apply BitVec.sub_eq_iff_eq_add.mpr
        rw [BitVec.add_comm (8 : Word), BitVec.add_assoc]; rfl
      rw [eq]
      change 8 + 8 ≤ 16 * (n + 1)
      omega
    have inside16 : range.covers (base + 16) 8 := by
      simp [range, Machine.Region.covers]
      omega
    have insideNext : range.covers (base + 16 + 16) (16 * n) := by
      unfold range Machine.Region.covers
      have eq : base + 16 + 16 - (base + 16) = (16 : Word) := by
        apply BitVec.sub_eq_iff_eq_add.mpr
        exact BitVec.add_comm _ _
      rw [eq]
      change 16 + 16 * n ≤ 16 * (n + 1)
      omega
    have away {a : Word} {size : Nat} (h : range.covers a size) :
        size ≤ (p - a).toNat :=
      Nat.le_of_not_lt (fun m => invisible (Machine.Region.covers_mem h m))
    rw [binsMemory, ih _ _ (away insideNext)]
    rw [Machine.writeLE_other _ _ _ _ _ (away inside16),
      Machine.writeLE_other _ _ _ _ _ (away inside24)]

/-- A read outside the initialized arrays bypasses the whole update. -/
def binsMemoryFast (n : Nat) (base : Word) (mem : NoCompiler.Deployment.Linux.Mem) : NoCompiler.Deployment.Linux.Mem :=
  fun p => if (p - (base + 16)).toNat < 16 * n then binsMemory n base mem p else mem p

theorem binsMemoryFast_eq (n : Nat) (base : Word) (mem : NoCompiler.Deployment.Linux.Mem) :
    binsMemoryFast n base mem = binsMemory n base mem := by
  funext p
  by_cases within : (p - (base + 16)).toNat < 16 * n
  · rw [binsMemoryFast, ite_eq_left within]
  · rw [binsMemoryFast, ite_eq_right within, binsMemory_frame n base mem p (Nat.le_of_not_lt within)]

/-- Closed form of `binsMemory`: a byte in the initialized range is read
directly from its bin index and byte offset, without replaying the
`2 * n` nested stores. Bin `k` holds `base + 16 * k` in both links. -/
def binsMemoryClosed (n : Nat) (base : Word) (mem : NoCompiler.Deployment.Linux.Mem) : NoCompiler.Deployment.Linux.Mem :=
  fun p =>
    let d := (p - (base + 16)).toNat
    if d < 16 * n then BitVec.ofNat 8 ((base + BitVec.ofNat 64 (16 * (d / 16))).toNat / 256 ^ (d % 8))
    else mem p

theorem binsMemoryClosed_eq (n : Nat) (bound : 16 * n + 16 < 2 ^ 64) (base : Word)
    (mem : NoCompiler.Deployment.Linux.Mem) : binsMemoryClosed n base mem = binsMemory n base mem := by
  induction n generalizing base mem with
  | zero => funext p; simp [binsMemoryClosed, binsMemory]
  | succ n ih =>
    funext p
    rw [binsMemory, ← ih (by omega)]
    simp only [binsMemoryClosed]
    rw [Machine.Bytes.writeLE_apply _ _ _ (by omega), Machine.Bytes.writeLE_apply _ _ _ (by omega)]
    generalize hd : (p - (base + 16)).toNat = d
    have hlt : d < 2 ^ 64 := hd ▸ (p - (base + 16)).isLt
    by_cases low : d < 16
    · have far : ¬ (p - (base + 16 + 16)).toNat < 16 * n := by
        have : (p - (base + 16 + 16)).toNat = d + 2 ^ 64 - 16 := by rw [← hd]; bv_omega
        omega
      have q : d / 16 = 0 := by omega
      rw [ite_eq_right far, ite_eq_left (by omega), q, Nat.mul_zero,
        show BitVec.ofNat 64 0 = (0 : Word) from rfl, show base + (0 : Word) = base from BitVec.add_zero base]
      by_cases first : d < 8
      · rw [ite_eq_left first, Nat.mod_eq_of_lt first]
      · have e : (p - (base + 24)).toNat = d - 8 := by rw [← hd]; bv_omega
        rw [ite_eq_right first, e, ite_eq_left (by omega)]
        rw [show d % 8 = d - 8 by omega]
    · have e : (p - (base + 16 + 16)).toNat = d - 16 := by rw [← hd]; bv_omega
      have e24 : ¬ (p - (base + 24)).toNat < 8 := by rw [show (p - (base + 24)).toNat = d - 8 by rw [← hd]; bv_omega]; omega
      rw [e, ite_eq_right (by omega : ¬ d < 8), ite_eq_right e24]
      by_cases inside : d < 16 * (n + 1)
      · rw [ite_eq_left inside, ite_eq_left (by omega)]
        have split : 16 * (d / 16) = 16 + 16 * ((d - 16) / 16) := by omega
        rw [split, BitVec.ofNat_add, ← BitVec.add_assoc, show (d - 16) % 8 = d % 8 by omega]
        rfl
      · rw [ite_eq_right inside, ite_eq_right (by omega)]

def compactBins (n : Nat) (s : NoCompiler.ISA.RV64.Mixed.State) : NoCompiler.ISA.RV64.Mixed.State :=
  match n with
  | 0 => s
  | n + 1 =>
    let base := s.integer.reg 15
    {s with integer :=
      {s.integer with
        regs := State.upd s.integer.regs 15 (base + 16 * BitVec.ofNat 64 (n + 1))
        pc := 0xc56cc
        mem := binsMemory (n + 1) base s.integer.mem}}

theorem compactBins_eq (n : Nat) (s : NoCompiler.ISA.RV64.Mixed.State) :
    compactBins n s = binsBatch n s := by
  induction n generalizing s with
  | zero => rfl
  | succ k ih =>
    cases k with
    | zero => rfl
    | succ m =>
      rw [binsBatch, ← ih]
      have read := (binsIteration_counter s 0xc56c2).2.1
      have mem : (binsIteration s 0xc56c2).integer.mem =
          Machine.writeLE (Machine.writeLE s.integer.mem (s.integer.reg 15 + 24) (s.integer.reg 15).toNat 8)
            (s.integer.reg 15 + 16) (s.integer.reg 15).toNat 8 := rfl
      have regs : (binsIteration s 0xc56c2).integer.regs =
          State.upd s.integer.regs 15 (s.integer.reg 15 + 16) := rfl
      have total : s.integer.reg 15 + 16 * BitVec.ofNat 64 (m + 1 + 1) =
          s.integer.reg 15 + 16 + 16 * BitVec.ofNat 64 (m + 1) := by
        rw [BitVec.ofNat_add, BitVec.mul_add, BitVec.add_assoc (s.integer.reg 15),
          BitVec.add_comm (16 * BitVec.ofNat 64 (m + 1))]
        rfl
      have upd (value : Word) :
          State.upd (State.upd s.integer.regs 15 (s.integer.reg 15 + 16)) 15 value =
            State.upd s.integer.regs 15 value := by
        funext r
        by_cases h : r = 15 <;> simp [State.upd, h]
      simp only [compactBins, read, mem, regs, upd, total]
      rfl

def fastCompactBins (n : Nat) (s : NoCompiler.ISA.RV64.Mixed.State) : NoCompiler.ISA.RV64.Mixed.State :=
  match n with
  | 0 => s
  | n + 1 => { (compactBins (n + 1) s) with integer :=
      ((compactBins (n + 1) s).integer.setMem (binsMemoryFast (n + 1) (s.integer.reg 15) s.integer.mem)) }

theorem fastCompactBins_eq (n : Nat) (s : NoCompiler.ISA.RV64.Mixed.State) :
    fastCompactBins n s = binsBatch n s := by
  rw [← compactBins_eq]
  cases n with
  | zero => rfl
  | succ n => rw [fastCompactBins, binsMemoryFast_eq]; rfl

#print axioms binsMemoryClosed_eq
#print axioms fastCompactBins_eq
#print axioms compactBins_eq

end Person.Program.Linux.TLSBoot
