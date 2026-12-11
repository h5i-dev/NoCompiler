import PersonScan.LinuxAllocatorBins

namespace PersonScan.LinuxFinal.TLSBoot
open NoCompiler NoCompiler.Rel LinuxProcess

/-- Only memory evolves inside the repeated bin stores. Each pair uses
the counter at that iteration. -/
def binsMemory : Nat → Word → LinuxProcess.Mem → LinuxProcess.Mem
  | 0, _, mem => mem
  | n + 1, base, mem =>
    binsMemory n (base + 16)
      (Shared.writeLE (Shared.writeLE mem (base + 24) base.toNat 8) (base + 16) base.toNat 8)

/-- The iterator changes only the contiguous bin-link range. -/
theorem binsMemory_frame (n : Nat) (base : Word) (mem : LinuxProcess.Mem) (p : Word)
    (outside : 16 * n ≤ (p - (base + 16)).toNat) :
    binsMemory n base mem p = mem p := by
  induction n generalizing base mem with
  | zero => rfl
  | succ n ih =>
    let range : Region := ⟨base + 16, 16 * (n + 1)⟩
    have invisible : ¬ range.mem p := Nat.not_lt_of_ge outside
    have inside24 : range.covers (base + 24) 8 := by
      unfold range Shared.Region.covers
      have eq : base + 24 - (base + 16) = (8 : Word) := by
        apply BitVec.sub_eq_iff_eq_add.mpr
        rw [BitVec.add_comm (8 : Word), BitVec.add_assoc]; rfl
      rw [eq]
      change 8 + 8 ≤ 16 * (n + 1)
      omega
    have inside16 : range.covers (base + 16) 8 := by
      simp [range, Shared.Region.covers]
      omega
    have insideNext : range.covers (base + 16 + 16) (16 * n) := by
      unfold range Shared.Region.covers
      have eq : base + 16 + 16 - (base + 16) = (16 : Word) := by
        apply BitVec.sub_eq_iff_eq_add.mpr
        exact BitVec.add_comm _ _
      rw [eq]
      change 16 + 16 * n ≤ 16 * (n + 1)
      omega
    have away {a : Word} {size : Nat} (h : range.covers a size) :
        size ≤ (p - a).toNat :=
      Nat.le_of_not_lt (fun m => invisible (Shared.Region.covers_mem h m))
    rw [binsMemory, ih _ _ (away insideNext)]
    rw [Shared.writeLE_other _ _ _ _ _ (away inside16),
      Shared.writeLE_other _ _ _ _ _ (away inside24)]

/-- A read outside the initialized arrays bypasses the whole update. -/
def binsMemoryFast (n : Nat) (base : Word) (mem : LinuxProcess.Mem) : LinuxProcess.Mem :=
  fun p => if (p - (base + 16)).toNat < 16 * n then binsMemory n base mem p else mem p

theorem binsMemoryFast_eq (n : Nat) (base : Word) (mem : LinuxProcess.Mem) :
    binsMemoryFast n base mem = binsMemory n base mem := by
  funext p
  by_cases within : (p - (base + 16)).toNat < 16 * n
  · rw [binsMemoryFast, ite_eq_left within]
  · rw [binsMemoryFast, ite_eq_right within, binsMemory_frame n base mem p (Nat.le_of_not_lt within)]

def compactBins (n : Nat) (s : RV64Mixed.State) : RV64Mixed.State :=
  match n with
  | 0 => s
  | n + 1 =>
    let base := s.integer.reg 15
    {s with integer :=
      {s.integer with
        regs := State.upd s.integer.regs 15 (base + 16 * BitVec.ofNat 64 (n + 1))
        pc := 0xc56cc
        mem := binsMemory (n + 1) base s.integer.mem}}

theorem compactBins_eq (n : Nat) (s : RV64Mixed.State) :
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
          Shared.writeLE (Shared.writeLE s.integer.mem (s.integer.reg 15 + 24) (s.integer.reg 15).toNat 8)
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

def fastCompactBins (n : Nat) (s : RV64Mixed.State) : RV64Mixed.State :=
  match n with
  | 0 => s
  | n + 1 => { (compactBins (n + 1) s) with integer :=
      ((compactBins (n + 1) s).integer.setMem (binsMemoryFast (n + 1) (s.integer.reg 15) s.integer.mem)) }

theorem fastCompactBins_eq (n : Nat) (s : RV64Mixed.State) :
    fastCompactBins n s = binsBatch n s := by
  rw [← compactBins_eq]
  cases n with
  | zero => rfl
  | succ n => rw [fastCompactBins, binsMemoryFast_eq]; rfl

#print axioms fastCompactBins_eq
#print axioms compactBins_eq

end PersonScan.LinuxFinal.TLSBoot
