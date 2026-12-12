import NoCompiler.Machine.Memory.Basic

/-! Decidable permission checks over regions of any address width, with their soundness: a region
covered by one of a list, a writable stack frame below `sp`, delegated loans covered by a parent
permission. -/

namespace NoCompiler.Machine

variable {w : Nat}

/-- Check that one available region covers the requested region. -/
def covers (available : List (Region w)) (need : Region w) : Bool :=
  available.any fun r => decide ((need.base - r.base).toNat + need.size ≤ r.size)

theorem covers_sound {available : List (Region w)} {need : Region w}
    (h : covers available need = true) : ∃ r ∈ available, need.within r := by
  simpa only [covers, Region.within, List.any_eq_true, decide_eq_true_eq] using h

/-- Check that a frame below the entry stack pointer is writable. -/
def checkStack (parent : Perm w) (sp : BitVec w) (bytes : Nat) : Bool :=
  bytes == 0 || covers parent.wr ⟨sp - BitVec.ofNat w bytes, bytes⟩

theorem checkStack_sound {parent : Perm w} {sp : BitVec w} {bytes : Nat}
    (h : checkStack parent sp bytes = true) :
    parent.canWrite (sp - BitVec.ofNat w bytes) bytes := by
  rcases Bool.or_eq_true_iff.mp h with hempty | hcovered
  · rw [eq_of_beq hempty]
    exact Perm.canWrite_zero _ _
  · obtain ⟨r, hr, hwithin⟩ := covers_sound hcovered
    exact Perm.canWrite_of_covers hr hwithin

/-- Check that delegated regions are covered by the parent permission. -/
def checkLoans (loans parent : Perm w) : Bool :=
  loans.rd.all (covers (parent.rd ++ parent.wr)) && loans.wr.all (covers parent.wr)

theorem checkLoans_sound {loans parent : Perm w} (h : checkLoans loans parent = true) :
    loans.le parent := by
  obtain ⟨hr, hw⟩ := Bool.and_eq_true_iff.mp h
  exact Perm.le_of (fun r hm => covers_sound (List.all_eq_true.mp hr r hm))
    (fun r hm => covers_sound (List.all_eq_true.mp hw r hm))

end NoCompiler.Machine
