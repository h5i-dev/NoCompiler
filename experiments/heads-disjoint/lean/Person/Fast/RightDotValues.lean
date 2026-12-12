import Person.Fast.RightCellReplay
open NoCompiler.ISA.RV64

/-! The real repeated dot return has the scalar left accumulators for
its two lanes, using the existing checked packed-buffer invariant. -/
namespace Person.Fast.RightDotValues
open NoCompiler NoCompiler.Rel NoCompiler.Rel.Reorder
open Person.Conv.FastPath.Compare

def filterLane (ρ : Env) (s : State) (lane : Fin 2) : Nat → Int :=
  fW s.mem (ρ.w 16) (ρ.w 31).toNat (2 * (ρ.w 39).toNat + lane.val)

def inputBytes (s : State) (i : Nat) : Int :=
  (s.mem (s.reg 21 + BitVec.ofNat 64 i)).toInt + 128

theorem scalar_lanes {s f : State} {ρ : Env} {n : Nat}
    (dot : PackDot.DotAtReturn s f n)
    (sp : s.reg 2 = ρ.w 2)
    (chunks : (ρ.w 42).toNat = n) (depth : (ρ.w 31).toNat = 8 * n)
    (small : (ρ.w 31).toNat ≤ 256)
    (packed : PairCellRightSegment.bufferInv.Holds 1 {ρ with m := fun _ => s.mem}) :
    ((f.reg 10 <<< 40).sshiftRight 40).setWidth 32 =
      accL (8 * n) (filterLane ρ s 0) (inputBytes s) ∧
    ((f.reg 10 - (f.reg 10 <<< 40).sshiftRight 40) >>> 24).setWidth 32 =
      accL (8 * n) (filterLane ρ s 1) (inputBytes s) := by
  have words := PairCellRightSegment.packed_values packed
    (show (ρ.w 31).toNat = 8 * (ρ.w 42).toNat by rw [chunks]; exact depth)
  rw [dot.2.2.2.2.2.2.1, sp]
  rw [Person.Conv.FastPath.Folds.pd_accR _ _ _ n (filterLane ρ s 0) (filterLane ρ s 1)]
  · have size : 8 * n ≤ 256 := depth ▸ small
    apply cmp_lanes n size
    · intro i _
      exact sb_range _ _
    · intro i _
      have lo : -128 ≤ (s.mem (s.reg 21 + BitVec.ofNat 64 i)).toInt := (sb_range _ _).1
      have hi : (s.mem (s.reg 21 + BitVec.ofNat 64 i)).toInt ≤ 127 := (sb_range _ _).2
      change 0 ≤ (s.mem (s.reg 21 + BitVec.ofNat 64 i)).toInt + 128 ∧
        (s.mem (s.reg 21 + BitVec.ofNat 64 i)).toInt + 128 ≤ 255
      omega
  · intro i hi
    have word := words i (show i < 8 * (ρ.w 42).toNat by omega)
    rw [BitVec.ofNat_add, ← BitVec.add_assoc] at word
    change loadVal .ld s.mem (ρ.w 2 + BitVec.ofNat 64 136 + BitVec.ofNat 64 (8 * i)) = _
    simpa only [filterLane, Fin.val_zero, Fin.val_one, Nat.add_zero] using word

end Person.Fast.RightDotValues
