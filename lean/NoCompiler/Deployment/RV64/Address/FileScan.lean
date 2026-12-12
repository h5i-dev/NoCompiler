import NoCompiler.Deployment.RV64.Address.Basic
open NoCompiler.ISA.RV64

namespace NoCompiler.Deployment.RV64
open NoCompiler.Rel
open NoCompiler.Deployment.RV64.Elf (PTree getP)

/-- Check a 32-bit file window against a candidate table. The highFilter test skips words whose high
16 bits do not occur in the target set. The soundness theorem requires that test to cover targets. -/
def fileTargetAt (highFilter target : Nat → Bool) (entries : List (Nat × Nat))
    (off c nxt r : Nat) : Bool :=
  let x := off + r
  let high := (leafPair off c nxt (x + 2)).toNat + 256 * (leafPair off c nxt (x + 3)).toNat
  !highFilter high || !target (le32Pair off c nxt x) || entries.contains (x, le32Pair off c nxt x)

/-- Check each of the eight possible starting bytes of a leaf, including windows that cross
into the next leaf. -/
def fileTargetLeaf (highFilter target : Nat → Bool) (entries : List (Nat × Nat))
    (off c nxt : Nat) : Bool :=
  (List.range 8).all (fileTargetAt highFilter target entries off c nxt)

theorem fileTargets_of_walk {d : Nat} {t : PTree d} {highFilter target : Nat → Bool}
    {entries : List (Nat × Nat)} {lo hi x value : Nat}
    (hprefix : ∀ n, target n = true → highFilter (n / 65536) = true)
    (hwalk : walkT (fileTargetLeaf highFilter target entries) lo hi d t 0 0 = true)
    (hx : lo ≤ x) (hy : x < hi) (hbound : x + 3 < 8 * 2 ^ d)
    (hvalue : le32At d t x = some value) (htarget : target value = true) :
    (x, value) ∈ entries := by
  have ws := walkT_sound d t 0 0 hwalk (x / 8) (by omega) (by omega) (by omega)
  simp only [Nat.zero_add] at ws
  let q := x / 8
  let c := leafAt d t q
  let nxt := if q + 1 < 2 ^ d then leafAt d t (q + 1) else 0
  have hc : fileTargetAt highFilter target entries (8 * q) c nxt (x % 8) = true :=
    List.all_eq_true.mp ws _ (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  have hxq : 8 * q + x % 8 = x := by dsimp [q]; omega
  have bytes (k : Nat) (hk : k < 4) :
      getP d t (x + k) = some (leafPair (8 * q) c nxt (x + k)) :=
    getP_pair (by omega) (by dsimp [q]; omega) (by dsimp [q]; omega)
  unfold le32At at hvalue
  have h0 := bytes 0 (by decide)
  simp only [Nat.add_zero] at h0
  rw [h0, bytes 1 (by decide), bytes 2 (by decide), bytes 3 (by decide)] at hvalue
  have hv : le32Pair (8 * q) c nxt x = value := Option.some.inj hvalue
  have hhigh : value / 65536 =
      (leafPair (8 * q) c nxt (x + 2)).toNat +
        256 * (leafPair (8 * q) c nxt (x + 3)).toNat := by
    rw [← hv, le32Pair]
    have h0 := (leafPair (8 * q) c nxt x).toNat_lt
    have h1 := (leafPair (8 * q) c nxt (x + 1)).toNat_lt
    omega
  have hp := hprefix value htarget
  rw [hhigh] at hp
  simpa [fileTargetAt, hxq, hp, hv, htarget, List.contains_iff_mem] using hc

end NoCompiler.Deployment.RV64
