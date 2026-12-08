/-!
Coverage of the out region by pigeonhole: `n` distinct offsets below `n` are all of them. The
reorder rule's units write pairwise different cell addresses inside `[out, out + len)`, `len` of
them in all, so every byte of the region is some unit's cell (no decoding of the loop's ranks).
-/
namespace NoCompiler.Rel.Reorder

theorem cover_nat (l : List Nat) (n : Nat) (hnd : l.Nodup) (hlt : ∀ a ∈ l, a < n)
    (hlen : l.length = n) : ∀ m, m < n → m ∈ l := by
  intro m hm
  refine Classical.byContradiction fun hn => ?_
  have hsub : l ⊆ (List.range n).erase m := by
    intro a ha
    have hne : a ≠ m := fun e => hn (by rw [← e]; exact ha)
    exact (List.mem_erase_of_ne hne).2 (List.mem_range.2 (hlt a ha))
  have := List.Nodup.length_le_of_subset hnd hsub
  rw [List.length_erase_of_mem (List.mem_range.2 hm), List.length_range] at this
  omega

/-- Over 64-bit addresses: `len` pairwise different addresses in `[out, out + len)` (offsets
    `(a − out).toNat < len`) cover it. -/
theorem cover_word (l : List (BitVec 64)) (out : BitVec 64) (len : Nat) (hnd : l.Nodup)
    (hin : ∀ a ∈ l, (a - out).toNat < len) (hlen : l.length = len) :
    ∀ x : BitVec 64, (x - out).toNat < len → x ∈ l := by
  intro x hx
  have hinj : ∀ a b : BitVec 64, (a - out).toNat = (b - out).toNat → a = b := by
    intro a b h
    have : a - out = b - out := BitVec.eq_of_toNat_eq h
    bv_omega
  have hnd' : (l.map fun a => (a - out).toNat).Nodup :=
    List.pairwise_map.2 (hnd.imp fun h e => h (hinj _ _ e))
  have := cover_nat _ len hnd' (by simpa using hin) (by simpa using hlen) _ hx
  obtain ⟨a, ha, e⟩ := List.mem_map.1 this
  rw [hinj a x e] at ha
  exact ha

end NoCompiler.Rel.Reorder
