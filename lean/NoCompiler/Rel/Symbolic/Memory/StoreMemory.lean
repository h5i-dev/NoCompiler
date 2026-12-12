import NoCompiler.Rel.Reorder.Unit

/-!
Stores as a function of memories (`stM`: a cut's slots over any base), for the reorder block's
exit: storing a memory's own slots again changes nothing (`stM_idem`), a byte some slot covers
does not depend on the base (`stM_cov`), the zone's words rebuild a memory (`zW_stM`), and zones
placed against a general term for `sp` (`inZoneT`, `outZoneT`).
-/

namespace NoCompiler.Rel.Reorder
open NoCompiler NoCompiler.Rel NoCompiler.Machine

/-- The slots stored over the memory `m`. -/
def stM (ρ : Env) (ss : List (Tm × Nat × Tm)) (m : Mem) : Mem :=
  ss.foldr (fun s m => writeLE m (s.1.W ρ) (s.2.2.W ρ).toNat s.2.1) m

theorem cutMem_M (ρ : Env) (mv : Nat) :
    ∀ ss : List (Tm × Nat × Tm), (cutMem ss mv).M ρ = stM ρ ss (ρ.m mv)
  | [] => rfl
  | s :: ss => by
    show writeLE ((cutMem ss mv).M ρ) _ _ _ = _
    rw [cutMem_M ρ mv ss]; rfl

theorem writeLE_pt {m m' : Mem} {x : Word} (h : m x = m' x) :
    ∀ (w : Nat) (a : Word) (v : Nat), writeLE m a v w x = writeLE m' a v w x
  | 0, _, _ => h
  | w + 1, a, v => by
    simp only [writeLE]
    split
    · rfl
    · exact writeLE_pt h w _ _

theorem writeLE_cov (m m' : Mem) (x : Word) :
    ∀ (w : Nat) (a : Word) (v : Nat), (x - a).toNat < w → writeLE m a v w x = writeLE m' a v w x
  | 0, _, _, h => by simp at h
  | w + 1, a, v, h => by
    simp only [writeLE]
    split
    · rfl
    · rename_i e
      exact writeLE_cov m m' x w _ _ (by bv_omega)

/-- Some slot covers the byte. -/
def Covers (ρ : Env) (ss : List (Tm × Nat × Tm)) (x : Word) : Prop :=
  ∃ s ∈ ss, (x - s.1.W ρ).toNat < s.2.1

theorem stM_pt {ρ : Env} {m m' : Mem} {x : Word} (h : m x = m' x) :
    ∀ ss, stM ρ ss m x = stM ρ ss m' x
  | [] => h
  | s :: ss => writeLE_pt (stM_pt h ss) _ _ _

theorem stM_out {ρ : Env} {m : Mem} {x : Word} :
    ∀ ss, ¬ Covers ρ ss x → stM ρ ss m x = m x
  | [], _ => rfl
  | s :: ss, h => by
    show writeLE (stM ρ ss m) _ _ _ x = _
    rw [writeLE_other _ _ _ _ _ (Nat.le_of_not_lt fun hl => h ⟨s, List.mem_cons_self .., hl⟩)]
    exact stM_out ss fun ⟨s', hs, hl⟩ => h ⟨s', List.mem_cons_of_mem _ hs, hl⟩

theorem stM_cov {ρ : Env} (m m' : Mem) {x : Word} :
    ∀ ss, Covers ρ ss x → stM ρ ss m x = stM ρ ss m' x
  | [], ⟨_, hs, _⟩ => by cases hs
  | s :: ss, h => by
    show writeLE (stM ρ ss m) _ _ _ x = writeLE (stM ρ ss m') _ _ _ x
    by_cases hs : (x - s.1.W ρ).toNat < s.2.1
    · exact writeLE_cov _ _ _ _ _ _ hs
    · obtain ⟨s', hm, hl⟩ := h
      rcases List.mem_cons.1 hm with rfl | hm
      · exact absurd hl hs
      · exact writeLE_pt (stM_cov m m' ss ⟨s', hm, hl⟩) _ _ _

/-- Storing the slots again changes nothing. -/
theorem stM_append (ρ : Env) (a b : List (Tm × Nat × Tm)) (m : Mem) :
    stM ρ (a ++ b) m = stM ρ a (stM ρ b m) := by
  unfold stM; rw [List.foldr_append]

/-- Stores each of which writes what the memory holds change nothing. -/
theorem stM_same {ρ : Env} {m : Mem} :
    ∀ ss : List (Tm × Nat × Tm), (∀ s ∈ ss, writeLE m (s.1.W ρ) (s.2.2.W ρ).toNat s.2.1 = m) →
      stM ρ ss m = m
  | [], _ => rfl
  | s :: ss, h => by
    show writeLE (stM ρ ss m) _ _ _ = _
    rw [stM_same ss fun s' hs => h s' (List.mem_cons_of_mem _ hs)]
    exact h s (List.mem_cons_self ..)

/-- Slots with the same addresses, widths and values under two valuations store the same. -/
theorem stM_map {ρ ρ' : Env} {f : Tm × Nat × Tm → Tm × Nat × Tm} {m : Mem} :
    ∀ ss : List (Tm × Nat × Tm), (∀ s ∈ ss, (f s).1.W ρ' = s.1.W ρ ∧ (f s).2.1 = s.2.1 ∧
      (f s).2.2.W ρ' = s.2.2.W ρ) → stM ρ' (ss.map f) m = stM ρ ss m
  | [], _ => rfl
  | s :: ss, h => by
    show writeLE (stM ρ' (ss.map f) m) _ _ _ = writeLE (stM ρ ss m) _ _ _
    obtain ⟨h1, h2, h3⟩ := h s (List.mem_cons_self ..)
    rw [stM_map ss fun s' hs => h s' (List.mem_cons_of_mem _ hs), h1, h2, h3]

theorem stM_idem (ρ : Env) (ss : List (Tm × Nat × Tm)) (m : Mem) :
    stM ρ ss (stM ρ ss m) = stM ρ ss m := by
  funext x
  by_cases h : Covers ρ ss x
  · exact stM_cov _ _ ss h
  · rw [stM_out ss h]

/-- The zone's `n` words from `lo`, in the variables from `zv`. -/
def zW (lo : Tm) (zv : Nat) : Nat → List (Tm × Nat × Tm)
  | 0 => []
  | n + 1 => (.rop .add lo (.lit (BitVec.ofNat 64 (8 * n))), 8, .var (zv + n)) :: zW lo zv n

/-- The zone's words holding `tm`'s rebuild `tm` in the zone. -/
theorem zW_stM {lo : Tm} {zv n0 : Nat} {ρ : Env} {tm : Mem}
    (hw : ∀ i, i < n0 →
      ρ.w (zv + i) = BitVec.ofNat 64 (readLE tm (lo.W ρ + BitVec.ofNat 64 (8 * i)) 8)) :
    ∀ n, n ≤ n0 → 8 * n < 2 ^ 64 → ∀ (m : Mem) (x : Word), stM ρ (zW lo zv n) m x =
      if (x - lo.W ρ).toNat < 8 * n then tm x else m x
  | 0, _, _, m, x => by simp [zW, stM]
  | n + 1, hn0, hn, m, x => by
    have ih := zW_stM hw n (by omega) (by omega) m x
    have ha : (Tm.rop .add lo (.lit (BitVec.ofNat 64 (8 * n)))).W ρ =
        lo.W ρ + BitVec.ofNat 64 (8 * n) := rfl
    have hv : ((Tm.var (zv + n)).W ρ).toNat = readLE tm (lo.W ρ + BitVec.ofNat 64 (8 * n)) 8 := by
      rw [Tm.W_var, hw n (by omega), BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt (readLE_lt _ _ 8)
    show writeLE (stM ρ (zW lo zv n) m) _ _ 8 x = _
    rw [ha, hv]
    generalize lo.W ρ = l at *
    by_cases hx : (x - (l + BitVec.ofNat 64 (8 * n))).toNat < 8
    · rw [writeLE_readLE _ _ 8 _ _ (by omega) hx]
      have : (x - l).toNat < 8 * (n + 1) := by bv_omega
      rw [if_pos this]
    · rw [writeLE_other _ _ _ _ _ (by omega), ih]
      have e : (x - l).toNat < 8 * (n + 1) ↔ (x - l).toNat < 8 * n := by bv_omega
      simp only [e]

/-- `[a, a + w)` within the zone of `spT` (`z` below, `zh` from it up). -/
def inZoneT (spT : Tm) (z zh : Nat) (a : Tm) (w : Nat) : Bool :=
  match ((lin a).sub (lin spT)).const? with
  | some k => decide ((k + BitVec.ofNat 64 z).toNat + w ≤ z + zh ∧ z + zh < 2 ^ 64)
  | none => false

/-- `[a, a + w)` clear of the zone of `spT`. -/
def outZoneT (spT : Tm) (z zh : Nat) (a : Tm) (w : Nat) : Bool :=
  match ((lin a).sub (lin spT)).const? with
  | some k => decide (z + zh ≤ (k + BitVec.ofNat 64 z).toNat ∧
      (k + BitVec.ofNat 64 z).toNat + w ≤ 2 ^ 64 ∧ z < 2 ^ 64)
  | none => false

theorem const_diff {a spT : Tm} {k : Word} (h : ((lin a).sub (lin spT)).const? = some k) (ρ : Env) :
    a.W ρ - spT.W ρ = k := by
  have := LinW.const?_eval (ρ := ρ) h
  simpa only [LinW.eval_sub, lin_eval] using this

theorem inZoneT_sound {spT : Tm} {z zh : Nat} {a : Tm} {w : Nat} (h : inZoneT spT z zh a w = true)
    (ρ : Env) {x : Word} (hx : (x - a.W ρ).toNat < w) : (zoneR (spT.W ρ) z zh).mem x := by
  unfold inZoneT at h
  split at h
  · rename_i k hk
    simp only [decide_eq_true_eq] at h
    have e := const_diff hk ρ
    unfold zoneR Machine.Region.mem
    simp only
    have hz : z < 2 ^ 64 := by omega
    have hz' : (BitVec.ofNat 64 z).toNat = z := by simp; omega
    generalize a.W ρ = A at *
    generalize spT.W ρ = S at *
    subst e
    bv_omega
  · cases h

theorem outZoneT_sound {spT : Tm} {z zh : Nat} {a : Tm} {w : Nat} (h : outZoneT spT z zh a w = true)
    (ρ : Env) {x : Word} (hx : (x - a.W ρ).toNat < w) : ¬ (zoneR (spT.W ρ) z zh).mem x := by
  unfold outZoneT at h
  split at h
  · rename_i k hk
    simp only [decide_eq_true_eq] at h
    have e := const_diff hk ρ
    unfold zoneR Machine.Region.mem
    simp only
    have hz' : (BitVec.ofNat 64 z).toNat = z := by simp; omega
    generalize a.W ρ = A at *
    generalize spT.W ρ = S at *
    subst e
    bv_omega
  · cases h

end NoCompiler.Rel.Reorder
