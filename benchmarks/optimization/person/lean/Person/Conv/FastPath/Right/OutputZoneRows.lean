import Person.Conv.FastPath.Right.VisitTable
import Person.Conv.Arithmetic.Below
import Person.Conv.Arithmetic.OutputGaps

/-! Replacement rows for the two right-cell frame queries. The input
facts express nonwrapping, disjoint output and stack intervals. -/
namespace Person.Conv.FastPath.Right.OutputZoneRows
open Person.ConvNest
open NoCompiler NoCompiler.Rel NoCompiler.Rel.Reorder

private def spT : Tm := .var 2
private def outEnd : Tm := .rop .add oT lT
private def stackEnd : Tm := .rop .add spT (.lit 2384)

def layoutFacts : List Tm :=
  [NLemma.leT oT outEnd, NLemma.leT spT stackEnd,
    orT (NLemma.leT outEnd spT) (NLemma.leT stackEnd oT)]

def coordinateFacts : List Tm :=
  [.br .bltu (.var 40) (.var 41),
   .br .bltu (.rop .add (.rop .mul (.lit 2) (.var 39)) (.lit 1)) (.var 30),
   .br .bltu (.var 39) (.lit 128),
   eqT (.var 41) (.rop .mul (.var 3) (.var 4)),
   NLemma.leT (.var 3) (.lit 128), NLemma.leT (.var 4) (.lit 128),
   NLemma.leT (.var 30) (.lit 256)]

private def seed : Path := factsPath (coordinateFacts ++ layoutFacts)

private def query (c : Tm) : Tm :=
  norm (NLemma.leT (.lit 2384) (.rop .sub c spT))

/-- The two keys are the existing TabR nonmembership queries. -/
def rows : List (Path × Tm × Bool) :=
  [(seed, query c0R, true), (seed, query c1R, true)]

theorem coordinate {ρ : Env} (h : (factsPath coordinateFacts).Holds ρ) :
    (ρ.w 40 * ρ.w 30).toNat = (ρ.w 40).toNat * (ρ.w 30).toNat ∧
    (ρ.w 40).toNat * (ρ.w 30).toNat + 2 * (ρ.w 39).toNat + 1 <
      (ρ.w 3 * ρ.w 4 * ρ.w 30).toNat := by
  have get (f : Tm) (member : f ∈ coordinateFacts) :=
    fact_of h member
  have pixel := get _ (by decide : .br .bltu (.var 40) (.var 41) ∈ coordinateFacts)
  have lane := get _ (by decide : .br .bltu (.rop .add (.rop .mul (.lit 2) (.var 39)) (.lit 1)) (.var 30) ∈ coordinateFacts)
  have pair := get _ (by decide : .br .bltu (.var 39) (.lit 128) ∈ coordinateFacts)
  have dims := get _ (by decide : eqT (.var 41) (.rop .mul (.var 3) (.var 4)) ∈ coordinateFacts)
  have H := get _ (by decide : NLemma.leT (.var 3) (.lit 128) ∈ coordinateFacts)
  have W := get _ (by decide : NLemma.leT (.var 4) (.lit 128) ∈ coordinateFacts)
  have D := get _ (by decide : NLemma.leT (.var 30) (.lit 256) ∈ coordinateFacts)
  simp only [Tm.B_br, Tm.W_var, Tm.W_rop, Tm.W_lit, evalR, evalBr, BitVec.ult] at pixel lane pair
  have pixelLt := of_decide_eq_true pixel
  have laneLt := of_decide_eq_true lane
  have pairLt := of_decide_eq_true pair
  simp only [NLemma.leT_B, Tm.W_var, Tm.W_lit] at H W D
  have hH : (ρ.w 3).toNat ≤ 128 := of_decide_eq_true H
  have hW : (ρ.w 4).toNat ≤ 128 := of_decide_eq_true W
  have hD : (ρ.w 30).toNat ≤ 256 := of_decide_eq_true D
  rw [eqT_B, Tm.W_var, Tm.W_rop, Tm.W_var, Tm.W_var, evalR, beq_iff_eq] at dims
  have hw := Nat.mul_le_mul hH hW
  have pixels : (ρ.w 41).toNat = (ρ.w 3).toNat * (ρ.w 4).toNat := by
    rw [dims, BitVec.toNat_mul, Nat.mod_eq_of_lt (by omega)]
  have lane' : 2 * (ρ.w 39).toNat + 1 < (ρ.w 30).toNat := by
    rw [BitVec.toNat_add, BitVec.toNat_mul] at laneLt
    change (ρ.w 39).toNat < 128 at pairLt
    change (((2 * (ρ.w 39).toNat) % 2 ^ 64 + 1) % 2 ^ 64) < _ at laneLt
    rw [Nat.mod_eq_of_lt (by omega : 2 * (ρ.w 39).toNat < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : 2 * (ρ.w 39).toNat + 1 < 2 ^ 64)] at laneLt
    exact laneLt
  have total := Nat.mul_le_mul hw hD
  have offset := Nat.mul_le_mul_right (ρ.w 30).toNat (Nat.le_of_lt pixelLt)
  rw [pixels] at offset
  have p := NestArith.rowR pixelLt lane'
  rw [pixels] at p
  constructor
  · rw [BitVec.toNat_mul, Nat.mod_eq_of_lt (by omega)]
  · rw [BitVec.toNat_mul, BitVec.toNat_mul,
      Nat.mod_eq_of_lt (by omega : (ρ.w 3).toNat * (ρ.w 4).toNat < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega)]
    exact p

private theorem outside_of_offset {ρ : Env} (h : seed.Holds ρ) {x : Word}
    (offset : (x - ρ.w 29).toNat < (ρ.w 3 * ρ.w 4 * ρ.w 30).toNat) :
    2384 ≤ (x - ρ.w 2).toNat := by
  have get (f : Tm) (member : f ∈ layoutFacts) :=
    fact_of h (List.mem_append_right coordinateFacts member)
  have outOrdered := get _ (by decide : NLemma.leT oT outEnd ∈ layoutFacts)
  have spOrdered := get _ (by decide : NLemma.leT spT stackEnd ∈ layoutFacts)
  have apart := get _ (by decide : orT (NLemma.leT outEnd spT) (NLemma.leT stackEnd oT) ∈ layoutFacts)
  simp only [orT_B, Bool.or_eq_true, NLemma.leT_B, decide_eq_true_eq, oT_eq, lT_eq, spT,
    outEnd, stackEnd, Tm.W_rop, Tm.W_var, Tm.W_lit, evalR] at outOrdered spOrdered apart
  let size := (ρ.w 3 * ρ.w 4 * ρ.w 30).toNat
  have noOutWrap := NestArith.nowrap (BitVec.le_def.mpr (of_decide_eq_true outOrdered))
  have noSPWrap := NestArith.nowrap (BitVec.le_def.mpr (of_decide_eq_true spOrdered))
  change (ρ.w 2).toNat + 2384 < 2 ^ 64 at noSPWrap
  have xNat : x.toNat = ((ρ.w 29).toNat + (x - ρ.w 29).toNat) % 2 ^ 64 := by
    rw [BitVec.toNat_sub]
    have := x.isLt
    have := (ρ.w 29).isLt
    omega
  rw [Nat.mod_eq_of_lt (by omega)] at xNat
  rcases apart with whenBefore | whenAfter
  · have before := of_decide_eq_true whenBefore
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt noOutWrap] at before
    rw [BitVec.toNat_sub, Nat.mod_eq_of_lt (by omega)]
    omega
  · have after := of_decide_eq_true whenAfter
    rw [BitVec.toNat_add] at after
    change ((ρ.w 2).toNat + 2384) % 2 ^ 64 ≤ (ρ.w 29).toNat at after
    rw [Nat.mod_eq_of_lt noSPWrap] at after
    rw [BitVec.toNat_sub, show 2 ^ 64 - (ρ.w 2).toNat + x.toNat =
      2 ^ 64 + (x.toNat - (ρ.w 2).toNat) by omega, Nat.add_mod, Nat.mod_self, Nat.zero_add,
      Nat.mod_mod, Nat.mod_eq_of_lt (by have := x.isLt; omega)]
    omega

theorem rows_ok : TabOk rows := by
  intro e member ρ h
  simp only [rows, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl
  all_goals
    have ⟨pixel, offset⟩ := coordinate (ρ := ρ) (fun q hq =>
      h q (by simpa only [seed, factsPath, List.map_append] using List.mem_append_left (factsPath layoutFacts) hq))
    simp only [query, norm_B, NLemma.leT_B, Tm.W_lit, Tm.W_rop, Tm.W_var, spT, evalR,
      decide_eq_true_eq]
    apply decide_eq_true
    apply outside_of_offset h
    simp only [c0R, c1R, Tm.W_rop, Tm.W_var, Tm.W_lit, evalR]
    generalize ρ.w 40 * ρ.w 30 = q at pixel ⊢
    generalize (ρ.w 40).toNat * (ρ.w 30).toNat = a at pixel offset
    generalize (ρ.w 3 * ρ.w 4 * ρ.w 30).toNat = n at offset ⊢
    bv_omega

private theorem cells_outside_of_seed {ρ : Env} (h : seed.Holds ρ) :
    2384 ≤ (c0R.W ρ - ρ.w 2).toNat ∧ 2384 ≤ (c1R.W ρ - ρ.w 2).toNat := by
  have first := rows_ok (seed, query c0R, true) (by decide +kernel) ρ h
  have second := rows_ok (seed, query c1R, true) (by decide +kernel) ρ h
  simp only [query, norm_B, NLemma.leT_B, Tm.W_lit, Tm.W_rop, Tm.W_var, spT, evalR] at first second
  exact ⟨of_decide_eq_true first, of_decide_eq_true second⟩

/-- Either arrangement of the output and stack makes both lane bytes
miss the entire block frame. -/
theorem cells_outside {ρ : Env}
    (coords : (factsPath coordinateFacts).Holds ρ) (layout : (factsPath layoutFacts).Holds ρ) :
    2384 ≤ (c0R.W ρ - ρ.w 2).toNat ∧ 2384 ≤ (c1R.W ρ - ρ.w 2).toNat := by
  apply cells_outside_of_seed
  intro q hq
  have either : q ∈ factsPath coordinateFacts ++ factsPath layoutFacts := by
    simpa only [seed, factsPath, List.map_append] using hq
  exact (List.mem_append.mp either).elim (coords q) (layout q)

/-- These are the same normalized queries as the two frame rows of
the current checker table. Only their input path is different. -/
theorem query_keys :
    rows.map (fun row => row.2.1) = ((tabR.drop 2).take 2).map (fun row => row.2.1) :=
  by decide +kernel

theorem dec_sound : DecSound (decTabSub rows Path.lookup) :=
  decTabSub_sound rows_ok lookup_sound

theorem checker_accepts :
    decTabSub rows Path.lookup seed (query c0R) = some true ∧
    decTabSub rows Path.lookup seed (query c1R) = some true := by decide +kernel

/-- Supply the new rows while consuming a certificate that still carries
the old order. The explicit no-wrap fact belongs to the strengthened
right cut, rather than to the older visit table. -/
private def legacySeed : Path := P0R ++ factsPath [NLemma.leT oT outEnd]

private theorem seed_from_legacy {ρ : Env} (h : legacySeed.Holds ρ) : seed.Holds ρ := by
  have old : P0R.Holds ρ := fun q hq => h q (List.mem_append_left _ hq)
  have coords : (factsPath coordinateFacts).Holds ρ := by
    have sub : (factsPath coordinateFacts).all (fun q => P0R.contains q) = true := by
      decide +kernel
    exact fun q hq => old q (List.contains_iff_mem.mp (List.all_eq_true.mp sub q hq))
  have out : (factsPath [NLemma.leT oT outEnd]).Holds ρ :=
    fun q hq => h q (List.mem_append_right _ hq)
  have outSafe := fact_of out (List.mem_singleton_self _)
  have facts := headR old
  have spBound := facts.2.2.2.2.2.2.2.2.2
  have outputBelow := facts.2.2.2.2.2.2.2.2.1
  have size := (offR old).2.2.1
  have layout : (factsPath layoutFacts).Holds ρ := by
    apply factsPath_holds
    intro f hf
    simp only [layoutFacts, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact outSafe
    · rw [NLemma.leT_B]
      apply decide_eq_true
      simp only [spT, stackEnd, Tm.W_var, Tm.W_rop, Tm.W_lit, evalR, BitVec.toNat_add]
      change (ρ.w 2).toNat ≤ ((ρ.w 2).toNat + 2384) % 2 ^ 64
      rw [Nat.mod_eq_of_lt (by omega)]
      omega
    · rw [orT_B, Bool.or_eq_true]
      left
      rw [NLemma.leT_B]
      apply decide_eq_true
      simpa only [oT_eq, lT_eq, outEnd, spT, Tm.W_rop, Tm.W_var, evalR, BitVec.toNat_add,
        size] using outputBelow
  intro q hq
  have either : q ∈ factsPath coordinateFacts ++ factsPath layoutFacts := by
    simpa only [seed, factsPath, List.map_append] using hq
  exact (List.mem_append.mp either).elim (coords q) (layout q)

theorem cells_outside_of_legacy {ρ : Env} (old : P0R.Holds ρ)
    (noWrap : (NLemma.leT oT outEnd).B ρ = true) :
    2384 ≤ (c0R.W ρ - ρ.w 2).toNat ∧ 2384 ≤ (c1R.W ρ - ρ.w 2).toNat := by
  have addition : (factsPath [NLemma.leT oT outEnd]).Holds ρ := by
    apply factsPath_holds
    intro f hf
    cases List.mem_singleton.mp hf
    exact noWrap
  have h := seed_from_legacy (ρ := ρ) (fun q hq =>
    (List.mem_append.mp hq).elim (old q) (addition q))
  exact cells_outside_of_seed h

private def legacyBridge : List (Path × Tm × Bool) :=
  seed.map fun q => (legacySeed, q.1, q.2)

private theorem legacyBridge_ok : TabOk legacyBridge := by
  intro e member ρ path
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp member
  exact seed_from_legacy path q hq

private def visitTable := tabR.take 2 ++ rows ++ tabR.drop 4

private theorem visitTable_ok : TabOk visitTable := by
  intro row member
  rcases List.mem_append.mp member with h | h
  · rcases List.mem_append.mp h with old | new
    · exact tabR_ok row (List.mem_of_mem_take old)
    · exact rows_ok row new
  · exact tabR_ok row (List.mem_of_mem_drop h)

def gapFacts : List Tm :=
  [NLemma.leT (.lit 2384) (.rop .sub (.var 29) (.var 2)),
   NLemma.leT lT (.rop .sub (.var 2) (.var 29))]

theorem cells_outside_of_gaps {ρ : Env}
    (coords : (factsPath coordinateFacts).Holds ρ) (gap : (factsPath gapFacts).Holds ρ) :
    2384 ≤ (c0R.W ρ - ρ.w 2).toNat ∧ 2384 ≤ (c1R.W ρ - ρ.w 2).toNat := by
  have room := fact_of gap (List.mem_cons_self ..)
  have length := fact_of gap (List.mem_cons_of_mem _ (List.mem_singleton_self _))
  simp only [NLemma.leT_B, Tm.W_var, Tm.W_rop, Tm.W_lit, evalR] at room length
  change decide (2384 ≤ (ρ.w 29 - ρ.w 2).toNat) = true at room
  have ⟨pixel, offset⟩ := coordinate coords
  constructor <;> apply Person.Conv.Arithmetic.OutputGaps.outside_of_gap
    (of_decide_eq_true room) (of_decide_eq_true length)
  all_goals
    simp only [c0R, c1R, lT_eq, Tm.W_rop, Tm.W_var, Tm.W_lit, evalR]
    generalize ρ.w 40 * ρ.w 30 = q at pixel ⊢
    generalize (ρ.w 40).toNat * (ρ.w 30).toNat = a at pixel offset
    generalize (ρ.w 3 * ρ.w 4 * ρ.w 30).toNat = n at offset ⊢
    bv_omega

def gapRows : List (Path × Tm × Bool) :=
  let seed := factsPath (coordinateFacts ++ gapFacts)
  [(seed, norm (NLemma.leT (.lit 2384) (.rop .sub c0R (.var 2))), true),
   (seed, norm (NLemma.leT (.lit 2384) (.rop .sub c1R (.var 2))), true)]

theorem gapRows_ok : TabOk gapRows := by
  intro e member ρ h
  simp only [gapRows, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl
  all_goals
    have left : (factsPath coordinateFacts).Holds ρ := fun q hq =>
      h q (by simpa only [factsPath, List.map_append] using List.mem_append_left (factsPath gapFacts) hq)
    have right : (factsPath gapFacts).Holds ρ := fun q hq =>
      h q (by simpa only [factsPath, List.map_append] using List.mem_append_right (factsPath coordinateFacts) hq)
    obtain ⟨lane0, lane1⟩ := cells_outside_of_gaps left right
    simp only [norm_B, NLemma.leT_B, Tm.W_var, Tm.W_rop, Tm.W_lit, evalR]
    apply decide_eq_true
  · exact lane0
  · exact lane1

theorem gap_query_keys :
    gapRows.map (fun row => row.2.1) = rows.map (fun row => row.2.1) := by decide +kernel

/-- Use the checked gap queries when the cut supplies them. The old
certificate still has visits containing only the ordered-path facts. -/
def visitDec := decAug legacyBridge (decTabSub (gapRows ++ visitTable) Person.Conv.FastPath.Reorder.LevelDecision.decV)

theorem visitDec_sound : DecSound visitDec := by
  apply decAug_sound legacyBridge_ok
  apply decTabSub_sound _ Person.Conv.FastPath.Reorder.LevelDecision.decV_sound
  intro row member
  rcases List.mem_append.mp member with gap | legacy
  · exact gapRows_ok row gap
  · exact visitTable_ok row legacy

#print axioms gapRows_ok
#print axioms rows_ok
#print axioms dec_sound
#print axioms checker_accepts
#print axioms visitDec_sound
end Person.Conv.FastPath.Right.OutputZoneRows
