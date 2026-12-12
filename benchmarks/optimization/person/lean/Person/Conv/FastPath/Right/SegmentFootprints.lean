import NoCompiler.Machine.Memory.Frame
import Person.Conv.FastPath.PairCell.DotFold
import Person.Conv.FastPath.PairCell.Finish
import NoCompiler.Rel.Summary.JumpValues
import NoCompiler.Rel.Reorder.Value
import Person.Conv.FastPath.Left.CellValue
import Person.Conv.FastPath.LoadDecision

/-! The candidate's scratch and output footprints at the explored segment ends (the cell's
    addresses and the pair's offsets, as `Person.Conv.FastPath.Right.Segment` uses them). -/

namespace Person.Fast.PairCellRightFrame
open NoCompiler NoCompiler.Rel NoCompiler.Rel.Reorder Person.ConvNest

private def pixel := Tm.var 40
private def pixels := Tm.var 41
private def pair := Tm.var 39
private def channels := Tm.var 30
private def pairs := Tm.rwop .srlw channels (.lit 1)
private def total := Tm.rop .mul pixels pairs
private def baseRank := Tm.rop .mul pair pixels
private def channelStep := Tm.br .blt (.rop .add (.rop .mul (.lit 2) pair) (.lit 2)) channels
private def pixelWrap := Tm.br .beq
  (.rop .add (.rop .add pixel (.rop .mul (.lit (-1)) pixels)) (.lit 1)) (.lit 0)
private def afterChannel := Tm.br .bltu (.rop .add pixels baseRank) total
private def afterPixel := Tm.br .bltu (.rop .add (.rop .add pixel baseRank) (.lit 1)) total

private theorem rankBound {ρ : Env} (hp : path.Holds ρ) {k p : Nat}
    (hk : k < (evalRW .srlw (ρ.w 30) 1#64).toNat) (hx : p < (ρ.w 41).toNat) :
    (ρ.w 41 * BitVec.ofNat 64 k + BitVec.ofNat 64 p).ult
      (ρ.w 41 * evalRW .srlw (ρ.w 30) 1#64) = true := by
  have hf : P0R.Holds ρ := by
    have sub : P0R.all (fun q => path.contains q) = true := by native_decide
    intro q hq
    exact hp q (List.contains_iff_mem.mp (List.all_eq_true.mp sub q hq))
  obtain ⟨_, _, _, he, dim, hH, hW, hOD, _, _⟩ := headR hf
  have P : (ρ.w 41).toNat ≤ 16384 := by
    rw [dim, BitVec.toNat_mul]
    have := Nat.mul_le_mul hH hW
    omega
  have halves := (Person.NestArith.srlw_half _ hOD he).2
  have N := Nat.mul_le_mul P (show (evalRW .srlw (ρ.w 30) 1#64).toNat ≤ 128 by omega)
  have kMul := Nat.mul_le_mul_left (ρ.w 41).toNat (Nat.le_of_lt hk)
  have rank' : k * (ρ.w 41).toNat + p <
      (ρ.w 41).toNat * (evalRW .srlw (ρ.w 30) 1#64).toNat := by
    have r := Person.NestArith.rowR (p := k) (P := (evalRW .srlw (ρ.w 30) 1#64).toNat) hk hx
    simpa only [Nat.mul_comm (evalRW .srlw (ρ.w 30) 1#64).toNat] using r
  simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (a := k) (by omega), Nat.mod_eq_of_lt (a := p) (by omega),
    Nat.mod_eq_of_lt (by omega : (ρ.w 41).toNat * k < 2 ^ 64)]
  rw [Nat.mul_comm (ρ.w 41).toNat k, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  exact rank'

def boundRows : TabN :=
  [(path ++ [(norm channelStep, true)], norm afterChannel, true),
   (path ++ [(norm pixelWrap, false)], norm afterPixel, true)]

theorem boundRows_sound : TabNOk boundRows := by
  intro row hr ρ hp
  have hbase (q : Path) (h : (path ++ q).Holds ρ) : path.Holds ρ :=
    fun l hl => h l (List.mem_append_left _ hl)
  have heads (q : Path) (h : (path ++ q).Holds ρ) : P0R.Holds ρ := by
    have sub : P0R.all (fun q => path.contains q) = true := by native_decide
    intro l hl
    exact hbase q h l (List.contains_iff_mem.mp (List.all_eq_true.mp sub l hl))
  simp only [boundRows, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · obtain ⟨pp, j, _, even, _, _, _, od, _, _⟩ := headR (heads _ hp)
    have h := hp (norm channelStep, true) (by simp)
    rw [norm_B] at h
    simp only [channelStep, pair, channels, Tm.B_br, Tm.W_rop, Tm.W_var, Tm.W_lit, evalR,
      evalBr, BitVec.slt_eq_decide, decide_eq_true_eq] at h
    have natBound : 2 * (ρ.w 39).toNat + 2 < (ρ.w 30).toNat := by
      have hsmall : (ρ.w 39).toNat < 128 := j
      have : (2#64 * ρ.w 39 + 2#64).toNat < (ρ.w 30).toNat := by
        have sign : ∀ a b : Word, a ≤ 256#64 → b ≤ 256#64 → a.toInt < b.toInt → a.toNat < b.toNat := by
          intro a b ha hb hh
          have eq (x : Word) (hx : x ≤ 256#64) : x.toInt = x.toNat := by
            rw [BitVec.toInt_eq_toNat_cond]
            have h' : x.toNat ≤ 256 := BitVec.le_def.mp hx
            split <;> omega
          rw [eq _ ha, eq _ hb] at hh
          omega
        apply sign _ _ _ (BitVec.le_def.mpr od) h
        apply BitVec.le_def.mpr
        rw [BitVec.toNat_add, BitVec.toNat_mul]
        simp [Nat.mod_eq_of_lt (show 2 * (ρ.w 39).toNat < 2^64 by omega),
          Nat.mod_eq_of_lt (show 2 * (ρ.w 39).toNat + 2 < 2^64 by omega)] <;> omega
      rw [BitVec.toNat_add, BitVec.toNat_mul] at this
      simpa [Nat.mod_eq_of_lt (show 2 * (ρ.w 39).toNat < 2^64 by omega),
        Nat.mod_eq_of_lt (show 2 * (ρ.w 39).toNat + 2 < 2^64 by omega)] using this
    have half := (Person.NestArith.srlw_half _ od even).2
    have b := rankBound (hbase _ hp) (k := (ρ.w 39).toNat + 1) (p := 0)
      (by omega) (by omega)
    rw [norm_B]
    simp only [afterChannel, pixels, baseRank, pair, total, pairs, channels,
      Tm.B_br, Tm.W_rop, Tm.W_rwop, Tm.W_var, Tm.W_lit, evalR, evalBr]
    rw [BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.mul_add] at b
    simpa [BitVec.mul_comm (ρ.w 41) (ρ.w 39), BitVec.add_comm] using b
  · obtain ⟨pp, j, chan, even, _, _, _, od, _, _⟩ := headR (heads _ hp)
    have h := hp (norm pixelWrap, false) (by simp)
    rw [norm_B] at h
    simp only [pixelWrap, pixel, pixels, Tm.B_br, Tm.W_rop, Tm.W_var, Tm.W_lit,
      evalR, evalBr, beq_eq_false_iff_ne] at h
    have px : (ρ.w 40).toNat + 1 < (ρ.w 41).toNat := by
      have ne : (ρ.w 40).toNat + 1 ≠ (ρ.w 41).toNat := by
        intro e
        apply h
        have e' : ρ.w 40 + 1#64 = ρ.w 41 := by
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by
            have := (ρ.w 41).isLt
            change (ρ.w 40).toNat + 1 < 2 ^ 64
            omega)]
          exact e
        have algebra (p P : Word) :
            p + (0xffffffffffffffff#64 * P) + 1#64 = p + 1#64 - P := by bv_decide
        change ρ.w 40 + (0xffffffffffffffff#64 * ρ.w 41) + 1#64 = 0#64
        rw [algebra, e', BitVec.sub_self]
      omega
    have half := (Person.NestArith.srlw_half _ od even).2
    have b := rankBound (hbase _ hp) (k := (ρ.w 39).toNat) (p := (ρ.w 40).toNat + 1)
      (by omega) px
    rw [norm_B]
    simp only [afterPixel, pixel, pixels, baseRank, pair, total, pairs, channels,
      Tm.B_br, Tm.W_rop, Tm.W_rwop, Tm.W_var, Tm.W_lit, evalR, evalBr]
    rw [BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.ofNat_toNat] at b
    simp only [BitVec.setWidth_eq] at b
    rw [BitVec.mul_comm (ρ.w 41) (ρ.w 39)] at b
    rw [BitVec.add_comm (ρ.w 40) (ρ.w 39 * ρ.w 41), BitVec.add_assoc]
    exact b

end Person.Fast.PairCellRightFrame
