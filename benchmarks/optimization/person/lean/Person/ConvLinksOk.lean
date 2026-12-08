import Person.ConvReorderImg
import Person.ConvLinks

/-! # ConvPerChannel's reorder links, proved (`ReorderCert.LinksOk` for `Person.ConvReorder.RC`)

The links of conv/reorder.cert hold whenever the compared cells are the same: the channels match
(`oc = 2j` / `2j + 1`, `Person.ConvLinks.cell_match`), and the lane of R's `nc_pair_dot` fold is
L's `ic` fold (`Person.ConvLinks.lo_link` / `hi_link`): the pixel's input row and the two filter
rows lie below `out`, where the two start memories agree, and R's packed buffer is its head
invariant. The certificate's parts are named here (`rfl`) so the proof reads them by index.
-/

namespace Person.ConvReorder
open NoCompiler NoCompiler.Rel NoCompiler.Rel.Reorder Person.ConvLinks

def factsL : List Tm := [((.br .beq (.var 32) (.lit 0x0#64)) : Tm), ((.br .bltu (.var 33) (.var 3)) : Tm), ((.br .bltu (.var 34) (.var 4)) : Tm), ((.br .bltu (.var 35) (.var 30)) : Tm), ((.br .beq (.ld .lw (.mvar 1) (.rop .add (.var 37) (.lit 0x8#64))) (.var 3)) : Tm), ((.br .beq (.ld .lw (.mvar 1) (.rop .add (.var 37) (.lit 0xc#64))) (.var 4)) : Tm), ((.br .beq (.ld .lw (.mvar 1) (.rop .add (.var 37) (.lit 0x10#64))) (.var 31)) : Tm), ((.br .beq (.ld .lw (.mvar 1) (.rop .add (.var 36) (.lit 0x8#64))) (.lit 0x1#64)) : Tm), ((.br .beq (.ld .lw (.mvar 1) (.rop .add (.var 36) (.lit 0xc#64))) (.lit 0x1#64)) : Tm), ((.br .beq (.ld .lw (.mvar 1) (.rop .add (.var 36) (.lit 0x10#64))) (.var 31)) : Tm), ((.br .beq (.ld .lw (.mvar 1) (.rop .add (.var 38) (.lit 0x8#64))) (.var 3)) : Tm), ((.br .beq (.ld .lw (.mvar 1) (.rop .add (.var 38) (.lit 0xc#64))) (.var 4)) : Tm), ((.br .beq (.ld .lw (.mvar 1) (.rop .add (.var 38) (.lit 0x10#64))) (.var 30)) : Tm), ((.bnot (.br .bltu (.var 29) (.rop .add (.var 37) (.lit 0x14#64)))) : Tm), ((.bnot (.br .bltu (.var 29) (.rop .add (.var 36) (.lit 0x14#64)))) : Tm), ((.bnot (.br .bltu (.var 29) (.rop .add (.var 38) (.lit 0x14#64)))) : Tm), ((.br .bltu (.var 37) (.var 29)) : Tm), ((.br .bltu (.var 36) (.var 29)) : Tm), ((.br .bltu (.var 38) (.var 29)) : Tm), ((.bnot (.br .bltu (.var 2) (.var 29))) : Tm), ((.br .bltu (.var 11) (.var 29)) : Tm), ((.br .bltu (.var 12) (.var 29)) : Tm), ((.br .bltu (.var 17) (.var 29)) : Tm), ((.br .bltu (.var 14) (.var 29)) : Tm), ((.br .bltu (.var 16) (.var 29)) : Tm), ((.bnot (.br .bltu (.var 3) (.lit 0x1#64))) : Tm), ((.bnot (.br .bltu (.lit 0x80#64) (.var 3))) : Tm), ((.bnot (.br .bltu (.var 4) (.lit 0x1#64))) : Tm), ((.bnot (.br .bltu (.lit 0x80#64) (.var 4))) : Tm), ((.bnot (.br .bltu (.var 30) (.lit 0x2#64))) : Tm), ((.bnot (.br .bltu (.lit 0x100#64) (.var 30))) : Tm), ((.bnot (.br .bltu (.var 31) (.lit 0x8#64))) : Tm), ((.bnot (.br .bltu (.lit 0x100#64) (.var 31))) : Tm), ((.bnot (.br .bltu (.var 2) (.rop .add (.var 29) (.rop .mul (.rop .mul (.var 3) (.var 4)) (.var 30))))) : Tm), ((.br .bltu (.var 2) (.lit 0x1000000000000000#64)) : Tm), ((.bnot (.br .bltu (.var 29) (.rop .add (.var 14) (.rop .mul (.rop .mul (.var 3) (.var 4)) (.var 31))))) : Tm), ((.bnot (.br .bltu (.var 29) (.rop .add (.var 16) (.rop .mul (.var 30) (.var 31))))) : Tm), ((.bnot (.br .bltu (.var 29) (.rop .add (.var 11) (.rop .mul (.lit 0x4#64) (.var 30))))) : Tm), ((.bnot (.br .bltu (.var 29) (.rop .add (.var 12) (.rop .mul (.lit 0x4#64) (.var 30))))) : Tm), ((.bnot (.br .bltu (.var 29) (.rop .add (.var 17) (.rop .mul (.lit 0x4#64) (.var 30))))) : Tm)]
def factsR : List Tm := [((.br .bltu (.var 11) (.var 29)) : Tm), ((.br .bltu (.var 12) (.var 29)) : Tm), ((.br .bltu (.var 17) (.var 29)) : Tm), ((.br .bltu (.var 40) (.var 41)) : Tm), ((.br .bltu (.rop .add (.rop .mul (.lit 0x2#64) (.var 39)) (.lit 0x1#64)) (.var 30)) : Tm), ((.br .beq (.var 41) (.rop .mul (.var 3) (.var 4))) : Tm), ((.br .beq (.var 31) (.rop .mul (.lit 0x8#64) (.var 42))) : Tm), ((.bnot (.br .bltu (.var 42) (.lit 0x1#64))) : Tm), ((.bnot (.br .bltu (.lit 0x20#64) (.var 42))) : Tm), ((.bnot (.br .bltu (.var 3) (.lit 0x1#64))) : Tm), ((.bnot (.br .bltu (.lit 0x80#64) (.var 3))) : Tm), ((.bnot (.br .bltu (.var 4) (.lit 0x1#64))) : Tm), ((.bnot (.br .bltu (.lit 0x80#64) (.var 4))) : Tm), ((.bnot (.br .bltu (.var 30) (.lit 0x2#64))) : Tm), ((.bnot (.br .bltu (.lit 0x100#64) (.var 30))) : Tm), ((.bnot (.br .bltu (.var 31) (.lit 0x8#64))) : Tm), ((.bnot (.br .bltu (.lit 0x100#64) (.var 31))) : Tm), ((.bnot (.br .bltu (.var 2) (.rop .add (.var 29) (.rop .mul (.rop .mul (.var 3) (.var 4)) (.var 30))))) : Tm), ((.br .bltu (.var 2) (.lit 0x1000000000000000#64)) : Tm), ((.bnot (.br .bltu (.var 29) (.rop .add (.var 14) (.rop .mul (.rop .mul (.var 3) (.var 4)) (.var 31))))) : Tm), ((.bnot (.br .bltu (.var 29) (.rop .add (.var 16) (.rop .mul (.var 30) (.var 31))))) : Tm), ((.bnot (.br .bltu (.var 29) (.rop .add (.var 11) (.rop .mul (.lit 0x4#64) (.var 30))))) : Tm), ((.bnot (.br .bltu (.var 29) (.rop .add (.var 12) (.rop .mul (.lit 0x4#64) (.var 30))))) : Tm), ((.bnot (.br .bltu (.var 29) (.rop .add (.var 17) (.rop .mul (.lit 0x4#64) (.var 30))))) : Tm)]
def links : List Tm := [((.ite (.bnot (.br .beq (.rop .add (.rop .add (.var 58) (.rop .mul (.rop .add (.rop .mul (.rop .add (.rop .mul (.var 64) (.var 6)) (.var 66)) (.var 8)) (.var 68)) (.var 60))) (.var 70)) (.rop .add (.rop .add (.var 58) (.rop .mul (.var 81) (.var 60))) (.rop .mul (.lit 0x2#64) (.var 79))))) (.blit true) (.br .beq (.rop .mul (.lit 0x2#64) (.var 79)) (.var 70))) : Tm), ((.ite (.bnot (.br .beq (.rop .add (.rop .add (.var 58) (.rop .mul (.rop .add (.rop .mul (.rop .add (.rop .mul (.var 64) (.var 6)) (.var 66)) (.var 8)) (.var 68)) (.var 60))) (.var 70)) (.rop .add (.rop .add (.rop .add (.var 58) (.rop .mul (.var 81) (.var 60))) (.rop .mul (.lit 0x2#64) (.var 79))) (.lit 0x1#64)))) (.blit true) (.br .beq (.rop .add (.rop .mul (.lit 0x2#64) (.var 79)) (.lit 0x1#64)) (.var 70))) : Tm), ((.ite (.bnot (.br .beq (.rop .add (.rop .add (.var 58) (.rop .mul (.rop .add (.rop .mul (.rop .add (.rop .mul (.var 64) (.var 6)) (.var 66)) (.var 8)) (.var 68)) (.var 60))) (.var 70)) (.rop .add (.rop .add (.var 58) (.rop .mul (.var 81) (.var 60))) (.rop .mul (.lit 0x2#64) (.var 79))))) (.blit true) (.br .beq (.sh .srai (.sh .slli (.var 2097153) 40) 40) (.var 2097152))) : Tm), ((.ite (.bnot (.br .beq (.rop .add (.rop .add (.var 58) (.rop .mul (.rop .add (.rop .mul (.rop .add (.rop .mul (.var 64) (.var 6)) (.var 66)) (.var 8)) (.var 68)) (.var 60))) (.var 70)) (.rop .add (.rop .add (.rop .add (.var 58) (.rop .mul (.var 81) (.var 60))) (.rop .mul (.lit 0x2#64) (.var 79))) (.lit 0x1#64)))) (.blit true) (.br .beq (.rwop .addw (.sh .srli (.rop .sub (.var 2097153) (.sh .srai (.sh .slli (.var 2097153) 40) 40)) 24) (.lit 0x0#64)) (.var 2097152))) : Tm), ((.ite (.bnot (.br .beq (.rop .add (.rop .add (.var 58) (.rop .mul (.rop .add (.rop .mul (.rop .add (.rop .mul (.var 64) (.var 6)) (.var 66)) (.var 8)) (.var 68)) (.var 60))) (.var 70)) (.rop .add (.rop .add (.rop .add (.var 58) (.rop .mul (.var 81) (.var 60))) (.rop .mul (.lit 0x2#64) (.var 79))) (.lit 0x1#64)))) (.blit true) (.br .beq (.rwop .addw (.ld .lw (.mvar 3) (.rop .add (.rop .add (.var 34) (.rop .mul (.lit 0x8#64) (.var 79))) (.lit 0x4#64))) (.sh .srli (.rop .sub (.var 2097153) (.sh .srai (.sh .slli (.var 2097153) 40) 40)) 24)) (.rwop .addw (.ld .lw (.mvar 2) (.rop .add (.var 34) (.rop .mul (.lit 0x4#64) (.var 70)))) (.var 2097152)))) : Tm)]
def declL : List SumDecl := [{ idx := 0, A0 := ((.lit 0x0#64) : Tm), k0 := ((.lit 0x0#64) : Tm), cnt := ((.var 31) : Tm), cv := 4194304, term := ((.rwop .mulw (.rwop .addw (.lit 0x80#64) (.ld .lb (.mvar 1) (.rop .add (.rop .add (.rop .add (.var 14) (.rwop .mulw (.rwop .divw (.var 35) (.var 30)) (.var 31))) (.rwop .mulw (.ld .lw (.mvar 1) (.rop .add (.var 37) (.lit 0x10#64))) (.rop .add (.var 34) (.rwop .mulw (.ld .lw (.mvar 1) (.rop .add (.var 37) (.lit 0xc#64))) (.rop .add (.var 33) (.rwop .mulw (.var 32) (.ld .lw (.mvar 1) (.rop .add (.var 37) (.lit 0x8#64))))))))) (.var 4194304)))) (.ld .lb (.mvar 1) (.rop .add (.rop .add (.var 16) (.rop .mul (.rop .mul (.ld .lw (.mvar 1) (.rop .add (.var 36) (.lit 0xc#64))) (.ld .lw (.mvar 1) (.rop .add (.var 36) (.lit 0x10#64)))) (.rwop .mulw (.ld .lw (.mvar 1) (.rop .add (.var 36) (.lit 0x8#64))) (.var 35)))) (.var 4194304)))) : Tm), w32 := true }]
def declR : List SumDecl := [{ idx := 0, A0 := ((.lit 0x0#64) : Tm), k0 := ((.lit 0x0#64) : Tm), cnt := ((.var 42) : Tm), cv := 4194304, term := ((.rop .add (.rop .add (.rop .add (.rop .add (.rop .add (.rop .add (.rop .add (.rop .mul (.ld .ld (.mvar 1) (.rop .add (.rop .add (.var 2) (.lit 0x88#64)) (.rop .mul (.lit 0x40#64) (.var 4194304)))) (.rop .add (.ld .lb (.mvar 1) (.rop .add (.rop .add (.var 14) (.rop .mul (.var 40) (.var 31))) (.rop .mul (.lit 0x8#64) (.var 4194304)))) (.lit 0x80#64))) (.rop .mul (.ld .ld (.mvar 1) (.rop .add (.rop .add (.var 2) (.lit 0x90#64)) (.rop .mul (.lit 0x40#64) (.var 4194304)))) (.rop .add (.ld .lb (.mvar 1) (.rop .add (.rop .add (.rop .add (.var 14) (.rop .mul (.var 40) (.var 31))) (.rop .mul (.lit 0x8#64) (.var 4194304))) (.lit 0x1#64))) (.lit 0x80#64)))) (.rop .mul (.ld .ld (.mvar 1) (.rop .add (.rop .add (.var 2) (.lit 0x98#64)) (.rop .mul (.lit 0x40#64) (.var 4194304)))) (.rop .add (.ld .lb (.mvar 1) (.rop .add (.rop .add (.rop .add (.var 14) (.rop .mul (.var 40) (.var 31))) (.rop .mul (.lit 0x8#64) (.var 4194304))) (.lit 0x2#64))) (.lit 0x80#64)))) (.rop .mul (.ld .ld (.mvar 1) (.rop .add (.rop .add (.var 2) (.lit 0xa0#64)) (.rop .mul (.lit 0x40#64) (.var 4194304)))) (.rop .add (.ld .lb (.mvar 1) (.rop .add (.rop .add (.rop .add (.var 14) (.rop .mul (.var 40) (.var 31))) (.rop .mul (.lit 0x8#64) (.var 4194304))) (.lit 0x3#64))) (.lit 0x80#64)))) (.rop .mul (.ld .ld (.mvar 1) (.rop .add (.rop .add (.var 2) (.lit 0xa8#64)) (.rop .mul (.lit 0x40#64) (.var 4194304)))) (.rop .add (.ld .lb (.mvar 1) (.rop .add (.rop .add (.rop .add (.var 14) (.rop .mul (.var 40) (.var 31))) (.rop .mul (.lit 0x8#64) (.var 4194304))) (.lit 0x4#64))) (.lit 0x80#64)))) (.rop .mul (.ld .ld (.mvar 1) (.rop .add (.rop .add (.var 2) (.lit 0xb0#64)) (.rop .mul (.lit 0x40#64) (.var 4194304)))) (.rop .add (.ld .lb (.mvar 1) (.rop .add (.rop .add (.rop .add (.var 14) (.rop .mul (.var 40) (.var 31))) (.rop .mul (.lit 0x8#64) (.var 4194304))) (.lit 0x5#64))) (.lit 0x80#64)))) (.rop .mul (.ld .ld (.mvar 1) (.rop .add (.rop .add (.var 2) (.lit 0xb8#64)) (.rop .mul (.lit 0x40#64) (.var 4194304)))) (.rop .add (.ld .lb (.mvar 1) (.rop .add (.rop .add (.rop .add (.var 14) (.rop .mul (.var 40) (.var 31))) (.rop .mul (.lit 0x8#64) (.var 4194304))) (.lit 0x6#64))) (.lit 0x80#64)))) (.rop .mul (.ld .ld (.mvar 1) (.rop .add (.rop .add (.var 2) (.lit 0xc0#64)) (.rop .mul (.lit 0x40#64) (.var 4194304)))) (.rop .add (.ld .lb (.mvar 1) (.rop .add (.rop .add (.rop .add (.var 14) (.rop .mul (.var 40) (.var 31))) (.rop .mul (.lit 0x8#64) (.var 4194304))) (.lit 0x7#64))) (.lit 0x80#64)))) : Tm) }]
def bufsR : List BufInv := [{ base := ((.rop .add (.var 2) (.lit 0x88#64)) : Tm), N := ((.var 31) : Tm), cv := 8388608, h := ((.rop .add (.sh .slli (.ld .lb (.mvar 1) (.rop .add (.rop .add (.rop .add (.var 16) (.rop .mul (.rop .mul (.lit 0x2#64) (.var 39)) (.var 31))) (.var 31)) (.var 8388608))) 24) (.ld .lb (.mvar 1) (.rop .add (.rop .add (.var 16) (.rop .mul (.rop .mul (.lit 0x2#64) (.var 39)) (.var 31))) (.var 8388608)))) : Tm) }]

theorem RC_factsL : RC.left.C.facts = factsL := rfl
theorem RC_factsR : RC.right.C.facts = factsR := rfl
theorem RC_links : RC.links = links := rfl
theorem RC_declL : RC.declL = declL := rfl
theorem RC_declR : RC.declR = declR := rfl
theorem RC_bufsR : RC.right.bufs = bufsR := rfl

theorem facts_of {ρ : Env} {fs : List Tm} (h : (factsPath fs).Holds ρ) : ∀ f ∈ fs, f.B ρ = true := by
  intro f hf
  have := h _ (List.mem_map.2 ⟨f, hf, rfl⟩)
  rw [← norm_B, litOf_B, this]; simp

theorem link_B (c d a b : Tm) (ρ : Env) :
    (Tm.ite (.bnot (.br .beq c d)) (.blit true) (.br .beq a b)).B ρ = true ↔
      (c.W ρ = d.W ρ → a.W ρ = b.W ρ) := by
  simp only [Tm.B, Tm.W, Tm.eval, evalBr]
  by_cases h : c.W ρ = d.W ρ <;> simp [h]

 theorem zadd' (z : Word) : 0#64 + z = z := by simp

theorem two_j (j OD : Word) (h : (2#64 * j + 1#64).toNat < OD.toNat) (hOD : OD.toNat ≤ 256) :
    (2#64 * j).toNat + 1 < OD.toNat := by bv_omega

theorem prod2 (a b : Word) (ha : a.toNat ≤ 256) (hb : b.toNat ≤ 256) :
    (a * b).toNat = a.toNat * b.toNat :=
  toNat_mul_lt _ _ (by have := Nat.mul_le_mul ha hb; omega)

theorem prod3 (a b c : Word) (ha : a.toNat ≤ 256) (hb : b.toNat ≤ 256) (hc : c.toNat ≤ 256) :
    (a * b * c).toNat = a.toNat * b.toNat * c.toNat := by
  rw [toNat_mul_lt _ _ (by
      rw [prod2 a b ha hb]
      have := Nat.mul_le_mul (Nat.mul_le_mul ha hb) hc; omega), prod2 a b ha hb]

theorem tn3 (a b : Word) (c : Nat) (h : a.toNat + b.toNat + c < 2 ^ 64) :
    (a + b + BitVec.ofNat 64 c).toNat = a.toNat + b.toNat + c := by
  rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat]; omega

theorem tn4 (a b d : Word) (c : Nat) (h : a.toNat + b.toNat + d.toNat + c < 2 ^ 64) :
    (a + b + d + BitVec.ofNat 64 c).toNat = a.toNat + b.toNat + d.toNat + c := by
  rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat]; omega

theorem mul8 (i : Nat) : (8 : Word) * BitVec.ofNat 64 i = BitVec.ofNat 64 (8 * i) := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_mul]

theorem addr_bi (BI j : Word) : BI + 8#64 * j + 4#64 = BI + 4#64 * (2#64 * j + 1#64) := by
  bv_omega

theorem fl_hi (FL D k : Word) : FL + D * (k + 1#64) = FL + k * D + D := by
  rw [BitVec.mul_add, BitVec.mul_one, BitVec.mul_comm D k, BitVec.add_assoc]

set_option maxHeartbeats 4000000 in
/-- **The links hold** (`ReorderCert.LinksOk`): when the compared cells are equal, the channel
    matches and R's lanes are L's folds. -/
theorem links_ok : RC.LinksOk I := by
  intro ρa ρb _ hreg hfa hfb hmem hdl hdr _ hbr l hl
  have fa := facts_of hfa
  have fb := facts_of hfb
  rw [RC_factsL] at fa
  rw [RC_factsR] at fb
  have L0 := fa (factsL[0]) (List.getElem_mem (by decide))
  have L1 := fa (factsL[1]) (List.getElem_mem (by decide))
  have L2 := fa (factsL[2]) (List.getElem_mem (by decide))
  have L3 := fa (factsL[3]) (List.getElem_mem (by decide))
  have L4 := fa (factsL[4]) (List.getElem_mem (by decide))
  have L5 := fa (factsL[5]) (List.getElem_mem (by decide))
  have L6 := fa (factsL[6]) (List.getElem_mem (by decide))
  have L7 := fa (factsL[7]) (List.getElem_mem (by decide))
  have L8 := fa (factsL[8]) (List.getElem_mem (by decide))
  have L9 := fa (factsL[9]) (List.getElem_mem (by decide))
  have L19 := fa (factsL[19]) (List.getElem_mem (by decide))
  have L22 := fa (factsL[22]) (List.getElem_mem (by decide))
  have L23 := fa (factsL[23]) (List.getElem_mem (by decide))
  have L24 := fa (factsL[24]) (List.getElem_mem (by decide))
  have L26 := fa (factsL[26]) (List.getElem_mem (by decide))
  have L28 := fa (factsL[28]) (List.getElem_mem (by decide))
  have L30 := fa (factsL[30]) (List.getElem_mem (by decide))
  have L32 := fa (factsL[32]) (List.getElem_mem (by decide))
  have L33 := fa (factsL[33]) (List.getElem_mem (by decide))
  have L34 := fa (factsL[34]) (List.getElem_mem (by decide))
  have L35 := fa (factsL[35]) (List.getElem_mem (by decide))
  have L36 := fa (factsL[36]) (List.getElem_mem (by decide))
  have L39 := fa (factsL[39]) (List.getElem_mem (by decide))
  have R3 := fb (factsR[3]) (List.getElem_mem (by decide))
  have R4 := fb (factsR[4]) (List.getElem_mem (by decide))
  have R5 := fb (factsR[5]) (List.getElem_mem (by decide))
  have R6 := fb (factsR[6]) (List.getElem_mem (by decide))
  have R7 := fb (factsR[7]) (List.getElem_mem (by decide))
  have R8 := fb (factsR[8]) (List.getElem_mem (by decide))
  clear fa fb hfa hfb
  simp only [factsL, factsR, List.getElem_cons_succ, List.getElem_cons_zero, Tm.B, Tm.W, Tm.eval,
    V.B, V.W, V.M, evalBr, evalR, beq_iff_eq, Bool.not_eq_true'] at L0 L1 L2 L3 L4 L5 L6 L7 L8 L9 L19 L22 L23 L24 L26 L28 L30 L32 L33 L34 L35 L36 L39 R3 R4 R5 R6 R7 R8
  have dL := hdl _ (by rw [RC_declL]; exact List.mem_cons_self ..)
  have dR := hdr _ (by rw [RC_declR]; exact List.mem_cons_self ..)
  have bR := hbr _ (by rw [RC_bufsR]; exact List.mem_cons_self ..)
  clear hdl hdr hbr
  simp only [SumDecl.Fact, BufInv.Holds, BufInv.Hv] at dL dR bR
  delta SumDecl.op SumDecl.at Env.setW at dL dR bR
  dsimp only at dL dR bR
  simp only [Tm.W, Tm.eval, V.W, V.M, evalR, ite_true, ite_false, Bool.false_eq_true,
    Nat.reduceEqDiff, reduceIte, zadd'] at dL dR bR
  have e2 := hreg 2 (by decide)
  have e14 := hreg 14 (by decide)
  have e16 := hreg 16 (by decide)
  have e3 := hreg 3 (by decide)
  have e4 := hreg 4 (by decide)
  have e30 := hreg 30 (by decide)
  have e31 := hreg 31 (by decide)
  have e17 := hreg 17 (by decide)
  simp only [e2, e3, e4, e14, e16, e17, e30, e31] at dR bR R3 R4 R5 R6 R7 R8
  simp only [L4, L5, L6, L7, L8, L9] at dL
  have efb : Reorder.fb 0 = 1048576 := rfl
  rw [efb] at dL dR
  change ∀ y, ¬ (y - ρa.w 29).toNat < (ρa.w 3 * ρa.w 4 * ρa.w 30).toNat →
      ¬ (y - (ρa.w 2 - 0#64)).toNat < 0 + 2384 → ρa.m 1 y = ρb.m 1 y at hmem
  change ∀ i : Word, i < ρa.w 31 → loadVal .ld (ρb.m 1) _ = _ at bR
  -- bounds
  have hH : (ρa.w 3).toNat ≤ 128 := by have := ult_f L26; simpa using this
  have hW : (ρa.w 4).toNat ≤ 128 := by have := ult_f L28; simpa using this
  have hOD : (ρa.w 30).toNat ≤ 256 := by have := ult_f L30; simpa using this
  have hD : (ρa.w 31).toNat ≤ 256 := by have := ult_f L32; simpa using this
  have hsp : (ρa.w 2).toNat < 1152921504606846976 := by have := ult_t L34; simpa using this
  have hOsp : (ρa.w 29).toNat ≤ (ρa.w 2).toNat := ult_f L19
  have hy := ult_t L1
  have hx := ult_t L2
  have hoc := ult_t L3
  have hIN := ult_t L23
  have hFL := ult_t L24
  have hBI := ult_t L22
  have hD8lo : 1 ≤ (ρb.w 42).toNat := by have := ult_f R7; simpa using this
  have hD8hi : (ρb.w 42).toNat ≤ 32 := by have := ult_f R8; simpa using this
  have hDD8 : (ρa.w 31).toNat = 8 * (ρb.w 42).toNat := by
    rw [R6, toNat_mul_lt _ _ (by simp; omega)]; simp
  have hp : (ρb.w 40).toNat < (ρa.w 3).toNat * (ρa.w 4).toNat := by
    have := ult_t R3; rw [R5, prod2 _ _ (by omega) (by omega)] at this; exact this
  have hj := two_j _ _ (ult_t R4) hOD
  have hHWD := prod3 (ρa.w 3) (ρa.w 4) (ρa.w 31) (by omega) (by omega) hD
  have hHWOD := prod3 (ρa.w 3) (ρa.w 4) (ρa.w 30) (by omega) (by omega) hOD
  have bHW := Nat.mul_le_mul hH hW
  have bHWOD := Nat.mul_le_mul bHW hOD
  have bHWD := Nat.mul_le_mul bHW hD
  -- the memories agree below `out`
  have hO : (ρa.w 29).toNat + (ρa.w 3 * ρa.w 4 * ρa.w 30).toNat ≤ (ρa.w 2).toNat := by
    have := ult_f L33; rw [toNat_add_lt _ _ (by omega)] at this; exact this
  have agree : ∀ y : Word, y.toNat < (ρa.w 29).toNat → ρb.m 1 y = ρa.m 1 y := fun y hy' =>
    have h := outside y (ρa.w 29) (ρa.w 2) (ρa.w 3 * ρa.w 4 * ρa.w 30) hy' hO hsp
    (hmem y h.1 h.2).symm
  have hINO : (ρa.w 14).toNat + (ρa.w 3).toNat * (ρa.w 4).toNat * (ρa.w 31).toNat ≤ (ρa.w 29).toNat := by
    have := ult_f L35; rw [toNat_add_lt _ _ (by omega), hHWD] at this; exact this
  have hFLO : (ρa.w 16).toNat + (ρa.w 30).toNat * (ρa.w 31).toNat ≤ (ρa.w 29).toNat := by
    have := ult_f L36
    rw [toNat_add_lt _ _ (by rw [prod2 _ _ hOD hD]; have := Nat.mul_le_mul hOD hD; omega),
      prod2 _ _ hOD hD] at this
    exact this
  have hBIO : (ρa.w 17).toNat + 4 * (ρa.w 30).toNat ≤ (ρa.w 29).toNat := by
    have := ult_f L39
    rw [toNat_add_lt _ _ (by rw [toNat_mul_lt _ _ (by simp; omega)]; simp; omega),
      toNat_mul_lt _ _ (by simp; omega)] at this
    simpa using this
  -- the rows
  have hpD : (ρb.w 40 * ρa.w 31).toNat = (ρb.w 40).toNat * (ρa.w 31).toNat :=
    toNat_mul_lt _ _ (by
      have := Nat.mul_le_mul (show (ρb.w 40).toNat ≤ 16384 by omega) hD; omega)
  have hkD := prod2 (2#64 * ρb.w 39) (ρa.w 31) (by omega) hD
  have bpD : (ρb.w 40).toNat * (ρa.w 31).toNat + (ρa.w 31).toNat ≤
      (ρa.w 3).toNat * (ρa.w 4).toNat * (ρa.w 31).toNat := by
    have := Nat.mul_le_mul_right (ρa.w 31).toNat (show (ρb.w 40).toNat + 1 ≤ (ρa.w 3).toNat * (ρa.w 4).toNat by omega)
    rw [Nat.add_mul, Nat.one_mul] at this; exact this
  have bkD : (2#64 * ρb.w 39).toNat * (ρa.w 31).toNat + (ρa.w 31).toNat + (ρa.w 31).toNat ≤
      (ρa.w 30).toNat * (ρa.w 31).toNat := by
    have := Nat.mul_le_mul_right (ρa.w 31).toNat (show (2#64 * ρb.w 39).toNat + 2 ≤ (ρa.w 30).toNat by omega)
    rw [Nat.add_mul] at this; omega
  have hag : Agree (ρa.m 1) (ρb.m 1) (ρa.w 14 + ρb.w 40 * ρa.w 31) (ρa.w 16 + 2#64 * ρb.w 39 * ρa.w 31)
      (ρa.w 16 + 2#64 * ρb.w 39 * ρa.w 31 + ρa.w 31) (8 * (ρb.w 42).toNat) := by
    intro i hi
    rw [← hDD8] at hi
    refine ⟨agree _ ?_, agree _ ?_, agree _ ?_⟩
    · rw [tn3 _ _ _ (by rw [hpD]; omega), hpD]; omega
    · rw [tn3 _ _ _ (by rw [hkD]; omega), hkD]; omega
    · rw [tn4 _ _ _ _ (by rw [hkD]; omega), hkD]; omega
  have hbuf : ∀ i, i < 8 * (ρb.w 42).toNat →
      loadVal .ld (ρb.m 1) (ρa.w 2 + 136#64 + BitVec.ofNat 64 (8 * i)) =
        ConvFuse.wpk (ρb.m 1) (ρa.w 16 + 2#64 * ρb.w 39 * ρa.w 31) (ρa.w 16 + 2#64 * ρb.w 39 * ρa.w 31 + ρa.w 31) i := by
    intro i hi
    rw [← hDD8] at hi
    have := bR (BitVec.ofNat 64 i) (by
      rw [BitVec.lt_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hi)
    rw [mul8] at this
    rw [this, evalSh, ConvSum.lb_eq, ConvSum.lb_eq, ConvFuse.wpk, BitVec.add_comm]
  have hR : ρb.w 1048576 = wfold (· + ·) 0
      (fun k => ConvPairDot.pd (ρb.m 1) (ρa.w 14 + ρb.w 40 * ρa.w 31) (ρa.w 2 + 136#64) (8 * (k + 1)) -
        ConvPairDot.pd (ρb.m 1) (ρa.w 14 + ρb.w 40 * ρa.w 31) (ρa.w 2 + 136#64) (8 * k))
      (ρb.w 42).toNat := by
    rw [dR]; congr 1; funext k
    exact chunk_eq (ρb.m 1) (ρa.w 2) (ρa.w 14 + ρb.w 40 * ρa.w 31) k
  rw [addr_in (ρa.w 14) (ρa.w 32) (ρa.w 3) (ρa.w 33) (ρa.w 4) (ρa.w 34) (ρa.w 30) (ρa.w 35) (ρa.w 31)
    L0 hy hH hx hW hoc hOD hD, addr_flt _ _ _ (by omega)] at dL
  have lo := lo_link (ρa.m 1) (ρb.m 1) _ _ _ _ _ (by omega) hD8hi _ (fun _ _ => rfl) hbuf hag
  have hi := hi_link (ρa.m 1) (ρb.m 1) _ _ _ _ _ (by omega) hD8hi _ (fun _ _ => rfl) hbuf hag
  rw [← hR] at lo hi
  have hk0 : (2#64 * ρb.w 39).toNat < (ρa.w 30).toNat := by omega
  -- the links
  rw [RC_links] at hl
  simp only [links, List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl | rfl <;> rw [link_B] <;> intro hc <;>
    simp only [Tm.W, Tm.eval, V.W, V.M, joint, evalR, evalSh, Nat.reduceMod, Nat.reduceDiv, ite_true,
      ite_false, Nat.one_ne_zero, Nat.reducePow, Nat.reduceMul, Nat.reduceAdd] at hc ⊢
  · exact (cell_match _ _ _ _ _ _ _ _ _ _ L0 hy hx hoc hp hk0 hH hW hOD hc).1.symm
  · exact (cell_match _ _ _ _ _ _ _ _ _ _ L0 hy hx hoc hp (ult_t R4) hH hW hOD
      (hc.trans (BitVec.add_assoc _ _ _))).1.symm
  · have cm := cell_match _ _ _ _ _ _ _ _ _ _ L0 hy hx hoc hp hk0 hH hW hOD hc
    rw [cm.1, cm.2, ofNat_mul_toNat, hDD8, BitVec.mul_comm (ρa.w 31)] at dL
    rw [dL]; exact lo
  · have cm := cell_match _ _ _ _ _ _ _ _ _ _ L0 hy hx hoc hp (ult_t R4) hH hW hOD
      (hc.trans (BitVec.add_assoc _ _ _))
    rw [cm.1, cm.2, ofNat_mul_toNat, hDD8, fl_hi] at dL
    rw [dL]; exact hi
  · have cm := cell_match _ _ _ _ _ _ _ _ _ _ L0 hy hx hoc hp (ult_t R4) hH hW hOD
      (hc.trans (BitVec.add_assoc _ _ _))
    have e : ρa.w 17 + 8#64 * ρb.w 39 + 4#64 = ρa.w 17 + 4#64 * ρa.w 35 := by rw [cm.1]; exact addr_bi _ _
    have h4 : (4#64 * ρa.w 35).toNat = 4 * (ρa.w 35).toNat := by
      rw [toNat_mul_lt _ _ (by simp; omega)]; simp
    rw [e, lw_congr (ρa.m 1) (ρb.m 1) _ (fun t ht => agree _ (by
      rw [BitVec.toNat_add, BitVec.toNat_add, h4, BitVec.toNat_ofNat]; omega))]
    rw [cm.1, cm.2, ofNat_mul_toNat, hDD8, fl_hi] at dL
    rw [dL]; exact (addw_congr _ _).trans (congrArg _ hi)

/-- **The image's links**: `RC`'s (only the pcs differ). -/
theorem links_okI : RCI.LinksOk I := by
  intro ρa ρb hu hreg hfa hfb hmem hdl hdr hbl hbr
  rw [RCI_links]
  rw [RCI_factsL] at hfa
  rw [RCI_factsR] at hfb
  rw [RCI_declL] at hdl
  rw [RCI_declR] at hdr
  rw [RCI_bufsL] at hbl
  rw [RCI_bufsR] at hbr
  exact links_ok ρa ρb hu hreg hfa hfb hmem hdl hdr hbl hbr

end Person.ConvReorder
