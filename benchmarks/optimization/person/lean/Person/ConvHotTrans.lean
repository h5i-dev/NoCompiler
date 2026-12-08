import Person.ConvHotGen.Elf
import Person.L4Fast

/-!
# ConvHot then requant: the two refinements composed

`Person.ConvHotGen.Elf.hot_patch` (generated) refines person-orig into the conv-patched file `elfB`
(ConvPerChannel hot-patched, requant the original's). Requant is then replaced in place in `elfB`
by the fast candidate (`elfC`), with requant's region proof (`Person.RqFastL4.region_equiv`) and
`refineVSE`, as `Person.L4Fast.person_l4_fast` does on person-orig: the same 140 bytes at the same
file offset, so the same bindings and fetches. `conv_rq_trans` composes the two
(`totalRefine_trans`).

The second refinement's hypotheses are about the conv-patched program `elfB` (its run from its
own initial state): the requant obligations of `person_l4_fast` (H-safe, H-term, H-cfi, H-entry,
H-miss, H-deadjump, H-exit, H-sys) and its two dead-map scans, restated for `imgB`.
-/
set_option maxRecDepth 100000

namespace Person.ConvHotTrans
open NoCompiler NoCompiler.Deployment NoCompiler.Rel NoCompiler.Rel.ReplaceCtxRV64
open NoCompiler.Rel.ReplaceMixed NoCompiler.Rel.ReplaceMixedElf
open NoCompiler.Rel.Replace.Safe (FaultFreeS TermS)
open Person.RqFastL4 (fnL fnR obsV codeL codeR region_equiv)

/-- The conv-patched file and its image (the generated module's right side). -/
noncomputable abbrev elfB : Elf := Person.ConvHotGen.Elf.elfR
noncomputable abbrev imgB : RV64Mixed.Image := Person.ConvHotGen.Elf.imgR

def rqBytes : List UInt8 := Person.L4Fast.candBytes

theorem rqBytes_length : rqBytes.length = 140 := Person.L4Fast.candBytes_length

/-- `elfB` with requant's 140 bytes (file offset `0x7cbf4`) replaced by the fast candidate. -/
noncomputable def elfC : Elf := patchElf elfB 0x7cbf4 rqBytes

noncomputable def imgC : RV64Mixed.Image :=
  joinImage elfC.bytes 0x8341c 0x7241c 0x5974c 0x10e000 0xf5000 1572

theorem hsC : 0x7cbf4 + rqBytes.length ≤ elfB.bytes.size := by
  rw [rqBytes_length, Person.ConvHotGen.Elf.sizeR]; decide

theorem sizeC : elfC.bytes.size = 0xf5000 + 1572 :=
  (patch_size hsC).trans Person.ConvHotGen.Elf.sizeR

/-- Byte `j` of `imgC`: requant's window, else `imgB`'s. -/
noncomputable def getC (j : Nat) : Option Byte :=
  if 0xa7d8 ≤ j ∧ j < 0xa7d8 + 140 then (rqBytes[j - 0xa7d8]?).map toByte
  else Person.ConvHotGen.Elf.getR j

theorem imgC_get : (fun j => imgC.bytes[j]?) = getC := by
  funext j
  have hB : imgB.bytes[j]? = Person.ConvHotGen.Elf.getR j :=
    congrFun Person.ConvHotGen.Elf.imgR_get j
  unfold getC
  rw [← hB]
  show (joinImage elfC.bytes _ _ _ _ _ _).bytes[j]? =
    if _ then _ else (joinImage elfB.bytes _ _ _ _ _ _).bytes[j]?
  rw [joinImage_get _ _ _ _ _ _ _ (by rw [sizeC]; decide) (by rw [sizeC]; omega) (by decide),
    joinImage_get _ _ _ _ _ _ _ (by rw [Person.ConvHotGen.Elf.sizeR]; decide)
      (by rw [Person.ConvHotGen.Elf.sizeR]; omega) (by decide),
    Person.ConvHotGen.Elf.voff_eq]
  simp only [textImage_get, elfC, patchElf, patch_get hsC, rqBytes_length]
  by_cases h1 : j < 0x5974c
  · by_cases hw : 0xa7d8 ≤ j ∧ j < 0xa7d8 + 140
    · simp only [h1, hw, if_true,
        show 0x7cbf4 ≤ 0x7241c + j ∧ 0x7241c + j < 0x7cbf4 + 140 by omega,
        show 0x7241c + j - 0x7cbf4 = j - 0xa7d8 by omega, and_self]
    · simp only [h1, hw, if_true, if_false,
        show ¬ (0x7cbf4 ≤ 0x7241c + j ∧ 0x7241c + j < 0x7cbf4 + 140) by omega]
  · have hw : ¬ (0xa7d8 ≤ j ∧ j < 0xa7d8 + 140) := by omega
    simp only [h1, hw, if_false,
      show ¬ (0x7cbf4 ≤ 0xf5000 + (j - 0x8abe4) ∧ 0xf5000 + (j - 0x8abe4) < 0x7cbf4 + 140) by omega]

theorem fetchC : imgC.fetch = fetchG getC 0x8341c := by
  rw [fetch_eq_fetchG, imgC_get]; rfl

theorem bindRqL : bindB imgB codeL = true := by
  rw [bindB_eq, Person.ConvHotGen.Elf.fetchR]; decide +kernel

theorem bindRqR : bindB imgC codeR = true := by
  rw [bindB_eq, fetchC]; decide +kernel

/-- The fetch that straddles requant's start. -/
theorem fetch_before :
    fetchG Person.ConvHotGen.Elf.getR 0x8341c 0x8dbf2 = fetchG getC 0x8341c 0x8dbf2 := by
  decide +kernel

/-- **`imgB` and `imgC` fetch the same outside requant.** -/
theorem hfetchQ (pc : Word) (h : ¬ (regionDL fnL []).mem pc) : imgB.fetch pc = imgC.fetch pc := by
  rw [Person.L4Fast.region_mem] at h
  rw [Person.ConvHotGen.Elf.fetchR, fetchC]
  by_cases he : pc = 0x8dbf2
  · subst he; exact fetch_before
  by_cases ha : aligned pc 2
  · apply fetchG_congr
    intro k hk
    unfold getC
    rw [if_neg]
    intro ⟨h1, h2⟩
    simp only [aligned] at ha
    have hb : ((pc - 0x8341c).toNat) + k < 0xa864 := by omega
    apply h
    bv_omega
  · simp [fetchG, ha]

/-- The replaced code bytes (requant's). -/
abbrev Zq (x : Word) : Prop := inRegion 0x8dbf4 0x8dc80 x.toNat = true

theorem patch_okB : patchOkB elfB 0x7cbf4 140 0x8dbf4 = true := by decide +kernel

theorem same_bytesB (x : Word) (hx : ¬ Zq x) : elfB.byte x = elfC.byte x := by
  refine byte_patch (rqBytes_length ▸ patch_okB) hsC x ?_
  rw [rqBytes_length]
  intro h; apply hx
  simp only [Zq, inRegion, decide_eq_true_eq]; omega

theorem entry_eqB : elfB.entry = elfC.entry := rfl

/-- **Requant replaced in the conv-patched file** (`person_l4_fast`'s proof on `elfB`). -/
theorem rq_on_conv (E : SysEnv) {inB inC : Linux.Input} {chB chC : LinuxRV64.Choice}
    (h : Linux.Coupled inB inC chB chC) (aux : chB.auxiliary = chC.auxiliary)
    (fp : NoCompiler.Reg → Word) (T : Typed.TokEnv) (K : DeadMap) (J : List Word)
    (hdead : deadOkXE imgB.fetch (regionDL fnL []) K J = true)
    (hin : regionInOk imgC.fetch (regionDL fnL []) K obsV = true)
    (hsafe : FaultFreeS (stepM E imgB) (inP fullDom) (initM elfB inB chB fp))
    (hterm : TermS (stepM E imgB) (inP fullDom) (initM elfB inB chB fp))
    (hcfi : CfiHyp E imgB fullDom (initM elfB inB chB fp) (regionDL fnL []) fnL.entry)
    (hentry : EntryHypM E imgB fullDom (initM elfB inB chB fp) fnL T)
    (hmiss : MissHypM E imgB fullDom (initM elfB inB chB fp) (regionDL fnL []) Zq)
    (hjump : DeadJumpHyp E imgB fullDom (initM elfB inB chB fp) K J)
    (hexit : ExitHyp E imgB fullDom (initM elfB inB chB fp) (regionDL fnL []) K obsV)
    (hsys : SysHypV E imgB imgC fullDom (initM elfB inB chB fp) Zq K) :
    Core.TotalRefine (stepM E imgB) (stepM E imgC) (inP fullDom) (inP fullDom)
      (InvV E imgB fullDom (initM elfB inB chB fp) (regionDL fnL []) fnL.entry Zq K)
      (initM elfB inB chB fp) (initM elfC inC chC fp) :=
  refineVSE (region_equiv T) bindRqL bindRqR hfetchQ (fun _ _ => fullDom_mem _) hin
    (agm_initial h aux entry_eqB same_bytesB fp) hsafe hterm hcfi
    (entryHypE_typed hentry (rdHyp_of_noFp _ _ _ _ Person.L4Fast.noFp_ok)) hmiss
    (deadStepHypOut_of_scanXE hdead hmiss hjump) hexit hsys

/-- **ConvHot then requant**: a refinement of person-orig into the conv-patched file (`hot_patch`'s
    last conjunct) and `rq_on_conv` compose into one of person-orig into `elfC`. -/
theorem conv_rq_trans (E : SysEnv) {σo : RV64Mixed.State → RV64Mixed.State → Prop}
    {s0 : RV64Mixed.State} {inB inC : Linux.Input} {chB chC : LinuxRV64.Choice}
    {fp : NoCompiler.Reg → Word} {o2 : RV64Mixed.State → RV64Mixed.State → Prop}
    (h1 : Core.TotalRefine (stepM E Person.ConvHotGen.Elf.imgO) (stepM E imgB) (inP fullDom)
      (inP fullDom) σo s0 (initM elfB inB chB fp))
    (h2 : Core.TotalRefine (stepM E imgB) (stepM E imgC) (inP fullDom) (inP fullDom) o2
      (initM elfB inB chB fp) (initM elfC inC chC fp)) :
    Core.TotalRefine (stepM E Person.ConvHotGen.Elf.imgO) (stepM E imgC) (inP fullDom)
      (inP fullDom) (fun a c => ∃ b, σo a b ∧ o2 b c) s0 (initM elfC inC chC fp) :=
  totalRefine_trans h1 h2

end Person.ConvHotTrans

#print axioms Person.ConvHotTrans.rq_on_conv
