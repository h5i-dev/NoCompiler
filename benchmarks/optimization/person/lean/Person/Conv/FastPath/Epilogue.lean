import Person.Conv.Arithmetic.Outer
import Person.Generated.HotPatch.Elf
import NoCompiler.Rel.Reorder.BlockExit
open NoCompiler.ISA.RV64
open NoCompiler.ISA.RV64.Rel

/-! # The epilogue: from the block's exit cut to the returns (`hepi`)

One general-checker segment from `BCI`'s exit cut (both sides) to the returns, as a certificate
with no cuts (`XE`): the exit cut's facts are its entry facts. It compares the registers `Vret`
observes at the return site (`keepE`: ra, sp, s0–s11; gp/tp neither side writes) and memory outside the 2400-byte
zone below the entry `sp`.
-/

namespace Person.ConvReorder
open NoCompiler NoCompiler.Rel NoCompiler.Rel.Gen NoCompiler.ISA.RV64.Rel.Gen NoCompiler.Rel.Reorder
open Person.Conv.Code (cLc cRc)
open NoCompiler.ISA.RV64.Rel.Replacement.Context (stepOf)
open NoCompiler.Rel.Replacement
open NoCompiler.Rel.Reorder

/-- The registers compared at the returns: those `Vret` observes (a0 is dead there). -/
def keepE : List Reg := [1, 2, 8, 9, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27]

/-- Each side's exit cut. -/
def EL0 : Cut := BCI.R.left.exitC.getD (BCI.entryC NoCompiler.ISA.RV64.Rel.Lowered.isa.ra)
def ER0 : Cut := BCI.R.right.exitC.getD (BCI.entryC NoCompiler.ISA.RV64.Rel.Lowered.isa.ra)

theorem hEL0 : BCI.R.left.exitC = some EL0 := rfl
theorem hER0 : BCI.R.right.exitC = some ER0 := rfl

/-- The block's exit cut (both sides' exit cuts, renamed to the entry registers). -/
def CE : Cut := BCI.exitCut NoCompiler.ISA.RV64.Rel.Lowered.isa.ra NoCompiler.ISA.RV64.Rel.Lowered.isa.sp EL0 ER0

def sideEL : Side := cutSide false CE.pcLo CE.regsL CE.slotsL CE.mem
def sideER : Side := cutSide true (some CE.pcR) CE.regsR CE.slotsR CE.rightMemory

/-- The epilogue's certificate: no cuts; the exit cut's facts as entry facts. -/
def XE : Cert := { outs := [], zone := 2400, pre := CE.facts, cuts := [] }

def decE := decLem RCI.hints dec

def epiCheckFor (cR : Code) : Bool :=
  checkWithChecks NoCompiler.ISA.RV64.Rel.Lowered.isa decE (defaultChecks NoCompiler.ISA.RV64.Rel.Lowered.isa decE keepE XE) (fun _ _ p => p)
    cLc Person.Generated.HotPatch.Elf.Drc cR Person.Generated.HotPatch.Elf.Drc XE sideEL sideER

abbrev epiCheck := epiCheckFor cRc

/-- The epilogue segment, checked. -/
theorem epi_check : epiCheck = true := by native_decide

/-- A block valuation for an entry state: `BCI`'s `bind` (`sp` = entry `sp` − 2384) and `ra`; the
    block's other variables are the values the entry segments leave (fresh). -/
def WB (s : State) (w0 : Nat → Word) : Prop :=
  w0 NoCompiler.ISA.RV64.Rel.Lowered.isa.sp = NoCompiler.ISA.RV64.Rel.Lowered.mach.reg s NoCompiler.ISA.RV64.Rel.Lowered.isa.sp - 0x950#64 ∧
    w0 NoCompiler.ISA.RV64.Rel.Lowered.isa.ra = NoCompiler.ISA.RV64.Rel.Lowered.mach.reg s NoCompiler.ISA.RV64.Rel.Lowered.isa.ra

/-- The entry valuation with the block variables (`blockVar + i`) set to `w0`. -/
def envB (s : State) (w0 : Nat → Word) : Env :=
  { Gen.entryEnv (M := NoCompiler.ISA.RV64.Rel.Lowered.mach) s with
    w := fun i => if i < 32 then Gen.regN (M := NoCompiler.ISA.RV64.Rel.Lowered.mach) s i
      else if blockVar ≤ i then w0 (i - blockVar) else 0 }

theorem BCI_bind : BCI.bind = [((2 : Nat), ((.rop .sub (.var 2) (.lit 0x950#64)) : Tm))] := rfl

theorem bindT_sp (ρ : Env) : (bindT BCI.bind 2).W ρ = ρ.w 2 - 0x950#64 := by
  rw [BCI_bind]; rfl

theorem envB_lt {s : State} {w0 : Nat → Word} {i : Nat} (hi : i < 32) :
    (envB s w0).w i = NoCompiler.ISA.RV64.Rel.Lowered.mach.reg s i := by
  simp [envB, hi, Gen.regN]

theorem blockW_envB {s : State} {w0 : Nat → Word} (hW : WB s w0) :
    ∀ i, i < 32 → blockW NoCompiler.ISA.RV64.Rel.Lowered.isa.ra BCI.bind (envB s w0) i = w0 i := by
  intro i hi
  unfold blockW
  by_cases hra : i = NoCompiler.ISA.RV64.Rel.Lowered.isa.ra
  · rw [if_pos hra, envB_lt hi, hra]; exact hW.2.symm
  · rw [if_neg hra]
    by_cases h2 : i = 2
    · subst h2; rw [bindT_sp, envB_lt (by decide)]; exact hW.1.symm
    · have e : bindT BCI.bind i = .var (blockVar + i) := by
        have hb : (i == 2) = false := by simp [h2]
        rw [BCI_bind]; simp only [bindT, List.lookup, hb]
      rw [e]
      show (envB s w0).w (blockVar + i) = w0 i
      simp [envB, blockVar]; omega

theorem envB_pure {s : State} {w0 : Nat → Word} {t : Tm} (ht : Tm.pure 32 t = true) :
    t.W (envB s w0) = t.W (Gen.entryEnv (M := NoCompiler.ISA.RV64.Rel.Lowered.mach) s) := by
  unfold Tm.W
  rw [pure_eval (lim := 32) (ρ' := Gen.entryEnv (M := NoCompiler.ISA.RV64.Rel.Lowered.mach) s)
    (fun i hi => by rw [envB_lt hi]; simp [Gen.entryEnv, Gen.regN, hi]) t ht]

/-- **The epilogue**: from both exits of the block (over the entry state `s`'s valuation), memories
    equal outside the zone and the kept words in place, every pair of finished runs ends equal
    (`keepE`, memory outside 2400 bytes below the entry `sp`). The segment is `epiCheck`. -/
theorem epi_final {cR : Code} (hck : epiCheckFor cR = true) {s uE vE l r : State} {w0 : Nat → Word} (hW : WB s w0)
    (hretL : ¬ NoCompiler.ISA.RV64.Rel.Lowered.mach.inDom Person.Generated.HotPatch.Elf.Drc
      (NoCompiler.ISA.RV64.Rel.Lowered.mach.retPc (NoCompiler.ISA.RV64.Rel.Lowered.mach.reg s NoCompiler.ISA.RV64.Rel.Lowered.isa.ra)))
    (hretOk : NoCompiler.ISA.RV64.Rel.Lowered.mach.retOk (NoCompiler.ISA.RV64.Rel.Lowered.mach.reg s NoCompiler.ISA.RV64.Rel.Lowered.isa.ra))
    (hEL : BCI.R.left.Exit (M := NoCompiler.ISA.RV64.Rel.Lowered.mach) NoCompiler.ISA.RV64.Rel.Lowered.isa w0 uE)
    (hER : BCI.R.right.Exit (M := NoCompiler.ISA.RV64.Rel.Lowered.mach) NoCompiler.ISA.RV64.Rel.Lowered.isa w0 vE)
    (hrel : ∀ x, ¬ BCI.R.left.Z NoCompiler.ISA.RV64.Rel.Lowered.isa w0 x → uE.mem x = vE.mem x)
    (hkL : ∀ k ∈ BCI.keepL, writeLE uE.mem (k.1.W (Gen.entryEnv (M := NoCompiler.ISA.RV64.Rel.Lowered.mach) s))
      (k.2.W (Gen.entryEnv (M := NoCompiler.ISA.RV64.Rel.Lowered.mach) s)).toNat 8 = uE.mem)
    (hkR : ∀ k ∈ BCI.keepR, writeLE vE.mem (k.1.W (Gen.entryEnv (M := NoCompiler.ISA.RV64.Rel.Lowered.mach) s))
      (k.2.W (Gen.entryEnv (M := NoCompiler.ISA.RV64.Rel.Lowered.mach) s)).toNat 8 = vE.mem)
    (pL : Core.Steps (stepOf cLc) (inDom Person.Generated.HotPatch.Elf.Drc) s uE)
    (pR : Core.Steps (stepOf cR) (inDom Person.Generated.HotPatch.Elf.Drc) s vE)
    (runL : Core.Run (stepOf cLc) (inDom Person.Generated.HotPatch.Elf.Drc) uE l)
    (runR : Core.Run (stepOf cR) (inDom Person.Generated.HotPatch.Elf.Drc) vE r) :
    FinalFrom (M := NoCompiler.ISA.RV64.Rel.Lowered.mach) keepE NoCompiler.ISA.RV64.Rel.Lowered.isa [] 2400 s l r s.mem := by
  have hdec : DecSound decE := decLem_sound dec_sound
  have hx : BCI.exitOk NoCompiler.ISA.RV64.Rel.Lowered.isa.ra NoCompiler.ISA.RV64.Rel.Lowered.isa.sp EL0 ER0 = true := by native_decide
  have hb : BCI.bind.all (fun b => Tm.pure 32 b.2) = true := by native_decide
  have hkp : (BCI.keepL ++ BCI.keepR).all (fun k => Tm.pure 32 k.1 && Tm.pure 32 k.2) = true := by
    native_decide
  have hwf : CE.wf = true := by native_decide
  obtain ⟨ρL, hcL, huL, hwL, -⟩ := hEL.2.2 EL0 hEL0
  obtain ⟨ρR, hcR, huR, hwR, -⟩ := hER.2.2 ER0 hER0
  obtain ⟨ρ5, hc5, h5w, h5u, -⟩ := exit_holds NoCompiler.ISA.RV64.Rel.Lowered.sym hx
    (fun b hb' => List.all_eq_true.1 hb b hb')
    (fun k hk => by
      have := List.all_eq_true.1 hkp k hk
      simp only [Bool.and_eq_true] at this; exact this)
    (ρ4 := envB s w0) rfl
    ⟨ρL, hcL, huL, fun i hi => (hwL i hi).trans (blockW_envB hW i hi).symm⟩
    ⟨ρR, hcR, huR, fun i hi => (hwR i hi).trans (blockW_envB hW i hi).symm⟩
    (fun x hx => hrel x (by
      unfold Spec.Z; rw [← blockW_envB hW _ NoCompiler.ISA.RV64.Rel.Lowered.sym.sp_lt]; exact hx))
    (fun k hk => by
      have hp := List.all_eq_true.1 hkp k (List.mem_append_left _ hk)
      simp only [Bool.and_eq_true] at hp
      rw [envB_pure hp.1, envB_pure hp.2]; exact hkL k hk)
    (fun k hk => by
      have hp := List.all_eq_true.1 hkp k (List.mem_append_right _ hk)
      simp only [Bool.and_eq_true] at hp
      rw [envB_pure hp.1, envB_pure hp.2]; exact hkR k hk)
  obtain ⟨repL, repR⟩ := cutSide_rep (M := NoCompiler.ISA.RV64.Rel.Lowered.mach) hwf hc5 rfl
  have hpre : (factsPath XE.pre).Holds (startEnv (M := NoCompiler.ISA.RV64.Rel.Lowered.mach) ρ5 uE vE) :=
    cut_facts (I := NoCompiler.ISA.RV64.Rel.Lowered.isa) hwf hc5
  have hw : ∀ i, i < 32 → (startEnv (M := NoCompiler.ISA.RV64.Rel.Lowered.mach) ρ5 uE vE).w i = NoCompiler.ISA.RV64.Rel.Lowered.mach.reg s i := by
    intro i hi
    show ρ5.w i = _
    rw [h5w i hi, envB_lt hi]
  have hctx : Ctx (M := NoCompiler.ISA.RV64.Rel.Lowered.mach) NoCompiler.ISA.RV64.Rel.Lowered.isa (startEnv (M := NoCompiler.ISA.RV64.Rel.Lowered.mach) ρ5 uE vE) s
      Person.Generated.HotPatch.Elf.Drc Person.Generated.HotPatch.Elf.Drc XE.entryMemR s.mem :=
    ⟨by rw [hw _ NoCompiler.ISA.RV64.Rel.Lowered.sym.ra_lt]; exact hretL, by rw [hw _ NoCompiler.ISA.RV64.Rel.Lowered.sym.ra_lt]; exact hretL,
      by rw [hw _ NoCompiler.ISA.RV64.Rel.Lowered.sym.ra_lt]; exact hretOk, hw, h5u, fun h => absurd rfl h⟩
  exact checkWith_sound_at (Inv := fun _ => True) NoCompiler.ISA.RV64.Rel.Lowered.sym hdec hck
    (fun _ _ _ _ _ h => h) (fun _ _ _ _ _ _ _ _ _ _ _ _ _ => trivial)
    hctx repL repR rfl rfl hpre trivial
    (fun _ _ _ _ _ _ _ path checked ctx left right pcL _ => by
      obtain ⟨regs, memory⟩ := Bool.and_eq_true_iff.mp checked
      exact final_obs NoCompiler.ISA.RV64.Rel.Lowered.sym hdec path rfl regs memory ctx left right pcL)
    (fun C hC => by simp [XE] at hC) pL pR runL runR

end Person.ConvReorder
