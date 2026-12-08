import Person.ConvOuter
import Person.ConvHotGen.Elf
import NoCompiler.Rel.Reorder.BlockExit

/-! # The epilogue: from the block's exit cut to the returns (`hepi`)

One general-checker segment from `BCI`'s exit cut (both sides) to the returns, as a certificate
with no cuts (`XE`): the exit cut's facts are its entry facts. It compares the registers `Vret`
observes at the return site (`keepE`: ra, sp, gp, tp, s0–s11) and memory outside the 2400-byte
zone below the entry `sp`.
-/

namespace Person.ConvReorder
open NoCompiler NoCompiler.Rel NoCompiler.Rel.Gen NoCompiler.Rel.Reorder
open Person.ConvCodes (cLc cRc)
open NoCompiler.Rel.ReplaceCtxRV64 (stepOf)
open NoCompiler.Rel.Replace

/-- The registers compared at the returns: those `Vret` observes (a0 is dead there). -/
def keepE : List Reg := [1, 2, 3, 4, 8, 9, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27]

/-- Each side's exit cut. -/
def EL0 : Cut := BCI.R.left.exitC.getD (BCI.entryC Lowered.isa.ra)
def ER0 : Cut := BCI.R.right.exitC.getD (BCI.entryC Lowered.isa.ra)

theorem hEL0 : BCI.R.left.exitC = some EL0 := rfl
theorem hER0 : BCI.R.right.exitC = some ER0 := rfl

/-- The block's exit cut (both sides' exit cuts, renamed to the entry registers). -/
def CE : Cut := BCI.exitCut Lowered.isa.ra Lowered.isa.sp EL0 ER0

def sideEL : Side := cutSide false CE.pcLo CE.regsL CE.slotsL CE.mem
def sideER : Side := cutSide true (some CE.pcR) CE.regsR CE.slotsR CE.rightMemory

/-- The epilogue's certificate: no cuts; the exit cut's facts as entry facts. -/
def XE : Cert := { outs := [], zone := 2400, pre := CE.facts, cuts := [] }

def decE := decLem RCI.hints dec

def epiCheck : Bool :=
  checkWithChecks Lowered.isa decE (defaultChecks Lowered.isa decE keepE XE) (fun _ _ p => p)
    cLc Person.ConvHotGen.Elf.Drc cRc Person.ConvHotGen.Elf.Drc XE sideEL sideER

/-- The epilogue segment, checked. -/
theorem epi_check : epiCheck = true := by native_decide

/-- The block valuation of an entry state: `BCI`'s `bind` over its registers. -/
def wB (s : State) : Nat → Word := blockW Lowered.isa.ra BCI.bind (Gen.entryEnv (M := Lowered.mach) s)

/-- **The epilogue**: from both exits of the block (over the entry state `s`'s valuation), memories
    equal outside the zone and the kept words in place, every pair of finished runs ends equal
    (`keepE`, memory outside 2400 bytes below the entry `sp`). The segment is `epiCheck`. -/
theorem epi_final (hck : epiCheck = true) {s uE vE l r : State}
    (hretL : ¬ Lowered.mach.inDom Person.ConvHotGen.Elf.Drc
      (Lowered.mach.retPc (Lowered.mach.reg s Lowered.isa.ra)))
    (hretOk : Lowered.mach.retOk (Lowered.mach.reg s Lowered.isa.ra))
    (hEL : BCI.R.left.Exit (M := Lowered.mach) Lowered.isa (wB s) uE)
    (hER : BCI.R.right.Exit (M := Lowered.mach) Lowered.isa (wB s) vE)
    (hrel : ∀ x, ¬ BCI.R.left.Z Lowered.isa (wB s) x → uE.mem x = vE.mem x)
    (hkL : ∀ k ∈ BCI.keepL, writeLE uE.mem (k.1.W (Gen.entryEnv (M := Lowered.mach) s))
      (k.2.W (Gen.entryEnv (M := Lowered.mach) s)).toNat 8 = uE.mem)
    (hkR : ∀ k ∈ BCI.keepR, writeLE vE.mem (k.1.W (Gen.entryEnv (M := Lowered.mach) s))
      (k.2.W (Gen.entryEnv (M := Lowered.mach) s)).toNat 8 = vE.mem)
    (pL : Core.Steps (stepOf cLc) (inDom Person.ConvHotGen.Elf.Drc) s uE)
    (pR : Core.Steps (stepOf cRc) (inDom Person.ConvHotGen.Elf.Drc) s vE)
    (runL : Core.Run (stepOf cLc) (inDom Person.ConvHotGen.Elf.Drc) uE l)
    (runR : Core.Run (stepOf cRc) (inDom Person.ConvHotGen.Elf.Drc) vE r) :
    FinalFrom (M := Lowered.mach) keepE Lowered.isa [] 2400 s l r s.mem := by
  have hdec : DecSound decE := decLem_sound dec_sound
  have hx : BCI.exitOk Lowered.isa.ra Lowered.isa.sp EL0 ER0 = true := by native_decide
  have hb : BCI.bind.all (fun b => Tm.pure 32 b.2) = true := by native_decide
  have hkp : (BCI.keepL ++ BCI.keepR).all (fun k => Tm.pure 32 k.1 && Tm.pure 32 k.2) = true := by
    native_decide
  have hwf : CE.wf = true := by native_decide
  obtain ⟨ρL, hcL, huL, hwL, -⟩ := hEL.2.2 EL0 hEL0
  obtain ⟨ρR, hcR, huR, hwR, -⟩ := hER.2.2 ER0 hER0
  obtain ⟨ρ5, hc5, h5w, h5u, -⟩ := exit_holds Lowered.sym hx
    (fun b hb' => List.all_eq_true.1 hb b hb')
    (fun k hk => by
      have := List.all_eq_true.1 hkp k hk
      simp only [Bool.and_eq_true] at this; exact this)
    (ρ4 := Gen.entryEnv (M := Lowered.mach) s) rfl ⟨ρL, hcL, huL, hwL⟩ ⟨ρR, hcR, huR, hwR⟩ hrel hkL hkR
  obtain ⟨repL, repR⟩ := cutSide_rep (M := Lowered.mach) hwf hc5 rfl
  have hpre : (factsPath XE.pre).Holds (startEnv (M := Lowered.mach) ρ5 uE vE) :=
    cut_facts (I := Lowered.isa) hwf hc5
  have hw : ∀ i, i < 32 → (startEnv (M := Lowered.mach) ρ5 uE vE).w i = Lowered.mach.reg s i := by
    intro i hi
    show ρ5.w i = _
    rw [h5w i hi]; simp [Gen.entryEnv, Gen.regN, hi]
  have hctx : Ctx (M := Lowered.mach) Lowered.isa (startEnv (M := Lowered.mach) ρ5 uE vE) s
      Person.ConvHotGen.Elf.Drc Person.ConvHotGen.Elf.Drc XE.entryMemR s.mem :=
    ⟨by rw [hw _ Lowered.sym.ra_lt]; exact hretL, by rw [hw _ Lowered.sym.ra_lt]; exact hretL,
      by rw [hw _ Lowered.sym.ra_lt]; exact hretOk, hw, h5u, fun h => absurd rfl h⟩
  exact checkWith_sound_at (Inv := fun _ => True) Lowered.sym hdec hck
    (fun _ _ _ _ _ h => h) (fun _ _ _ _ _ _ _ _ _ _ _ _ _ => trivial)
    hctx repL repR rfl rfl hpre trivial
    (fun _ _ _ _ _ _ _ path checked ctx left right pcL _ => by
      obtain ⟨regs, memory⟩ := Bool.and_eq_true_iff.mp checked
      exact final_obs Lowered.sym hdec path rfl regs memory ctx left right pcL)
    (fun C hC => by simp [XE] at hC) pL pR runL runR

end Person.ConvReorder
