import Person.Conv.Code
import Person.Conv.Compose
import Person.Conv.FastPath.Summary
import Person.Program.Replacement.HotExit
import Person.Conv.FastPath.Block
import Person.Conv.FastPath.Epilogue
open NoCompiler.ISA.RV64
open NoCompiler.ISA.RV64.Rel

/-!
# ConvPerChannel: the frame words and registers both sides keep

What the function-level theorem and the fast-path heads share: the kept frame words (`KeptL`,
`KeptR`) and why they survive the loop nests (`kept_out_all`, `wz_L`, `wz_R`, `kept_stable`), the
registers a run without `ecall` keeps (`aux_run`, `keep_run`, `noDst`), and the returns' agreement
as the region's observation (`obs_of_final`).
-/
set_option maxRecDepth 100000

namespace Person.Conv.FastPath.Kept
open NoCompiler NoCompiler.Machine NoCompiler.Rel NoCompiler.Rel.Replacement NoCompiler.Deployment.RV64
open NoCompiler.ISA.RV64.Rel.Replacement.Context (stepOf SysEnv)
open NoCompiler.ISA.RV64.Rel.Replacement.Congr (AgZ)
open NoCompiler.Rel.Reorder
open Person.Conv.Code (cLc cRc)
open Person.Generated.HotPatch.Elf (imgL imgR Drc Dc)
open Person.Conv.Compose

abbrev ec : Word := 0x8d3e8#64

/-- The starts the same-start equivalence covers: those agreeing outside `Z` with an entry state
    satisfying `Pr`. -/
def Qc (Pr : (Word → Prop) → State → Prop) (s : State) : Prop :=
  ∃ Z l, Entry Drc ec l ∧ Pr Z l ∧ AgZ Z l s

/-- What the ends must satisfy: the region statement's agreement, for every such entry state. -/
def ObsC (Pr : (Word → Prop) → State → Prop) (V : NoCompiler.ISA.RV64.Lowering.Reg → Bool) (N : Nat)
    (s s' r' : State) : Prop :=
  ∀ Z l, Entry Drc ec l → Pr Z l → AgZ Z l s →
    MAgree V (fun _ => true) (fun x => (NoCompiler.ISA.RV64.Spec.stackRegion l N).mem x)
      (NoCompiler.ISA.RV64.Lowering.view s') (NoCompiler.ISA.RV64.Lowering.view r')

/-- The kept frame words (`BCI.keepL`): each reads its saved value (over the entry registers). -/
def KeptL (s u : State) : Prop := ∀ k ∈ Person.ConvReorder.BCI.keepL,
  readLE u.mem (k.1.W (Gen.entryEnv (M := NoCompiler.ISA.RV64.Rel.Lowered.mach) s)) 8 = (k.2.W (Gen.entryEnv (M := NoCompiler.ISA.RV64.Rel.Lowered.mach) s)).toNat

def KeptR (s v : State) : Prop := ∀ k ∈ Person.ConvReorder.BCI.keepR,
  readLE v.mem (k.1.W (Gen.entryEnv (M := NoCompiler.ISA.RV64.Rel.Lowered.mach) s)) 8 = (k.2.W (Gen.entryEnv (M := NoCompiler.ISA.RV64.Rel.Lowered.mach) s)).toNat

/-- The block's `sp` is its `bind` term over the entry registers. -/
theorem sp_of_WB {s : State} {w0 : Nat → Word} (hW : Person.ConvReorder.WB s w0) :
    w0 NoCompiler.ISA.RV64.Rel.Lowered.isa.sp = (bindT Person.ConvReorder.BCI.bind 2).W (Gen.entryEnv (M := NoCompiler.ISA.RV64.Rel.Lowered.mach) s) := by
  rw [hW.1, Person.ConvReorder.bindT_sp]; simp [Gen.entryEnv, Gen.regN]; rfl

/-- The left head's register-only facts at a block valuation. -/
def HeadF (w0 : Nat → Word) : Prop :=
  ∀ f ∈ Person.ConvReorder.BCI.R.left.C.facts, Tm.pure 32 f = true → f.B (env0 w0) = true

theorem headF_of_inv : ∀ w0 N u, Person.ConvReorder.BCI.R.left.Inv (M := NoCompiler.ISA.RV64.Rel.Lowered.mach) NoCompiler.ISA.RV64.Rel.Lowered.isa w0 N 0 u → HeadF w0 := by
  rintro w0 N u ⟨ρ, hch, -, -, hw, -⟩ f hf hp
  have h := hch.2.2.2.2.2.2.2.2.2.2 f hf
  unfold Tm.B at h ⊢
  rw [pure_eval (ρ := env0 w0) (ρ' := ρ) (fun i hi => (hw i hi).symm) f hp]; exact h

/-- The facts the output's place needs: H, W ≤ 128, OD ≤ 256, the output below the block `sp`, and
    `sp < 2^60`. -/
theorem out_facts {w0 : Nat → Word} (h : HeadF w0) :
    ¬ (0x80#64 < w0 3) ∧ ¬ (0x80#64 < w0 4) ∧ ¬ (0x100#64 < w0 30) ∧
      ¬ (w0 2 < w0 29 + w0 3 * w0 4 * w0 30) ∧ w0 2 < 0x1000000000000000#64 := by
  have g := fun (t : Tm) (hm : t ∈ Person.ConvReorder.BCI.R.left.C.facts) (hp : Tm.pure 32 t = true) => h t hm hp
  have f20 := g (.bnot (.br .bltu (.lit 0x80#64) (.var 3))) (by native_decide) (by decide)
  have f22 := g (.bnot (.br .bltu (.lit 0x80#64) (.var 4))) (by native_decide) (by decide)
  have f24 := g (.bnot (.br .bltu (.lit 0x100#64) (.var 30))) (by native_decide) (by decide)
  have f27 := g (.bnot (.br .bltu (.var 2) (.rop .add (.var 29)
    (.rop .mul (.rop .mul (.var 3) (.var 4)) (.var 30))))) (by native_decide) (by decide)
  have f28 := g (.br .bltu (.var 2) (.lit 0x1000000000000000#64)) (by native_decide) (by decide)
  simp [Tm.B, Tm.eval, V.B, V.W, evalBr, evalR, env0] at f20 f22 f24 f27 f28
  have nf : ∀ a b : Word, a.ult b = false → ¬ a < b := fun a b h hl => by
    rw [← BitVec.ult_iff_lt, h] at hl; cases hl
  exact ⟨nf _ _ f20, nf _ _ f22, nf _ _ f24, nf _ _ f27, (BitVec.ult_iff_lt).1 f28⟩

/-- A kept word `entry sp − c` (8 ≤ c ≤ 208) lies outside the output. -/
theorem kept_out {s : State} {w0 : Nat → Word} {x c : Word} (hW : Person.ConvReorder.WB s w0) (hF : HeadF w0)
    (hc1 : 8 ≤ c.toNat) (hc2 : c.toNat ≤ 208)
    (hx : (x - (NoCompiler.ISA.RV64.Rel.Lowered.mach.reg s NoCompiler.ISA.RV64.Rel.Lowered.isa.sp - c)).toNat < 8) :
    ¬ (x - w0 29).toNat < (w0 3 * w0 4 * w0 30).toNat := by
  obtain ⟨h3, h4, h30, hO, hsp⟩ := out_facts hF
  have hL : (w0 3 * w0 4 * w0 30).toNat ≤ 2 ^ 22 := by
    have a3 : (w0 3).toNat ≤ 128 := by bv_omega
    have a4 : (w0 4).toNat ≤ 128 := by bv_omega
    have a30 : (w0 30).toNat ≤ 256 := by bv_omega
    have e1 : (w0 3 * w0 4).toNat = (w0 3).toNat * (w0 4).toNat := by
      rw [BitVec.toNat_mul, Nat.mod_eq_of_lt]
      exact Nat.lt_of_le_of_lt (Nat.mul_le_mul a3 a4) (by decide)
    rw [BitVec.toNat_mul, e1, Nat.mod_eq_of_lt]
    · calc (w0 3).toNat * (w0 4).toNat * (w0 30).toNat ≤ 128 * 128 * 256 :=
            Nat.mul_le_mul (Nat.mul_le_mul a3 a4) a30
        _ = 2 ^ 22 := by decide
    · exact Nat.lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul a3 a4) a30) (by decide)
  have hs2 : w0 2 = NoCompiler.ISA.RV64.Rel.Lowered.mach.reg s NoCompiler.ISA.RV64.Rel.Lowered.isa.sp - 0x950#64 := hW.1
  generalize w0 3 * w0 4 * w0 30 = L at *
  generalize w0 29 = O at *
  generalize NoCompiler.ISA.RV64.Rel.Lowered.mach.reg s NoCompiler.ISA.RV64.Rel.Lowered.isa.sp = sp0 at *
  generalize w0 2 = b at *
  bv_omega

/-- The kept words of `ks`: each `entry sp − c` with 8 ≤ c ≤ 208. -/
def keptShape (ks : List (Tm × Tm)) : Bool :=
  ks.all fun k => match k.1 with
    | .rop .sub (.var 2) (.lit c) => decide (8 ≤ c.toNat ∧ c.toNat ≤ 208)
    | _ => false

open Person.Conv.FastPath.Summary in
theorem kept_out_all {ks : List (Tm × Tm)} (hk : keptShape ks = true) {s : State} {w0 : Nat → Word}
    (hW : Person.ConvReorder.WB s w0) (hF : HeadF w0) :
    ∀ k ∈ ks, ∀ x, (x - k.1.W (Gen.entryEnv (M := NoCompiler.ISA.RV64.Rel.Lowered.mach) s)).toNat < 8 →
      ¬ InOut Person.ConvReorder.BCI.R w0 x := by
  intro k hk' x hx
  have := List.all_eq_true.1 hk k hk'
  split at this
  · rename_i c heq
    simp only [decide_eq_true_eq] at this
    rw [heq] at hx
    have e : (Tm.rop .sub (.var 2) (.lit c)).W (Gen.entryEnv (M := NoCompiler.ISA.RV64.Rel.Lowered.mach) s) =
        NoCompiler.ISA.RV64.Rel.Lowered.mach.reg s NoCompiler.ISA.RV64.Rel.Lowered.isa.sp - c := by
      simp [Tm.W, Tm.eval, V.W, evalR, Gen.entryEnv, Gen.regN]; rfl
    rw [e] at hx
    exact kept_out hW hF this.1 this.2 hx
  · cases this

theorem keptShape_L : keptShape Person.ConvReorder.BCI.keepL = true := by native_decide
theorem keptShape_R : keptShape Person.ConvReorder.BCI.keepR = true := by native_decide

/-- **The kept words avoid each side's write zone** (`outZoneT` on the block's numbers). -/
theorem wz_L {s : State} {w0 : Nat → Word} (hW : Person.ConvReorder.WB s w0) :
    ∀ k ∈ Person.ConvReorder.BCI.keepL, ∀ x, (x - k.1.W (Gen.entryEnv (M := NoCompiler.ISA.RV64.Rel.Lowered.mach) s)).toNat < 8 →
      ¬ Person.ConvReorder.BCI.R.left.WZ NoCompiler.ISA.RV64.Rel.Lowered.isa w0 x := by
  have hc : (Person.ConvReorder.BCI.keepL.all fun k => outZoneT (bindT Person.ConvReorder.BCI.bind 2) Person.ConvReorder.BCI.R.left.wz Person.ConvReorder.BCI.R.left.wzh k.1 8) = true := by
    native_decide
  intro k hk x hx hw
  have := outZoneT_sound (List.all_eq_true.1 hc k hk) (Gen.entryEnv (M := NoCompiler.ISA.RV64.Rel.Lowered.mach) s) hx
  unfold Spec.WZ at hw; rw [sp_of_WB hW] at hw; exact this hw

theorem wz_R {s : State} {w0 : Nat → Word} (hW : Person.ConvReorder.WB s w0) :
    ∀ k ∈ Person.ConvReorder.BCI.keepR, ∀ x, (x - k.1.W (Gen.entryEnv (M := NoCompiler.ISA.RV64.Rel.Lowered.mach) s)).toNat < 8 →
      ¬ Person.ConvReorder.BCI.R.right.WZ NoCompiler.ISA.RV64.Rel.Lowered.isa w0 x := by
  have hc : (Person.ConvReorder.BCI.keepR.all fun k => outZoneT (bindT Person.ConvReorder.BCI.bind 2) Person.ConvReorder.BCI.R.right.wz Person.ConvReorder.BCI.R.right.wzh k.1 8) = true := by
    native_decide
  intro k hk x hx hw
  have := outZoneT_sound (List.all_eq_true.1 hc k hk) (Gen.entryEnv (M := NoCompiler.ISA.RV64.Rel.Lowered.mach) s) hx
  unfold Spec.WZ at hw; rw [sp_of_WB hW] at hw; exact this hw

/-- Words read their values while memory outside a region they avoid is unchanged. -/
theorem kept_stable {ks : List (Tm × Tm)} {ρ : Env} {Out : Word → Prop} {a b : State}
    (hd : ∀ k ∈ ks, ∀ x, (x - k.1.W ρ).toNat < 8 → ¬ Out x)
    (ha : ∀ k ∈ ks, readLE a.mem (k.1.W ρ) 8 = (k.2.W ρ).toNat)
    (hf : ∀ x, ¬ Out x → b.mem x = a.mem x) :
    ∀ k ∈ ks, readLE b.mem (k.1.W ρ) 8 = (k.2.W ρ).toNat := by
  intro k hk
  rw [← ha k hk]
  exact Machine.readLE_congr fun i hi => hf _ (hd k hk _ (by
    rw [show k.1.W ρ + BitVec.ofNat 64 i - k.1.W ρ = BitVec.ofNat 64 i by bv_omega, BitVec.toNat_ofNat]
    exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) hi))

/-- Runs without an `ecall` keep `x0`'s slot and the trace. -/
theorem aux_steps {c : Code} {D : Dom} (hne : ∀ u, inDom D u → c.instr u.pc ≠ some .ecall)
    {s t : State} (h : Core.Steps (stepOf c) (inDom D) s t) : t.regs 0 = s.regs 0 ∧ t.trace = s.trace := by
  induction h with
  | refl => exact ⟨rfl, rfl⟩
  | step hd hs _ ih =>
    cases hs with
    | exec _ _ _ he => obtain ⟨a, b, -⟩ := NoCompiler.ISA.RV64.Rel.Replacement.Context.exec_aux he; exact ⟨ih.1.trans a, ih.2.trans b⟩
    | sys _ hi _ _ => exact absurd hi (hne _ hd)

theorem aux_run {c : Code} {D : Dom} (hne : ∀ u, inDom D u → c.instr u.pc ≠ some .ecall)
    {s t : State} (h : Core.Run (stepOf c) (inDom D) s t) : t.regs 0 = s.regs 0 ∧ t.trace = s.trace := by
  induction h with
  | done => exact ⟨rfl, rfl⟩
  | step hd hs _ ih =>
    cases hs with
    | exec _ _ _ he => obtain ⟨a, b, -⟩ := NoCompiler.ISA.RV64.Rel.Replacement.Context.exec_aux he; exact ⟨ih.1.trans a, ih.2.trans b⟩
    | sys _ hi _ _ => exact absurd hi (hne _ hd)

/-- No instruction of `c` writes `r` (a scan of its words). -/
def noDst (c : Code) (r : NoCompiler.Reg) : Bool :=
  c.words.toList.all fun w => match decode w with
    | some i => instrDst i != some r
    | none => true

theorem noDst_sound {c : Code} {r : NoCompiler.Reg} (h : noDst c r = true) {p : Word} {i : Instr}
    (hi : c.instr p = some i) : instrDst i ≠ some r := by
  unfold Code.instr Code.fetch at hi
  obtain ⟨w, hw, hd⟩ := Option.bind_eq_some_iff.1 hi
  simp only at hw
  split at hw
  · have hm : w ∈ c.words.toList := Array.mem_toList_iff.2 (Array.mem_of_getElem? hw)
    have := List.all_eq_true.1 h w hm
    rw [hd] at this
    simpa using this
  · cases hw

theorem keep_steps {c : Code} {D : Dom} {r : NoCompiler.Reg} (hn : noDst c r = true)
    (hne : ∀ u, inDom D u → c.instr u.pc ≠ some .ecall)
    {s t : State} (h : Core.Steps (stepOf c) (inDom D) s t) : t.reg r = s.reg r := by
  induction h with
  | refl => rfl
  | step hd hs _ ih =>
    cases hs with
    | exec _ hi _ he => exact ih.trans (exec_reg_other he (noDst_sound hn hi))
    | sys _ hi _ _ => exact absurd hi (hne _ hd)

theorem keep_run {c : Code} {D : Dom} {r : NoCompiler.Reg} (hn : noDst c r = true)
    (hne : ∀ u, inDom D u → c.instr u.pc ≠ some .ecall)
    {s t : State} (h : Core.Run (stepOf c) (inDom D) s t) : t.reg r = s.reg r := by
  induction h with
  | done => rfl
  | step hd hs _ ih =>
    cases hs with
    | exec _ hi _ he => exact ih.trans (exec_reg_other he (noDst_sound hn hi))
    | sys _ hi _ _ => exact absurd hi (hne _ hd)

theorem noDst_gp_L : noDst cLc 3 = true := by native_decide
theorem noDst_tp_L : noDst cLc 4 = true := by native_decide
theorem noDst_gp_R : noDst cRc 3 = true := by native_decide
theorem noDst_tp_R : noDst cRc 4 = true := by native_decide

/-- The registers `Vret` observes are compared at the returns (`keepE`), or `x0`, or gp/tp (unwritten). -/
theorem vret_keep : ∀ q : NoCompiler.Reg, Person.Program.Replacement.HotExit.Vret (some q) = true →
    q ∈ Person.ConvReorder.keepE ∨ q = 0 ∨ q = 3 ∨ q = 4 := by native_decide

open NoCompiler.Rel.Gen (FinalFrom) in
/-- **The returns' agreement is the region's observation**: `FinalFrom` (`keepE`, 2400 bytes below
    the entry `sp`) on two runs from `s` without an `ecall` gives `ObsC` for `Vret` and 2400. -/
theorem obs_of_final {Pr : (Word → Prop) → State → Prop} {s l' r' : State}
    (hL : l'.regs 0 = s.regs 0 ∧ l'.trace = s.trace) (hR : r'.regs 0 = s.regs 0 ∧ r'.trace = s.trace)
    (hgt : ∀ q : NoCompiler.Reg, q = 3 ∨ q = 4 → l'.reg q = s.reg q ∧ r'.reg q = s.reg q)
    (hf : FinalFrom (M := NoCompiler.ISA.RV64.Rel.Lowered.mach) Person.ConvReorder.keepE NoCompiler.ISA.RV64.Rel.Lowered.isa [] 2400 s l' r' s.mem) :
    ObsC Pr Person.Program.Replacement.HotExit.Vret 2400 s l' r' := by
  intro Z l _ _ ag
  obtain ⟨pc, liveL, liveR, regs, mem, -, -⟩ := hf
  have hsp : l.reg Reg.sp = s.reg Reg.sp := ag.reg (some Reg.sp) rfl
  refine ⟨fun r hr => ?_, fun _ _ => rfl, fun x hx => ?_, pc, ?_⟩
  · cases r with
    | none => rfl
    | some q =>
      rcases vret_keep q hr with hk | h0 | hg
      · have e := regs q (by simpa using hk)
        simpa [NoCompiler.ISA.RV64.Rel.Lowered.mach, Rel.regN, NoCompiler.ISA.RV64.Lowering.view] using e
      · subst h0; simp [NoCompiler.ISA.RV64.Lowering.view, NoCompiler.ISA.RV64.State.reg]
      · have e := hgt q hg
        show l'.reg q = r'.reg q
        rw [e.1, e.2]
  · refine mem x (fun hz => hx ?_) rfl
    have e : NoCompiler.ISA.RV64.Rel.Lowered.mach.reg s NoCompiler.ISA.RV64.Rel.Lowered.isa.sp = l.reg Reg.sp := by
      rw [hsp]; simp [NoCompiler.ISA.RV64.Rel.Lowered.mach, Rel.regN, NoCompiler.ISA.RV64.Rel.Lowered.isa]
    rw [e] at hz; exact hz
  · show (l'.regs 0, l'.trace, l'.exit) = (r'.regs 0, r'.trace, r'.exit)
    rw [hL.1, hL.2, hR.1, hR.2, show l'.exit = none from liveL, show r'.exit = none from liveR]

end Person.Conv.FastPath.Kept
