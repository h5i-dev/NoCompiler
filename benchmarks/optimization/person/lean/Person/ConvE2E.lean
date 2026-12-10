import Person.ConvCodes
import Person.ConvCompose
import Person.ConvFast
import Person.ConvBlock
import Person.ConvSummary
import Person.ConvPreL
import Person.ConvHotExit
import Person.ConvHotFalseGen
import Person.ConvHotFalse
import Person.ConvEpi
import Person.ConvPlug

/-!
# ConvPerChannel: the end-to-end assembly (hand route)

`hot_patch`'s fast path `hfast` from the chain
`ReorderCert.sound` → `same_of_reorder` → `regionEqVZ_of_same` → `fastEquiv_of_regionEqVZ`,
over the codes of `Person.ConvCodes`. Every part not proved yet is a named hypothesis, so that
each finished part plugs in:

* tool-checked (route ①, listed with the image scans): the bodies' typing `hmL`/`hmR`
  (`Typed.Meets` over `Drc` at the entry);
* open: `hck` (the reorder certificate's check), `hpreL`/`hpreR` (the typing's preconditions at
  the entry), `hheads` (both preludes to the loop heads), `hepi` (exits to the returns), `hret`,
  `hexit`/`hexs` (the region's exits), and `hot_patch`'s and `rq_on_conv`'s own hypotheses.
-/
set_option maxRecDepth 100000

namespace Person.ConvE2E
open NoCompiler NoCompiler.Shared NoCompiler.Rel NoCompiler.Rel.Replace NoCompiler.Rel.ReplaceMixed
open NoCompiler.Rel.ReplaceCtxRV64 (stepOf SysEnv)
open NoCompiler.Rel.ReplaceCongrRV64 (AgZ)
open NoCompiler.Rel.Reorder
open Person.ConvCodes (cLc cRc)
open Person.ConvHotGen.Elf (imgL imgR Drc Dc)
open Person.ConvCompose

abbrev ec : Word := 0x8d3e8#64

/-- The starts the same-start equivalence covers: those agreeing outside `Z` with an entry state
    satisfying `Pr`. -/
def Qc (Pr : (Word → Prop) → State → Prop) (s : State) : Prop :=
  ∃ Z l, Entry Drc ec l ∧ Pr Z l ∧ AgZ Z l s

/-- What the ends must satisfy: the region statement's agreement, for every such entry state. -/
def ObsC (Pr : (Word → Prop) → State → Prop) (V : RV64.Lower.Reg → Bool) (N : Nat)
    (s s' r' : State) : Prop :=
  ∀ Z l, Entry Drc ec l → Pr Z l → AgZ Z l s →
    MAgree V (fun _ => true) (fun x => (Spec.stackRegion l N).mem x)
      (RV64.Lower.view s') (RV64.Lower.view r')

/-- Each side's write zone lies in the zone (`zoneR_mono` on the block's numbers). -/
theorem hwL_bci : ∀ w0 x, Person.ConvReorder.BCI.R.left.WZ Lowered.isa w0 x → Person.ConvReorder.BCI.R.left.Z Lowered.isa w0 x :=
  fun _ _ h => zoneR_mono (by native_decide) (by native_decide) (by native_decide) h

theorem hwR_bci : ∀ w0 x, Person.ConvReorder.BCI.R.right.WZ Lowered.isa w0 x → Person.ConvReorder.BCI.R.left.Z Lowered.isa w0 x :=
  fun _ _ h => zoneR_mono (by native_decide) (by native_decide) (by native_decide) h

/-- L's prelude: from the region's entry to the head (pre-l.cert). -/
abbrev preL0 : Option Spec := Person.ConvReorder.BCI.preL.map Person.ConvReorder.BCI.R.left.asPre

/-- R's prelude: V's, from `nc_conv_body` after its prologue. -/
abbrev preR0 : Option Spec := Person.ConvReorder.BCI.preR.map Person.ConvReorder.BCI.R.right.asPre

/-- The kept frame words (`BCI.keepL`): each reads its saved value (over the entry registers). -/
def KeptL (s u : State) : Prop := ∀ k ∈ Person.ConvReorder.BCI.keepL,
  readLE u.mem (k.1.W (Gen.entryEnv (M := Lowered.mach) s)) 8 = (k.2.W (Gen.entryEnv (M := Lowered.mach) s)).toNat

def KeptR (s v : State) : Prop := ∀ k ∈ Person.ConvReorder.BCI.keepR,
  readLE v.mem (k.1.W (Gen.entryEnv (M := Lowered.mach) s)) 8 = (k.2.W (Gen.entryEnv (M := Lowered.mach) s)).toNat

/-- The block's `sp` is its `bind` term over the entry registers. -/
theorem sp_of_WB {s : State} {w0 : Nat → Word} (hW : Person.ConvReorder.WB s w0) :
    w0 Lowered.isa.sp = (bindT Person.ConvReorder.BCI.bind 2).W (Gen.entryEnv (M := Lowered.mach) s) := by
  rw [hW.1, Person.ConvReorder.bindT_sp]; simp [Gen.entryEnv, Gen.regN]; rfl

/-- The left head's register-only facts at a block valuation. -/
def HeadF (w0 : Nat → Word) : Prop :=
  ∀ f ∈ Person.ConvReorder.BCI.R.left.C.facts, Tm.pure 32 f = true → f.B (env0 w0) = true

theorem headF_of_inv : ∀ w0 N u, Person.ConvReorder.BCI.R.left.Inv (M := Lowered.mach) Lowered.isa w0 N 0 u → HeadF w0 := by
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
    (hx : (x - (Lowered.mach.reg s Lowered.isa.sp - c)).toNat < 8) :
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
  have hs2 : w0 2 = Lowered.mach.reg s Lowered.isa.sp - 0x950#64 := hW.1
  generalize w0 3 * w0 4 * w0 30 = L at *
  generalize w0 29 = O at *
  generalize Lowered.mach.reg s Lowered.isa.sp = sp0 at *
  generalize w0 2 = b at *
  bv_omega

/-- The kept words of `ks`: each `entry sp − c` with 8 ≤ c ≤ 208. -/
def keptShape (ks : List (Tm × Tm)) : Bool :=
  ks.all fun k => match k.1 with
    | .rop .sub (.var 2) (.lit c) => decide (8 ≤ c.toNat ∧ c.toNat ≤ 208)
    | _ => false

open Person.ConvSummary in
theorem kept_out_all {ks : List (Tm × Tm)} (hk : keptShape ks = true) {s : State} {w0 : Nat → Word}
    (hW : Person.ConvReorder.WB s w0) (hF : HeadF w0) :
    ∀ k ∈ ks, ∀ x, (x - k.1.W (Gen.entryEnv (M := Lowered.mach) s)).toNat < 8 →
      ¬ InOut Person.ConvReorder.BCI.R w0 x := by
  intro k hk' x hx
  have := List.all_eq_true.1 hk k hk'
  split at this
  · rename_i c heq
    simp only [decide_eq_true_eq] at this
    rw [heq] at hx
    have e : (Tm.rop .sub (.var 2) (.lit c)).W (Gen.entryEnv (M := Lowered.mach) s) =
        Lowered.mach.reg s Lowered.isa.sp - c := by
      simp [Tm.W, Tm.eval, V.W, evalR, Gen.entryEnv, Gen.regN]; rfl
    rw [e] at hx
    exact kept_out hW hF this.1 this.2 hx
  · cases this

theorem keptShape_L : keptShape Person.ConvReorder.BCI.keepL = true := by native_decide
theorem keptShape_R : keptShape Person.ConvReorder.BCI.keepR = true := by native_decide

/-- **The kept words avoid each side's write zone** (`outZoneT` on the block's numbers). -/
theorem wz_L {s : State} {w0 : Nat → Word} (hW : Person.ConvReorder.WB s w0) :
    ∀ k ∈ Person.ConvReorder.BCI.keepL, ∀ x, (x - k.1.W (Gen.entryEnv (M := Lowered.mach) s)).toNat < 8 →
      ¬ Person.ConvReorder.BCI.R.left.WZ Lowered.isa w0 x := by
  have hc : (Person.ConvReorder.BCI.keepL.all fun k => outZoneT (bindT Person.ConvReorder.BCI.bind 2) Person.ConvReorder.BCI.R.left.wz Person.ConvReorder.BCI.R.left.wzh k.1 8) = true := by
    native_decide
  intro k hk x hx hw
  have := outZoneT_sound (List.all_eq_true.1 hc k hk) (Gen.entryEnv (M := Lowered.mach) s) hx
  unfold Spec.WZ at hw; rw [sp_of_WB hW] at hw; exact this hw

theorem wz_R {s : State} {w0 : Nat → Word} (hW : Person.ConvReorder.WB s w0) :
    ∀ k ∈ Person.ConvReorder.BCI.keepR, ∀ x, (x - k.1.W (Gen.entryEnv (M := Lowered.mach) s)).toNat < 8 →
      ¬ Person.ConvReorder.BCI.R.right.WZ Lowered.isa w0 x := by
  have hc : (Person.ConvReorder.BCI.keepR.all fun k => outZoneT (bindT Person.ConvReorder.BCI.bind 2) Person.ConvReorder.BCI.R.right.wz Person.ConvReorder.BCI.R.right.wzh k.1 8) = true := by
    native_decide
  intro k hk x hx hw
  have := outZoneT_sound (List.all_eq_true.1 hc k hk) (Gen.entryEnv (M := Lowered.mach) s) hx
  unfold Spec.WZ at hw; rw [sp_of_WB hW] at hw; exact this hw

/-- Words read their values while memory outside a region they avoid is unchanged. -/
theorem kept_stable {ks : List (Tm × Tm)} {ρ : Env} {Out : Word → Prop} {a b : State}
    (hd : ∀ k ∈ ks, ∀ x, (x - k.1.W ρ).toNat < 8 → ¬ Out x)
    (ha : ∀ k ∈ ks, readLE a.mem (k.1.W ρ) 8 = (k.2.W ρ).toNat)
    (hf : ∀ x, ¬ Out x → b.mem x = a.mem x) :
    ∀ k ∈ ks, readLE b.mem (k.1.W ρ) 8 = (k.2.W ρ).toNat := by
  intro k hk
  rw [← ha k hk]
  exact Shared.readLE_congr fun i hi => hf _ (hd k hk _ (by
    rw [show k.1.W ρ + BitVec.ofNat 64 i - k.1.W ρ = BitVec.ofNat 64 i by bv_omega, BitVec.toNat_ofNat]
    exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) hi))

open Person.ConvSummary in
/-- **The region statement from the summaries** (the block's certificate `BCI.R`: `RCI` with exit
    cuts and write zones). -/
theorem regionEq_sums {Pr : (Word → Prop) → State → Prop} {V : RV64.Lower.Reg → Bool} {N : Nat}
    {T : Typed.TokEnv} {σL σR : Typed.Sig} {FL FR : (Nat → Word) → (Word → NoCompiler.Byte) → Nat → NoCompiler.Byte}
    {dec : Path → Tm → Option Bool}
    (hmL : Typed.Meets cLc Drc ec T σL) (hmR : Typed.Meets cRc Drc ec T σR)
    (hpreL : ∀ Z l, Entry Drc ec l → Pr Z l →
      ∃ a, (σL.spec T).pre a l ∧ ∀ y, ((σL.spec T).perm a l).readable y → ¬ Z y)
    (hpreR : ∀ s, Qc Pr s → Entry Drc ec s ∧ ∃ a, (σR.spec T).pre a s)
    (sumL : SideSum Person.ConvReorder.BCI.R Person.ConvReorder.BCI.R.left cLc Drc FL)
    (sumR : SideSum Person.ConvReorder.BCI.R Person.ConvReorder.BCI.R.right cRc Drc FR)
    (cmp : ∀ w0 N u0 (v0 : State), Person.ConvReorder.BCI.R.left.Inv (M := Lowered.mach) Lowered.isa w0 N 0 u0 →
      (∀ x, ¬ Person.ConvReorder.BCI.R.left.Z Lowered.isa w0 x → u0.mem x = v0.mem x) →
      ∀ i, i < (Person.ConvReorder.BCI.R.len.W (env0 w0)).toNat → FL w0 u0.mem i = FR w0 v0.mem i)
    (hwL : ∀ w0 x, Person.ConvReorder.BCI.R.left.WZ Lowered.isa w0 x → Person.ConvReorder.BCI.R.left.Z Lowered.isa w0 x)
    (hwR : ∀ w0 x, Person.ConvReorder.BCI.R.right.WZ Lowered.isa w0 x → Person.ConvReorder.BCI.R.left.Z Lowered.isa w0 x)
    (hdec : DecSound dec)
    (hpR : Person.ConvReorder.BCI.R.right.PreOk Lowered.isa dec Person.ConvReorder.BCI.R.left.zone Person.ConvReorder.BCI.R.left.zoneHi cRc Drc preR0)
    (hs : ∀ s, Qc Pr s → ∀ s' r', Core.Run (stepOf cLc) (inDom Drc) s s' →
      Core.Run (stepOf cRc) (inDom Drc) s r' → ∃ w0 u v, Person.ConvReorder.WB s w0 ∧
        Core.Steps (stepOf cLc) (inDom Drc) s u ∧ Core.Run (stepOf cLc) (inDom Drc) u s' ∧
        Person.ConvReorder.BCI.R.left.Start Lowered.mach Lowered.isa w0 u preL0 ∧ KeptL s u ∧
        (∀ x, ¬ Person.ConvReorder.BCI.R.left.Z Lowered.isa w0 x → u.mem x = s.mem x) ∧
        Core.Steps (stepOf cRc) (inDom Drc) s v ∧ Core.Run (stepOf cRc) (inDom Drc) v r' ∧
        Person.ConvReorder.BCI.R.right.Start Lowered.mach Lowered.isa w0 v preR0 ∧ KeptR s v ∧
        ∀ x, ¬ Person.ConvReorder.BCI.R.left.Z Lowered.isa w0 x → v.mem x = s.mem x)
    (hepi : ∀ s w0 uE vE, Qc Pr s → Person.ConvReorder.WB s w0 →
      Person.ConvReorder.BCI.R.left.Exit (M := Lowered.mach) Lowered.isa w0 uE →
      Person.ConvReorder.BCI.R.right.Exit (M := Lowered.mach) Lowered.isa w0 vE →
      (∀ x, ¬ Person.ConvReorder.BCI.R.left.Z Lowered.isa w0 x → uE.mem x = vE.mem x) →
      KeptL s uE → KeptR s vE → Core.Steps (stepOf cLc) (inDom Drc) s uE → Core.Steps (stepOf cRc) (inDom Drc) s vE →
      ∀ l' r', Core.Run (stepOf cLc) (inDom Drc) uE l' → Core.Run (stepOf cRc) (inDom Drc) vE r' →
        ObsC Pr V N s l' r') :
    RegionEqVZ cLc cRc Drc ec Pr V N := by
  refine regionEqVZ_of_same Person.ConvCodes.hneL
    (fun Z l he hp => hexL_of_meets hmL he (hpreL Z l he hp)) ?_
  intro Z l s he hp ag s' run
  let KL : State → State → Prop := fun s u => Qc Pr s → KeptL s u
  let KR : State → State → Prop := fun s v => Qc Pr s → KeptR s v
  have hKL : ∀ s w0 a b, Person.ConvReorder.WB s w0 → HeadF w0 → KL s a → (∀ x, ¬ InOut Person.ConvReorder.BCI.R w0 x →
      ¬ Person.ConvReorder.BCI.R.left.WZ Lowered.isa w0 x → b.mem x = a.mem x) → KL s b :=
    fun s w0 a b hw hF ka hf hq => kept_stable (Out := fun x => InOut Person.ConvReorder.BCI.R w0 x ∨
        Person.ConvReorder.BCI.R.left.WZ Lowered.isa w0 x)
      (fun k hk x hx h => h.elim (kept_out_all keptShape_L hw hF k hk x hx) (wz_L hw k hk x hx)) (ka hq)
      (fun x hx => hf x (fun h => hx (.inl h)) (fun h => hx (.inr h)))
  have hKR : ∀ s w0 a b, Person.ConvReorder.WB s w0 → HeadF w0 → KR s a → (∀ x, ¬ InOut Person.ConvReorder.BCI.R w0 x →
      ¬ Person.ConvReorder.BCI.R.right.WZ Lowered.isa w0 x → b.mem x = a.mem x) → KR s b :=
    fun s w0 a b hw hF ka hf hq => kept_stable (Out := fun x => InOut Person.ConvReorder.BCI.R w0 x ∨
        Person.ConvReorder.BCI.R.right.WZ Lowered.isa w0 x)
      (fun k hk x hx h => h.elim (kept_out_all keptShape_R hw hF k hk x hx) (wz_R hw k hk x hx)) (ka hq)
      (fun x hx => hf x (fun h => hx (.inl h)) (fun h => hx (.inr h)))
  have hKLz : ∀ s w0 a b, Person.ConvReorder.WB s w0 → KL s a →
      (∀ x, ¬ Person.ConvReorder.BCI.R.left.WZ Lowered.isa w0 x → b.mem x = a.mem x) → KL s b :=
    fun s w0 a b hw ka hf hq => kept_stable (Out := fun x => Person.ConvReorder.BCI.R.left.WZ Lowered.isa w0 x)
      (fun k hk x hx => wz_L hw k hk x hx) (ka hq) hf
  have hKRz : ∀ s w0 a b, Person.ConvReorder.WB s w0 → KR s a →
      (∀ x, ¬ Person.ConvReorder.BCI.R.right.WZ Lowered.isa w0 x → b.mem x = a.mem x) → KR s b :=
    fun s w0 a b hw ka hf hq => kept_stable (Out := fun x => Person.ConvReorder.BCI.R.right.WZ Lowered.isa w0 x)
      (fun k hk x hx => wz_R hw k hk x hx) (ka hq) hf
  obtain ⟨r', hr, ho⟩ := same_of_nestSem (nest_of_sums _ sumL sumR cmp hwL hwR) (Qc Pr)
    Person.ConvReorder.WB KL KR HeadF headF_of_inv (ObsC Pr V N)
    (fun s hq => hexR_of_meets hmR (hpreR s hq).1 (hpreR s hq).2)
    (heads_of_preludes (Qc Pr) Person.ConvReorder.WB KL KR hdec (preL := preL0) trivial hpR
      (fun _ h => Gen.callsOk_nil (by cases h)) (fun _ h => Gen.callsOk_nil (by cases h; rfl))
      (fun s hq s' r' rL rR =>
        let ⟨w0, u, v, hw, a, b, c, d, e, f, g, h, i, j⟩ := hs s hq s' r' rL rR
        ⟨w0, u, v, hw, a, b, c, fun _ => d, e, f, g, h, fun _ => i, j⟩)
      hKLz hKRz)
    hKL hKR (fun s w0 uE vE hq hw a b c kl kr => hepi s w0 uE vE hq hw a b c (kl hq) (kr hq))
    s ⟨Z, l, he, hp, ag⟩ s' run
  exact ⟨r', hr, ho Z l he hp ag⟩

/-- Runs without an `ecall` keep `x0`'s slot and the trace. -/
theorem aux_steps {c : Code} {D : Dom} (hne : ∀ u, inDom D u → c.instr u.pc ≠ some .ecall)
    {s t : State} (h : Core.Steps (stepOf c) (inDom D) s t) : t.regs 0 = s.regs 0 ∧ t.trace = s.trace := by
  induction h with
  | refl => exact ⟨rfl, rfl⟩
  | step hd hs _ ih =>
    cases hs with
    | exec _ _ _ he => obtain ⟨a, b, -⟩ := ReplaceCtxRV64.exec_aux he; exact ⟨ih.1.trans a, ih.2.trans b⟩
    | sys _ hi _ _ => exact absurd hi (hne _ hd)

theorem aux_run {c : Code} {D : Dom} (hne : ∀ u, inDom D u → c.instr u.pc ≠ some .ecall)
    {s t : State} (h : Core.Run (stepOf c) (inDom D) s t) : t.regs 0 = s.regs 0 ∧ t.trace = s.trace := by
  induction h with
  | done => exact ⟨rfl, rfl⟩
  | step hd hs _ ih =>
    cases hs with
    | exec _ _ _ he => obtain ⟨a, b, -⟩ := ReplaceCtxRV64.exec_aux he; exact ⟨ih.1.trans a, ih.2.trans b⟩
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
theorem vret_keep : ∀ q : NoCompiler.Reg, Person.ConvHotExit.Vret (some q) = true →
    q ∈ Person.ConvReorder.keepE ∨ q = 0 ∨ q = 3 ∨ q = 4 := by native_decide

open NoCompiler.Rel.Gen (FinalFrom) in
/-- **The returns' agreement is the region's observation**: `FinalFrom` (`keepE`, 2400 bytes below
    the entry `sp`) on two runs from `s` without an `ecall` gives `ObsC` for `Vret` and 2400. -/
theorem obs_of_final {Pr : (Word → Prop) → State → Prop} {s l' r' : State}
    (hL : l'.regs 0 = s.regs 0 ∧ l'.trace = s.trace) (hR : r'.regs 0 = s.regs 0 ∧ r'.trace = s.trace)
    (hgt : ∀ q : NoCompiler.Reg, q = 3 ∨ q = 4 → l'.reg q = s.reg q ∧ r'.reg q = s.reg q)
    (hf : FinalFrom (M := Lowered.mach) Person.ConvReorder.keepE Lowered.isa [] 2400 s l' r' s.mem) :
    ObsC Pr Person.ConvHotExit.Vret 2400 s l' r' := by
  intro Z l _ _ ag
  obtain ⟨pc, liveL, liveR, regs, mem, -, -⟩ := hf
  have hsp : l.reg Reg.sp = s.reg Reg.sp := ag.reg (some Reg.sp) rfl
  refine ⟨fun r hr => ?_, fun _ _ => rfl, fun x hx => ?_, pc, ?_⟩
  · cases r with
    | none => rfl
    | some q =>
      rcases vret_keep q hr with hk | h0 | hg
      · have e := regs q (by simpa using hk)
        simpa [Lowered.mach, Rel.regN, RV64.Lower.view] using e
      · subst h0; simp [RV64.Lower.view, State.reg]
      · have e := hgt q hg
        show l'.reg q = r'.reg q
        rw [e.1, e.2]
  · refine mem x (fun hz => hx ?_) rfl
    have e : Lowered.mach.reg s Lowered.isa.sp = l.reg Reg.sp := by
      rw [hsp]; simp [Lowered.mach, Rel.regN, Lowered.isa]
    rw [e] at hz; exact hz
  · show (l'.regs 0, l'.trace, l'.exit) = (r'.regs 0, r'.trace, r'.exit)
    rw [hL.1, hL.2, hR.1, hR.2, show l'.exit = none from liveL, show r'.exit = none from liveR]

open NoCompiler.Rel.Gen (FinalFrom) in
/-- **`hepi` from the epilogue segment** (`Person.ConvReorder.epi_final`): the segment's check, the
    return address outside the region (`hra`); the kept words at the exits come with the exits. -/
theorem hepi_of {Pr : (Word → Prop) → State → Prop}
    (hC : Person.ConvReorder.epiCheck = true)
    (hra : ∀ s, Qc Pr s → ¬ Lowered.mach.inDom Drc (Lowered.mach.retPc (Lowered.mach.reg s Lowered.isa.ra)) ∧
      Lowered.mach.retOk (Lowered.mach.reg s Lowered.isa.ra)) :
    ∀ s w0 uE vE, Qc Pr s → Person.ConvReorder.WB s w0 →
      Person.ConvReorder.BCI.R.left.Exit (M := Lowered.mach) Lowered.isa w0 uE →
      Person.ConvReorder.BCI.R.right.Exit (M := Lowered.mach) Lowered.isa w0 vE →
      (∀ x, ¬ Person.ConvReorder.BCI.R.left.Z Lowered.isa w0 x → uE.mem x = vE.mem x) →
      KeptL s uE → KeptR s vE → Core.Steps (stepOf cLc) (inDom Drc) s uE → Core.Steps (stepOf cRc) (inDom Drc) s vE →
      ∀ l' r', Core.Run (stepOf cLc) (inDom Drc) uE l' → Core.Run (stepOf cRc) (inDom Drc) vE r' →
        ObsC Pr Person.ConvHotExit.Vret 2400 s l' r' := by
  intro s w0 uE vE hq hw hEL hER hrel kL kR pL pR l' r' rL rR
  have hk1 := fun k hk => keep_exit (kL k hk) (fun _ _ => rfl)
  have hk2 := fun k hk => keep_exit (kR k hk) (fun _ _ => rfl)
  have a1 := aux_steps Person.ConvCodes.hneL pL
  have a2 := aux_run Person.ConvCodes.hneL rL
  have b1 := aux_steps Person.ConvCodes.hneR pR
  have b2 := aux_run Person.ConvCodes.hneR rR
  have gt : ∀ q : NoCompiler.Reg, q = 3 ∨ q = 4 → l'.reg q = s.reg q ∧ r'.reg q = s.reg q := by
    rintro q (rfl | rfl)
    · exact ⟨(keep_run noDst_gp_L Person.ConvCodes.hneL rL).trans (keep_steps noDst_gp_L Person.ConvCodes.hneL pL),
        (keep_run noDst_gp_R Person.ConvCodes.hneR rR).trans (keep_steps noDst_gp_R Person.ConvCodes.hneR pR)⟩
    · exact ⟨(keep_run noDst_tp_L Person.ConvCodes.hneL rL).trans (keep_steps noDst_tp_L Person.ConvCodes.hneL pL),
        (keep_run noDst_tp_R Person.ConvCodes.hneR rR).trans (keep_steps noDst_tp_R Person.ConvCodes.hneR pR)⟩
  exact obs_of_final ⟨a2.1.trans a1.1, a2.2.trans a1.2⟩ ⟨b2.1.trans b1.1, b2.2.trans b1.2⟩ gt
    (Person.ConvReorder.epi_final hC hw (hra s hq).1 (hra s hq).2 hEL hER hrel hk1 hk2 pL pR rL rR)

/-! ## The heads and the epilogue on the block route

One run of the general checker over the whole region, with the reorder block `BCI` at the heads
cut (`checkWithBlocks`): the outer certificate `X` takes both sides from the entry to the block's
start, the block runs the loops to its exit cuts, and `X` goes on to the returns, where the
default final check compares the kept registers and the memory (`final_obs`). This replaces
`same_of_reorder`'s `hheads`/`hepi`. Named: the outer check `hckX`, the block's links (`hlkB`),
the entry link `hentryX` (an entry state gives the checker's start: `Ctx`, `Rep`, `X.pre`) and
`hobs` (the final check's agreement is the region statement's). -/

open NoCompiler.Rel.Gen in
/-- **The region statement from one block-route checker run.** -/
theorem regionEq_blocks {Pr : (Word → Prop) → State → Prop} {V : RV64.Lower.Reg → Bool} {N : Nat}
    {T : Typed.TokEnv} {σL σR : Typed.Sig} {dec : Path → Tm → Option Bool}
    (X : Cert) (keep : List Reg)
    -- tool-checked: the bodies' typing
    (hmL : Typed.Meets cLc Drc ec T σL) (hmR : Typed.Meets cRc Drc ec T σR)
    (hpreL : ∀ Z l, Entry Drc ec l → Pr Z l →
      ∃ a, (σL.spec T).pre a l ∧ ∀ y, ((σL.spec T).perm a l).readable y → ¬ Z y)
    (hpreR : ∀ s, Qc Pr s → Entry Drc ec s ∧ ∃ a, (σR.spec T).pre a s)
    (hdec : DecSound dec)
    (hckX : checkWithBlocks Lowered.isa dec (defaultChecks Lowered.isa dec keep X) (fun _ _ p => p)
      cLc Drc cRc Drc X (entrySide ec) (entrySide ec) [Person.ConvReorder.BCI] = true)
    (hlkB : Person.ConvReorder.BCI.R.LinksOk Lowered.isa)
    (hentryX : ∀ Z l s, Entry Drc ec l → Pr Z l → AgZ Z l s →
      ∃ ρ, Ctx (M := Lowered.mach) Lowered.isa ρ s Drc Drc X.entryMemR s.mem ∧
        Rep Lowered.mach Lowered.isa.ra ρ (entrySide ec) s ∧ (factsPath X.pre).Holds ρ)
    (hobs : ∀ Z l s s' r', Entry Drc ec l → Pr Z l → AgZ Z l s →
      FinalFrom (M := Lowered.mach) keep Lowered.isa X.outs X.zone s s' r' s.mem →
      MAgree V (fun _ => true) (fun x => (Spec.stackRegion l N).mem x)
        (RV64.Lower.view s') (RV64.Lower.view r')) :
    RegionEqVZ cLc cRc Drc ec Pr V N := by
  refine regionEqVZ_of_same Person.ConvCodes.hneL
    (fun Z l he hp => hexL_of_meets hmL he (hpreL Z l he hp)) ?_
  intro Z l s he hp ag s' run
  have hq : Qc Pr s := ⟨Z, l, he, hp, ag⟩
  obtain ⟨r', runR, -⟩ := Core.Exec.run (hexR_of_meets hmR (hpreR s hq).1 (hpreR s hq).2)
  obtain ⟨ρ, ctx, rep, pre⟩ := hentryX Z l s he hp ag
  have fin : FinalFrom (M := Lowered.mach) keep Lowered.isa X.outs X.zone s s' r' s.mem :=
    checkWithBlocks_sound Lowered.sym hdec hckX
      (fun B hB => by simp only [List.mem_singleton] at hB; subst hB; exact hlkB)
      (fun _ _ _ _ h => h) ctx rep rep rfl rfl pre
      (fun _ _ _ _ _ _ path checked ctx left right hpc _ => by
        obtain ⟨regs, memory⟩ := Bool.and_eq_true_iff.mp checked
        exact final_obs Lowered.sym hdec path rfl regs memory ctx left right hpc)
      run runR
  exact ⟨r', runR, hobs Z l s s' r' he hp ag fin⟩

/-! ## `hot_patch`'s fast path -/

section
open NoCompiler.Rel.RV64Mixed (Image)
open NoCompiler.Rel.ReplaceMixedElf
open Person.ConvHotGen.Elf (elfL Z)
open Person.ConvHotGen.HotScans (K S)

/-- **`hfast` from the chain**, in `hot_patch`'s form (guard `G` on the integer state). -/
theorem hfast_chain (E : SysEnv) {inL : Deployment.Linux.Input} {chL : Deployment.LinuxRV64.Choice}
    {fp : NoCompiler.Reg → Word} {Prc : (Word → Prop) → State → Prop} {G : State → Prop}
    {V : RV64.Lower.Reg → Bool} {N : Nat}
    (h : RegionEqVZ cLc cRc Drc ec (fun Z s => Prc Z s ∧ G s) V N)
    (hret : ∀ s, Entry Dc ec s → Prc Z s → ¬ Drc.mem (s.reg Reg.ra))
    (hexit : ExitHyp E imgL fullDom (initM elfL inL chL fp) Drc K V)
    (hexs : ExitStackHyp E imgL fullDom (initM elfL inL chL fp) Drc ec N S) :
    ∀ l r, ReachedM E imgL fullDom (initM elfL inL chL fp) l → Entry Dc ec l.integer →
      Prc Z l.integer → G l.integer → AgV (vAt K l.integer.pc) (zW Z S l) l r →
      ∀ l', Core.Run (stepM E imgL) (fun u => inDom Drc u.integer) l l' →
        ∃ r', Core.Run (stepM E imgR) (fun u => inDom Drc u.integer) r r' ∧
          AgV (vSt K l') (zW Z S l') l' r' :=
  Person.ConvFast.fastEquiv_of_regionEqVZ h Person.ConvCodes.bindL Person.ConvCodes.bindR
    (fun _ _ => fullDom_mem _) hret (by decide) (by native_decide) (by native_decide) hexit hexs

end

/-! ## End to end: person-orig refined by the file with both patches -/

section
open NoCompiler.Rel.RV64Mixed (Image)
open NoCompiler.Rel.ReplaceMixedElf
open NoCompiler.Rel.Replace.Safe (FaultFreeS TermS)
open Person.ConvHotGen.Elf (elfO elfL imgO Z Zp)
open Person.ConvHotGen.HotScans (K S Xd Xr Xj)
open Person.ConvHotTrans (elfB imgB elfC imgC Zq)
open Person.RqFastL4 (fnL obsV)

/-- The entry facts: the typed ones with `ra` outside the region (`PtRa`), the layout (`Hyp`). -/
abbrev PrcW (Pt : (Word → Prop) → State → Prop) : (Word → Prop) → State → Prop :=
  Person.ConvHot.Prc (Person.ConvHotExit.PtRa Pt)

/-- The guard's condition. -/
abbrev GW : State → Prop := Person.ConvGuard.Guard

open NoCompiler.Rel.Gen in
/-- The return address at the region's entry: outside the region (`PtRa`), 4-aligned (`hraA`). -/
theorem hra_of {Pt : (Word → Prop) → State → Prop} (hraA : ∀ Z s, Pt Z s → aligned (s.reg Reg.ra) 4) :
    ∀ s, Qc (fun Z s => PrcW Pt Z s ∧ GW s) s →
      ¬ Lowered.mach.inDom Drc (Lowered.mach.retPc (Lowered.mach.reg s Lowered.isa.ra)) ∧
      Lowered.mach.retOk (Lowered.mach.reg s Lowered.isa.ra) := by
  rintro s ⟨Z, l, -, ⟨⟨-, hpt, hd⟩, -⟩, ag⟩
  have e : Lowered.mach.reg s Lowered.isa.ra = l.reg Reg.ra := (ag.reg (some Reg.ra) rfl).symm
  rw [e]
  rw [Person.ConvHotFalseGen.drc_eq] at hd
  exact ⟨hd, hraA Z l hpt⟩

open NoCompiler.Rel.Gen (FinalFrom) in
/-- **ConvPerChannel and requant replaced, end to end**: every run of person-orig is matched by
    the file with both patches (`hot_patch`, then `rq_on_conv`, composed by `conv_rq_trans`), with
    `hot_patch`'s fast path from the chain (`regionEq_chain`, `hfast_chain`). Hypotheses: the
    bodies' typing (`hmL`, `hmR`) and the scans are tool-checked; the others are named, each to be
    discharged by its own proof. -/
theorem conv_e2e (E : SysEnv) {inL inR inC : Deployment.Linux.Input}
    {chL chR chC : Deployment.LinuxRV64.Choice}
    (h1 : Deployment.Linux.Coupled inL inR chL chR) (aux1 : chL.auxiliary = chR.auxiliary)
    (h2 : Deployment.Linux.Coupled inR inC chR chC) (aux2 : chR.auxiliary = chC.auxiliary)
    (fp : NoCompiler.Reg → Word) (Pt : (Word → Prop) → State → Prop)
    (foot : State → Word → Prop) (regs : State → List NoCompiler.Reg)
    (T : Typed.TokEnv) (σL σR : Typed.Sig)
    (fin : (Nat → Word) → (Word → NoCompiler.Byte) → Nat → BitVec 32 → BitVec 8) (D8 : (Nat → Word) → Nat)
    (dec : Path → Tm → Option Bool)
    (Tq : Typed.TokEnv) (Kq : DeadMap) (Jq : List Word)
    -- tool-checked: the bodies' typing and the scans
    (hmL : Typed.Meets cLc Drc ec T σL) (hmR : Typed.Meets cRc Drc ec T σR)
    (hdead : deadOkX imgL.fetch Dc K Xd = true)
    (hstack : stackOk imgL.fetch Dc K S Xr Xj = true)
    (hno : ∀ pc, Dc.mem pc → noEcall imgL.fetch pc = true)
    (hdeadq : deadOkXE imgB.fetch (ReplaceCtxRV64.regionDL fnL []) Kq Jq = true)
    (hinq : regionInOk imgC.fetch (ReplaceCtxRV64.regionDL fnL []) Kq obsV = true)
    -- the typing's preconditions at the entry (items 2, 3)
    (hpreL : ∀ Z l, Entry Drc ec l → (PrcW Pt Z l ∧ GW l) →
      ∃ a, (σL.spec T).pre a l ∧ ∀ y, ((σL.spec T).perm a l).readable y → ¬ Z y)
    (hpreR : ∀ s, Qc (fun Z s => PrcW Pt Z s ∧ GW s) s → Entry Drc ec s ∧ ∃ a, (σR.spec T).pre a s)
    -- the nest: each side's summary (V) and the comparison of the closed forms (V, item 1)
    {dcL : Path → Tm → Option Bool} (hdcL : DecSound dcL)
    (hckL : ({ Person.ConvReorder.BCI.R.left with hints := Person.ConvReorder.RC.hints } : Spec).check
      Lowered.isa dcL cLc Drc = true)
    {dvL : Path → Tm → Option Bool} (hdvL : DecSound dvL)
    (hvL : ({ Person.ConvReorder.BCI.R.left with hints := Person.ConvReorder.RC.hints } : Spec).visitOk
      Lowered.isa dvL Person.ConvReorder.RC.out Person.ConvReorder.RC.len Person.ConvReorder.RC.lim = true)
    (hvalL : ∀ w0 N u0 k u u', Person.ConvReorder.BCI.R.left.Inv (M := Lowered.mach) Lowered.isa w0 N 0 u0 →
      Person.ConvReorder.BCI.R.left.Inv (M := Lowered.mach) Lowered.isa w0 N k u →
      (({ Person.ConvReorder.BCI.R.left with hints := Person.ConvReorder.RC.hints } : Spec).toSide
        Lowered.mach Lowered.isa dcL cLc Drc w0 N).Seg k u u' →
      (∀ y, ¬ (y - Person.ConvReorder.RC.out.W (env0 w0)).toNat < (Person.ConvReorder.RC.len.W (env0 w0)).toNat →
        ¬ Person.ConvReorder.BCI.R.left.WZ Lowered.isa w0 y → u.mem y = u0.mem y) →
      ∀ x ∈ Person.ConvReorder.BCI.R.left.addrs Lowered.mach u, u'.mem x = Person.ConvPlug.FAL fin D8 w0 u0.mem x)
    {dcR : Path → Tm → Option Bool} (hdcR : DecSound dcR)
    (hckR : ({ Person.ConvReorder.BCI.R.right with hints := Person.ConvReorder.RC.hints } : Spec).check
      Lowered.isa dcR cRc Drc = true)
    {dvR : Path → Tm → Option Bool} (hdvR : DecSound dvR)
    (hvR : ({ Person.ConvReorder.BCI.R.right with hints := Person.ConvReorder.RC.hints } : Spec).visitOk
      Lowered.isa dvR Person.ConvReorder.RC.out Person.ConvReorder.RC.len Person.ConvReorder.RC.lim = true)
    (hvalR : ∀ w0 N u0 k u u', Person.ConvReorder.BCI.R.right.Inv (M := Lowered.mach) Lowered.isa w0 N 0 u0 →
      Person.ConvReorder.BCI.R.right.Inv (M := Lowered.mach) Lowered.isa w0 N k u →
      (({ Person.ConvReorder.BCI.R.right with hints := Person.ConvReorder.RC.hints } : Spec).toSide
        Lowered.mach Lowered.isa dcR cRc Drc w0 N).Seg k u u' →
      (∀ y, ¬ (y - Person.ConvReorder.RC.out.W (env0 w0)).toNat < (Person.ConvReorder.RC.len.W (env0 w0)).toNat →
        ¬ Person.ConvReorder.BCI.R.right.WZ Lowered.isa w0 y → u.mem y = u0.mem y) →
      ∀ x ∈ Person.ConvReorder.BCI.R.right.addrs Lowered.mach u, u'.mem x = Person.ConvPlug.FAR fin D8 w0 u0.mem x)
    -- the comparison (ConvCmp.cmp): D = 8·D8 ≤ 256, and R's closed form reads only outside the zone
    (hD8 : ∀ w0 N u0, Person.ConvReorder.BCI.R.left.Inv (M := Lowered.mach) Lowered.isa w0 N 0 u0 → 8 * D8 w0 ≤ 256)
    (hread : ∀ w0 N u0 (v0 : State), Person.ConvReorder.BCI.R.left.Inv (M := Lowered.mach) Lowered.isa w0 N 0 u0 →
      (∀ x, ¬ Person.ConvReorder.BCI.R.left.Z Lowered.isa w0 x → u0.mem x = v0.mem x) →
      ∀ i, i < (Person.ConvReorder.BCI.R.len.W (env0 w0)).toNat →
        Person.ConvCmp.FR (fin w0 u0.mem) u0.mem (w0 14) (w0 16) (D8 w0) (w0 30).toNat i =
          Person.ConvCmp.FR (fin w0 v0.mem) v0.mem (w0 14) (w0 16) (D8 w0) (w0 30).toNat i)
    -- the preludes (item 4): both checked (L: pre-l.cert, W; R: BCI.preR, V), L's start at the
    -- entry (the entry link), R's entry segment (wrapper, guard true, nc_conv_body's prologue)
    (hdec : DecSound dec)
    (hpR : Person.ConvReorder.BCI.R.right.PreOk Lowered.isa dec Person.ConvReorder.BCI.R.left.zone Person.ConvReorder.BCI.R.left.zoneHi cRc Drc preR0)
    (hs : ∀ s, Qc (fun Z s => PrcW Pt Z s ∧ GW s) s → ∀ s' r', Core.Run (stepOf cLc) (inDom Drc) s s' →
      Core.Run (stepOf cRc) (inDom Drc) s r' → ∃ w0 u v, Person.ConvReorder.WB s w0 ∧
        Core.Steps (stepOf cLc) (inDom Drc) s u ∧ Core.Run (stepOf cLc) (inDom Drc) u s' ∧
        Person.ConvReorder.BCI.R.left.Start Lowered.mach Lowered.isa w0 u preL0 ∧ KeptL s u ∧
        (∀ x, ¬ Person.ConvReorder.BCI.R.left.Z Lowered.isa w0 x → u.mem x = s.mem x) ∧
        Core.Steps (stepOf cRc) (inDom Drc) s v ∧ Core.Run (stepOf cRc) (inDom Drc) v r' ∧
        Person.ConvReorder.BCI.R.right.Start Lowered.mach Lowered.isa w0 v preR0 ∧ KeptR s v ∧
        ∀ x, ¬ Person.ConvReorder.BCI.R.left.Z Lowered.isa w0 x → v.mem x = s.mem x)
    -- the exits to the returns (item 5): the epilogue segment from the block's exit cut
    -- (Person.ConvReorder.epiCheck), the return address, the kept words
    (hraA : ∀ Z s, Pt Z s → aligned (s.reg Reg.ra) 4)
    -- the region's exits (R's ConvHotExit): H-ret and H-retsp of the original program
    (hrets : Person.ConvHotExit.ExitRetHyp E imgL fullDom (initM elfL inL chL fp) Person.ConvHot.Drc
      Person.ConvHotGen.HotScans.rets)
    (hretsp : RetSpHyp E imgL fullDom (initM elfL inL chL fp) Person.ConvHot.Drc Person.ConvHot.ec
      Person.ConvHotGen.HotScans.rets)
    -- the guard false (R's guardFalseM_of): entry facts, two dead/stack-map facts at the guard's
    -- return, no re-entry of the hot region
    (hZ : ∀ y : Word, Z y → y.toNat < 0x10f000)
    (hspPt : ∀ s, Person.ConvHotExit.PtRa Pt Z s → Person.ConvGuard.SpHigh s)
    (hK1 : ∀ x : NoCompiler.Reg, x ≠ 0 → vAt K 0x8d3ec#64 (some x) = true → x ∈ Person.ConvGuard.certAlI.outs)
    (hS1 : ∀ (s : State) (x : Word), (Spec.stackRegion s 104).mem x →
      inWin (wAt S 0x8d3ec#64) ((Person.ConvGuard.stepA s).reg Reg.sp) x)
    (hnore : ∀ lk : RV64Mixed.State, lk.integer.pc = 0x8d3ec#64 →
      ∀ u, ReachedM E imgL Person.ConvHot.Drc lk u → inP Person.ConvHot.Drc u →
        ¬ Person.ConvHot.Dc.mem u.integer.pc)
    -- the original program's (hot_patch)
    (hphdr : PhdrHyp E imgO imgL Zp (initM elfO inL chL fp) (initM elfL inL chL fp))
    (hsafe : FaultFreeS (stepM E imgL) (inP fullDom) (initM elfL inL chL fp))
    (hterm : TermS (stepM E imgL) (inP fullDom) (initM elfL inL chL fp))
    (hcfi : CfiHyp E imgL fullDom (initM elfL inL chL fp) Dc ec)
    (hentry : EntryHypE E imgL fullDom (initM elfL inL chL fp) Dc ec (PrcW Pt) Z)
    (hmiss : MissHypM E imgL fullDom (initM elfL inL chL fp) [] Z)
    (hjump : DeadJumpHyp E imgL fullDom (initM elfL inL chL fp) K Xd)
    (hrd : DeadStackReadHyp E imgL fullDom (initM elfL inL chL fp) S Xr)
    (hjs : DeadStackJumpHyp E imgL fullDom (initM elfL inL chL fp) S Xj)
    (hloc : EnvRegs E foot regs) (hsm : SysMissHyp E imgL fullDom (initM elfL inL chL fp) foot Z)
    (hsd : SysDeadHyp E imgL fullDom (initM elfL inL chL fp) regs K)
    (hss : SysStackHyp E imgL fullDom (initM elfL inL chL fp) foot S)
    -- the conv-patched program's (rq_on_conv)
    (qsafe : FaultFreeS (stepM E imgB) (inP fullDom) (initM elfB inR chR fp))
    (qterm : TermS (stepM E imgB) (inP fullDom) (initM elfB inR chR fp))
    (qcfi : CfiHyp E imgB fullDom (initM elfB inR chR fp) (ReplaceCtxRV64.regionDL fnL []) fnL.entry)
    (qentry : EntryHypM E imgB fullDom (initM elfB inR chR fp) fnL Tq)
    (qmiss : MissHypM E imgB fullDom (initM elfB inR chR fp) (ReplaceCtxRV64.regionDL fnL []) Zq)
    (qjump : DeadJumpHyp E imgB fullDom (initM elfB inR chR fp) Kq Jq)
    (qexit : ExitHyp E imgB fullDom (initM elfB inR chR fp) (ReplaceCtxRV64.regionDL fnL []) Kq obsV)
    (qsys : SysHypV E imgB imgC fullDom (initM elfB inR chR fp) Zq Kq) :
    ∃ gs : List (SegW E imgL imgR fullDom (initM elfL inL chL fp) Z K S),
      Core.TotalRefine (stepM E imgO) (stepM E imgC) (inP fullDom) (inP fullDom)
        (fun a c => ∃ b, (∃ l, AgM Zp a l ∧ InvMW E imgL fullDom (initM elfL inL chL fp) Z K S gs l b) ∧
          InvV E imgB fullDom (initM elfB inR chR fp) (ReplaceCtxRV64.regionDL fnL []) fnL.entry Zq Kq b c)
        (initM elfO inL chL fp) (initM elfC inC chC fp) := by
  have hreg := regionEq_sums (V := Person.ConvHotExit.Vret) (N := 2400) hmL hmR hpreL hpreR
    (Person.ConvPlug.sum_of_side _ cLc Drc hdcL hckL (Gen.callsOk_nil rfl) hdvL hvL _ hvalL)
    (Person.ConvPlug.sum_of_side _ cRc Drc hdcR hckR (Gen.callsOk_nil rfl) hdvR hvR _ hvalR)
    (Person.ConvPlug.cmp_plug fin D8 hD8 hread) hwL_bci hwR_bci hdec hpR hs (hepi_of Person.ConvReorder.epi_check (hra_of hraA))
  have hexit := Person.ConvHotExit.hexit hrets
  have hexs := Person.ConvHotExit.hexs_2400 hretsp
  rw [Person.ConvHotFalseGen.drc_eq] at hexit hexs
  have hfast := hfast_chain E hreg
    (fun s _ h => by rw [← Person.ConvHotFalseGen.drc_eq]; exact Person.ConvHotExit.hret_of s h)
    hexit hexs
  have hgf := Person.ConvHot.guardFalseM_of E imgL imgR (initM elfL inL chL fp) Z K S
    (Person.ConvHotExit.PtRa Pt) hZ hspPt Person.ConvCodes.bindI Person.ConvCodes.bindA
    Person.ConvCodes.bindJump (by native_decide) (by native_decide) hK1 hS1 (fun lk h _ => hnore lk h)
    (fun pc h1 h2 => Person.ConvHotGen.Elf.hfetch pc (by rwa [Person.ConvHotFalseGen.dc_eq] at h1))
  have hfalse := Person.ConvHotFalseGen.hfalse_of E (initM elfL inL chL fp) Z K S
    (Person.ConvHotExit.PtRa Pt) hgf
  obtain ⟨-, -, -, gs, hr⟩ := Person.ConvHotGen.Elf.hot_patch E h1 aux1 fp (PrcW Pt)
    Person.ConvHot.GuardM foot regs hdead hstack hno hfast hfalse hphdr hsafe hterm hcfi hentry hmiss
    hjump hrd hjs hloc hsm hsd hss
  exact ⟨gs, Person.ConvHotTrans.conv_rq_trans E hr
    (Person.ConvHotTrans.rq_on_conv E h2 aux2 fp Tq Kq Jq hdeadq hinq qsafe qterm qcfi qentry qmiss
      qjump qexit qsys)⟩
end

#print axioms conv_e2e

end Person.ConvE2E
