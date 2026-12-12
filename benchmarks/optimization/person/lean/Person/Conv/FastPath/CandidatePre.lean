import Person.Conv.FinalImage
import Person.Generated.Typed.ConvBody
import NoCompiler.Typed.CapFacts
import Person.Conv.Guard.Spec
import NoCompiler.ISA.RV64.Rel.Replacement.Congr
open NoCompiler.ISA.RV64

/-! # The body's precondition at the patch's hand-over

The patch (`nc_conv_patch`) calls the body (`nc_conv_body`) with conv's arguments: `a0`–`a6` as
at conv's entry, `sp` 96 lower, and the three stack arguments copied to the new `sp`
(`ConvPatchEnd.EndFacts`). The body's signature has conv's capabilities and argument registers;
it differs in the stack it uses (2288 bytes) and in its entry constraint, which adds the guard's
facts (`8 ∣ D`, `2 ∣ OD`, ...) and their consequences.

`pre_body` carries conv's precondition (σL at the entry `s`) to the body's at the hand-over
state `u`, under the valuation with `sa` 96 lower. The type checker does not check this call
(a callee with stack arguments), so this is the call rule for it, by hand: the stack-argument
capability is the only one that moves; every other one keeps its variables and lies outside the
112 bytes the patch and the guard write. -/

namespace Person.Conv.FastPath.CandidatePre
open NoCompiler NoCompiler.Typed NoCompiler.Logic NoCompiler.ISA.RV64.Typed

abbrev σL : Sig := Person.Conv.FinalImage.σL
abbrev σB : Sig := Export.conv_body_rq_typed.sig_nc_conv_body

theorem caps_eq : σB.entryCaps = σL.entryCaps := by decide
theorem regs_eq : σB.inRegs = σL.inRegs := by decide

/-- The stack-argument capability (`sa |-> bytes[24] {0: b, 8: ω, 16: o}`), the eighth. -/
def cSA : Cap := σL.entryCaps[7]'(by decide)

theorem cSA_mem : cSA ∈ σL.entryCaps := List.getElem_mem _
theorem cSA_excl : cSA.exclusive = false := by native_decide
/-- Every other capability leaves `sa` (variable 7) alone. -/
theorem vars_other : ∀ c ∈ σL.entryCaps, c ≠ cSA → 7 ∉ c.vars := by native_decide

/-- The valuation at the hand-over: `sa` 96 lower. -/
def shift (ι : Val) : Val := fun x => if x = 7 then ι 7 - 96 else ι x

theorem shift_other {ι : Val} {x : Nat} (h : x ≠ 7) : shift ι x = ι x := by simp [shift, h]

theorem other_congr (T : TokEnv) {ι : Val} {F : TokFp} {c : Cap} (hc : c ∈ σL.entryCaps)
    (hne : c ≠ cSA) :
    (∀ x, c.fp ι F x ↔ c.fp (shift ι) F x) ∧ (∀ m, c.valid T ι F m ↔ c.valid T (shift ι) F m) :=
  Cap.congr_vars fun x hx => by
    have : x ≠ 7 := fun h => vars_other c hc hne (h ▸ hx)
    rw [shift_other this]

theorem cSA_eq : cSA = { guard := .tt, kind := .bytes { base := ⟨0, [(1, 7)]⟩, len := ⟨24, []⟩, mode := .ro, heap := false, fields := [⟨0, ⟨0, [(1, 8)]⟩, false, false⟩, ⟨8, ⟨0, [(1, 9)]⟩, false, false⟩, ⟨16, ⟨0, [(1, 10)]⟩, false, false⟩] } } := by
  native_decide

theorem inRegs_eq : σL.inRegs = [(10, ⟨0, [(1, 0)]⟩), (11, ⟨0, [(1, 1)]⟩), (12, ⟨0, [(1, 2)]⟩),
    (13, ⟨0, [(1, 3)]⟩), (14, ⟨0, [(1, 4)]⟩), (15, ⟨0, [(1, 5)]⟩), (16, ⟨0, [(1, 6)]⟩),
    (2, ⟨0, [(1, 7)]⟩)] := by native_decide
theorem stackL : σL.stack = 352 := by native_decide
theorem stackB : σB.stack = 2288 := by native_decide

/-- The 112 bytes below `sp` lie in conv's 352-byte stack region. -/
theorem zone_sub {s : State} {x : Word} (h : (Rel.zoneRegion (s.reg Reg.sp) 112).mem x) :
    (NoCompiler.ISA.RV64.Spec.stackRegion s 352).mem x := by
  simp only [Rel.zoneRegion, NoCompiler.ISA.RV64.Spec.stackRegion, Machine.Region.mem] at h ⊢
  bv_omega

/-- **The body's precondition at the hand-over.** -/
theorem pre_body (T : TokEnv) {ι : Val} {F : TokFp} {s u : State}
    (hpre : σL.Pre T ι F s)
    (hlay : ∀ c ∈ σL.entryCaps, ∀ x, c.fp ι F x → ¬ (NoCompiler.ISA.RV64.Spec.stackRegion s 2384).mem x)
    (hspLo : 2384 ≤ (s.reg Reg.sp).toNat) (hspHi : (s.reg Reg.sp).toNat ≤ 2 ^ 60)
    (hD8 : 8 ≤ ι 13) (hD : ι 13 % 8 = 0) (hOD : ι 14 % 2 = 0) (hOD2 : 2 ≤ ι 14)
    (husp : u.reg Reg.sp = s.reg Reg.sp + (0#64 - 96#64))
    (hargs : ∀ i, i < 7 → Rel.regN u (10 + i) = Rel.regN s (10 + i))
    (hframe : ∀ x, ¬ (Rel.zoneRegion (s.reg Reg.sp) 112).mem x → u.mem x = s.mem x)
    (hstk : ∀ k ∈ [0, 8, 16], NoCompiler.loadVal .ld u.mem (u.reg Reg.sp + BitVec.ofNat 64 k) =
      NoCompiler.loadVal .ld s.mem (s.reg Reg.sp + BitVec.ofNat 64 k)) :
    σB.Pre T (shift ι) F u := by
  obtain ⟨hregs, hw, hval, hsep, hstack, hsz⟩ := hpre
  rw [stackL] at hstack
  have hSA := hval cSA cSA_mem
  rw [cSA_eq] at hSA
  simp [Cap.valid, Constr.holds, Constr.eval, Cap.Field.holds, IExpr.eval, HasInt] at hSA
  obtain ⟨h0, h24, ⟨ha0, hf0⟩, ⟨-, hf8⟩, -, hf16⟩ := hSA
  have hr2 := hregs (2, ⟨0, [(1, 7)]⟩) (by rw [inRegs_eq]; decide)
  simp [HasInt, IExpr.eval] at hr2
  change ((s.reg Reg.sp).toNat : Int) % _ = _ at hr2
  have hlt := (s.reg Reg.sp).isLt
  have h7 : ι 7 = ((s.reg Reg.sp).toNat : Int) := by omega
  have hu : (u.reg Reg.sp).toNat = (s.reg Reg.sp).toNat - 96 := by rw [husp]; bv_omega
  have hlt' := (u.reg Reg.sp).isLt
  have huw : BitVec.ofInt 64 (ι 7 - 96) = u.reg Reg.sp := by
    apply BitVec.eq_of_toNat_eq
    rw [hu, BitVec.toNat_ofInt, h7]
    omega
  -- the other capabilities' footprints miss the 112 bytes the patch and the guard write
  have hsame : ∀ c ∈ σL.entryCaps, ∀ x, c.fp ι F x → s.mem x = u.mem x := fun c hc x hx =>
    (hframe x fun hz => hstack c hc x hx (zone_sub hz)).symm
  have fpSA : ∀ x, cSA.fp (shift ι) F x → (x - u.reg Reg.sp).toNat < 24 := by
    intro x hx
    rw [cSA_eq] at hx
    simp [Cap.fp, Cap.regions, BytesCap.region, IExpr.eval, Constr.eval, shift,
      Machine.Region.mem] at hx
    rw [← huw]; exact hx
  unfold Sig.Pre
  rw [caps_eq]
  refine ⟨?regs, ?wh, ?valid, ?sep, ?stk, ?sz⟩
  case regs =>
    rw [regs_eq, inRegs_eq]
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have e : u.reg 10 = s.reg 10 := hargs 0 (by decide)
      have h := hregs (10, ⟨0, [(1, 0)]⟩) (by rw [inRegs_eq]; decide)
      show HasInt (shift ι) (u.reg 10) ⟨0, [(1, 0)]⟩
      rw [e]; simpa [HasInt, IExpr.eval, shift] using h
    · have e : u.reg 11 = s.reg 11 := hargs 1 (by decide)
      have h := hregs (11, ⟨0, [(1, 1)]⟩) (by rw [inRegs_eq]; decide)
      show HasInt (shift ι) (u.reg 11) ⟨0, [(1, 1)]⟩
      rw [e]; simpa [HasInt, IExpr.eval, shift] using h
    · have e : u.reg 12 = s.reg 12 := hargs 2 (by decide)
      have h := hregs (12, ⟨0, [(1, 2)]⟩) (by rw [inRegs_eq]; decide)
      show HasInt (shift ι) (u.reg 12) ⟨0, [(1, 2)]⟩
      rw [e]; simpa [HasInt, IExpr.eval, shift] using h
    · have e : u.reg 13 = s.reg 13 := hargs 3 (by decide)
      have h := hregs (13, ⟨0, [(1, 3)]⟩) (by rw [inRegs_eq]; decide)
      show HasInt (shift ι) (u.reg 13) ⟨0, [(1, 3)]⟩
      rw [e]; simpa [HasInt, IExpr.eval, shift] using h
    · have e : u.reg 14 = s.reg 14 := hargs 4 (by decide)
      have h := hregs (14, ⟨0, [(1, 4)]⟩) (by rw [inRegs_eq]; decide)
      show HasInt (shift ι) (u.reg 14) ⟨0, [(1, 4)]⟩
      rw [e]; simpa [HasInt, IExpr.eval, shift] using h
    · have e : u.reg 15 = s.reg 15 := hargs 5 (by decide)
      have h := hregs (15, ⟨0, [(1, 5)]⟩) (by rw [inRegs_eq]; decide)
      show HasInt (shift ι) (u.reg 15) ⟨0, [(1, 5)]⟩
      rw [e]; simpa [HasInt, IExpr.eval, shift] using h
    · have e : u.reg 16 = s.reg 16 := hargs 6 (by decide)
      have h := hregs (16, ⟨0, [(1, 6)]⟩) (by rw [inRegs_eq]; decide)
      show HasInt (shift ι) (u.reg 16) ⟨0, [(1, 6)]⟩
      rw [e]; simpa [HasInt, IExpr.eval, shift] using h
    · show HasInt (shift ι) (u.reg 2) ⟨0, [(1, 7)]⟩
      simp only [HasInt, IExpr.eval, shift]
      simp
      change ((u.reg Reg.sp).toNat : Int) % _ = _
      rw [hu]; omega
  case wh =>
    have hw' := hw
    simp [σL, Person.Conv.FinalImage.σL, Export.conv_orig_rq_typed.sig_conv_orig, Constr.holds,
      Constr.eval, IExpr.eval] at hw'
    simp [σB, Export.conv_body_rq_typed.sig_nc_conv_body, Constr.holds, Constr.eval, IExpr.eval,
      shift]
    obtain ⟨a0, a1, a2, a3, a5, a8, a9, ⟨h11a, h11b⟩, ⟨h12a, h12b⟩, ⟨-, h13b⟩, ⟨-, h14b⟩, m15, m16,
      m17, m18, b15, b16, b17, b18, -⟩ := hw'
    have p15 : 1 ≤ ι 15 := by
      rw [m15]; have := Int.mul_le_mul (show (1 : Int) ≤ ι 11 by omega) (show (1 : Int) ≤ ι 12 by omega)
        (by omega) (by omega); simpa using this
    have p16 : ι 13 ≤ ι 16 := by
      rw [m16]; have := Int.mul_le_mul_of_nonneg_right p15 (show (0 : Int) ≤ ι 13 by omega)
      simpa using this
    have p17 : 2 * ι 13 ≤ ι 17 := by
      rw [m17]; exact Int.mul_le_mul_of_nonneg_right hOD2 (by omega)
    have p18 : 2 ≤ ι 18 := by
      rw [m18]; have := Int.mul_le_mul p15 hOD2 (by omega) (by omega); simpa using this
    exact ⟨a0, a1, a2, a3, a5, a8, a9, ⟨h11a, h11b⟩, ⟨h12a, h12b⟩, ⟨by omega, h13b⟩, hD, hOD,
      ⟨by omega, h14b⟩, m15, m16, m17, m18, ⟨by omega, b15⟩, ⟨by omega, b16⟩, ⟨by omega, b17⟩,
      ⟨by omega, b18⟩, by omega⟩
  case valid =>
    intro c hc
    by_cases hne : c = cSA
    · subst hne
      rw [cSA_eq]
      simp [Cap.valid, Constr.holds, Constr.eval, Cap.Field.holds, IExpr.eval, HasInt, shift]
      have hl := (s.reg Reg.sp).isLt
      have addr : ∀ (k : Nat) (x : Int), k ≤ 16 → x = ι 7 + k →
          BitVec.ofInt 64 x = s.reg Reg.sp + BitVec.ofNat 64 k := by
        intro k x hk hx
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_ofInt, BitVec.toNat_add, BitVec.toNat_ofNat, hx, h7]
        omega
      have addrU : ∀ (k : Nat) (x : Int), k ≤ 16 → x = ι 7 - 96 + k →
          BitVec.ofInt 64 x = u.reg Reg.sp + BitVec.ofNat 64 k := by
        intro k x hk hx
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_ofInt, BitVec.toNat_add, BitVec.toNat_ofNat, hx, hu, h7]
        omega
      have rd : ∀ (k : Nat) (x y : Int), k ∈ [0, 8, 16] → x = ι 7 - 96 + k → y = ι 7 + k →
          read64 u.mem (BitVec.ofInt 64 x) = read64 s.mem (BitVec.ofInt 64 y) := by
        intro k x y hk hx hy
        have hk16 : k ≤ 16 := by simp at hk; omega
        rw [addrU k x hk16 hx, addr k y hk16 hy]
        exact hstk k hk
      refine ⟨by omega, by omega, ⟨by omega, ?_⟩, ⟨by omega, ?_⟩, by omega, ?_⟩
      · rw [rd 0 _ (ι 7) (by simp) (by simp) (by simp)]; exact hf0
      · rw [rd 8 _ (ι 7 + 8) (by simp) (by simp) (by simp)]; exact hf8
      · rw [rd 16 _ (ι 7 + 16) (by simp) (by simp) (by simp)]; exact hf16
    · exact ((other_congr T hc hne).2 u.mem).mp
        (Typed.CapW.valid_congr (k := 8) (by decide) (hval c hc) (hsame c hc))
  case sep =>
    intro i j hi hj hij hex x hxi hxj
    by_cases hci : σL.entryCaps[i] = cSA
    · rw [hci, cSA_excl] at hex; exact absurd hex (by decide)
    have hmi := List.getElem_mem hi
    have hxi' := ((other_congr T hmi hci).1 x).mpr hxi
    by_cases hcj : σL.entryCaps[j] = cSA
    · rw [hcj] at hxj
      apply hstack _ hmi x hxi'
      have h := fpSA x hxj
      simp only [NoCompiler.ISA.RV64.Spec.stackRegion, Machine.Region.mem]
      rw [husp] at h
      bv_omega
    · exact hsep i j hi hj hij hex x hxi' (((other_congr T (List.getElem_mem hj) hcj).1 x).mpr hxj)
  case stk =>
    rw [stackB]
    intro c hc x hx
    by_cases hne : c = cSA
    · subst hne
      have h := fpSA x hx
      simp only [NoCompiler.ISA.RV64.Spec.stackRegion, Machine.Region.mem]
      have := hu
      bv_omega
    · have h := hlay c hc x (((other_congr T hc hne).1 x).mpr hx)
      simp only [NoCompiler.ISA.RV64.Spec.stackRegion, Machine.Region.mem] at h ⊢
      rw [husp]
      bv_omega
  case sz => rw [stackB, hu]; omega

/-- The input shape (`a3`) and the filter shape (`a5`): their capabilities, with `D` (v13) and
    `OD` (v14) at offsets 16 and 4. -/
theorem c3_eq : σL.entryCaps[3]'(by decide) = { guard := .tt, kind := .bytes { base := ⟨0, [(1, 3)]⟩, len := ⟨24, []⟩, mode := .ro, heap := false, fields := [⟨4, ⟨1, []⟩, false, true⟩, ⟨8, ⟨0, [(1, 11)]⟩, false, true⟩, ⟨12, ⟨0, [(1, 12)]⟩, false, true⟩, ⟨16, ⟨0, [(1, 13)]⟩, false, true⟩] } } := by
  native_decide
theorem c5_eq : σL.entryCaps[5]'(by decide) = { guard := .tt, kind := .bytes { base := ⟨0, [(1, 5)]⟩, len := ⟨24, []⟩, mode := .ro, heap := false, fields := [⟨4, ⟨0, [(1, 14)]⟩, false, true⟩, ⟨8, ⟨1, []⟩, false, true⟩, ⟨12, ⟨1, []⟩, false, true⟩, ⟨16, ⟨0, [(1, 13)]⟩, false, true⟩] } } := by
  native_decide

/-- A 4-byte field of a capability at register `r`'s base: the word there is the variable. -/
theorem field32 {ι : Val} {s : State} {r : Nat} {v : Nat} {off : Nat} (hr : r < 32)
    (hreg : ((s.reg ⟨r, hr⟩).toNat : Int) % 2 ^ 64 = ι v % 2 ^ 64) (h0 : 0 ≤ ι v)
    (hlen : ι v + 24 ≤ 2 ^ 64) (hoff : off ≤ 20)
    {t : Nat} (hf : ((readLE s.mem (BitVec.ofInt 64 (ι v + off)) 4 : Nat) : Int) % 2 ^ 32 = ι t % 2 ^ 32)
    (ht0 : 0 ≤ ι t) (ht : ι t < 2 ^ 31) :
    ((Person.ConvGuard.r32 s.mem (Rel.regN s r + BitVec.ofNat 64 off)).toNat : Int) = ι t := by
  have hl := (s.reg ⟨r, hr⟩).isLt
  have ha : BitVec.ofInt 64 (ι v + off) = Rel.regN s r + BitVec.ofNat 64 off := by
    apply BitVec.eq_of_toNat_eq
    simp only [Rel.regN, hr, dite_true]
    rw [BitVec.toNat_ofInt, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  rw [ha] at hf
  simp only [Person.ConvGuard.r32, BitVec.toNat_ofNat]
  omega

/-- **The guard's facts in conv's valuation**: `D` (v13) a positive multiple of 8, `OD` (v14) of
    2. -/
theorem guard_iota (T : TokEnv) {ι : Val} {F : TokFp} {s : State} (hpre : σL.Pre T ι F s)
    (hg : Person.ConvGuard.Guard s) :
    8 ≤ ι 13 ∧ ι 13 % 8 = 0 ∧ ι 14 % 2 = 0 ∧ 2 ≤ ι 14 := by
  obtain ⟨hregs, hw, hval, -⟩ := hpre
  have sp := (Person.ConvGuard.spec_of_guard s hg).bounds
  simp [σL, Person.Conv.FinalImage.σL, Export.conv_orig_rq_typed.sig_conv_orig, Constr.holds,
    Constr.eval, IExpr.eval] at hw
  obtain ⟨-, -, -, -, -, -, -, -, -, ⟨h13a, h13b⟩, ⟨h14a, h14b⟩, -⟩ := hw
  have h3 := hval _ (List.getElem_mem (show 3 < σL.entryCaps.length by decide))
  rw [c3_eq] at h3
  simp [Cap.valid, Constr.holds, Constr.eval, Cap.Field.holds, IExpr.eval] at h3
  have h5 := hval _ (List.getElem_mem (show 5 < σL.entryCaps.length by decide))
  rw [c5_eq] at h5
  simp [Cap.valid, Constr.holds, Constr.eval, Cap.Field.holds, IExpr.eval] at h5
  have r13 := hregs (13, ⟨0, [(1, 3)]⟩) (by rw [inRegs_eq]; decide)
  have r15 := hregs (15, ⟨0, [(1, 5)]⟩) (by rw [inRegs_eq]; decide)
  simp [HasInt, IExpr.eval] at r13 r15
  obtain ⟨a0, a24, -, -, -, -, hlo13, hhi13, hf13⟩ := h3
  obtain ⟨b0, b24, ⟨-, hlo14, hhi14, hf14⟩, -⟩ := h5
  have eD : (Person.ConvGuard.D s : Int) = ι 13 :=
    field32 (r := 13) (by decide) r13 a0 a24 (by decide) hf13 (by omega) hhi13
  have eOD : (Person.ConvGuard.OD s : Int) = ι 14 :=
    field32 (r := 15) (by decide) r15 b0 b24 (by decide) hf14 (by omega) hhi14
  obtain ⟨-, -, -, -, d1, -, d8, o1, -, o2⟩ := sp
  omega

/-- A capability's footprint is readable under the signature's permission. -/
theorem fp_readable (σ : Sig) (T : TokEnv) {ι : Val} {F : TokFp} {s : State} {c : Cap}
    (hc : c ∈ σ.entryCaps) {x : Word} (hx : c.fp ι F x) :
    ((σ.spec T).perm (ι, F) s).readable x := by
  obtain ⟨r, hr, hm⟩ := hx
  refine ⟨r, ?_, hm⟩
  simp only [NoCompiler.ISA.RV64.Spec.perm, Sig.spec, Sig.readRegions, Sig.writeRegions, List.mem_append,
    List.mem_flatMap, List.mem_filter]
  cases h : c.exclusive
  · exact .inl ⟨c, ⟨hc, by simp [h]⟩, hr⟩
  · exact .inr (.inl ⟨c, ⟨hc, h⟩, hr⟩)

/-- conv's precondition at a state equal but for memory in `Z`, which no capability reaches. -/
theorem pre_agz (T : TokEnv) {ι : Val} {F : TokFp} {Z : Word → Prop} {l s : State}
    (hp : σL.Pre T ι F l) (hz : ∀ c ∈ σL.entryCaps, ∀ x, c.fp ι F x → ¬ Z x)
    (ag : NoCompiler.ISA.RV64.Rel.Replacement.Congr.AgZ Z l s) : σL.Pre T ι F s := by
  obtain ⟨hregs, hw, hval, hsep, hstack, hsz⟩ := hp
  have hreg : ∀ r, l.reg r = s.reg r := fun r => by simpa [NoCompiler.ISA.RV64.Lowering.view] using ag.reg r rfl
  have hmem : ∀ x, ¬ Z x → l.mem x = s.mem x := fun x hx => by
    simpa [NoCompiler.ISA.RV64.Lowering.view] using ag.mem x hx
  have hst : ∀ n, NoCompiler.ISA.RV64.Spec.stackRegion s n = NoCompiler.ISA.RV64.Spec.stackRegion l n := fun n => by
    simp [NoCompiler.ISA.RV64.Spec.stackRegion, hreg]
  refine ⟨fun p hp => (hreg p.1) ▸ hregs p hp, hw, fun c hc => ?_, hsep, fun c hc x hx => ?_, ?_⟩
  · exact Typed.CapW.valid_congr (k := 8) (by decide) (hval c hc)
      (fun x hx => hmem x (hz c hc x hx))
  · rw [hst]; exact hstack c hc x hx
  · rw [← hreg]; exact hsz

end Person.Conv.FastPath.CandidatePre