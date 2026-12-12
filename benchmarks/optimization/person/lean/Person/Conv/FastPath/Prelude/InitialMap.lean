import Person.Conv.FastPath.Prelude.ReplayEndpoints
import Person.Generated.Replay.Right
import NoCompiler.Machine.Memory.Frame
import Person.Conv.FastPath.Prelude.InitialMapRows
import NoCompiler.Core.ReplaySummary
open NoCompiler.ISA.RV64
open NoCompiler.ISA.RV64.Rel

set_option maxHeartbeats 3000000
set_option maxRecDepth 12000
namespace Person.Conv.FastPath.Prelude.InitialMap
open NoCompiler NoCompiler.Rel NoCompiler.Rel.Gen NoCompiler.ISA.RV64.Rel.Gen NoCompiler.Rel.Reorder
open Person.Fast Person.Fast.PersonFullUse Person.Fast.PersonEndpointUse
open Person.Conv.FinalImage (cRcF)
open Person.ConvHot (Drc)
open Person.Generated.Replay.Right (replaySpec)

/-- The pack map as `DataR` records it. Its filter facts (`F + 2 * n <=u Sp`, no wrap to `F + 2 * n`)
    are a placement order; `J` replaces them (below). -/
abbrev J0 : MapSpec := replaySpec.maps[0]'(by decide)

/-- The pack map: `J0` with the filter's facts weakened to `factFilter` (the filter's first `2n`
    bytes wholly below `Sp` or wholly above the 2384-byte stack window) and `factNoWrap` (no wrap up
    to its last byte), written here by hand (`conv/cert/map-facts.lines` keeps the placement order). Only the prelude and the repack
    edge establish these facts; no other check of `DataR` uses them. -/
abbrev J : MapSpec :=
  { J0 with C := { J0.C with facts := J0.C.facts.take 3 ++
    [Person.Conv.FastPath.Prelude.InitialMapRows.factFilter, Person.Conv.FastPath.Prelude.InitialMapRows.factNoWrap] } }
abbrev IM := mach cRcF
abbrev II := isa RRepackStep.code
abbrev step := NoCompiler.ISA.RV64.Rel.Replacement.Context.stepOf cRcF
abbrev inside := inDom Drc
abbrev Prefix := Core.ReplayPrefixOn step inside inside
abbrev Summary := Core.ReplaySummaryOn step inside inside

/-- The map with the filter below the stack window, and above it: `MapSpec.hOut` asks each load
    on one side of the buffer, so each case is checked separately. -/
def Jb : MapSpec :=
  { J with C := { J.C with facts := J0.C.facts.take 3 ++ [Person.Conv.FastPath.Prelude.InitialMapRows.factBelow,
    Person.Conv.FastPath.Prelude.InitialMapRows.factNoWrapB] } }
def Ja : MapSpec :=
  { J with C := { J.C with facts := J0.C.facts.take 3 ++ [Person.Conv.FastPath.Prelude.InitialMapRows.factAbove,
    Person.Conv.FastPath.Prelude.InitialMapRows.factNoWrap] } }

abbrev packDecB := decN (decTabN Person.Conv.FastPath.Prelude.InitialMapRows.rowsBelow Path.lookup)
abbrev packDecA := decN (decTabN Person.Conv.FastPath.Prelude.InitialMapRows.rowsAbove Path.lookup)

theorem mapCheckedB : Jb.check II packDecB RRepackStep.code Drc = true := by
  decide +kernel

theorem mapCheckedA : Ja.check II packDecA RRepackStep.code Drc = true := by
  decide +kernel

/-- `J`'s invariant is one of the two cases'. The filter is above the window, or else below it
    with its end `F + 2n` not wrapping (a wrapping end would put it above: `Sp < 2^60`, `n ≤ 256`). -/
theorem inv_cases {w0 : Nat → Word} {ρb : Env} {j : Word} {u : State}
    (h : J.Inv IM II w0 ρb j u) : Jb.Inv IM II w0 ρb j u ∨ Ja.Inv IM II w0 ρb j u := by
  obtain ⟨ρ, cut, rest⟩ := h
  have facts := cut.2.2.2.2.2.2.2.2.2.2
  have prior : ∀ f ∈ J0.C.facts.take 3, f.B ρ = true := fun f hf => facts f (List.mem_append_left _ hf)
  have filter := facts Person.Conv.FastPath.Prelude.InitialMapRows.factFilter (by simp)
  have noWrap := facts Person.Conv.FastPath.Prelude.InitialMapRows.factNoWrap (by simp)
  rw [Person.Conv.FastPath.Prelude.InitialMapRows.factFilter, orT_B, Bool.or_eq_true] at filter
  have rebuild (f g : Tm) (hf : f.B ρ = true) (hg : g.B ρ = true)
      (C' : Cut) (same : C' = { J.C with facts := J0.C.facts.take 3 ++ [f, g] }) :
      CutHolds (M := IM) II.ra C' ρ (ρ.w II.ra) u u := by
    subst same
    refine ⟨cut.1, cut.2.1, cut.2.2.1, cut.2.2.2.1, cut.2.2.2.2.1, cut.2.2.2.2.2.1,
      cut.2.2.2.2.2.2.1, cut.2.2.2.2.2.2.2.1, cut.2.2.2.2.2.2.2.2.1, cut.2.2.2.2.2.2.2.2.2.1, ?_⟩
    intro e he
    rcases List.mem_append.mp he with he | he
    · exact prior e he
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · exact hf
      · exact hg
  by_cases above : Person.Conv.FastPath.Prelude.InitialMapRows.factAbove.B ρ = true
  · exact .inr ⟨ρ, rebuild _ _ above noWrap _ rfl, rest⟩
  have below : Person.Conv.FastPath.Prelude.InitialMapRows.factBelow.B ρ = true := by
    rcases filter with h | h
    · exact h
    · exact absurd h above
  have sp := facts (.br .bltu (.var 33) (.lit 0x1000000000000000)) (by decide +kernel)
  have small := facts (.bnot (.br .bltu (.lit 256) (.var 35))) (by decide +kernel)
  change BitVec.ult (ρ.w 33) 0x1000000000000000#64 = true at sp
  change (!(BitVec.ult (256#64) (ρ.w 35))) = true at small
  change (!(BitVec.ult (ρ.w 34 + 2#64 * ρ.w 35 - 1#64) (ρ.w 34))) = true at noWrap
  change ¬ (!(BitVec.ult (ρ.w 34) (ρ.w 33 + 0x950#64))) = true at above
  have endOk : Person.Conv.FastPath.Prelude.InitialMapRows.factNoWrapB.B ρ = true := by
    change (!(BitVec.ult (ρ.w 34 + 2#64 * ρ.w 35) (ρ.w 34))) = true
    simp only [BitVec.ult] at sp small noWrap above ⊢
    simp at sp small noWrap above ⊢
    bv_omega
  exact .inl ⟨ρ, rebuild _ _ below endOk _ rfl, rest⟩

/-- The whole pack from `J`'s invariant at rank 0: the checked map of the filter's case. -/
theorem pack_run {w0 : Nat → Word} {ρb : Env} (hbu : ρb.u = IM.uf)
    (hbw : ∀ i, i < 32 → ρb.w i = w0 i) {u sf : State} {n : Nat}
    (positive : (0 : Word) < J.NN ρb) (inv : J.Inv IM II w0 ρb 0 u)
    (run : Core.Run.N (IM.step RRepackStep.code) (IM.inD Drc) n u sf) :
    ∃ u' m, m < n ∧ Core.Run.N (IM.step RRepackStep.code) (IM.inD Drc) m u' sf ∧
      Core.Steps (IM.step RRepackStep.code) (IM.inD Drc) u u' ∧ J.Exit IM II w0 ρb u' ∧
      (J.base.W ρb).toNat + 8 * (J.NN ρb).toNat < 2 ^ 64 := by
  rcases inv_cases inv with below | above
  · exact map_sound (PersonFullUse.sound PersonFinalMatches.mapStep)
      (decN_sound (decTabN_sound Person.Conv.FastPath.Prelude.InitialMapRows.rowsBelow_ok lookup_sound)) mapCheckedB
      w0 ρb hbu hbw _ 0 u n sf rfl positive below run
  · exact map_sound (PersonFullUse.sound PersonFinalMatches.mapStep)
      (decN_sound (decTabN_sound Person.Conv.FastPath.Prelude.InitialMapRows.rowsAbove_ok lookup_sound)) mapCheckedA
      w0 ρb hbu hbw _ 0 u n sf rfl positive above run

def packRegion (ρ : Env) : NoCompiler.Machine.Footprint := [⟨J.base.W ρ, 8 * (J.NN ρ).toNat⟩]

def Packed (ρ : Env) (mem : Mem) : Prop :=
  ∀ i : Word, i < J.NN ρ →
    Machine.readLE mem (J.base.W ρ + 8*i) 8 = (J.H ρ (J.k0.W ρ + i)).toNat

def HasHeight (sp : Word) (mem : Mem) : Prop :=
  loadVal .ld mem (sp + 64) ≠ 0

structure MapEntry (ρ : Env) (t : State) : Prop where
  uf : ρ.u = IM.uf
  inv : J.Inv IM II ρ.w ρ 0 t
  positive : (0 : Word) < J.NN ρ

structure Ready (ρ : Env) (t : State) : Prop extends MapEntry ρ t where
  height : HasHeight (t.reg 2) t.mem
  alignedLink : aligned (t.reg 1) 4
  pairZero : loadVal .ld t.mem (t.reg 2 + 88) = 0#64

def entryArgPins : List (Reg × Nat) := [(9, 37), (24, 44), (25, 45), (27, 46)]

structure Resume (ρ : Env) (t u : State) : Prop where
  pc : u.pc = 0x10e418
  live : u.exit = none
  sp : u.reg 2 = t.reg 2
  link : u.reg 1 = t.reg 1
  baseEq : J.base.W ρ = t.reg 2 + 136
  bound : (J.NN ρ).toNat ≤ 256
  packed : Packed ρ u.mem
  filter : u.reg 16 = ρ.w 34
  depth : u.reg 26 = ρ.w 35
  keptArgs : ∀ q ∈ entryArgPins, u.reg q.1 = t.reg q.1

theorem wholePack (ρ : Env) {t : State} (ready : MapEntry ρ t) :
    Summary t (fun u => Resume ρ t u ∧ NoCompiler.Machine.MemoryFrame (packRegion ρ) t.mem u.mem) := by
  intro n sf run
  obtain ⟨u, m, lt, tail, took, hex, _⟩ :=
    pack_run ready.uf (fun _ _ => rfl) ready.positive ready.inv run
  obtain ⟨r, head, _, _, _, _, pins', headPacked⟩ := ready.inv
  obtain ⟨_, _, _, _, _, _, headRegs, _, headMem, _, headFacts⟩ := head
  obtain ⟨e, ended, _, _, _, fixed, packed⟩ := hex
  obtain ⟨_, endPC, live, _, _, _, endRegs, _, _, _, _⟩ := ended
  have spH : t.reg 2 = r.w 33 := headRegs (2, .var 33) (by decide)
  have linkH : t.reg 1 = r.w 36 := headRegs (1, .var 36) (by decide)
  have spE : u.reg 2 = e.w 33 := endRegs (2, .var 33) (by decide)
  have linkE : u.reg 1 = e.w 36 := endRegs (1, .var 36) (by decide)
  have bound : (ρ.w 35).toNat ≤ 256 := by
    have h := headFacts (.bnot (.br .bltu (.lit 256) (.var 35))) (by decide)
    change (!(BitVec.ult (256#64) (r.w 35))) = true at h
    rw [pins' 35 (by decide)] at h
    simp [BitVec.ult] at h
    omega
  have mem0 : t.mem = ρ.m J.C.mem := by
    have h : t.mem = r.m J.C.mem := headMem
    rw [h]
    funext x
    exact headPacked.1 x (by simp)
  refine ⟨u, m, ⟨⟨endPC, live, ?_, ?_, ?_, ?_, packed.2, ?_, ?_, ?_⟩, ?_⟩, took, Nat.le_of_lt lt, tail⟩
  · exact spE.trans ((fixed 33 (by decide) (by decide)).trans ((pins' 33 (by decide)).symm.trans spH.symm))
  · exact linkE.trans ((fixed 36 (by decide) (by decide)).trans ((pins' 36 (by decide)).symm.trans linkH.symm))
  · change ρ.w 33 + 136 = t.reg 2 + 136
    rw [spH, pins' 33 (by decide)]
  · change (ρ.w 35 - 0).toNat ≤ 256
    simpa using bound
  · exact (endRegs (16, .var 34) (by decide)).trans (fixed 34 (by decide) (by decide))
  · exact (endRegs (26, .var 35) (by decide)).trans (fixed 35 (by decide) (by decide))
  · intro q hq
    have slot (reg : Reg) (var : Nat)
        (atHead : (reg, .var var) ∈ J.C.regsL)
        (atExit : (reg, .var var) ∈ J.E.regsL)
        (inFixed : var ∈ J.fixed) (inVars : var ∈ J.E.vars) :
        u.reg reg = t.reg reg := by
      have eh := endRegs (reg, .var var) atExit
      have hh := headRegs (reg, .var var) atHead
      change Rel.regN u reg.val = e.w var at eh
      change Rel.regN t reg.val = r.w var at hh
      simpa only [Rel.regN, dif_pos reg.isLt] using
        eh.trans ((fixed var inFixed inVars).trans ((pins' var inFixed).symm.trans hh.symm))
    simp only [entryArgPins, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact slot 9 37 (by decide) (by decide) (by decide) (by decide)
    · exact slot 24 44 (by decide) (by decide) (by decide) (by decide)
    · exact slot 25 45 (by decide) (by decide) (by decide) (by decide)
    · exact slot 27 46 (by decide) (by decide) (by decide) (by decide)
  · intro x outside
    apply (packed.1 x ?_).trans (congrFun mem0 x).symm
    exact Nat.le_of_not_gt fun hit => outside ⟨_, List.mem_singleton_self _, hit⟩


def scratch (sp : Word) : NoCompiler.Machine.Footprint := [⟨sp + 72, 56⟩]
def savedHeight (sp : Word) : NoCompiler.Machine.Footprint := [⟨sp + 64, 8⟩]

private theorem wordBytes {a : Word} {i : Nat} (h : i < 8) :
    (⟨a, 8⟩ : Machine.Region 64).mem (a + BitVec.ofNat 64 i) := by
  change ((a + BitVec.ofNat 64 i) - a).toNat < 8
  rw [show a + BitVec.ofNat 64 i - a = BitVec.ofNat 64 i by bv_omega,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  exact h

private theorem heightLocal (sp : Word) : NoCompiler.Machine.ReadsOnly (savedHeight sp) (HasHeight sp) := by
  intro m m' same h
  unfold HasHeight at *
  have he := Reorder.readLE_congr (m := m') (m' := m) 8 (sp + 64) fun i hi =>
    same _ ⟨_, List.mem_singleton_self _, wordBytes hi⟩
  change BitVec.ofNat 64 (Machine.readLE m' (sp + 64) 8) ≠ 0
  rw [he]
  exact h

private theorem packedLocal (ρ : Env) (bound : (J.NN ρ).toNat ≤ 256) : NoCompiler.Machine.ReadsOnly (packRegion ρ) (Packed ρ) := by
  intro m m' same h i hi
  rw [Reorder.readLE_congr (m := m') (m' := m) _ _ (fun k hk => same _ ⟨_, List.mem_singleton_self _, ?_⟩)]
  · exact h i hi
  · change ((J.base.W ρ + 8 * i + BitVec.ofNat 64 k) - J.base.W ρ).toNat < 8 * (J.NN ρ).toNat
    have hn : (J.NN ρ).toNat < 2^61 := by omega
    have hi' := BitVec.lt_def.mp hi
    rw [show J.base.W ρ + 8*i + BitVec.ofNat 64 k - J.base.W ρ =
      8*i + BitVec.ofNat 64 k by bv_omega, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
    change ((8*i.toNat) % 2^64 + k % 2^64) % 2^64 < 8 * (J.NN ρ).toNat
    rw [Nat.mod_eq_of_lt (by omega : 8 * i.toNat < 2^64),
      Nat.mod_eq_of_lt (by omega : k < 2^64), Nat.mod_eq_of_lt (by omega : 8*i.toNat+k < 2^64)]
    omega

/-- A byte in a lower stack window cannot belong to the pack region.
    The modular-distance proof also covers wrapping stack pointers. -/
private theorem beforePack {ρ : Env} {sp x : Word} {off width : Nat}
    (baseEq : J.base.W ρ = sp + 136) (bound : (J.NN ρ).toNat ≤ 256)
    (window : off + width ≤ 136) (hit : (⟨sp + BitVec.ofNat 64 off, width⟩ : Machine.Region 64).mem x) :
    ¬ NoCompiler.Machine.Footprint.mem (packRegion ρ) x := by
  rintro ⟨reg, member, inside⟩
  cases List.mem_singleton.mp member
  change (x - (sp + BitVec.ofNat 64 off)).toNat < width at hit
  change (x - J.base.W ρ).toNat < 8 * (J.NN ρ).toNat at inside
  let k := (x - (sp + BitVec.ofNat 64 off)).toNat
  have hk : k < width := hit
  have addr : x - (sp + 136) = BitVec.ofNat 64 (off + k) - 136 := by
    rw [BitVec.ofNat_add]
    have hkEq : BitVec.ofNat 64 k = x - (sp + BitVec.ofNat 64 off) := by simp only [k, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    rw [hkEq]
    bv_omega
  rw [baseEq, addr, BitVec.toNat_sub] at inside
  change (2^64 - 136 + (off+k) % 2^64) % 2^64 < 8*(J.NN ρ).toNat at inside
  rw [Nat.mod_eq_of_lt (by omega : off + k < 2^64),
    Nat.mod_eq_of_lt (by omega : 2^64 - 136 + (off+k) < 2^64)] at inside
  omega

private theorem toScratch {sp x : Word} {off : Nat} (lo : 72 ≤ off) (hi : off + 8 ≤ 128)
    (hit : (x - (sp + BitVec.ofNat 64 off)).toNat < 8) :
    NoCompiler.Machine.Footprint.mem (scratch sp) x := by
  refine ⟨_, List.mem_singleton_self _, ?_⟩
  change (x - (sp + 72)).toNat < 56
  let k := (x - (sp + BitVec.ofNat 64 off)).toNat
  have hk : k < 8 := hit
  have eq : x - (sp + 72) = BitVec.ofNat 64 k + BitVec.ofNat 64 (off - 72) := by
    have hkEq : BitVec.ofNat 64 k = x - (sp + BitVec.ofNat 64 off) := by simp only [k, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    rw [hkEq, ← BitVec.ofNat_sub_ofNat_of_le off 72 (by decide) lo]
    bv_omega
  rw [eq, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : k < 2^64), Nat.mod_eq_of_lt (by omega : off - 72 < 2^64),
    Nat.mod_eq_of_lt (by omega : k + (off - 72) < 2^64)]
  omega


private def suffixOuts :=
  (play RPostMapGuarded.code Drc RPostMapGuarded.cuts RPostMapGuarded.fuel
    RPostMapGuarded.entry RPostMapGuarded.seed RPostMapGuarded.tree).getD []

private def atOff (off : Word) : Tm := .rop .add (.var 2) (.lit off)

private theorem suffixShape : suffixOuts.all (fun o =>
    o.1.pc == some 0x10e4a4 && base o.1.mem == .mvar 0 &&
    stores o.1.mem == [(atOff 96, 8), (atOff 120, 8), (atOff 104, 8), (atOff 72, 8)] &&
    Gen.get o.1 1 == .var 1 && Gen.get o.1 2 == .var 2 &&
    Gen.get o.1 21 == .ld .ld (.mvar 0) (atOff 48)) = true := by
  decide +kernel

private theorem savedHeightSeed {ρ : Env} {t u : State}
    (heightAtEntry : HasHeight (t.reg 2) t.mem) (ended : Resume ρ t u)
    (frame : NoCompiler.Machine.MemoryFrame (packRegion ρ) t.mem u.mem) :
    RPostMapGuarded.seed.Holds (Gen.entryEnv (M := IM) u) := by
  have sep : NoCompiler.Machine.Footprint.Disjoint (savedHeight (t.reg 2)) (packRegion ρ) := by
    rintro x ⟨r, hm, hit⟩
    cases List.mem_singleton.mp hm
    exact beforePack ended.baseEq ended.bound (by decide : 64 + 8 ≤ 136) hit
  have height := frame.transport (heightLocal _) sep heightAtEntry
  apply factsPath_holds
  intro f hf
  cases List.mem_singleton.mp hf
  change (loadVal .ld u.mem (u.reg 2 + 64) != 0) = true
  rw [ended.sp]
  exact bne_iff_ne.mpr height

private def loaded (off : Word) : Tm := .ld .ld (.mvar 0) (atOff off)

def copiedSlots : List Word := [16, 24, 32, 40, 48, 56, 64, 80, 88, 112, 128]

private theorem suffixCellPins : suffixOuts.all (fun o =>
    (get o.1 20 == loaded 16) && (get o.1 26 == .var 26) &&
    (nf (.ld .ld o.1.mem (atOff 72)) == .var 16) &&
    copiedSlots.all (fun off => nf (.ld .ld o.1.mem (atOff off)) == loaded off)) = true := by
  decide +kernel

private def pairAdvance : Tm := .rop .mul (.lit 4) (loaded 88)
private def oddAdvance : Tm := .rop .or (.lit 4) pairAdvance

private theorem suffixOperandPins : suffixOuts.all (fun o =>
    (get o.1 18 == .rop .add (loaded 40) pairAdvance) &&
    (get o.1 19 == .rop .add oddAdvance (loaded 40)) &&
    (get o.1 22 == .rop .add oddAdvance (loaded 32)) &&
    (get o.1 23 == loaded 80) &&
    (get o.1 24 == .var 24) &&
    (nf (.ld .ld o.1.mem (atOff 96)) == .rop .add (.var 24) oddAdvance) &&
    (nf (.ld .ld o.1.mem (atOff 104)) == .rop .add (.var 24) pairAdvance) &&
    (nf (.ld .ld o.1.mem (atOff 120)) == .rop .add (loaded 32) pairAdvance)) = true := by
  decide +kernel

private theorem suffixArgPins : suffixOuts.all (fun o =>
    entryArgPins.all (fun q => get o.1 q.1.val == .var q.1.val)) = true := by
  decide +kernel

/-- At the first pixel, the packed words and the saved dot arguments originate
    in the pack loop and its entry frame. -/
structure RankZero (ρ : Env) (t v : State) : Prop where
  pc : v.pc = 0x10e4a4
  live : v.exit = none
  sp : v.reg 2 = t.reg 2
  link : v.reg 1 = t.reg 1
  input : v.reg 21 = loadVal .ld t.mem (t.reg 2 + 48)
  chunks : loadVal .ld v.mem (v.reg 2 + 112) = loadVal .ld t.mem (t.reg 2 + 112)
  baseEq : J.base.W ρ = t.reg 2 + 136
  bound : (J.NN ρ).toNat ≤ 256
  packed : Packed ρ v.mem
  frame : NoCompiler.Machine.MemoryFrame (scratch (t.reg 2) ++ packRegion ρ) t.mem v.mem
  remainingPixels : v.reg 20 = loadVal .ld t.mem (t.reg 2 + 16)
  depth : v.reg 26 = ρ.w 35
  filterSlot : loadVal .ld v.mem (v.reg 2 + 72) = ρ.w 34
  copied : ∀ off ∈ copiedSlots, loadVal .ld v.mem (v.reg 2 + off) =
    loadVal .ld t.mem (t.reg 2 + off)
  evenShift : v.reg 18 = loadVal .ld t.mem (t.reg 2 + 40)
  oddShift : v.reg 19 = loadVal .ld t.mem (t.reg 2 + 40) + 4#64
  oddMultiplier : v.reg 22 = loadVal .ld t.mem (t.reg 2 + 32) + 4#64
  oddOutput : v.reg 23 = loadVal .ld t.mem (t.reg 2 + 80)
  oddBiasSlot : loadVal .ld v.mem (v.reg 2 + 96) = v.reg 24 + 4#64
  evenBiasSlot : loadVal .ld v.mem (v.reg 2 + 104) = v.reg 24
  evenMultiplierSlot : loadVal .ld v.mem (v.reg 2 + 120) =
    loadVal .ld t.mem (t.reg 2 + 32)

  keptArgs : ∀ q ∈ entryArgPins, v.reg q.1 = t.reg q.1


/-- The checked suffix at a pair with an arbitrary saved channel index. -/
structure RepackedHead (ρ : Env) (t v : State) : Prop where
  pc : v.pc = 0x10e4a4
  live : v.exit = none
  sp : v.reg 2 = t.reg 2
  link : v.reg 1 = t.reg 1
  input : v.reg 21 = loadVal .ld t.mem (t.reg 2 + 48)
  chunks : loadVal .ld v.mem (v.reg 2 + 112) = loadVal .ld t.mem (t.reg 2 + 112)
  baseEq : J.base.W ρ = t.reg 2 + 136
  bound : (J.NN ρ).toNat ≤ 256
  packed : Packed ρ v.mem
  frame : NoCompiler.Machine.MemoryFrame (scratch (t.reg 2) ++ packRegion ρ) t.mem v.mem
  remainingPixels : v.reg 20 = loadVal .ld t.mem (t.reg 2 + 16)
  depth : v.reg 26 = ρ.w 35
  filterSlot : loadVal .ld v.mem (v.reg 2 + 72) = ρ.w 34
  copied : ∀ off ∈ copiedSlots, loadVal .ld v.mem (v.reg 2 + off) =
    loadVal .ld t.mem (t.reg 2 + off)
  evenShift : v.reg 18 = loadVal .ld t.mem (t.reg 2 + 40) +
    4#64 * loadVal .ld t.mem (t.reg 2 + 88)
  oddShift : v.reg 19 = loadVal .ld t.mem (t.reg 2 + 40) +
    (4#64 ||| 4#64 * loadVal .ld t.mem (t.reg 2 + 88))
  oddMultiplier : v.reg 22 = loadVal .ld t.mem (t.reg 2 + 32) +
    (4#64 ||| 4#64 * loadVal .ld t.mem (t.reg 2 + 88))
  oddOutput : v.reg 23 = loadVal .ld t.mem (t.reg 2 + 80)
  oddBiasSlot : loadVal .ld v.mem (v.reg 2 + 96) =
    v.reg 24 + (4#64 ||| 4#64 * loadVal .ld t.mem (t.reg 2 + 88))
  evenBiasSlot : loadVal .ld v.mem (v.reg 2 + 104) =
    v.reg 24 + 4#64 * loadVal .ld t.mem (t.reg 2 + 88)
  evenMultiplierSlot : loadVal .ld v.mem (v.reg 2 + 120) =
    loadVal .ld t.mem (t.reg 2 + 32) + 4#64 * loadVal .ld t.mem (t.reg 2 + 88)

  keptArgs : ∀ q ∈ entryArgPins, v.reg q.1 = t.reg q.1


private theorem savedDotFrame {ρ : Env} {t u : State} (ended : Resume ρ t u)
    (frame : NoCompiler.Machine.MemoryFrame (packRegion ρ) t.mem u.mem) {off : Nat} (window : off + 8 ≤ 136) :
    loadVal .ld u.mem (t.reg 2 + BitVec.ofNat 64 off) =
      loadVal .ld t.mem (t.reg 2 + BitVec.ofNat 64 off) :=
  NoCompiler.Rel.loadVal_congr .ld (Machine.readLE_congr fun i hi =>
    frame _ (beforePack ended.baseEq ended.bound window (wordBytes hi)))

theorem suffixAfterPack {ρ : Env} {t u : State}
    (height : HasHeight (t.reg 2) t.mem) (ra : aligned (t.reg 1) 4)
    (ended : Resume ρ t u) (frame : NoCompiler.Machine.MemoryFrame (packRegion ρ) t.mem u.mem) :
    Prefix u (RepackedHead ρ t) := by
  intro n sf run
  have rep := Gen.entrySide_rep (M := IM) 1 u RPostMapGuarded.entry ended.pc ended.live trivial
  have link : IM.retOk ((Gen.entryEnv (M := IM) u).w 1) := by
    change aligned (u.reg 1) 4
    rw [ended.link]
    exact ra
  have result := applyPlan (Post := RepackedHead ρ t)
    PersonFinalMatches.post commitPlan rep link (savedHeightSeed height ended frame) run ?_
  · obtain ⟨v, m, post, took, tail, lt⟩ := result
    exact ⟨v, m, post, took, lt, tail⟩
  · intro o ho _ v hr
    have hs := List.all_eq_true.mp suffixShape o ho
    obtain ⟨⟨⟨⟨⟨pcs, bas⟩, storesEq⟩, linkEq⟩, spEq⟩, inputEq⟩ :=
      (by simpa only [Bool.and_eq_true, beq_iff_eq] using hs :
        (((((o.1.pc = some 0x10e4a4 ∧ base o.1.mem = .mvar 0) ∧
          stores o.1.mem = [(atOff 96, 8), (atOff 120, 8), (atOff 104, 8), (atOff 72, 8)]) ∧
          Gen.get o.1 1 = .var 1) ∧ Gen.get o.1 2 = .var 2) ∧
          Gen.get o.1 21 = .ld .ld (.mvar 0) (atOff 48)))
    have hm : v.mem = o.1.mem.M (Gen.entryEnv (M := IM) u) := hr.2.2.2.2.1
    have frameS : NoCompiler.Machine.MemoryFrame (scratch (t.reg 2)) u.mem v.mem := by
      intro x outside
      rw [hm, M_of_not_stores, bas]
      · rfl
      · intro p member
        rw [storesEq] at member
        simp only [List.mem_cons, List.not_mem_nil, or_false] at member
        rcases member with rfl | rfl | rfl | rfl <;>
          apply Nat.le_of_not_gt <;> intro hit <;> apply outside
        all_goals
          change (x - (u.reg 2 + _)).toNat < 8 at hit
          rw [ended.sp] at hit
          exact toScratch (by decide) (by decide) hit
    have sep : NoCompiler.Machine.Footprint.Disjoint (packRegion ρ) (scratch (t.reg 2)) := by
      intro x pack ⟨r, hm, hit⟩
      cases List.mem_singleton.mp hm
      exact beforePack ended.baseEq ended.bound (by decide : 72 + 56 ≤ 136) hit pack
    have spV : v.reg 2 = u.reg 2 := by
      have h := hr.2.2.1 2 (by decide)
      rw [spEq] at h
      exact h
    have linkV : v.reg 1 = u.reg 1 := by
      have h := hr.2.2.1 1 (by decide)
      rw [linkEq] at h
      exact h
    have inputV : v.reg 21 = loadVal .ld u.mem (u.reg 2 + 48) := by
      have h := hr.2.2.1 21 (by decide)
      rw [inputEq] at h
      exact h
    have chunksV : loadVal .ld v.mem (u.reg 2 + 112) = loadVal .ld u.mem (u.reg 2 + 112) := by
      apply NoCompiler.Rel.loadVal_congr .ld
      apply Machine.readLE_congr
      intro i hi
      rw [hm, M_of_not_stores, bas]
      · rfl
      · intro a member
        rw [storesEq] at member
        simp only [List.mem_cons, List.not_mem_nil, or_false] at member
        change i < 8 at hi
        have small : i < 2 ^ 64 := by omega
        have bound : (BitVec.ofNat 64 i).toNat < 8 := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt small]
          exact hi
        rcases member with rfl | rfl | rfl | rfl
        · change 8 ≤ ((u.reg 2 + 112 + BitVec.ofNat 64 i) - (u.reg 2 + 96)).toNat
          bv_omega
        · change 8 ≤ ((u.reg 2 + 112 + BitVec.ofNat 64 i) - (u.reg 2 + 120)).toNat
          bv_omega
        · change 8 ≤ ((u.reg 2 + 112 + BitVec.ofNat 64 i) - (u.reg 2 + 104)).toNat
          bv_omega
        · change 8 ≤ ((u.reg 2 + 112 + BitVec.ofNat 64 i) - (u.reg 2 + 72)).toNat
          bv_omega
    have packed := NoCompiler.Machine.MemoryFrame.after_cut frame frameS (packedLocal ρ ended.bound) sep ended.packed
    have operandPins := List.all_eq_true.mp suffixOperandPins o ho
    simp only [Bool.and_eq_true, beq_iff_eq] at operandPins
    obtain ⟨⟨⟨⟨⟨⟨⟨evenShift, oddShift⟩, oddMul⟩, oddOut⟩, biasReg⟩, oddBias⟩, evenBias⟩, evenMul⟩ :=
      operandPins
    let env := Gen.entryEnv (M := IM) u
    have saved (off : Nat) (h : off + 8 ≤ 136) :
        (loaded (BitVec.ofNat 64 off)).W env = loadVal .ld t.mem (t.reg 2 + BitVec.ofNat 64 off) := by
      change loadVal .ld u.mem (u.reg 2 + BitVec.ofNat 64 off) = _
      rw [ended.sp]
      exact savedDotFrame ended frame h
    have pair : pairAdvance.W env = 4#64 * loadVal .ld t.mem (t.reg 2 + 88) := by
      change 4#64 * (loaded 88#64).W env = _
      rw [saved 88 (by decide)] <;> rfl
    have odd : oddAdvance.W env = 4#64 ||| 4#64 * loadVal .ld t.mem (t.reg 2 + 88) := by
      change 4#64 ||| pairAdvance.W env = _
      rw [pair]
    have reg (r : Reg) {term : Tm} (pin : get o.1 r.val = term) : v.reg r = term.W env := by
      have value : Rel.regN v r.val = term.W env :=
        (hr.2.2.1 r.val r.isLt).trans (congrArg (Tm.W env) pin)
      simpa only [Rel.regN, dif_pos r.isLt] using value
    have slot (off : Word) {term : Tm} (pin : nf (.ld .ld o.1.mem (atOff off)) = term) :
        loadVal .ld v.mem (v.reg 2 + off) = term.W env := by
      rw [spV, hm]
      exact (nf_W env _).symm.trans (congrArg (Tm.W env) pin)
    refine ⟨pc_of_output hr pcs, hr.2.1, spV.trans ended.sp, linkV.trans ended.link,
      ?_, ?_, ended.baseEq, ended.bound, packed.1, packed.2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [inputV, ended.sp]
      exact savedDotFrame ended frame (off := 48) (by decide)
    · rw [spV, chunksV, ended.sp]
      exact savedDotFrame ended frame (off := 112) (by decide)
    all_goals
      have pins := List.all_eq_true.mp suffixCellPins o ho
      simp only [Bool.and_eq_true, beq_iff_eq] at pins
    · have pixels := hr.2.2.1 20 (by decide)
      rw [pins.1.1.1] at pixels
      change v.reg 20 = loadVal .ld u.mem (u.reg 2 + 16) at pixels
      rw [pixels, ended.sp]
      exact savedDotFrame ended frame (off := 16) (by decide)
    · have depth := hr.2.2.1 26 (by decide)
      rw [pins.1.1.2] at depth
      exact depth.trans ended.depth
    · let env := Gen.entryEnv (M := IM) u
      have word := (nf_W env _).symm.trans (congrArg (Tm.W env) pins.1.2)
      rw [spV, hm]
      exact word.trans ended.filter
    · intro off member
      have small : off.toNat + 8 ≤ 136 := by
        simp only [copiedSlots, List.mem_cons, List.not_mem_nil, or_false] at member
        rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      let env := Gen.entryEnv (M := IM) u
      have literal := beq_iff_eq.mp (List.all_eq_true.mp pins.2 off member)
      have word := (nf_W env _).symm.trans (congrArg (Tm.W env) literal)
      rw [spV, hm]
      exact word.trans (by
        change loadVal .ld u.mem (u.reg 2 + off) = _
        rw [ended.sp]
        simpa only [BitVec.ofNat_toNat, BitVec.setWidth_eq] using
          savedDotFrame ended frame (off := off.toNat) small)
    · rw [reg 18 evenShift]
      change (loaded 40#64).W env + pairAdvance.W env = _
      rw [pair, saved 40 (by decide)] <;> rfl
    · rw [reg 19 oddShift]
      change oddAdvance.W env + (loaded 40#64).W env = _
      rw [odd, saved 40 (by decide), BitVec.add_comm] <;> rfl
    · rw [reg 22 oddMul]
      change oddAdvance.W env + (loaded 32#64).W env = _
      rw [odd, saved 32 (by decide), BitVec.add_comm] <;> rfl
    · exact (reg 23 oddOut).trans (saved 80 (by decide))
    · rw [slot 96 oddBias, reg 24 biasReg]
      change u.reg 24 + oddAdvance.W env = _
      rw [odd] <;> rfl
    · rw [slot 104 evenBias, reg 24 biasReg]
      change u.reg 24 + pairAdvance.W env = _
      rw [pair] <;> rfl
    · rw [slot 120 evenMul]
      change (loaded 32#64).W env + pairAdvance.W env = _
      rw [pair, saved 32 (by decide)] <;> rfl

    · intro q hq
      have saved := beq_iff_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp suffixArgPins o ho) q hq)
      exact (reg q.1 saved).trans (by
        change Gen.regN (M := IM) u q.1.val = t.reg q.1
        change (if q.1.val < 32 then IM.reg u q.1.val else if 64 ≤ q.1.val then IM.xw u q.1.val else 0) = t.reg q.1
        rw [if_pos q.1.isLt]
        change Rel.regN u q.1.val = t.reg q.1
        simpa only [Rel.regN, dif_pos q.1.isLt] using ended.keptArgs q hq)



theorem suffixAtRankZero {ρ : Env} {t u : State} (ready : Ready ρ t)
    (ended : Resume ρ t u) (frame : NoCompiler.Machine.MemoryFrame (packRegion ρ) t.mem u.mem) :
    Prefix u (RankZero ρ t) := by
  intro n finish run
  obtain ⟨v, m, h, steps, less, tail⟩ := suffixAfterPack ready.height ready.alignedLink ended frame run
  refine ⟨v, m, ⟨h.pc, h.live, h.sp, h.link, h.input, h.chunks, h.baseEq, h.bound,
    h.packed, h.frame, h.remainingPixels, h.depth, h.filterSlot, h.copied,
    ?_, ?_, ?_, h.oddOutput, ?_, ?_, ?_, h.keptArgs⟩, steps, less, tail⟩
  · simpa only [ready.pairZero, BitVec.mul_zero, BitVec.add_zero] using h.evenShift
  · simpa only [ready.pairZero, BitVec.mul_zero, BitVec.or_zero] using h.oddShift
  · simpa only [ready.pairZero, BitVec.mul_zero, BitVec.or_zero] using h.oddMultiplier
  · simpa only [ready.pairZero, BitVec.mul_zero, BitVec.or_zero] using h.oddBiasSlot
  · simpa only [ready.pairZero, BitVec.mul_zero, BitVec.add_zero] using h.evenBiasSlot
  · simpa only [ready.pairZero, BitVec.mul_zero, BitVec.add_zero] using h.evenMultiplierSlot

theorem suffixWithFrame {ρ : Env} {t u : State} (ready : Ready ρ t)
    (ended : Resume ρ t u) (frame : NoCompiler.Machine.MemoryFrame (packRegion ρ) t.mem u.mem) :
    Prefix u (fun v => v.pc = 0x10e4a4 ∧ Packed ρ v.mem ∧
      NoCompiler.Machine.MemoryFrame (scratch (t.reg 2) ++ packRegion ρ) t.mem v.mem) := by
  intro n sf run
  obtain ⟨v, m, post, took, lt, rest⟩ := suffixAtRankZero ready ended frame run
  exact ⟨v, m, ⟨post.pc, post.packed, post.frame⟩, took, lt, rest⟩

def bodyOuts :=
  (play RBody.code Drc RBody.cuts RBody.fuel RBody.entry [] RBody.tree).getD []

private theorem bodyStops : bodyOuts.all (fun o =>
    o.1.pc == some 0x10e3f0 || o.1.pc == some 0x10e418 || o.1.pc == some 0x10e518) = true :=
  by decide +kernel

def Alternate (v : State) : Prop := v.pc = 0x10e418 ∨ v.pc = 0x10e518

/-- Exactly the obligations at the successful body endpoint. For each fully
    concrete prefix that reaches the pack head, construct the genuine
    iteration-zero MapSpec invariant, the positive count, the saved height
    and the aligned link in a base environment with the machine's uf. -/
def BodyLayout (s : State) : Prop :=
  ∀ o ∈ bodyOuts, o.1.pc = some 0x10e3f0 →
    o.2.Holds (Gen.entryEnv (M := IM) s) →
    ∀ t, Rep IM 1 (Gen.entryEnv (M := IM) s) o.1 t → ∃ ρ, Ready ρ t

theorem bodyPrefix {s : State} (pc : s.pc = 0x10e31c) (live : s.exit = none)
    (ra : aligned (s.reg 1) 4) (layout : BodyLayout s) :
    Prefix s (fun t => (∃ ρ, Ready ρ t) ∨ Alternate t) := by
  intro n sf run
  have rep := Gen.entrySide_rep (M := IM) 1 s RBody.entry pc live trivial
  have checked := Gen.replayOut_eq_some splitBodyPlan
  obtain ⟨o, ho, facts, t, m, hr, tail, progress, took⟩ :=
    consumePrefix PersonFinalMatches.splitBody checked rep ra (by simp [Path.Holds]) run
  have h := List.all_eq_true.mp bodyStops o ho
  simp only [Bool.or_eq_true, beq_iff_eq] at h
  refine ⟨t, m, ?_, took, progress, tail⟩
  rcases h with (head | skip) | done
  · exact Or.inl (layout o ho head facts t hr)
  · exact Or.inr (.inl (pc_of_output hr skip))
  · exact Or.inr (.inr (pc_of_output hr done))

def Result (v : State) : Prop :=
  (∃ ρ t, Ready ρ t ∧ v.pc = 0x10e4a4 ∧ Packed ρ v.mem ∧
    NoCompiler.Machine.MemoryFrame (scratch (t.reg 2) ++ packRegion ρ) t.mem v.mem) ∨ Alternate v

/-- Compose the actual candidate's body replay, the full initial MapSpec and
    guarded suffix. The two alternate body stops remain explicit. -/
theorem bodyToRankZero {s : State} (pc : s.pc = 0x10e31c) (live : s.exit = none)
    (ra : aligned (s.reg 1) 4) (layout : BodyLayout s) : Prefix s Result := by
  intro n sf run
  refine Core.replay_summary_replay_on
    (Cut := fun t => ∃ ρ, Ready ρ t) (PrefixExit := Alternate)
    (Resume := fun _ u => u.pc = 0x10e418)
    (Frame := fun t u => ∃ ρ, Ready ρ t ∧ Resume ρ t u ∧ NoCompiler.Machine.MemoryFrame (packRegion ρ) t.mem u.mem) (Early := fun _ _ => False)
    (Post := Result) (bodyPrefix pc live ra layout) ?_ ?_ (fun _ => Or.inr)
    (fun _ _ _ h => h.elim) run
  · intro t ⟨ρ, ready⟩ n sf run
    obtain ⟨u, m, ⟨ended, frame⟩, took, le, tail⟩ := wholePack ρ ready.toMapEntry run
    exact ⟨u, m, .inl ⟨ended.pc, ρ, ready, ended, frame⟩, took, le, tail⟩
  · intro t u _ _ ⟨ρ, ready, ended, frame⟩ n sf run
    obtain ⟨v, m, ⟨pc, packed, composed⟩, took, lt, tail⟩ := suffixWithFrame ready ended frame run
    exact ⟨v, m, .inl ⟨ρ, t, ready, pc, packed, composed⟩, took, lt, tail⟩

theorem firstRankZero {ρ : Env} {t : State} (ready : Ready ρ t) :
    Prefix t (RankZero ρ t) := by
  intro n sf run
  obtain ⟨u, m, ⟨ended, frame⟩, took, _, tail⟩ := wholePack ρ ready.toMapEntry run
  obtain ⟨v, l, post, last, lt, rest⟩ := suffixAtRankZero ready ended frame tail
  exact ⟨v, l, post, took.trans last, by omega, rest⟩

/-- Once the actual first pack head satisfies its checked entry invariant,
    the full pack and suffix reach the rank-zero PC. -/
theorem packHeadToRankZero {ρ : Env} {t : State} (ready : Ready ρ t) :
    Prefix t (fun v => v.pc = 0x10e4a4 ∧ Packed ρ v.mem ∧
      NoCompiler.Machine.MemoryFrame (scratch (t.reg 2) ++ packRegion ρ) t.mem v.mem) := by
  intro n sf run
  obtain ⟨v, l, post, steps, lt, rest⟩ := firstRankZero ready run
  exact ⟨v, l, ⟨post.pc, post.packed, post.frame⟩, steps, lt, rest⟩

/-- Record the existing final-image binding alongside the composed run
    theorem. All three portions run in the very same full code and domain. -/
theorem finalImageBodyToRankZero {s : State}
    (pc : s.pc = 0x10e31c) (live : s.exit = none)
    (ra : aligned (s.reg 1) 4) (layout : BodyLayout s) :
    NoCompiler.Deployment.RV64.bindB Person.ConvHot.imgR cRcF = true ∧ Prefix s Result :=
  ⟨Person.Conv.FinalImage.bindR, fun run => bodyToRankZero pc live ra layout run⟩

#print axioms mapCheckedB
#print axioms mapCheckedA
#print axioms wholePack
#print axioms savedHeightSeed
#print axioms firstRankZero
#print axioms suffixWithFrame
#print axioms bodyToRankZero
#print axioms packHeadToRankZero
#print axioms finalImageBodyToRankZero

end Person.Conv.FastPath.Prelude.InitialMap
