import Person.Fast.ReplayEndpoints
import Person.Fast.DataR
import NoCompiler.Rel.Composition.MemoryFrame
import Person.Fast.InitialMapRows
import NoCompiler.Core.ReplaySummary

set_option maxHeartbeats 3000000
set_option maxRecDepth 12000
namespace PersonInitialMap
open NoCompiler NoCompiler.Rel NoCompiler.Rel.Gen NoCompiler.Rel.Reorder
open Person.Fast Person.Fast.PersonFullUse Person.Fast.PersonEndpointUse
open Person.ConvFinal (cRcF)
open Person.ConvHot (Drc)
open Person.Fast.R (replaySpec)

abbrev J : MapSpec := replaySpec.maps[0]'(by decide)
abbrev IM := mach cRcF
abbrev II := isa RRepackStep.code
abbrev step := ReplaceCtxRV64.stepOf cRcF
abbrev inside := inDom Drc
abbrev Prefix := Core.ReplayPrefixOn step inside inside
abbrev Summary := Core.ReplaySummaryOn step inside inside

abbrev packDec := decN (decTabN PersonInitialMapRows.rows Path.lookup)

theorem mapChecked : J.check II packDec RRepackStep.code Drc = true := by
  decide +kernel

def packRegion (ρ : Env) : Footprint := [⟨J.base.W ρ, 8 * (J.NN ρ).toNat⟩]

def Packed (ρ : Env) (mem : Mem) : Prop :=
  ∀ i : Word, i < J.NN ρ →
    Shared.readLE mem (J.base.W ρ + 8*i) 8 = (J.H ρ (J.k0.W ρ + i)).toNat

def HasHeight (sp : Word) (mem : Mem) : Prop :=
  loadVal .ld mem (sp + 64) ≠ 0

structure MapEntry (ρ : Env) (t : State) : Prop where
  uf : ρ.u = IM.uf
  inv : J.Inv IM II ρ.w ρ 0 t
  positive : (0 : Word) < J.NN ρ

structure Ready (ρ : Env) (t : State) : Prop extends MapEntry ρ t where
  height : HasHeight (t.reg 2) t.mem
  alignedLink : aligned (t.reg 1) 4

structure Resume (ρ : Env) (t u : State) : Prop where
  pc : u.pc = 0x10e418
  live : u.exit = none
  sp : u.reg 2 = t.reg 2
  link : u.reg 1 = t.reg 1
  baseEq : J.base.W ρ = t.reg 2 + 136
  bound : (J.NN ρ).toNat ≤ 256
  packed : Packed ρ u.mem

theorem wholePack (ρ : Env) {t : State} (ready : MapEntry ρ t) :
    Summary t (fun u => Resume ρ t u ∧ MemoryFrame (packRegion ρ) t.mem u.mem) := by
  intro n sf run
  obtain ⟨u, m, lt, tail, took, hex, _⟩ := map_sound
    (PersonFullUse.sound PersonFinalMatches.mapStep) (decN_sound (decTabN_sound PersonInitialMapRows.rows_ok lookup_sound)) mapChecked
    ρ.w ρ ready.uf (fun _ _ => rfl) _ 0 t n sf rfl ready.positive ready.inv run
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
  refine ⟨u, m, ⟨⟨endPC, live, ?_, ?_, ?_, ?_, packed.2⟩, ?_⟩, took, Nat.le_of_lt lt, tail⟩
  · exact spE.trans ((fixed 33 (by decide) (by decide)).trans ((pins' 33 (by decide)).symm.trans spH.symm))
  · exact linkE.trans ((fixed 36 (by decide) (by decide)).trans ((pins' 36 (by decide)).symm.trans linkH.symm))
  · change ρ.w 33 + 136 = t.reg 2 + 136
    rw [spH, pins' 33 (by decide)]
  · change (ρ.w 35 - 0).toNat ≤ 256
    simpa using bound
  · intro x outside
    apply (packed.1 x ?_).trans (congrFun mem0 x).symm
    exact Nat.le_of_not_gt fun hit => outside ⟨_, List.mem_singleton_self _, hit⟩


def scratch (sp : Word) : Footprint := [⟨sp + 72, 56⟩]
def savedHeight (sp : Word) : Footprint := [⟨sp + 64, 8⟩]

private theorem wordBytes {a : Word} {i : Nat} (h : i < 8) :
    (⟨a, 8⟩ : Shared.Region 64).mem (a + BitVec.ofNat 64 i) := by
  change ((a + BitVec.ofNat 64 i) - a).toNat < 8
  rw [show a + BitVec.ofNat 64 i - a = BitVec.ofNat 64 i by bv_omega,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  exact h

private theorem heightLocal (sp : Word) : ReadsOnly (savedHeight sp) (HasHeight sp) := by
  intro m m' same h
  unfold HasHeight at *
  have he := Reorder.readLE_congr (m := m') (m' := m) 8 (sp + 64) fun i hi =>
    same _ ⟨_, List.mem_singleton_self _, wordBytes hi⟩
  change BitVec.ofNat 64 (Shared.readLE m' (sp + 64) 8) ≠ 0
  rw [he]
  exact h

private theorem packedLocal (ρ : Env) (bound : (J.NN ρ).toNat ≤ 256) : ReadsOnly (packRegion ρ) (Packed ρ) := by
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
    (window : off + width ≤ 136) (hit : (⟨sp + BitVec.ofNat 64 off, width⟩ : Shared.Region 64).mem x) :
    ¬ Footprint.mem (packRegion ρ) x := by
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
    Footprint.mem (scratch sp) x := by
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
    (ready : Ready ρ t) (ended : Resume ρ t u)
    (frame : MemoryFrame (packRegion ρ) t.mem u.mem) :
    RPostMapGuarded.seed.Holds (Gen.entryEnv (M := IM) u) := by
  have sep : Footprint.Disjoint (savedHeight (t.reg 2)) (packRegion ρ) := by
    rintro x ⟨r, hm, hit⟩
    cases List.mem_singleton.mp hm
    exact beforePack ended.baseEq ended.bound (by decide : 64 + 8 ≤ 136) hit
  have height := frame.transport (heightLocal _) sep ready.height
  apply factsPath_holds
  intro f hf
  cases List.mem_singleton.mp hf
  change (loadVal .ld u.mem (u.reg 2 + 64) != 0) = true
  rw [ended.sp]
  exact bne_iff_ne.mpr height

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
  frame : MemoryFrame (scratch (t.reg 2) ++ packRegion ρ) t.mem v.mem

private theorem savedDotFrame {ρ : Env} {t u : State} (ended : Resume ρ t u)
    (frame : MemoryFrame (packRegion ρ) t.mem u.mem) {off : Nat} (window : off + 8 ≤ 136) :
    loadVal .ld u.mem (t.reg 2 + BitVec.ofNat 64 off) =
      loadVal .ld t.mem (t.reg 2 + BitVec.ofNat 64 off) :=
  NoCompiler.Rel.loadVal_congr .ld (Shared.readLE_congr fun i hi =>
    frame _ (beforePack ended.baseEq ended.bound window (wordBytes hi)))

theorem suffixAtRankZero {ρ : Env} {t u : State} (ready : Ready ρ t)
    (ended : Resume ρ t u) (frame : MemoryFrame (packRegion ρ) t.mem u.mem) :
    Prefix u (RankZero ρ t) := by
  intro n sf run
  have rep := Gen.entrySide_rep (M := IM) 1 u RPostMapGuarded.entry ended.pc ended.live trivial
  have link : IM.retOk ((Gen.entryEnv (M := IM) u).w 1) := by
    change aligned (u.reg 1) 4
    rw [ended.link]
    exact ready.alignedLink
  have result := applyPlan (Post := RankZero ρ t)
    PersonFinalMatches.post commitPlan rep link (savedHeightSeed ready ended frame) run ?_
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
    have frameS : MemoryFrame (scratch (t.reg 2)) u.mem v.mem := by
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
    have sep : Footprint.Disjoint (packRegion ρ) (scratch (t.reg 2)) := by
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
      apply Shared.readLE_congr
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
    have packed := MemoryFrame.after_cut frame frameS (packedLocal ρ ended.bound) sep ended.packed
    refine ⟨pc_of_output hr pcs, hr.2.1, spV.trans ended.sp, linkV.trans ended.link,
      ?_, ?_, ended.baseEq, ended.bound, packed.1, packed.2⟩
    · rw [inputV, ended.sp]
      exact savedDotFrame ended frame (off := 48) (by decide)
    · rw [spV, chunksV, ended.sp]
      exact savedDotFrame ended frame (off := 112) (by decide)

theorem suffixWithFrame {ρ : Env} {t u : State} (ready : Ready ρ t)
    (ended : Resume ρ t u) (frame : MemoryFrame (packRegion ρ) t.mem u.mem) :
    Prefix u (fun v => v.pc = 0x10e4a4 ∧ Packed ρ v.mem ∧
      MemoryFrame (scratch (t.reg 2) ++ packRegion ρ) t.mem v.mem) := by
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
    MemoryFrame (scratch (t.reg 2) ++ packRegion ρ) t.mem v.mem) ∨ Alternate v

/-- Compose the actual candidate's body replay, the full initial MapSpec and
    guarded suffix. The two alternate body stops remain explicit. -/
theorem bodyToRankZero {s : State} (pc : s.pc = 0x10e31c) (live : s.exit = none)
    (ra : aligned (s.reg 1) 4) (layout : BodyLayout s) : Prefix s Result := by
  intro n sf run
  refine Core.replay_summary_replay_on
    (Cut := fun t => ∃ ρ, Ready ρ t) (PrefixExit := Alternate)
    (Resume := fun _ u => u.pc = 0x10e418)
    (Frame := fun t u => ∃ ρ, Ready ρ t ∧ Resume ρ t u ∧ MemoryFrame (packRegion ρ) t.mem u.mem) (Early := fun _ _ => False)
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
      MemoryFrame (scratch (t.reg 2) ++ packRegion ρ) t.mem v.mem) := by
  intro n sf run
  obtain ⟨v, l, post, steps, lt, rest⟩ := firstRankZero ready run
  exact ⟨v, l, ⟨post.pc, post.packed, post.frame⟩, steps, lt, rest⟩

/-- Record the existing final-image binding alongside the composed run
    theorem. All three portions run in the very same full code and domain. -/
theorem finalImageBodyToRankZero {s : State}
    (pc : s.pc = 0x10e31c) (live : s.exit = none)
    (ra : aligned (s.reg 1) 4) (layout : BodyLayout s) :
    ReplaceMixed.bindB Person.ConvHot.imgR cRcF = true ∧ Prefix s Result :=
  ⟨Person.ConvFinal.bindR, fun run => bodyToRankZero pc live ra layout run⟩

#print axioms mapChecked
#print axioms wholePack
#print axioms savedHeightSeed
#print axioms firstRankZero
#print axioms suffixWithFrame
#print axioms bodyToRankZero
#print axioms packHeadToRankZero
#print axioms finalImageBodyToRankZero

end PersonInitialMap
