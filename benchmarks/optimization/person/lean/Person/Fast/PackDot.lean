import Person.Fast.InitialMap
import Person.Fast.DotReplay
import NoCompiler.Rel.Composition.RegionSlice

/-! The first packing loop, the argument setup, and the Rust-generated dot
replay consume successive prefixes of the same linked candidate run. -/

namespace Person.Fast.PackDot

open NoCompiler NoCompiler.Rel NoCompiler.Rel.Gen NoCompiler.Rel.Reorder
open Person.ConvCmp
open Person.ConvHot (Drc)
open Person.ConvFinal (cRcF)
open Person.Fast.PersonFullUse Person.Fast.PersonEndpointUse PersonInitialMap

set_option maxHeartbeats 3000000
set_option maxRecDepth 12000

private def callOuts := (play DotCall.code Drc DotCall.cuts DotCall.fuel
  DotCall.entry [] DotCall.tree).getD []

private theorem callAccepted :
    (play DotCall.code Drc DotCall.cuts DotCall.fuel DotCall.entry [] DotCall.tree).isSome =
      true := by decide +kernel

private theorem callMatches : ∀ pc w, DotCall.code.fetch pc = some w → cRcF.fetch pc = some w :=
  PersonFinalMatches.rightMatched (by decide +kernel) (by decide) (by decide)

private theorem callShape : callOuts.all (fun o =>
    o.1.pc == some 0x10e558 && o.1.mem == .mvar 0 &&
    Gen.get o.1 1 == .lit 0x10e4b8 && Gen.get o.1 2 == .var 2 &&
    Gen.get o.1 10 == .var 21 &&
    Gen.get o.1 11 == .rop .add (.var 2) (.lit 136) &&
    Gen.get o.1 12 == .ld .ld (.mvar 0) (.rop .add (.var 2) (.lit 112))) = true := by
  decide +kernel

structure Call (s u : State) : Prop where
  pc : u.pc = 0x10e558
  live : u.exit = none
  mem : u.mem = s.mem
  link : u.reg 1 = 0x10e4b8
  sp : u.reg 2 = s.reg 2
  input : u.reg 10 = s.reg 21
  weights : u.reg 11 = s.reg 2 + 136
  chunks : u.reg 12 = loadVal .ld s.mem (s.reg 2 + 112)

/-- The exact five instructions between the rank-zero cut and the dot entry. -/
theorem reachCall {s : State} (pc : s.pc = 0x10e4a4) (live : s.exit = none)
    (ra : aligned (s.reg 1) 4) : Prefix s (Call s) := by
  intro n sf run
  have rep := Gen.entrySide_rep (M := IM) 1 s DotCall.entry pc live trivial
  obtain ⟨u, m, post, steps, tail, lt⟩ := applyPlan (Post := Call s) callMatches callAccepted
    rep ra (by simp [Path.Holds]) run (by
      intro o ho _ u h
      have shape := List.all_eq_true.mp callShape o ho
      simp only [Bool.and_eq_true, beq_iff_eq] at shape
      obtain ⟨⟨⟨⟨⟨⟨pc', mem⟩, link⟩, sp⟩, input⟩, weights⟩, chunks⟩ := shape
      have word {i : Nat} (lt : i < 32) {a : Tm} (eq : Gen.get o.1 i = a) :
          u.reg ⟨i, lt⟩ = a.W (Gen.entryEnv (M := IM) s) := by
        have hw := h.2.2.1 i lt
        rw [eq] at hw
        change NoCompiler.Rel.regN u i = _ at hw
        simpa only [NoCompiler.Rel.regN, lt, dite_true] using hw
      have same := h.2.2.2.2.1
      rw [mem] at same
      exact ⟨pc_of_output h pc', h.2.1, same, word (by decide) link,
        word (by decide) sp, word (by decide) input, word (by decide) weights,
        word (by decide) chunks⟩)
  exact ⟨u, m, post, steps, lt, tail⟩

private theorem entry {s u : State} (h : Call s u) (sp : aligned (s.reg 2) 16) :
    Entry PersonDotReplay.D PersonDotReplay.fn.entry u := by
  refine ⟨h.pc, h.live, ?_, ?_, ?_⟩
  · change ¬ PersonDotReplay.D.mem (u.reg 1)
    rw [h.link]
    decide
  · change aligned (u.reg 1) 4
    rw [h.link]
    decide
  · change aligned (u.reg 2) 16
    rw [h.sp]
    exact sp

private theorem dotSub : Shared.Dom.sub PersonDotReplay.D Drc :=
  Dom.sub_of_subB (by decide +kernel)

private theorem packMemory {ρ : Env} {t : State} (ready : Ready ρ t) :
    ρ.m J.C.mem = t.mem := by
  obtain ⟨r, head, _, _, _, _, _, preserved⟩ := ready.inv
  obtain ⟨_, _, _, _, _, _, _, _, read, _, _⟩ := head
  have mem : t.mem = r.m J.C.mem := read
  rw [mem]
  funext x
  exact (preserved.1 x (by simp)).symm

def low (ρ : Env) (t : State) (i : Nat) : Int :=
  sb t.mem (ρ.w 34 + BitVec.ofNat 64 i)

def high (ρ : Env) (t : State) (i : Nat) : Int :=
  sb t.mem (ρ.w 34 + ρ.w 35 + BitVec.ofNat 64 i)

/-- Interpret the checked pack invariant using the two filter rows at the
original pack entry, and the buffer address installed by the checked call. -/
theorem packedArguments {ρ : Env} {t v u : State} {n : Nat}
    (ready : Ready ρ t) (cut : RankZero ρ t v) (call : Call v u)
    (depth : (J.NN ρ).toNat = 8 * n) :
    ∀ i < 8 * n, loadVal .ld u.mem (u.reg 11 + BitVec.ofNat 64 (8 * i)) =
      BitVec.ofInt 64 (high ρ t i * 2 ^ 24 + low ρ t i) := by
  intro i hi
  have small : i < 2 ^ 64 := by have := (J.NN ρ).isLt; omega
  have index : BitVec.ofNat 64 i < J.NN ρ := by
    apply BitVec.lt_def.mpr
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt small, depth]
    exact hi
  have packed := cut.packed (BitVec.ofNat 64 i) index
  have k0 : J.k0.W ρ = 0 := rfl
  rw [k0] at packed
  change _ = (J.H ρ (0#64 + BitVec.ofNat 64 i)).toNat at packed
  rw [BitVec.zero_add] at packed
  rw [call.mem, call.weights, cut.sp, ← cut.baseEq, BitVec.ofNat_mul]
  change BitVec.ofNat 64 (Shared.readLE v.mem (J.base.W ρ + 8 * BitVec.ofNat 64 i) 8) = _
  rw [packed, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  change ((loadVal .lb (ρ.m J.C.mem) (ρ.w 34 + ρ.w 35 + BitVec.ofNat 64 i)) <<< 24) +
    loadVal .lb (ρ.m J.C.mem) (ρ.w 34 + BitVec.ofNat 64 i) = _
  rw [packMemory ready]
  simp only [high, low, sb, BitVec.ofInt_add, BitVec.ofInt_mul, Person.NestVal.sext_ofInt64,
    Person.ConvNest.lb_val, BitVec.shiftLeft_eq_mul_twoPow]
  rfl

def input (t v : State) (i : Nat) : Int :=
  sb v.mem (loadVal .ld t.mem (t.reg 2 + 48) + BitVec.ofNat 64 i) + 128

/-- The first packing loop supplies the actual dot call. The caller must show
that the saved chunk count agrees with the map's depth and that its stack is
ABI-aligned. The input bytes are those at the first pixel cut. -/
theorem firstPackToDot {ρ : Env} {t : State} {n : Nat}
    (ready : Ready ρ t) (sp : aligned (t.reg 2) 16)
    (depth : (J.NN ρ).toNat = 8 * n)
    (chunks : loadVal .ld t.mem (t.reg 2 + 112) = BitVec.ofNat 64 n) :
    Prefix t (fun f => f.pc = 0x10e4b8 ∧ f.exit = none ∧
      lane (f.reg 10) 0 = accL (8 * n) (low ρ t) (input t f) ∧
      lane (f.reg 10) 1 = accL (8 * n) (high ρ t) (input t f) ∧
      MemoryFrame (scratch (t.reg 2) ++ packRegion ρ) t.mem f.mem) := by
  intro fuel sf run
  obtain ⟨v, m, cut, packSteps, packLt, rest⟩ := firstRankZero ready run
  obtain ⟨u, k, call, callSteps, callLt, afterCall⟩ :=
    reachCall cut.pc cut.live (cut.link ▸ ready.alignedLink) rest
  have he := entry call (cut.sp ▸ sp)
  have sub : ∀ s, inDom PersonDotReplay.D s → inDom Drc s :=
    fun s h => ⟨dotSub s.pc h.1, h.2⟩
  obtain ⟨f, l, dot, afterDot, le, _⟩ := afterCall.split sub
  have positive : 0 < n := by
    have h := BitVec.lt_def.mp ready.positive
    rw [depth] at h
    omega
  have small : 8 * n ≤ 256 := depth ▸ cut.bound
  have count := call.chunks.trans (cut.chunks.trans chunks)
  have result := PersonDotReplay.replay_run he positive (by omega) count dot
  have packed := PersonDotReplay.packedValue u n (low ρ t) (high ρ t)
    (packedArguments ready cut call depth)
  have sum := result.2.2.2.1.trans packed
  have mem : f.mem = v.mem := result.2.2.1.trans call.mem
  have x : (fun i => (u.mem (u.reg 10 + BitVec.ofNat 64 i)).toInt + 128) = input t f := by
    funext i
    simp only [call.input, cut.input, call.mem, mem, input, sb]
  rw [x] at sum
  have lanes := cmp_lanes n small (low ρ t) (high ρ t) (input t f)
    (fun i _ => sb_range _ _) (fun i _ => by
      let byte := sb f.mem (loadVal .ld t.mem (t.reg 2 + 48) + BitVec.ofNat 64 i)
      have h : -128 ≤ byte ∧ byte ≤ 127 := sb_range _ _
      change 0 ≤ byte + 128 ∧ byte + 128 ≤ 255
      omega)
  refine ⟨f, l, ⟨result.1.trans call.link, result.2.1, ?_, ?_, ?_⟩,
    packSteps.trans (callSteps.trans (ReplaceUntypedRV64.steps_of_run sub dot)), by omega, afterDot⟩
  · rw [sum]
    exact lanes.1
  · rw [sum]
    exact lanes.2
  · rw [mem]
    exact cut.frame

#print axioms reachCall
#print axioms firstPackToDot

end Person.Fast.PackDot
