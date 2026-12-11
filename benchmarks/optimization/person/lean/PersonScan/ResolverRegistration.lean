import PersonScan.DispatchProcess

namespace PersonScan.ResolverRegistration

open NoCompiler NoCompiler.Rel NoCompiler.Rel.Gen NoCompiler.Rel.ReplaceMixed NoCompiler.Rel.ReplaceMixedElf
open Person.Fast.PersonFullUse Person.Fast.PersonEndpointUse
open PersonScan.CallerProvenance PersonScan.ConvEvalFrame

set_option maxRecDepth 12000
set_option maxHeartbeats 600000

def code : Code := ⟨0x83724, #[0x03800593#32, 0x02b50533#32, 0x0f810613#32, 0x03013683#32, 0x02813703#32, 0x02013783#32, 0x00a60533#32, 0x02d53823#32, 0x02e53423#32, 0x02f53023#32, 0x01813683#32, 0x01013703#32, 0x00813783#32, 0x00013803#32, 0x00d53c23#32, 0x00e53823#32, 0x00f53423#32, 0x01053023#32]⟩
def domain : Dom := [(0x83724, 72)]
def cuts : List (Word × Nat) := [(0x8376c, 1)]
def entry : Word := 0x83724
def fuel : Nat := 24

def tree : Gen.Replay :=
  (List.range code.words.size).foldr (fun k rest =>
    .next (code.base + BitVec.ofNat 64 (4*k)) (code.words[k]!.setWidth 64) rest)
    (.stop (some 0x8376c))

/-- The linked resolver has its 56-byte registration records at offset 8. -/
def resolverSlot (resolver index : Word) : Word := resolver + 8 + 56 * index

private def resolverBase : Tm := .rop .add (.var 2) (.rop .mul (.lit 56) (.var 10))

private def slotOffset (off : Nat) : Tm := .rop .add resolverBase (.lit (BitVec.ofNat 64 (248+off)))

private def tempOffset (off : Nat) : Tm :=
  if off = 0 then .var 2 else .rop .add (.var 2) (.lit (BitVec.ofNat 64 off))

private def upperCopy : Tm :=
  [48, 40, 32].foldl (fun m off =>
    .st 8 m (slotOffset off) (.ld .ld (.mvar 0) (tempOffset off))) (.mvar 0)

private def copied : Tm :=
  [24, 16, 8, 0].foldl (fun m off =>
    .st 8 m (slotOffset off) (.ld .ld upperCopy (tempOffset off))) upperCopy

private def outs := (play code domain cuts fuel entry [] tree).getD []

private theorem plan : (play code domain cuts fuel entry [] tree).isSome = true := by decide +kernel

private theorem valid :
    outs.all (fun o => o.1.pc == some 0x8376c && o.1.mem == copied &&
      Gen.get o.1 2 == .var 2 && Gen.get o.1 11 == .lit 56 && Gen.get o.1 12 == tempOffset 248) = true := by decide +kernel

private theorem copiedWord (s : State) (bounded : (s.reg 10).toNat < 5)
    (known : Registered s.mem (s.reg 2)) :
    Registered (copied.M (Gen.entryEnv (M := mach code) s))
      (resolverSlot (s.reg 2 + 240) (s.reg 10)) := by
  let base := s.reg 2 + 56 * s.reg 10
  have slot : resolverSlot (s.reg 2 + 240) (s.reg 10) + 24 = base + BitVec.ofNat 64 272 := by
    unfold resolverSlot base
    bv_omega
  unfold Registered
  rw [slot]
  have readTemp : read64 (upperCopy.M (Gen.entryEnv (M := mach code) s)) (s.reg 2 + 24) =
      read64 s.mem (s.reg 2 + 24) := by
    let j := (s.reg 10).toNat
    have upper (k : Nat) :
        base + BitVec.ofNat 64 (248+k) = s.reg 2 + BitVec.ofNat 64 (56*j + 248 + k) := by
      have mul : (56 : Word) * s.reg 10 = BitVec.ofNat 64 (56*j) := by
        rw [BitVec.ofNat_mul]
        unfold j
        rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
        rfl
      unfold base
      rw [mul, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_assoc]
    change read64 (writeLE (writeLE (writeLE s.mem (base + BitVec.ofNat 64 296)
        (read64 s.mem (s.reg 2 + 48)).toNat 8) (base + BitVec.ofNat 64 288)
        (read64 s.mem (s.reg 2 + 40)).toNat 8) (base + BitVec.ofNat 64 280)
        (read64 s.mem (s.reg 2 + 32)).toNat 8) (s.reg 2 + BitVec.ofNat 64 24) = _
    rw [upper 48, upper 40, upper 32]
    rw [read64_writeLE_other _ _ _ (i := 24) (j := 56*j + 248 + 32) (by decide) (by omega) (by omega)]
    rw [read64_writeLE_other _ _ _ (i := 24) (j := 56*j + 248 + 40) (by decide) (by omega) (by omega)]
    rw [read64_writeLE_other _ _ _ (i := 24) (j := 56*j + 248 + 48) (by decide) (by omega) (by omega)]
    rfl
  let m := upperCopy.M (Gen.entryEnv (M := mach code) s)
  change read64 (writeLE (writeLE (writeLE (writeLE m (base + BitVec.ofNat 64 272)
      (read64 m (s.reg 2 + 24)).toNat 8) (base + BitVec.ofNat 64 264)
      (read64 m (s.reg 2 + 16)).toNat 8) (base + BitVec.ofNat 64 256)
      (read64 m (s.reg 2 + 8)).toNat 8) (base + BitVec.ofNat 64 248)
      (read64 m (s.reg 2)).toNat 8) (base + BitVec.ofNat 64 272) = _
  rw [read64_writeLE_other _ _ _ (i := 272) (j := 248) (by decide) (by decide) (by decide),
    read64_writeLE_other _ _ _ (i := 272) (j := 256) (by decide) (by decide) (by decide),
    read64_writeLE_other _ _ _ (i := 272) (j := 264) (by decide) (by decide) (by decide),
    read64_writeLE_same, readTemp]
  exact known

structure Copied (s t : State) : Prop where
  pc : t.pc = 0x8376c
  sp : t.reg 2 = s.reg 2
  stride : t.reg 11 = 56
  tableBase : t.reg 12 = s.reg 2 + 248
  registered : Registered t.mem (resolverSlot (s.reg 2 + 240) (s.reg 10))
  frame : ∀ x, 56 ≤ (x - resolverSlot (s.reg 2 + 240) (s.reg 10)).toNat → t.mem x = s.mem x

private theorem copied_frame (s : State) {x : Word}
    (far : 56 ≤ (x - resolverSlot (s.reg 2 + 240) (s.reg 10)).toNat) :
    copied.M (Gen.entryEnv (M := mach code) s) x = s.mem x := by
  have storesExact : stores copied = ([0, 8, 16, 24, 32, 40, 48] : List Nat).map
      (fun j => (slotOffset j, 8)) := by decide
  rw [M_of_not_stores]
  · rfl
  · intro p mem
    rw [storesExact] at mem
    obtain ⟨j, inj, rfl⟩ := List.mem_map.mp mem
    have fit : j + 8 ≤ 56 := by
      simp at inj
      omega
    have offset : (BitVec.ofNat 64 j).toNat = j := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : j < 2^64)]
    let chosen := resolverSlot (s.reg 2 + 240) (s.reg 10)
    have eval : (slotOffset j).W (Gen.entryEnv (M := mach code) s) =
        chosen + BitVec.ofNat 64 j := by
      change s.reg 2 + 56 * s.reg 10 + BitVec.ofNat 64 (248+j) = _
      unfold chosen resolverSlot
      rw [BitVec.ofNat_add]
      bv_omega
    change 8 ≤ (x - (slotOffset j).W (Gen.entryEnv (M := mach code) s)).toNat
    rw [eval]
    have away : x - (chosen + BitVec.ofNat 64 j) = (x - chosen) - BitVec.ofNat 64 j := by bv_omega
    rw [away]
    change 56 ≤ (x - chosen).toNat at far
    bv_omega

private theorem copy_replay {s t : State}
    (pc : s.pc = entry) (live : s.exit = none) (link : aligned (s.reg 1) 4)
    (bounded : (s.reg 10).toNat < 5) (known : Registered s.mem (s.reg 2))
    (run : Core.Run (ReplaceCtxRV64.stepOf code) (inDom domain) s t) :
    Copied s t := by
  have rep := Gen.entrySide_rep (M := mach code) 1 s entry pc live trivial
  obtain ⟨_, counted⟩ := Core.Run.toN run
  obtain ⟨u, _, proved, _, tail, _⟩ := applyPlan (fun _ _ h => h) plan rep link
    (by simp [Path.Holds]) counted
    (Post := Copied s)
    (fun o member _ v represented => by
      have cert := List.all_eq_true.mp valid o member
      simp only [Bool.and_eq_true, beq_iff_eq] at cert
      have mem := represented.2.2.2.2.1
      rw [cert.1.1.1.2] at mem
      have sp := represented.2.2.1 2 (by decide)
      rw [cert.1.1.2] at sp
      have stride := represented.2.2.1 11 (by decide)
      rw [cert.1.2] at stride
      have base := represented.2.2.1 12 (by decide)
      rw [cert.2] at base
      change v.mem = copied.M (Gen.entryEnv (M := mach code) s) at mem
      refine ⟨pc_of_output represented cert.1.1.1.1, sp, stride, base, ?_, ?_⟩
      · rw [mem]
        exact copiedWord s bounded known
      · intro x far
        rw [mem]
        exact copied_frame s far)
  have outside : ¬ inDom domain u := fun active => (by decide : ¬ domain.mem 0x8376c)
    (proved.pc ▸ active.1)
  have final := tail.final outside
  subst t
  exact proved

private theorem binding {img : RV64Mixed.Image}
    (image : img = Person.Orig.imgL ∨ img = Person.ConvHot.imgR) : bindB img code = true := by
  have left : bindB Person.Orig.imgL code = true := by
    rw [bindB_eq, Person.Orig.fetchL]
    decide +kernel
  rcases image with rfl | rfl
  · exact left
  · rw [bindB_eq] at left ⊢
    rw [bindF_congr (g := Person.Orig.imgL.fetch), left]
    intro k hk
    have unchanged : (List.range code.words.size).all (fun k =>
      let p := code.base + BitVec.ofNat 64 (4*k)
      decide (¬ Person.ConvHot.Dc.mem p ∧ ¬ Person.ConvHot.Dq.mem p)) = true := by decide
    have safe := of_decide_eq_true (List.all_eq_true.mp unchanged k (List.mem_range.mpr hk))
    exact (Person.ConvHot.hfetch _ safe.1 safe.2).symm

/-- The inlined resolver insertion copies the actual ConvEval callback
from the temporary record into the allocated 56-byte registration slot. -/
theorem copy_into_resolver {OS : Type} {img : RV64Mixed.Image}
    {perm : OS → Perm} {exec : OS → Word → RV64Mixed.Width → Prop}
    {syscall : OS → State → LinuxProcess.Outcome OS → Prop} {s t : LinuxProcess.Config OS}
    (image : img = Person.Orig.imgL ∨ img = Person.ConvHot.imgR)
    (pc : s.cpu.integer.pc = entry) (live : s.cpu.integer.exit = none)
    (link : aligned (s.cpu.integer.reg 1) 4)
    (bounded : (s.cpu.integer.reg 10).toNat < 5)
    (known : Registered s.cpu.integer.mem (s.cpu.integer.reg 2))
    (run : Core.Run (LinuxProcess.Next (LinuxProcess.Step img perm exec syscall))
      (fun c => inDom domain c.cpu.integer) s t) :
    Copied s.cpu.integer t.cpu.integer :=
  copy_replay pc live link bounded known (contiguous_aligned_process_run (n := 18)
    (binding image) (by decide) (by decide +kernel) run (by rw [pc]; decide))

#print axioms copy_into_resolver
namespace Lookup

def code : Code := ⟨0x84d90, #[0x02000613, 0x02c58263, 0x12056603, 0x00060e63,
  0x03050513, 0x00052683, 0x00b68c63, 0xfff60613, 0x03850513, 0xfe0618e3,
  0x00000513, 0x00008067, 0xfd850513, 0x00008067]⟩

def domain : Dom := [(0x84d90, 44), (0x84dc0, 4)]
def cuts : List (Word × Nat) := [(0x84da4, 6), (0x84dbc, 1), (0x84dc4, 1)]
def entry : Word := 0x84d90
def fuel : Nat := 40

private def noMatch : Gen.Replay := .next 0x84db8 0x00000513 (.stop (some 0x84dbc))

private def search : Nat → Gen.Replay
  | 0 => .stop (some 0x84da4)
  | n+1 =>
    .next 0x84da4 0x00052683
      (.fork 0x84da8 0x00b68c63 (.next 0x84dc0 0xfd850513 (.stop (some 0x84dc4)))
        (.next 0x84dac 0xfff60613 (.next 0x84db0 0x03850513
          (.fork 0x84db4 0xfe0618e3 (search n) noMatch))))

def tree : Gen.Replay :=
  .next 0x84d90 0x02000613 (.fork 0x84d94 0x02c58263 noMatch
    (.next 0x84d98 0x12056603 (.fork 0x84d9c 0x00060e63 noMatch
      (.next 0x84da0 0x03050513 (search 5)))))

def registeredConv (s : State) : Prop :=
  ∀ k < (loadVal .lwu s.mem (s.reg 10 + 288)).toNat,
    let a := resolverSlot (s.reg 10) (BitVec.ofNat 64 k)
    loadVal .lw s.mem (a + 40) = 3 → Registered s.mem a

private def count : Tm := .ld .lwu (.mvar 0) (.rop .add (.var 10) (.lit 288))

private def remaining (n : Nat) : Tm :=
  let lhs := if n = 0 then count else .rop .add count (.lit (-(BitVec.ofNat 64 n)))
  .br .beq lhs (.lit 0)

private def found (p : Path) (value : Tm) (i : Nat) : Bool :=
  let op := .ld .lw (.mvar 0) (.rop .add (.var 10) (.lit (BitVec.ofNat 64 (48+56*i))))
  let same := Tm.br .beq (.rop .add (.var 11) (.rop .mul (.lit (-1)) op)) (.lit 0)
  value == .rop .add (.var 10) (.lit (BitVec.ofNat 64 (8+56*i))) && p.contains (same, true) &&
    (List.range (i+1)).all (fun n => p.contains (remaining n, false))

private def outputs := (play code domain cuts fuel entry [] tree).getD []

private theorem checked : (play code domain cuts fuel entry [] tree).isSome = true := by decide +kernel

private theorem outcomes :
    outputs.all (fun o =>
      let a0 := Gen.get o.1 10
      o.1.mem == .mvar 0 && Gen.get o.1 1 == .var 1 && Gen.get o.1 8 == .var 8 &&
      ((o.1.pc == some 0x84dbc && a0 == .lit 0) ||
        (o.1.pc == some 0x84dc4 && (List.range 5).any (found o.2 a0)) ||
        (List.range 6).all (fun n => o.2.contains (remaining n, false)))) = true := by
  decide +kernel

private theorem scanned {s : State} {p : Path} {n : Nat}
    (validated : (List.range n).all (fun j => p.contains (remaining j, false)) = true)
    (holds : p.Holds (Gen.entryEnv (M := mach code) s)) :
    n ≤ (loadVal .lwu s.mem (s.reg 10 + 288)).toNat := by
  let k := (loadVal .lwu s.mem (s.reg 10 + 288)).toNat
  apply Nat.le_of_not_gt
  intro bad
  have guard := holds _ (List.contains_iff_mem.mp (List.all_eq_true.mp validated _ (List.mem_range.mpr bad)))
  have actual : loadVal .lwu s.mem (s.reg 10 + 288) = BitVec.ofNat 64 k := by
    unfold k
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  by_cases zero : k = 0
  · have term : remaining k = remaining 0 := congrArg remaining zero
    rw [term] at guard
    change (loadVal .lwu s.mem (s.reg 10 + 288) == (0 : Word)) = false at guard
    rw [actual, zero] at guard
    contradiction
  · have term : remaining k =
        .br .beq (.rop .add count (.lit (-(BitVec.ofNat 64 k)))) (.lit 0) := by
      unfold remaining
      rw [ite_eq_right zero]
    rw [term] at guard
    change ((loadVal .lwu s.mem (s.reg 10 + 288) + (-BitVec.ofNat 64 k)) == (0 : Word)) = false at guard
    rw [actual, BitVec.add_neg_eq_sub, BitVec.sub_self] at guard
    contradiction

/-- Every successful Conv2D lookup observes a callback from a matching
live resolver slot. A failed lookup preserves memory and returns null. -/
theorem lookup {s t : State}
    (pc : s.pc = entry) (live : s.exit = none) (link : aligned (s.reg 1) 4)
    (key : s.reg 11 = 3) (size : (loadVal .lwu s.mem (s.reg 10 + 288)).toNat ≤ 5)
    (registry : registeredConv s)
    (run : Core.Run (ReplaceCtxRV64.stepOf code) (inDom domain) s t) :
    t.mem = s.mem ∧ t.reg 1 = s.reg 1 ∧ t.reg 8 = s.reg 8 ∧
      ((t.pc = 0x84dbc ∧ t.reg 10 = 0) ∨ (t.pc = 0x84dc4 ∧ Registered t.mem (t.reg 10))) := by
  let ρ := Gen.entryEnv (M := mach code) s
  have rep := Gen.entrySide_rep (M := mach code) 1 s entry pc live trivial
  obtain ⟨_, n⟩ := Core.Run.toN run
  obtain ⟨u, _, proof, _, tail, _⟩ := applyPlan (fun _ _ h => h) checked rep link
    (by simp [Path.Holds]) n
    (Post := fun v => v.mem = s.mem ∧ v.reg 1 = s.reg 1 ∧ v.reg 8 = s.reg 8 ∧
      ((v.pc = 0x84dbc ∧ v.reg 10 = 0) ∨ (v.pc = 0x84dc4 ∧ Registered v.mem (v.reg 10))))
    (fun o member hp v result => by
      have certificate := List.all_eq_true.mp outcomes o member
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at certificate
      obtain ⟨⟨⟨m, ra⟩, slot⟩, branch⟩ := certificate
      have sameMem : v.mem = s.mem := by
        have mem := result.2.2.2.2.1
        rw [m] at mem
        exact mem
      have sameRA : v.reg 1 = s.reg 1 := by
        have pin := result.2.2.1 1 (by decide)
        rw [ra] at pin
        exact pin
      have sameSlot : v.reg 8 = s.reg 8 := by
        have pin := result.2.2.1 8 (by decide)
        rw [slot] at pin
        exact pin
      refine ⟨sameMem, sameRA, sameSlot, ?_⟩
      rcases branch with (⟨out, null⟩ | ⟨out, present⟩) | excess
      · have returned := result.2.2.1 10 (by decide)
        rw [null] at returned
        exact Or.inl ⟨pc_of_output result out, returned⟩
      · obtain ⟨k, included, matchData⟩ := List.any_eq_true.mp present
        simp only [found, Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at matchData
        have value := result.2.2.1 10 (by decide)
        rw [matchData.1.1] at value
        have ret : v.reg 10 = resolverSlot (s.reg 10) (BitVec.ofNat 64 k) := by
          change v.reg 10 = s.reg 10 + BitVec.ofNat 64 (8+56*k) at value
          rw [value, resolverSlot, BitVec.ofNat_add, BitVec.ofNat_mul, BitVec.add_assoc]
          rfl
        have callback := hp _ matchData.1.2
        change ((s.reg 11 + (-1 : Word) * loadVal .lw s.mem
          (s.reg 10 + BitVec.ofNat 64 (48+56*k))) == (0 : Word)) = true at callback
        have op : loadVal .lw s.mem (resolverSlot (s.reg 10) (BitVec.ofNat 64 k) + 40) = 3 := by
          have eq := beq_iff_eq.mp callback
          change s.reg 11 + (-1#64) * loadVal .lw s.mem
            (s.reg 10 + BitVec.ofNat 64 (48+56*k)) = 0 at eq
          rw [key, ← BitVec.neg_eq_neg_one_mul, BitVec.add_neg_eq_sub] at eq
          have address : resolverSlot (s.reg 10) (BitVec.ofNat 64 k) + 40 =
              s.reg 10 + BitVec.ofNat 64 (48+56*k) := by
            unfold resolverSlot
            rw [BitVec.ofNat_add, BitVec.ofNat_mul, ← BitVec.add_assoc]
            change s.reg 10 + 8 + 56 * BitVec.ofNat 64 k + 40 =
              s.reg 10 + 48 + 56 * BitVec.ofNat 64 k
            bv_omega
          rw [address]
          bv_omega
        refine Or.inr ⟨pc_of_output result out, ?_⟩
        rw [sameMem, ret]
        exact registry _ (scanned matchData.2 hp) op
      · have impossible := scanned excess hp
        omega)
  have outside : ¬ inDom domain u := by
    intro active
    rcases proof.2.2.2 with ⟨pc, _⟩ | ⟨pc, _⟩
    · exact (by decide : ¬ domain.mem 0x84dbc) (pc ▸ active.1)
    · exact (by decide : ¬ domain.mem 0x84dc4) (pc ▸ active.1)
  have final := tail.final outside
  subst t
  exact proof

#print axioms lookup

private def indexes : List Nat := List.range 11 ++ [12]

private theorem coverage (u : State) (active : inDom domain u) (alignedPc : aligned u.pc 4) :
    ∃ i successors, code.instr u.pc = some i ∧
      staticSuccs u.pc .ordinary (.integer i) = some successors ∧ ∀ p ∈ successors, aligned p 4 := by
  let d := (u.pc - code.base).toNat
  have regions : d < 44 ∨ (u.pc - 0x84dc0).toNat < 4 := by
    simpa [Shared.Dom.mem, Shared.Region.mem, domain, code, d] using active.1
  have range : d < 44 ∨ (48 ≤ d ∧ d < 52) := by
    rcases regions with h | h
    · exact Or.inl h
    · right
      have eq : u.pc - code.base = (u.pc - 0x84dc0) + 48 := by
        calc
          _ = (u.pc - code.base - (48 : Word)) + 48 := (BitVec.sub_add_cancel _ _).symm
          _ = _ := by rw [BitVec.sub_sub]; rfl
      unfold d
      rw [eq, BitVec.toNat_add]
      change 48 ≤ ((u.pc - 0x84dc0).toNat + 48) % 2^64 ∧
        ((u.pc - 0x84dc0).toNat + 48) % 2^64 < 52
      rw [Nat.mod_eq_of_lt (by omega)]
      omega
  have multiple : d % 4 = 0 := by
    change u.pc.toNat % 4 = 0 at alignedPc
    unfold d code
    bv_omega
  have k : d / 4 ∈ indexes := by
    simp only [indexes, List.mem_append, List.mem_range, List.mem_singleton]
    omega
  have pc : u.pc = code.base + BitVec.ofNat 64 (4*(d/4)) := by
    rw [Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero multiple)]
    unfold d
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
    bv_omega
  have checked : indexes.all (alignedCodeRow code) = true := by decide +kernel
  have row := List.all_eq_true.mp checked _ k
  unfold alignedCodeRow at row
  simp only [Id.run] at row
  split at row
  · rename_i i instruction
    split at row
    · rename_i succ pcs
      exact ⟨i, succ, pc.symm ▸ instruction, pc.symm ▸ pcs,
        fun p h => of_decide_eq_true (List.all_eq_true.mp row p h)⟩
    · contradiction
  · contradiction

private theorem bindLookup {img : RV64Mixed.Image}
    (image : img = Person.Orig.imgL ∨ img = Person.ConvHot.imgR) : bindB img code = true := by
  have source : bindB Person.Orig.imgL code = true := by
    rw [bindB_eq, Person.Orig.fetchL]
    decide +kernel
  rcases image with rfl | rfl
  · exact source
  · rw [bindB_eq] at source ⊢
    rw [bindF_congr (g := Person.Orig.imgL.fetch), source]
    intro k hk
    have unchanged : (List.range code.words.size).all (fun k =>
      let p := code.base + BitVec.ofNat 64 (4*k)
      decide (¬ Person.ConvHot.Dc.mem p ∧ ¬ Person.ConvHot.Dq.mem p)) = true := by decide
    have safe := of_decide_eq_true (List.all_eq_true.mp unchanged k (List.mem_range.mpr hk))
    exact (Person.ConvHot.hfetch _ safe.1 safe.2).symm

/-- Resolve the live Conv2D registration and follow the actual returning
edge of FindOp back into the node population routine. -/
theorem lookup_process {OS : Type} {img : RV64Mixed.Image}
    {perm : OS → Perm} {exec : OS → Word → RV64Mixed.Width → Prop}
    {syscall : OS → State → LinuxProcess.Outcome OS → Prop} {s ret t : LinuxProcess.Config OS}
    (image : img = Person.Orig.imgL ∨ img = Person.ConvHot.imgR)
    (pc : s.cpu.integer.pc = entry) (live : s.cpu.integer.exit = none)
    (link : s.cpu.integer.reg 1 = 0x8a844)
    (key : s.cpu.integer.reg 11 = 3)
    (size : (loadVal .lwu s.cpu.integer.mem (s.cpu.integer.reg 10 + 288)).toNat ≤ 5)
    (registry : registeredConv s.cpu.integer)
    (run : Core.Run (LinuxProcess.Next (LinuxProcess.Step img perm exec syscall))
      (fun c => inDom domain c.cpu.integer) s ret)
    (edge : LinuxProcess.Next (LinuxProcess.Step img perm exec syscall) ret t) :
    t.cpu.integer.pc = 0x8a844 ∧ t.cpu.integer.mem = s.cpu.integer.mem ∧
      t.cpu.integer.reg 8 = s.cpu.integer.reg 8 ∧
      (t.cpu.integer.reg 10 = 0 ∨ Registered t.cpu.integer.mem (t.cpu.integer.reg 10)) := by
  have plain := bound_aligned_process_run (bindLookup image) coverage run (by rw [pc]; decide)
  obtain ⟨mem, ra, slot, result⟩ := lookup pc live (by rw [link]; decide) key size registry plain
  have retStep (addr : Word) (here : ret.cpu.integer.pc = addr)
      (fetched : Person.Orig.imgL.fetch addr = some (.ordinary, 0x00008067))
      (conv : ¬ Person.ConvHot.Dc.mem addr) (requant : ¬ Person.ConvHot.Dq.mem addr) :
      t.cpu.integer = ret.cpu.integer.setPc 0x8a844 :=
    ordinary_process_effect image here fetched conv requant
      (show RV64Mixed.decodeFetched (.ordinary, 0x00008067) =
        some (.integer (.jalr 0 1 0)) by decide) (by decide)
      (by simp only [RV64Mixed.execInteger, ra, link, RV64.Lower.setReg_zero]; rfl) edge
  have effect : t.cpu.integer = ret.cpu.integer.setPc 0x8a844 := by
    rcases result with ⟨stopped, _⟩ | ⟨stopped, _⟩ <;>
      exact retStep _ stopped (by rw [Person.Orig.fetchL]; decide +kernel) (by decide) (by decide)
  refine ⟨congrArg State.pc effect, ?_, ?_, ?_⟩
  · rw [effect, State.setPc_mem, mem]
  · rw [effect, State.setPc_reg, slot]
  · rw [effect, State.setPc_mem, State.setPc_reg]
    exact result.imp And.right And.right

#print axioms lookup_process

end Lookup

def NodePublishPC (s : State) : Prop := s.pc ∈ ([0x8a844, 0x8a848, 0x8a84c] : List Word)

private theorem take {σ : Type} {step : σ → σ → Prop} {D : σ → Prop} {s t : σ}
    (run : Core.Run step D s t) (inside : D s) : ∃ u, step s u ∧ Core.Run step D u t := by
  cases run with
  | done outside => exact (outside inside).elim
  | step _ one tail => exact ⟨_, one, tail⟩

/-- A successful live resolver lookup is installed into the actual node
field, including the finalized callback provenance consumed by dispatch. -/
theorem populate_conv_node {OS : Type} {img : RV64Mixed.Image}
    {perm : OS → Perm} {exec : OS → Word → RV64Mixed.Width → Prop}
    {syscall : OS → State → LinuxProcess.Outcome OS → Prop}
    {s inner found t : LinuxProcess.Config OS} {node : Word}
    (image : img = Person.Orig.imgL ∨ img = Person.ConvHot.imgR)
    (pc : s.cpu.integer.pc = Lookup.entry) (live : s.cpu.integer.exit = none)
    (link : s.cpu.integer.reg 1 = 0x8a844)
    (key : s.cpu.integer.reg 11 = 3)
    (size : (loadVal .lwu s.cpu.integer.mem (s.cpu.integer.reg 10 + 288)).toNat ≤ 5)
    (registry : Lookup.registeredConv s.cpu.integer)
    (slot : s.cpu.integer.reg 8 = node + 56)
    (lookup : Core.Run (LinuxProcess.Next (LinuxProcess.Step img perm exec syscall))
      (fun c => inDom Lookup.domain c.cpu.integer) s inner)
    (returned : LinuxProcess.Next (LinuxProcess.Step img perm exec syscall) inner found)
    (nonnull : found.cpu.integer.reg 10 ≠ 0)
    (separate : ∀ i < 8, 8 ≤ (found.cpu.integer.reg 10 + 24 + BitVec.ofNat 64 i - (node + 56)).toNat)
    (publish : Core.Run (LinuxProcess.Next (LinuxProcess.Step img perm exec syscall))
      (fun c => NodePublishPC c.cpu.integer) found t) :
    t.cpu.integer.pc = 0x8a850 ∧ PersonScan.DispatchProcess.RegisteredNode t.cpu.integer.mem node := by
  obtain ⟨start, _, keepSlot, target⟩ :=
    Lookup.lookup_process image pc live link key size registry lookup returned
  have registered := target.resolve_left nonnull
  obtain ⟨a, move, tail⟩ := take publish (by unfold NodePublishPC; rw [start]; decide)
  have aEq := ordinary_process_effect image start (raw := 0x00050593)
    (by rw [Person.Orig.fetchL]; decide +kernel) (by decide) (by decide)
    (show RV64Mixed.decodeFetched (.ordinary, 0x00050593) =
      some (.integer (.iop .addi 11 10 0)) by decide) (by decide)
    (endState := (found.cpu.integer.setReg 11 (found.cpu.integer.reg 10)).setPc 0x8a848)
    (by
      simp only [RV64Mixed.execInteger, NoCompiler.exec, start]
      have register : evalI .addi (found.cpu.integer.reg 10) ((0 : BitVec 12).signExtend 64) = found.cpu.integer.reg 10 :=
        BitVec.add_zero _
      rw [register]
      rfl) move
  have aPc : a.cpu.integer.pc = 0x8a848 := congrArg State.pc aEq
  obtain ⟨b, clear, tail⟩ := take tail (by unfold NodePublishPC; rw [aPc]; decide)
  have bEq := ordinary_process_effect image aPc (raw := 0x00000513)
    (by rw [Person.Orig.fetchL]; decide +kernel) (by decide) (by decide)
    (show RV64Mixed.decodeFetched (.ordinary, 0x00000513) =
      some (.integer (.iop .addi 10 0 0)) by decide) (by decide)
    (endState := (a.cpu.integer.setReg 10 0).setPc 0x8a84c)
    (by simp only [RV64Mixed.execInteger, NoCompiler.exec, aPc, State.reg_zero]; rfl) clear
  have bPc : b.cpu.integer.pc = 0x8a84c := congrArg State.pc bEq
  have bSlot : b.cpu.integer.reg 8 = node + 56 := by
    rw [bEq, State.setPc_reg, State.reg_setReg_other _ 10 _ 8 (by decide),
      aEq, State.setPc_reg, State.reg_setReg_other _ 11 _ 8 (by decide), keepSlot, slot]
  have bObj : b.cpu.integer.reg 11 = found.cpu.integer.reg 10 := by
    rw [bEq, State.setPc_reg, State.reg_setReg_other _ 10 _ 11 (by decide),
      aEq, State.setPc_reg, State.reg_setReg_same _ _ _ (by decide)]
  have bMem : b.cpu.integer.mem = found.cpu.integer.mem := by
    rw [bEq, State.setPc_mem, State.setReg_mem, aEq, State.setPc_mem, State.setReg_mem]
  obtain ⟨ret, store, tail⟩ := take tail (by unfold NodePublishPC; rw [bPc]; decide)
  obtain ⟨done, ptr, frame⟩ := PersonScan.DispatchProcess.publish_node_registration image bPc bSlot store
  have outside : ¬ NodePublishPC ret.cpu.integer := by unfold NodePublishPC; rw [done]; decide
  have final := (Core.Run.toN tail).choose_spec.final outside
  subst t
  refine ⟨done, ?_⟩
  unfold PersonScan.DispatchProcess.RegisteredNode
  rw [ptr, bObj]
  exact registered_frame registered (fun i hi => (frame _ (separate i hi)).trans (congrFun bMem _))

#print axioms populate_conv_node

end PersonScan.ResolverRegistration
