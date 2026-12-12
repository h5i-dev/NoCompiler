import Person.Program.Dispatch.Process

namespace Person.Program.Dispatch.ResolverRegistration

open NoCompiler NoCompiler.Rel NoCompiler.Rel.Gen NoCompiler.Rel.ReplaceMixed NoCompiler.Rel.ReplaceMixedElf
open Person.Fast.PersonFullUse Person.Fast.PersonEndpointUse
open Person.Program.Caller.Provenance Person.Program.Tensor.EvalFrame

set_option maxRecDepth 12000
set_option maxHeartbeats 600000

inductive AddSite where
  | avgPool | conv2d | depthwise | reshape | softmax
  deriving DecidableEq

def AddSite.copyPC : AddSite → Word
  | .avgPool => 0x83614
  | .conv2d => 0x83724
  | .depthwise => 0x83834
  | .reshape => 0x83944
  | .softmax => 0x83a54

def AddSite.tag : AddSite → Word
  | .avgPool => 1
  | .conv2d => 3
  | .depthwise => 4
  | .reshape => 22
  | .softmax => 25

def AddSite.stampPC (site : AddSite) : Word := site.copyPC + 72

def AddSite.finishedPC (site : AddSite) : Word := site.stampPC + 28

def codeAt (site : AddSite) : Code := ⟨site.copyPC, #[0x03800593#32, 0x02b50533#32, 0x0f810613#32, 0x03013683#32, 0x02813703#32, 0x02013783#32, 0x00a60533#32, 0x02d53823#32, 0x02e53423#32, 0x02f53023#32, 0x01813683#32, 0x01013703#32, 0x00813783#32, 0x00013803#32, 0x00d53c23#32, 0x00e53823#32, 0x00f53423#32, 0x01053023#32]⟩
def copyDomain (site : AddSite) : Dom := [(site.copyPC, 72)]
private def copyCuts (site : AddSite) : List (Word × Nat) := [(site.stampPC, 1)]

def code := codeAt .conv2d
def domain := copyDomain .conv2d
def entry := AddSite.copyPC .conv2d

private def tree (site : AddSite) : Gen.Replay :=
  let code := codeAt site
  (List.range code.words.size).foldr (fun k rest =>
    .next (code.base + BitVec.ofNat 64 (4*k)) (code.words[k]!.setWidth 64) rest)
    (.stop (some site.stampPC))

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

private def resultPaths (site : AddSite) :=
  play (codeAt site) (copyDomain site) (copyCuts site) 24 site.copyPC [] (tree site)

private theorem plan (site : AddSite) : (resultPaths site).isSome = true := by
  cases site <;> decide +kernel

private theorem valid (site : AddSite) :
    ((resultPaths site).getD []).all (fun o => o.1.pc == some site.stampPC && o.1.mem == copied &&
      Gen.get o.1 2 == .var 2 && Gen.get o.1 11 == .lit 56 && Gen.get o.1 12 == tempOffset 248 &&
      Gen.get o.1 1 == .var 1) = true := by
  cases site <;> decide +kernel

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

structure CopiedAt (site : AddSite) (s t : State) : Prop where
  pc : t.pc = site.stampPC
  live : t.exit = none
  ra : t.reg 1 = s.reg 1
  sp : t.reg 2 = s.reg 2
  stride : t.reg 11 = 56
  tableBase : t.reg 12 = s.reg 2 + 248
  registered : site = .conv2d → Registered t.mem (resolverSlot (s.reg 2 + 240) (s.reg 10))
  frame : ∀ x, 56 ≤ (x - resolverSlot (s.reg 2 + 240) (s.reg 10)).toNat → t.mem x = s.mem x

abbrev Copied := CopiedAt .conv2d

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

private theorem copy_replay {site : AddSite} {s t : State}
    (pc : s.pc = site.copyPC) (live : s.exit = none) (link : aligned (s.reg 1) 4)
    (bounded : (s.reg 10).toNat < 5) (known : site = .conv2d → Registered s.mem (s.reg 2))
    (run : Core.Run (ReplaceCtxRV64.stepOf (codeAt site)) (inDom (copyDomain site)) s t) :
    CopiedAt site s t := by
  have rep := Gen.entrySide_rep (M := mach (codeAt site)) 1 s site.copyPC pc live trivial
  obtain ⟨_, counted⟩ := Core.Run.toN run
  obtain ⟨u, _, proved, _, tail, _⟩ := applyPlan (fun _ _ h => h) (plan site) rep link
    (by simp [Path.Holds]) counted
    (Post := CopiedAt site s)
    (fun o member _ v represented => by
      have cert := List.all_eq_true.mp (valid site) o member
      simp only [Bool.and_eq_true, beq_iff_eq] at cert
      have mem := represented.2.2.2.2.1
      rw [cert.1.1.1.1.2] at mem
      have sp := represented.2.2.1 2 (by decide)
      rw [cert.1.1.1.2] at sp
      have stride := represented.2.2.1 11 (by decide)
      rw [cert.1.1.2] at stride
      have base := represented.2.2.1 12 (by decide)
      rw [cert.1.2] at base
      have ra := represented.2.2.1 1 (by decide)
      rw [cert.2] at ra
      change v.mem = copied.M (Gen.entryEnv (M := mach code) s) at mem
      refine ⟨pc_of_output represented cert.1.1.1.1.1, represented.2.1, ra, sp, stride, base, ?_, ?_⟩
      · intro conv
        rw [mem]
        exact copiedWord s bounded (known conv)
      · intro x far
        rw [mem]
        exact copied_frame s far)
  have endCode : ¬ (copyDomain site).mem site.stampPC := by cases site <;> decide
  have outside : ¬ inDom (copyDomain site) u := fun active => endCode (proved.pc ▸ active.1)
  have final := tail.final outside
  subst t
  exact proved

private theorem binding {img : RV64Mixed.Image} (site : AddSite)
    (image : img = Person.Orig.imgL ∨ img = Person.ConvHot.imgR) : bindB img (codeAt site) = true := by
  have left : bindB Person.Orig.imgL (codeAt site) = true := by
    rw [bindB_eq, Person.Orig.fetchL]
    cases site <;> decide +kernel
  rcases image with rfl | rfl
  · exact left
  · rw [bindB_eq] at left ⊢
    rw [bindF_congr (g := Person.Orig.imgL.fetch), left]
    intro k hk
    have unchanged : (List.range (codeAt site).words.size).all (fun k =>
      let p := (codeAt site).base + BitVec.ofNat 64 (4*k)
      decide (¬ Person.ConvHot.Dc.mem p ∧ ¬ Person.ConvHot.Dq.mem p)) = true := by
      cases site <;> decide
    have safe := of_decide_eq_true (List.all_eq_true.mp unchanged k (List.mem_range.mpr hk))
    exact (Person.ConvHot.hfetch _ safe.1 safe.2).symm

theorem copy_at_site {OS : Type} {img : RV64Mixed.Image}
    {perm : OS → Perm} {exec : OS → Word → RV64Mixed.Width → Prop}
    {syscall : OS → State → LinuxProcess.Outcome OS → Prop} {s t : LinuxProcess.Config OS}
    {site : AddSite}
    (image : img = Person.Orig.imgL ∨ img = Person.ConvHot.imgR)
    (pc : s.cpu.integer.pc = site.copyPC) (live : s.cpu.integer.exit = none)
    (link : aligned (s.cpu.integer.reg 1) 4)
    (bounded : (s.cpu.integer.reg 10).toNat < 5)
    (known : site = .conv2d → Registered s.cpu.integer.mem (s.cpu.integer.reg 2))
    (run : Core.Run (LinuxProcess.Next (LinuxProcess.Step img perm exec syscall))
      (fun c => inDom (copyDomain site) c.cpu.integer) s t) :
    CopiedAt site s.cpu.integer t.cpu.integer := by
  have align : aligned site.copyPC 4 := by cases site <;> decide
  have rows : (List.range 18).all (alignedCodeRow (codeAt site)) = true := by
    cases site <;> decide +kernel
  exact copy_replay pc live link bounded known (contiguous_aligned_process_run (n := 18)
    (binding site image) align rows run (pc.symm ▸ align))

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
  copy_at_site (site := .conv2d) image pc live link bounded (fun _ => known) run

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

theorem registeredConv_transport {s t : State}
    (registered : registeredConv s) (resolver : t.reg 10 = s.reg 10)
    (count : ∀ i < 4, t.mem (s.reg 10 + 288 + BitVec.ofNat 64 i) =
      s.mem (s.reg 10 + 288 + BitVec.ofNat 64 i))
    (tags : ∀ k < (loadVal .lwu s.mem (s.reg 10 + 288)).toNat,
      let a := resolverSlot (s.reg 10) (BitVec.ofNat 64 k)
      ∀ i < 4, t.mem (a + 40 + BitVec.ofNat 64 i) = s.mem (a + 40 + BitVec.ofNat 64 i))
    (callbacks : ∀ k < (loadVal .lwu s.mem (s.reg 10 + 288)).toNat,
      let a := resolverSlot (s.reg 10) (BitVec.ofNat 64 k)
      ∀ i < 8, t.mem (a + 24 + BitVec.ofNat 64 i) = s.mem (a + 24 + BitVec.ofNat 64 i)) :
    registeredConv t := by
  have len : loadVal .lwu t.mem (s.reg 10 + 288) = loadVal .lwu s.mem (s.reg 10 + 288) :=
    loadVal_congr .lwu (readLE_congr count)
  unfold registeredConv
  rw [resolver, len]
  intro k live
  dsimp only
  intro matched
  have tag := loadVal_congr .lw (readLE_congr (tags k live))
  exact registered_frame (registered k live (tag.symm.trans matched)) (callbacks k live)

private def count : Tm := .ld .lwu (.mvar 0) (.rop .add (.var 10) (.lit 288))

private def remaining (n : Nat) : Tm :=
  let lhs := if n = 0 then count else .rop .add count (.lit (-(BitVec.ofNat 64 n)))
  .br .beq lhs (.lit 0)

private def compares (i : Nat) : Tm :=
  let op := .ld .lw (.mvar 0) (.rop .add (.var 10) (.lit (BitVec.ofNat 64 (48+56*i))))
  .br .beq (.rop .add (.var 11) (.rop .mul (.lit (-1)) op)) (.lit 0)

private def found (p : Path) (value : Tm) (i : Nat) : Bool :=
  value == .rop .add (.var 10) (.lit (BitVec.ofNat 64 (8+56*i))) && p.contains (compares i, true) &&
    (List.range (i+1)).all (fun n => p.contains (remaining n, false))

private def reserved : Tm :=
  .br .beq (.rop .add (.var 11) (.lit 0xffffffffffffffe0#64)) (.lit 0)

private def fails (p : Path) : Bool :=
  p.contains (reserved, true) ||
    (List.range 6).any (fun n =>
      p.contains (remaining n, true) && (List.range n).all (fun k => p.contains (compares k, false)))

def NotPresent (s : State) : Prop :=
  s.reg 11 = 32 ∨ ∀ k < (loadVal .lwu s.mem (s.reg 10 + 288)).toNat,
    loadVal .lw s.mem (resolverSlot (s.reg 10) (BitVec.ofNat 64 k) + 40) ≠ s.reg 11

private def outputs := (play code domain cuts fuel entry [] tree).getD []

private theorem checked : (play code domain cuts fuel entry [] tree).isSome = true := by decide +kernel

private theorem outcomes :
    outputs.all (fun o =>
      let a0 := Gen.get o.1 10
      o.1.mem == .mvar 0 && Gen.get o.1 1 == .var 1 && Gen.get o.1 8 == .var 8 && Gen.get o.1 2 == .var 2 &&
      ((o.1.pc == some 0x84dbc && a0 == .lit 0 && fails o.2) ||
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

private theorem tag_address (base : Word) (k : Nat) :
    resolverSlot base (BitVec.ofNat 64 k) + 40 = base + BitVec.ofNat 64 (48+56*k) := by
  unfold resolverSlot
  rw [BitVec.ofNat_add, BitVec.ofNat_mul, ← BitVec.add_assoc]
  change base + 8 + 56 * BitVec.ofNat 64 k + 40 = base + 48 + 56 * BitVec.ofNat 64 k
  bv_omega

private theorem eq_of_cancel (x y : Word) (h : x + (-y) = 0) : x = y := by
  have diff : x - y = 0 := (BitVec.sub_eq_add_neg x y).trans h
  exact (BitVec.sub_add_cancel x y).symm.trans ((congrArg (fun z => z + y) diff).trans (BitVec.zero_add y))

private theorem reserved_eval (s : State) :
    reserved.B (Gen.entryEnv (M := mach code) s) =
      evalBr .beq (evalR .add (s.reg 11) 0xffffffffffffffe0#64) 0 := by
  have query : (Tm.var 11).W (Gen.entryEnv (M := mach code) s) = s.reg 11 := by
    change NoCompiler.Rel.regN s 11 = s.reg 11
    simp only [NoCompiler.Rel.regN, show 11 < 32 by decide, dite_true]
    exact congrArg s.reg (Fin.ext rfl)
  unfold reserved
  rw [Tm.B_br, Tm.W_rop, Tm.W_lit, Tm.W_lit, query]

private theorem reserved_key {s : State}
    (test : reserved.B (Gen.entryEnv (M := mach code) s) = true) : s.reg 11 = 32 := by
  have signal := (reserved_eval s).symm.trans test
  change ((s.reg 11 + 0xffffffffffffffe0#64) == (0 : Word)) = true at signal
  have probe : s.reg 11 + 0xffffffffffffffe0#64 = (0 : Word) := beq_iff_eq.mp signal
  have complement : 0xffffffffffffffe0#64 + 32#64 = 0#64 := by decide +kernel
  have result : s.reg 11 = 32#64 := calc
    s.reg 11 = s.reg 11 + 0#64 := (BitVec.add_zero (s.reg 11)).symm
    _ = s.reg 11 + (0xffffffffffffffe0#64 + 32#64) := congrArg (s.reg 11 + ·) complement.symm
    _ = (s.reg 11 + 0xffffffffffffffe0#64) + 32#64 := (BitVec.add_assoc _ _ _).symm
    _ = (0 : Word) + 32#64 := congrArg (· + 32#64) probe
    _ = 32#64 := BitVec.zero_add _
  exact result

private theorem exact_count {s : State} {n : Nat}
    (check : (remaining n).B (Gen.entryEnv (M := mach code) s) = true) :
    loadVal .lwu s.mem (s.reg 10 + 288) = BitVec.ofNat 64 n := by
  by_cases zero : n = 0
  · subst n
    change (loadVal .lwu s.mem (s.reg 10 + 288) == (0 : Word)) = true at check
    exact beq_iff_eq.mp check
  · unfold remaining at check
    rw [ite_eq_right zero] at check
    change ((loadVal .lwu s.mem (s.reg 10 + 288) +
      (-BitVec.ofNat 64 n)) == (0 : Word)) = true at check
    exact eq_of_cancel _ _ (beq_iff_eq.mp check)

private theorem tag_mismatch {s : State} {k : Nat}
    (different : (compares k).B (Gen.entryEnv (M := mach code) s) = false) :
    loadVal .lw s.mem (resolverSlot (s.reg 10) (BitVec.ofNat 64 k) + 40) ≠ s.reg 11 := by
  intro tag
  change ((s.reg 11 + (-1 : Word) * loadVal .lw s.mem
    (s.reg 10 + BitVec.ofNat 64 (48+56*k))) == (0 : Word)) = false at different
  rw [← tag_address, tag] at different
  have zero : s.reg 11 + (-1 : Word) * s.reg 11 = 0 := by
    change s.reg 11 + (-1#64) * s.reg 11 = 0#64
    rw [← BitVec.neg_eq_neg_one_mul, BitVec.add_right_neg]
  rw [zero] at different
  exact (by decide : true ≠ false) different

private theorem failed_lookup {s : State} {p : Path} (failed : fails p = true)
    (holds : p.Holds (Gen.entryEnv (M := mach code) s)) : NotPresent s := by
  simp only [fails, Bool.or_eq_true] at failed
  rcases failed with reservedPath | ordinary
  · have tested := List.contains_iff_mem.mp reservedPath
    exact Or.inl (reserved_key (holds (reserved, true) tested))
  · right
    obtain ⟨n, member, test⟩ := List.any_eq_true.mp ordinary
    have nBound := List.mem_range.mp member
    simp only [Bool.and_eq_true] at test
    have done := holds (remaining n, true) (List.contains_iff_mem.mp test.1)
    have amount := exact_count done
    intro k kBound
    rw [amount, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n < 2^64)] at kBound
    have checked := List.all_eq_true.mp test.2 k (List.mem_range.mpr kBound)
    exact tag_mismatch (holds (compares k, false) (List.contains_iff_mem.mp checked))

/-- Lookup is read-only, and every non-null result names an in-bounds
live slot bearing the queried operation tag. -/
theorem lookup_tag {s t : State}
    (pc : s.pc = entry) (live : s.exit = none) (link : aligned (s.reg 1) 4)
    (size : (loadVal .lwu s.mem (s.reg 10 + 288)).toNat ≤ 5)
    (run : Core.Run (ReplaceCtxRV64.stepOf code) (inDom domain) s t) :
    t.mem = s.mem ∧ t.reg 1 = s.reg 1 ∧ t.reg 8 = s.reg 8 ∧ t.reg 2 = s.reg 2 ∧ t.exit = none ∧
      ((t.pc = 0x84dbc ∧ t.reg 10 = 0 ∧ NotPresent s) ∨ (t.pc = 0x84dc4 ∧
        ∃ k < (loadVal .lwu s.mem (s.reg 10 + 288)).toNat,
          t.reg 10 = resolverSlot (s.reg 10) (BitVec.ofNat 64 k) ∧
          loadVal .lw s.mem (t.reg 10 + 40) = s.reg 11)) := by
  let ρ := Gen.entryEnv (M := mach code) s
  have rep := Gen.entrySide_rep (M := mach code) 1 s entry pc live trivial
  obtain ⟨_, n⟩ := Core.Run.toN run
  obtain ⟨u, _, proof, _, tail, _⟩ := applyPlan (fun _ _ h => h) checked rep link
    (by simp [Path.Holds]) n
    (Post := fun v => v.mem = s.mem ∧ v.reg 1 = s.reg 1 ∧ v.reg 8 = s.reg 8 ∧ v.reg 2 = s.reg 2 ∧
      v.exit = none ∧ ((v.pc = 0x84dbc ∧ v.reg 10 = 0 ∧ NotPresent s) ∨ (v.pc = 0x84dc4 ∧
        ∃ k < (loadVal .lwu s.mem (s.reg 10 + 288)).toNat,
          v.reg 10 = resolverSlot (s.reg 10) (BitVec.ofNat 64 k) ∧
          loadVal .lw s.mem (v.reg 10 + 40) = s.reg 11)))
    (fun o member hp v result => by
      have certificate := List.all_eq_true.mp outcomes o member
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at certificate
      obtain ⟨⟨⟨⟨m, ra⟩, slot⟩, sp⟩, branch⟩ := certificate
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
      have sameSp : v.reg 2 = s.reg 2 := by
        have pin := result.2.2.1 2 (by decide)
        rw [sp] at pin
        exact pin
      refine ⟨sameMem, sameRA, sameSlot, sameSp, result.2.1, ?_⟩
      rcases branch with (⟨⟨out, null⟩, failure⟩ | ⟨out, present⟩) | excess
      · have returned := result.2.2.1 10 (by decide)
        rw [null] at returned
        exact Or.inl ⟨pc_of_output result out, returned, failed_lookup failure hp⟩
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
        have op : loadVal .lw s.mem (resolverSlot (s.reg 10) (BitVec.ofNat 64 k) + 40) = s.reg 11 := by
          have eq := beq_iff_eq.mp callback
          change s.reg 11 + (-1#64) * loadVal .lw s.mem
            (s.reg 10 + BitVec.ofNat 64 (48+56*k)) = 0 at eq
          rw [← BitVec.neg_eq_neg_one_mul, BitVec.add_neg_eq_sub] at eq
          rw [tag_address]
          bv_omega
        exact Or.inr ⟨pc_of_output result out, k, scanned matchData.2 hp, ret,
          (congrArg (fun w => loadVal .lw s.mem (w + 40)) ret).trans op⟩
      · have impossible := scanned excess hp
        omega)
  have outside : ¬ inDom domain u := by
    intro active
    rcases proof.2.2.2.2.2 with ⟨pc, _⟩ | ⟨pc, _⟩
    · exact (by decide : ¬ domain.mem 0x84dbc) (pc ▸ active.1)
    · exact (by decide : ¬ domain.mem 0x84dc4) (pc ▸ active.1)
  have final := tail.final outside
  subst t
  exact proof

/-- Every successful Conv2D lookup observes a callback from a matching
live resolver slot. A failed lookup preserves memory and returns null. -/
theorem lookup {s t : State}
    (pc : s.pc = entry) (live : s.exit = none) (link : aligned (s.reg 1) 4)
    (key : s.reg 11 = 3) (size : (loadVal .lwu s.mem (s.reg 10 + 288)).toNat ≤ 5)
    (registry : registeredConv s)
    (run : Core.Run (ReplaceCtxRV64.stepOf code) (inDom domain) s t) :
    t.mem = s.mem ∧ t.reg 1 = s.reg 1 ∧ t.reg 8 = s.reg 8 ∧
      ((t.pc = 0x84dbc ∧ t.reg 10 = 0) ∨ (t.pc = 0x84dc4 ∧ Registered t.mem (t.reg 10))) := by
  obtain ⟨mem, ra, slot, _, _, result⟩ := lookup_tag pc live link size run
  refine ⟨mem, ra, slot, result.imp (fun h => ⟨h.1, h.2.1⟩) ?_⟩
  rintro ⟨returned, k, kBound, ptr, tag⟩
  refine ⟨returned, ?_⟩
  rw [mem, ptr]
  exact registry k kBound ((congrArg (fun w => loadVal .lw s.mem (w + 40)) ptr).symm.trans (tag.trans key))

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

/-- Complete a live resolver call including its exact return to whichever
linked caller supplied the aligned continuation. -/
theorem lookup_tag_process {OS : Type} {img : RV64Mixed.Image}
    {perm : OS → Perm} {exec : OS → Word → RV64Mixed.Width → Prop}
    {syscall : OS → State → LinuxProcess.Outcome OS → Prop} {s ret t : LinuxProcess.Config OS}
    (image : img = Person.Orig.imgL ∨ img = Person.ConvHot.imgR)
    (pc : s.cpu.integer.pc = entry) (live : s.cpu.integer.exit = none)
    (link : aligned (s.cpu.integer.reg 1) 4)
    (size : (loadVal .lwu s.cpu.integer.mem (s.cpu.integer.reg 10 + 288)).toNat ≤ 5)
    (run : Core.Run (LinuxProcess.Next (LinuxProcess.Step img perm exec syscall))
      (fun c => inDom domain c.cpu.integer) s ret)
    (edge : LinuxProcess.Next (LinuxProcess.Step img perm exec syscall) ret t) :
    t.cpu.integer.pc = s.cpu.integer.reg 1 ∧ t.cpu.integer.mem = s.cpu.integer.mem ∧
      t.cpu.integer.reg 8 = s.cpu.integer.reg 8 ∧ t.cpu.integer.reg 2 = s.cpu.integer.reg 2 ∧
      t.cpu.integer.exit = none ∧ t.cpu.integer.reg 1 = s.cpu.integer.reg 1 ∧
      ((t.cpu.integer.reg 10 = 0 ∧ NotPresent s.cpu.integer) ∨
        ∃ k < (loadVal .lwu s.cpu.integer.mem (s.cpu.integer.reg 10 + 288)).toNat,
          t.cpu.integer.reg 10 = resolverSlot (s.cpu.integer.reg 10) (BitVec.ofNat 64 k) ∧
          loadVal .lw s.cpu.integer.mem (t.cpu.integer.reg 10 + 40) = s.cpu.integer.reg 11) := by
  have plain := bound_aligned_process_run (bindLookup image) coverage run (by rw [pc]; decide)
  obtain ⟨mem, ra, slot, sp, retLive, result⟩ := lookup_tag pc live link size plain
  have retStep (addr : Word) (here : ret.cpu.integer.pc = addr)
      (fetched : Person.Orig.imgL.fetch addr = some (.ordinary, 0x00008067))
      (conv : ¬ Person.ConvHot.Dc.mem addr) (requant : ¬ Person.ConvHot.Dq.mem addr) :
      t.cpu.integer = ret.cpu.integer.setPc (s.cpu.integer.reg 1) :=
    ordinary_process_effect image here fetched conv requant
      (show RV64Mixed.decodeFetched (.ordinary, 0x00008067) =
        some (.integer (.jalr 0 1 0)) by decide) (by decide)
      (by
        simp only [RV64Mixed.execInteger, ra, RV64.Lower.setReg_zero]
        change (if aligned ((s.cpu.integer.reg 1 + 0) &&& ~~~1#64) 2 then
          some (ret.cpu.integer.setPc ((s.cpu.integer.reg 1 + 0) &&& ~~~1#64)) else none) = _
        have zero : s.cpu.integer.reg 1 + (0 : Word) = s.cpu.integer.reg 1 := BitVec.add_zero _
        have masked : s.cpu.integer.reg 1 &&& ~~~1#64 = s.cpu.integer.reg 1 := and_not_one_of_aligned link
        rw [zero, masked]
        have half : aligned (s.cpu.integer.reg 1) 2 := by
          unfold aligned at link ⊢
          omega
        rw [ite_eq_left half]) edge
  have effect : t.cpu.integer = ret.cpu.integer.setPc (s.cpu.integer.reg 1) := by
    rcases result with ⟨stopped, _⟩ | ⟨stopped, _⟩ <;>
      exact retStep _ stopped (by rw [Person.Orig.fetchL]; decide +kernel) (by decide) (by decide)
  refine ⟨congrArg State.pc effect, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [effect, State.setPc_mem, mem]
  · rw [effect, State.setPc_reg, slot]
  · rw [effect, State.setPc_reg, sp]
  · rw [effect, State.setPc_exit, retLive]
  · rw [effect, State.setPc_reg, ra]
  · rw [effect, State.setPc_reg]
    exact result.imp And.right And.right

#print axioms lookup_tag_process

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
  obtain ⟨retPc, mem, slot, _, _, _, result⟩ := lookup_tag_process image pc live
    (by rw [link]; decide) size run edge
  refine ⟨retPc.trans link, mem, slot, result.imp And.left ?_⟩
  rintro ⟨k, kBound, ptr, tag⟩
  rw [mem, ptr]
  exact registry k kBound ((congrArg (fun w => loadVal .lw s.cpu.integer.mem (w + 40)) ptr).symm.trans
    (tag.trans key))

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
    t.cpu.integer.pc = 0x8a850 ∧ Person.Program.Dispatch.Process.RegisteredNode t.cpu.integer.mem node := by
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
  obtain ⟨done, ptr, frame⟩ := Person.Program.Dispatch.Process.publish_node_registration image bPc bSlot store
  have outside : ¬ NodePublishPC ret.cpu.integer := by unfold NodePublishPC; rw [done]; decide
  have final := (Core.Run.toN tail).choose_spec.final outside
  subst t
  refine ⟨done, ?_⟩
  unfold Person.Program.Dispatch.Process.RegisteredNode
  rw [ptr, bObj]
  exact registered_frame registered (fun i hi => (frame _ (separate i hi)).trans (congrFun bMem _))

#print axioms populate_conv_node


/-- The registered table's concrete Conv2D tag forces a successful lookup;
the caller can publish its verified callback without assuming a non-null result. -/
theorem populate_conv_node_present {OS : Type} {img : RV64Mixed.Image}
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
    (present : ∃ k < (loadVal .lwu s.cpu.integer.mem (s.cpu.integer.reg 10 + 288)).toNat,
      loadVal .lw s.cpu.integer.mem (resolverSlot (s.cpu.integer.reg 10) (BitVec.ofNat 64 k) + 40) = 3)
    (nonzero : ∀ k < (loadVal .lwu s.cpu.integer.mem (s.cpu.integer.reg 10 + 288)).toNat,
      resolverSlot (s.cpu.integer.reg 10) (BitVec.ofNat 64 k) ≠ 0)
    (separate : ∀ i < 8, 8 ≤ (found.cpu.integer.reg 10 + 24 + BitVec.ofNat 64 i - (node + 56)).toNat)
    (publish : Core.Run (LinuxProcess.Next (LinuxProcess.Step img perm exec syscall))
      (fun c => NodePublishPC c.cpu.integer) found t) :
    t.cpu.integer.pc = 0x8a850 ∧ Person.Program.Dispatch.Process.RegisteredNode t.cpu.integer.mem node := by
  obtain ⟨_, _, _, _, _, _, result⟩ := Lookup.lookup_tag_process image pc live
    (by rw [link]; decide) size lookup returned
  have discovered : found.cpu.integer.reg 10 ≠ 0 := by
    rcases result with ⟨_, failure⟩ | ⟨k, hk, ptr, _⟩
    · rcases failure with reserved | missing
      · rw [key] at reserved
        contradiction
      · obtain ⟨k, hk, actualTag⟩ := present
        exact (missing k hk (actualTag.trans key.symm)).elim
    · exact ptr.symm ▸ nonzero k hk
  exact populate_conv_node image pc live link key size registry slot lookup returned discovered separate publish

#print axioms populate_conv_node_present

/-- The actual resolver initializer establishes the empty live table before
any builtin is inserted. The unused record bytes may have arbitrary contents. -/
theorem initialize_resolver {OS : Type} {img : RV64Mixed.Image}
    {perm : OS → Perm} {exec : OS → Word → RV64Mixed.Width → Prop}
    {syscall : OS → State → LinuxProcess.Outcome OS → Prop}
    {s t : LinuxProcess.Config OS}
    (image : img = Person.Orig.imgL ∨ img = Person.ConvHot.imgR)
    (pc : s.cpu.integer.pc = 0x83588)
    (alignedCount : aligned (s.cpu.integer.reg 2 + 528) 4)
    (step : LinuxProcess.Next (LinuxProcess.Step img perm exec syscall) s t) :
    t.cpu.integer.pc = 0x8358c ∧
      t.cpu.integer.reg 2 = s.cpu.integer.reg 2 ∧
      loadVal .lwu t.cpu.integer.mem (t.cpu.integer.reg 2 + 528) = 0 ∧
      Lookup.registeredConv (t.cpu.integer.setReg 10 (t.cpu.integer.reg 2 + 240)) := by
  let addr := s.cpu.integer.reg 2 + 528
  have eq := ordinary_process_effect image pc (raw := 0x20012823)
    (by rw [Person.Orig.fetchL]; decide +kernel) (by decide) (by decide)
    (show RV64Mixed.decodeFetched (.ordinary, 0x20012823) =
      some (.integer (.store .sw 2 0 528)) by decide) (by decide)
    (endState := (s.cpu.integer.setMem (writeLE s.cpu.integer.mem addr 0 4)).setPc 0x8358c)
    (by
      simp only [RV64Mixed.execInteger, NoCompiler.exec, pc, State.reg_zero]
      have align : aligned (ea s.cpu.integer 2 528) StOp.sw.width := alignedCount
      rw [ite_eq_left align]
      rfl) step
  have sp : t.cpu.integer.reg 2 = s.cpu.integer.reg 2 := by rw [eq, State.setPc_reg]; rfl
  have count : loadVal .lwu t.cpu.integer.mem (t.cpu.integer.reg 2 + 528) = 0 := by
    rw [sp, eq, State.setPc_mem]
    change (BitVec.ofNat 64 (readLE (writeLE s.cpu.integer.mem addr 0 4) addr 4)) = 0
    rw [readLE_writeLE_same _ _ _ (by decide)]
    rfl
  refine ⟨congrArg State.pc eq, sp, count, ?_⟩
  unfold Lookup.registeredConv
  intro i hi
  rw [State.reg_setReg_same _ _ _ (by decide)] at hi
  have address : t.cpu.integer.reg 2 + 240 + 288 = t.cpu.integer.reg 2 + 528 := by bv_omega
  rw [address, State.setReg_mem, count] at hi
  exact (Nat.not_lt_zero i hi).elim

#print axioms initialize_resolver

namespace Stamp

private def flagInstruction : AddSite → BitVec 32
  | .avgPool => 0x00100613
  | .conv2d => 0x00300613
  | .depthwise => 0x00400613
  | .reshape => 0x01600613
  | .softmax => 0x01900613

def codeAt (site : AddSite) : Code := ⟨site.stampPC, #[0x21016503, 0x02b505b3, 0x00b605b3,
  flagInstruction site, 0x02c5a423, 0x0015051b, 0x20a12823]⟩

def stampDomain (site : AddSite) : Dom := [(site.stampPC, 28)]
private def cutsAt (site : AddSite) : List (Word × Nat) := [(site.finishedPC, 1)]

def domain := stampDomain .conv2d

private def tree (site : AddSite) : Gen.Replay :=
  let code := codeAt site
  (List.range code.words.size).foldr (fun k rest =>
    .next (code.base + BitVec.ofNat 64 (4*k)) (code.words[k]!.setWidth 64) rest)
    (.stop (some site.finishedPC))

private def counterAddr : Tm := .rop .add (.var 2) (.lit 528)
private def count : Tm := .ld .lwu (.mvar 0) counterAddr
private def flagAddr : Tm := .rop .add (.rop .add (.var 12) (.rop .mul (.var 11) count)) (.lit 40)
private def newMem (site : AddSite) : Tm :=
  .st 4 (.st 4 (.mvar 0) flagAddr (.lit site.tag)) counterAddr
    (.rwop .addw (.rop .add count (.lit 1)) (.lit 0))

private def paths (site : AddSite) :=
  play (codeAt site) (stampDomain site) (cutsAt site) 12 site.stampPC [] (tree site)

private theorem checked (site : AddSite) : (paths site).isSome = true := by
  cases site <;> decide +kernel

private theorem exits (site : AddSite) :
    ((paths site).getD []).all (fun o => o.1.pc == some site.finishedPC && o.1.mem == newMem site) = true := by
  cases site <;> decide +kernel

private theorem stamp_replay {site : AddSite} {s t : State}
    (pc : s.pc = site.stampPC) (live : s.exit = none) (link : aligned (s.reg 1) 4)
    (run : Core.Run (ReplaceCtxRV64.stepOf (codeAt site)) (inDom (stampDomain site)) s t) :
    t.pc = site.finishedPC ∧ t.mem = (newMem site).M (Gen.entryEnv (M := mach (codeAt site)) s) := by
  have rep := Gen.entrySide_rep (M := mach (codeAt site)) 1 s site.stampPC pc live trivial
  obtain ⟨_, count⟩ := Core.Run.toN run
  obtain ⟨mid, _, atExit, _, tail, _⟩ := applyPlan (fun _ _ h => h) (checked site) rep link
    (by simp [Path.Holds]) count
    (Post := fun v => v.pc = site.finishedPC ∧ v.mem = (newMem site).M (Gen.entryEnv (M := mach (codeAt site)) s))
    (fun o member _ v result => by
      have cert := List.all_eq_true.mp (exits site) o member
      simp only [Bool.and_eq_true, beq_iff_eq] at cert
      have mem := result.2.2.2.2.1
      rw [cert.2] at mem
      exact ⟨pc_of_output result cert.1, mem⟩)
  have endCode : ¬ (stampDomain site).mem site.finishedPC := by cases site <;> decide
  have outside : ¬ inDom (stampDomain site) mid := fun active => endCode (atExit.1 ▸ active.1)
  have done := tail.final outside
  subst t
  exact atExit

private theorem bindStamp {img : RV64Mixed.Image} (site : AddSite)
    (image : img = Person.Orig.imgL ∨ img = Person.ConvHot.imgR) : bindB img (codeAt site) = true := by
  have source : bindB Person.Orig.imgL (codeAt site) = true := by
    rw [bindB_eq, Person.Orig.fetchL]
    cases site <;> decide +kernel
  rcases image with rfl | rfl
  · exact source
  · rw [bindB_eq] at source ⊢
    rw [bindF_congr (g := Person.Orig.imgL.fetch), source]
    intro k hk
    have unchanged : (List.range (codeAt site).words.size).all (fun k =>
      let p := (codeAt site).base + BitVec.ofNat 64 (4*k)
      decide (¬ Person.ConvHot.Dc.mem p ∧ ¬ Person.ConvHot.Dq.mem p)) = true := by
      cases site <;> decide
    have safe := of_decide_eq_true (List.all_eq_true.mp unchanged k (List.mem_range.mpr hk))
    exact (Person.ConvHot.hfetch _ safe.1 safe.2).symm

private theorem at_small_offset (base : Word) {i j n : Nat}
    (hi : i < 1024) (hj : j < 1024) (width : n ≤ 64)
    (outside : i < j ∨ j + n ≤ i) :
    n ≤ (base + BitVec.ofNat 64 i - (base + BitVec.ofNat 64 j)).toNat := by
  have i' : (BitVec.ofNat 64 i).toNat = i := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2^64)]
  have j' : (BitVec.ofNat 64 j).toNat = j := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : j < 2^64)]
  have same : base + BitVec.ofNat 64 i - (base + BitVec.ofNat 64 j) =
      BitVec.ofNat 64 i - BitVec.ofNat 64 j := by bv_omega
  rw [same]
  bv_omega

private theorem slots (sp : Word) (k : Nat) :
    resolverSlot (sp + 240) (BitVec.ofNat 64 k) = sp + BitVec.ofNat 64 (248 + 56*k) := by
  unfold resolverSlot
  rw [BitVec.ofNat_add, BitVec.ofNat_mul, ← BitVec.add_assoc]
  have same : sp + 240 + 8 = sp + BitVec.ofNat 64 248 := by
    rw [BitVec.add_assoc]
    rfl
  rw [same]
  rfl

private theorem little_count (n : Nat) (bound : n < 5) :
    (evalRW .addw (BitVec.ofNat 64 (n+1)) 0).toNat = n+1 := by
  have indices : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 := by omega
  rcases indices with rfl | rfl | rfl | rfl | rfl <;> decide

private theorem readCounter (m : Mem) (sp : Word) (n : Nat) (bound : n < 5) :
    (loadVal .lwu (writeLE m (sp+528) (n+1) 4) (sp+528)).toNat = n+1 := by
  have read := readLE_writeLE_in m (sp+528) (n+1) (by decide : 0+4≤4) (by decide)
  have address : sp + 528 + BitVec.ofNat 64 0 = sp + 528 := BitVec.add_zero _
  rw [address] at read
  change (BitVec.ofNat 64 (readLE (writeLE m (sp+528) (n+1) 4) (sp+528) 4)).toNat = _
  rw [read]
  simp only [Nat.pow_zero, Nat.div_one]
  rw [Nat.mod_eq_of_lt (by omega : n+1 < 256^4), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n+1 < 2^64)]

/-- The exact two writes after insertion mark the new live resolver slot
as builtin Conv2D and increment the length. Older records are preserved. -/
theorem finish_insert_exact {site : AddSite} {OS : Type} {img : RV64Mixed.Image}
    {perm : OS → Perm} {exec : OS → Word → RV64Mixed.Width → Prop}
    {syscall : OS → State → LinuxProcess.Outcome OS → Prop}
    {s mid t : LinuxProcess.Config OS} {n : Nat}
    (image : img = Person.Orig.imgL ∨ img = Person.ConvHot.imgR)
    (copy : CopiedAt site s.cpu.integer mid.cpu.integer)
    (live : mid.cpu.integer.exit = none) (link : aligned (mid.cpu.integer.reg 1) 4)
    (bound : n < 5) (index : s.cpu.integer.reg 10 = BitVec.ofNat 64 n)
    (count : loadVal .lwu s.cpu.integer.mem (s.cpu.integer.reg 2 + 528) = BitVec.ofNat 64 n)
    (previous : Lookup.registeredConv (s.cpu.integer.setReg 10 (s.cpu.integer.reg 2 + 240)))
    (run : Core.Run (LinuxProcess.Next (LinuxProcess.Step img perm exec syscall))
      (fun c => inDom (stampDomain site) c.cpu.integer) mid t) :
    t.cpu.integer.pc = site.finishedPC ∧
      (loadVal .lwu t.cpu.integer.mem (s.cpu.integer.reg 2 + 528)).toNat = n+1 ∧
      Lookup.registeredConv (t.cpu.integer.setReg 10 (s.cpu.integer.reg 2 + 240)) ∧
      loadVal .lw t.cpu.integer.mem (resolverSlot (s.cpu.integer.reg 2 + 240) (BitVec.ofNat 64 n) + 40) =
        site.tag ∧
      ∀ k < n, let offset := resolverSlot (s.cpu.integer.reg 2 + 240) (BitVec.ofNat 64 k) + 40
        loadVal .lw t.cpu.integer.mem offset = loadVal .lw s.cpu.integer.mem offset := by
  let sp := s.cpu.integer.reg 2
  let off := 248 + 56*n
  have near (i : Nat) (range : i < 4) :
      56 ≤ (sp + 528 + BitVec.ofNat 64 i - resolverSlot (sp+240) (s.cpu.integer.reg 10)).toNat := by
    rw [index, slots]
    change 56 ≤ (sp + BitVec.ofNat 64 528 + BitVec.ofNat 64 i - (sp + BitVec.ofNat 64 off)).toNat
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact at_small_offset sp (by omega) (by unfold off; omega) (by omega) (Or.inr (by unfold off; omega))
  have liveCount : loadVal .lwu mid.cpu.integer.mem (mid.cpu.integer.reg 2 + 528) = BitVec.ofNat 64 n := by
    rw [copy.sp, ← count]
    exact loadVal_congr .lwu (readLE_congr fun i hi => copy.frame _ (near i hi))
  have align : aligned site.stampPC 4 := by cases site <;> decide
  have rows : (List.range 7).all (alignedCodeRow (codeAt site)) = true := by cases site <;> decide +kernel
  have base := contiguous_aligned_process_run (n := 7) (bindStamp site image) align
    rows run (copy.pc.symm ▸ align)
  obtain ⟨pc, effect⟩ := stamp_replay copy.pc live link base
  have mem : t.cpu.integer.mem = writeLE (writeLE mid.cpu.integer.mem (sp + BitVec.ofNat 64 (off+40)) site.tag.toNat 4)
      (sp + 528) (n+1) 4 := by
    rw [effect]
    change writeLE (writeLE mid.cpu.integer.mem
        (mid.cpu.integer.reg 12 + mid.cpu.integer.reg 11 *
          loadVal .lwu mid.cpu.integer.mem (mid.cpu.integer.reg 2 + 528) + 40) site.tag.toNat 4)
      (mid.cpu.integer.reg 2 + 528)
      (evalRW .addw (loadVal .lwu mid.cpu.integer.mem (mid.cpu.integer.reg 2 + 528) + 1) 0).toNat 4 = _
    rw [liveCount, copy.stride, copy.tableBase, copy.sp]
    have add : BitVec.ofNat 64 n + 1 = BitVec.ofNat 64 (n+1) := by
      rw [BitVec.ofNat_add]
      rfl
    rw [add, little_count n bound]
    unfold off sp
    rw [BitVec.ofNat_add, BitVec.ofNat_add, BitVec.ofNat_mul]
    simp only [BitVec.add_assoc]
    rfl
  have countAfter : (loadVal .lwu t.cpu.integer.mem (sp + 528)).toNat = n+1 :=
    (congrArg (fun m : Mem => (loadVal .lwu m (sp+528)).toNat) mem).trans (readCounter _ _ n bound)
  have stamped : loadVal .lw t.cpu.integer.mem (resolverSlot (sp + 240) (BitVec.ofNat 64 n) + 40) = site.tag := by
    let cell := sp + BitVec.ofNat 64 (off+40)
    have cellAt : resolverSlot (sp + 240) (BitVec.ofNat 64 n) + 40 = cell := by
      rw [slots]
      unfold cell
      change sp + BitVec.ofNat 64 off + BitVec.ofNat 64 40 = sp + BitVec.ofNat 64 (off+40)
      exact (BitVec.add_assoc _ _ _).trans (congrArg (fun x => sp + x) (BitVec.ofNat_add off 40).symm)
    rw [cellAt, mem]
    unfold NoCompiler.loadVal
    change (BitVec.ofNat 32 (readLE (writeLE (writeLE mid.cpu.integer.mem cell site.tag.toNat 4)
      (sp+528) (n+1) 4) cell 4)).signExtend 64 = _
    have separ (i : Nat) (hi : i < 4) :
        4 ≤ (cell + BitVec.ofNat 64 i - (sp+528)).toNat := by
      unfold cell
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact at_small_offset sp (i := off+40+i) (j := 528) (by unfold off; omega)
        (by decide) (by decide) (Or.inl (by unfold off; omega))
    rw [readLE_writeLE_out _ _ _ _ separ]
    have read := readLE_writeLE_in mid.cpu.integer.mem cell site.tag.toNat
      (by decide : 0+4≤4) (by decide)
    rw [show cell + BitVec.ofNat 64 0 = cell from BitVec.add_zero _] at read
    rw [read]
    cases site <;> decide
  have older (k : Nat) (earlier : k < n) :
      let addr := resolverSlot (sp+240) (BitVec.ofNat 64 k)
      ∀ j < 56, t.cpu.integer.mem (addr + BitVec.ofNat 64 j) =
        s.cpu.integer.mem (addr + BitVec.ofNat 64 j) := by
    intro addr j jBound
    have atSlot : addr = sp + BitVec.ofNat 64 (248+56*k) := slots _ _
    have untouched : t.cpu.integer.mem (addr + BitVec.ofNat 64 j) =
        mid.cpu.integer.mem (addr + BitVec.ofNat 64 j) := by
      rw [mem, atSlot, BitVec.add_assoc, ← BitVec.ofNat_add]
      have left : 248+56*k+j < 528 := by omega
      have right : 248+56*k+j < off+40 := by unfold off; omega
      have outer : 4 ≤ (sp + BitVec.ofNat 64 (248+56*k+j) - (sp+528)).toNat :=
        at_small_offset sp (i := 248+56*k+j) (j := 528) (by omega) (by decide) (by decide) (Or.inl left)
      rw [Shared.writeLE_other _ _ _ _ _ outer]
      exact Shared.writeLE_other _ _ _ _ _
        (at_small_offset sp (i := 248+56*k+j) (j := off+40)
          (by omega) (by unfold off; omega) (by decide) (Or.inl right))
    refine untouched.trans (copy.frame _ ?_)
    rw [index, slots, atSlot, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact at_small_offset sp (i := 248+56*k+j) (j := 248+56*n) (by omega) (by omega)
      (by decide) (Or.inl (by omega))
  have olderTag (k : Nat) (earlier : k < n) :
      let addr := resolverSlot (sp+240) (BitVec.ofNat 64 k) + 40
      loadVal .lw t.cpu.integer.mem addr = loadVal .lw s.cpu.integer.mem addr := by
    dsimp only
    apply loadVal_congr
    apply readLE_congr
    intro j jBound
    change j < 4 at jBound
    have same := older k earlier (40+j) (by omega)
    rw [BitVec.ofNat_add, ← BitVec.add_assoc] at same
    exact same
  refine ⟨pc, countAfter, ?_, stamped, olderTag⟩
  unfold Lookup.registeredConv at previous ⊢
  rw [State.setReg_mem, State.reg_setReg_same _ _ _ (by decide)] at previous ⊢
  change (∀ k < (loadVal .lwu s.cpu.integer.mem (sp + 240 + 288)).toNat,
      _) at previous
  have countAt : sp + 240 + 288 = sp + 528 := by
    rw [BitVec.add_assoc]
    rfl
  rw [countAt, count] at previous
  rw [countAt, countAfter]
  have n' : (BitVec.ofNat 64 n).toNat = n := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n < 2^64)]
  rw [n'] at previous
  intro k belongs
  dsimp only
  intro opcode
  let atK := resolverSlot (sp+240) (BitVec.ofNat 64 k)
  have bounded : k ≤ n := by omega
  have atKrep : atK = sp + BitVec.ofNat 64 (248+56*k) := slots _ _
  have kept (j : Nat) (fit : j < 48)
      (skipStamp : 248 + 56*k + j < off+40) :
      t.cpu.integer.mem (atK + BitVec.ofNat 64 j) =
        mid.cpu.integer.mem (atK + BitVec.ofNat 64 j) := by
    rw [mem, atKrep, BitVec.add_assoc, ← BitVec.ofNat_add]
    have outer : 4 ≤ (sp + BitVec.ofNat 64 (248+56*k+j) - (sp+528)).toNat :=
      at_small_offset sp (i := 248+56*k+j) (j := 528) (by omega) (by decide) (by decide)
        (Or.inl (by omega))
    rw [Shared.writeLE_other _ _ _ _ _ outer]
    exact Shared.writeLE_other _ _ _ _ _
      (at_small_offset sp (i := 248+56*k+j) (j := off+40) (by omega)
        (by unfold off; omega) (by decide) (Or.inl skipStamp))
  by_cases last : k = n
  · subst k
    have tagConv : site.tag = 3 := stamped.symm.trans opcode
    have conv : site = .conv2d := by cases site <;> first | rfl | contradiction
    have saved : Registered mid.cpu.integer.mem atK := by
      unfold atK
      rw [← index]
      exact copy.registered conv
    exact registered_frame (after := t.cpu.integer.mem) saved (fun i hi => by
      have hit := kept (24+i) (by omega) (by unfold off; omega)
      rw [BitVec.ofNat_add, ← BitVec.add_assoc] at hit
      exact hit)
  · have earlier : k < n := by omega
    have tag : loadVal .lw s.cpu.integer.mem (atK + 40) = 3 :=
      (olderTag k earlier).symm.trans opcode
    exact registered_frame (after := t.cpu.integer.mem) (previous k earlier tag) (fun i hi => by
      have same := older k earlier (24+i) (by omega)
      rw [BitVec.ofNat_add, ← BitVec.add_assoc] at same
      exact same)

/-- The exact two writes after insertion mark the new live resolver slot
as builtin Conv2D and increment the length. Older records are preserved. -/
theorem finish_insert_at {site : AddSite} {OS : Type} {img : RV64Mixed.Image}
    {perm : OS → Perm} {exec : OS → Word → RV64Mixed.Width → Prop}
    {syscall : OS → State → LinuxProcess.Outcome OS → Prop}
    {s mid t : LinuxProcess.Config OS} {n : Nat}
    (image : img = Person.Orig.imgL ∨ img = Person.ConvHot.imgR)
    (copy : CopiedAt site s.cpu.integer mid.cpu.integer)
    (live : mid.cpu.integer.exit = none) (link : aligned (mid.cpu.integer.reg 1) 4)
    (bound : n < 5) (index : s.cpu.integer.reg 10 = BitVec.ofNat 64 n)
    (count : loadVal .lwu s.cpu.integer.mem (s.cpu.integer.reg 2 + 528) = BitVec.ofNat 64 n)
    (previous : Lookup.registeredConv (s.cpu.integer.setReg 10 (s.cpu.integer.reg 2 + 240)))
    (run : Core.Run (LinuxProcess.Next (LinuxProcess.Step img perm exec syscall))
      (fun c => inDom (stampDomain site) c.cpu.integer) mid t) :
    t.cpu.integer.pc = site.finishedPC ∧
      (loadVal .lwu t.cpu.integer.mem (s.cpu.integer.reg 2 + 528)).toNat = n+1 ∧
      Lookup.registeredConv (t.cpu.integer.setReg 10 (s.cpu.integer.reg 2 + 240)) := by
  obtain ⟨next, length, kept, _, _⟩ := finish_insert_exact image copy live link bound index count previous run
  exact ⟨next, length, kept⟩

#print axioms finish_insert_exact

theorem finish_insert {OS : Type} {img : RV64Mixed.Image}
    {perm : OS → Perm} {exec : OS → Word → RV64Mixed.Width → Prop}
    {syscall : OS → State → LinuxProcess.Outcome OS → Prop}
    {s mid t : LinuxProcess.Config OS} {n : Nat}
    (image : img = Person.Orig.imgL ∨ img = Person.ConvHot.imgR)
    (copy : Copied s.cpu.integer mid.cpu.integer)
    (live : mid.cpu.integer.exit = none) (link : aligned (mid.cpu.integer.reg 1) 4)
    (bound : n < 5) (index : s.cpu.integer.reg 10 = BitVec.ofNat 64 n)
    (count : loadVal .lwu s.cpu.integer.mem (s.cpu.integer.reg 2 + 528) = BitVec.ofNat 64 n)
    (previous : Lookup.registeredConv (s.cpu.integer.setReg 10 (s.cpu.integer.reg 2 + 240)))
    (run : Core.Run (LinuxProcess.Next (LinuxProcess.Step img perm exec syscall))
      (fun c => inDom domain c.cpu.integer) mid t) :
    t.cpu.integer.pc = 0x83788 ∧
      (loadVal .lwu t.cpu.integer.mem (s.cpu.integer.reg 2 + 528)).toNat = n+1 ∧
      Lookup.registeredConv (t.cpu.integer.setReg 10 (s.cpu.integer.reg 2 + 240)) :=
  finish_insert_at (site := .conv2d) image copy live link bound index count previous run

#print axioms finish_insert_at

end Stamp

/-- The actual Conv2D registration preparation initializes the temporary
record while preserving the count, tags, and callbacks in the live table. -/
theorem prepare_conv_preserves_resolver {OS : Type} {img : RV64Mixed.Image}
    {perm : OS → Perm} {exec : OS → Word → RV64Mixed.Width → Prop}
    {syscall : OS → State → LinuxProcess.Outcome OS → Prop}
    {s t : LinuxProcess.Config OS}
    (image : img = Person.Orig.imgL ∨ img = Person.ConvHot.imgR)
    (pc : s.cpu.integer.pc = 0x836a0) (live : s.cpu.integer.exit = none)
    (alignedSave : aligned (s.cpu.integer.reg 2 - 8) 8)
    (bounded : (loadVal .lwu s.cpu.integer.mem (s.cpu.integer.reg 2 + 528)).toNat ≤ 5)
    (registry : Lookup.registeredConv (s.cpu.integer.setReg 10 (s.cpu.integer.reg 2 + 240)))
    (run : Core.Run (LinuxProcess.Next (LinuxProcess.Step img perm exec syscall))
      (fun c => Person.Program.Dispatch.Process.ResolverConstructorPC c.cpu.integer) s t) :
    t.cpu.integer.pc = 0x836ac ∧ t.cpu.integer.exit = none ∧ t.cpu.integer.reg 2 = s.cpu.integer.reg 2 ∧
      Registered t.cpu.integer.mem (t.cpu.integer.reg 2) ∧
      loadVal .lwu t.cpu.integer.mem (t.cpu.integer.reg 2 + 528) =
        loadVal .lwu s.cpu.integer.mem (s.cpu.integer.reg 2 + 528) ∧
      Lookup.registeredConv (t.cpu.integer.setReg 10 (t.cpu.integer.reg 2 + 240)) := by
  obtain ⟨done, alive, stack, known, frame⟩ :=
    Person.Program.Dispatch.Process.prepare_conv_registration image pc live alignedSave run
  let sp := s.cpu.integer.reg 2
  have keep (off : Nat) (low : 56 ≤ off) (high : off ≤ 532) :
      t.cpu.integer.mem (sp + BitVec.ofNat 64 off) =
        s.cpu.integer.mem (sp + BitVec.ofNat 64 off) := by
    apply frame
    · change 56 ≤ (sp + BitVec.ofNat 64 off - sp).toNat
      rw [BitVec.add_comm, BitVec.add_sub_cancel,
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : off < 2^64)]
      exact low
    · change 8 ≤ (sp + BitVec.ofNat 64 off - (sp - 8)).toNat
      have offset : sp + BitVec.ofNat 64 off - (sp - 8) = BitVec.ofNat 64 (off+8) := by
        rw [BitVec.ofNat_add]
        change sp + BitVec.ofNat 64 off - (sp - 8) = BitVec.ofNat 64 off + 8
        bv_omega
      rw [offset, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : off+8 < 2^64)]
      omega
  have count (j : Nat) (hi : j < 4) :
      t.cpu.integer.mem (sp + 528 + BitVec.ofNat 64 j) =
        s.cpu.integer.mem (sp + 528 + BitVec.ofNat 64 j) := by
    have eq : sp + 528 + BitVec.ofNat 64 j = sp + BitVec.ofNat 64 (528+j) := by
      change sp + BitVec.ofNat 64 528 + BitVec.ofNat 64 j = _
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    rw [eq]
    exact keep (528+j) (by omega) (by omega)
  have slot (k j : Nat) (hk : k < 5) (hj : j < 56) :
      t.cpu.integer.mem (resolverSlot (sp + 240) (BitVec.ofNat 64 k) + BitVec.ofNat 64 j) =
        s.cpu.integer.mem (resolverSlot (sp + 240) (BitVec.ofNat 64 k) + BitVec.ofNat 64 j) := by
    have atSlot : resolverSlot (sp + 240) (BitVec.ofNat 64 k) = sp + BitVec.ofNat 64 (248+56*k) := by
      unfold resolverSlot
      rw [BitVec.ofNat_add, BitVec.ofNat_mul]
      change sp + 240 + 8 + 56 * BitVec.ofNat 64 k = sp + (248 + 56 * BitVec.ofNat 64 k)
      bv_omega
    rw [atSlot, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact keep _ (by omega) (by omega)
  have addr : s.cpu.integer.reg 2 + 240 + 288 = sp + 528 := by unfold sp; bv_omega
  refine ⟨done, alive, stack, stack.symm ▸ known, ?_, ?_⟩
  · rw [stack]
    exact loadVal_congr .lwu (readLE_congr count)
  · rw [stack]
    apply Lookup.registeredConv_transport registry
    · rw [State.reg_setReg_same _ _ _ (by decide), State.reg_setReg_same _ _ _ (by decide)]
    · simp only [State.setReg_mem, State.reg_setReg_same _ 10 _ (by decide), addr]
      exact count
    · simp only [State.setReg_mem, State.reg_setReg_same _ 10 _ (by decide), addr]
      intro k hk j hj
      have h := slot k (40+j) (by change k < (loadVal .lwu s.cpu.integer.mem
        (s.cpu.integer.reg 2 + 528)).toNat at hk; omega) (by omega)
      rw [BitVec.ofNat_add, ← BitVec.add_assoc] at h
      exact h
    · simp only [State.setReg_mem, State.reg_setReg_same _ 10 _ (by decide), addr]
      intro k hk j hj
      have h := slot k (24+j) (by change k < (loadVal .lwu s.cpu.integer.mem
        (s.cpu.integer.reg 2 + 528)).toNat at hk; omega) (by omega)
      rw [BitVec.ofNat_add, ← BitVec.add_assoc] at h
      exact h

#print axioms prepare_conv_preserves_resolver

namespace ConvLookupCaller

def code : Code := ⟨0x836ac, #[0x0f013503#32, 0x00053603#32, 0x0f010513#32, 0x00300593#32]⟩
def domain : Dom := [(0x836ac, 16)]
private def cuts : List (Word × Nat) := [(0x836bc, 1)]

private def tree : Gen.Replay :=
  .next 0x836ac 0x0f013503 (.next 0x836b0 0x00053603 (.next 0x836b4 0x0f010513
    (.next 0x836b8 0x00300593 (.stop (some 0x836bc)))))

private theorem binding {img : RV64Mixed.Image}
    (image : img = Person.Orig.imgL ∨ img = Person.ConvHot.imgR) : bindB img code = true := by
  have left : bindB Person.Orig.imgL code = true := by rw [bindB_eq, Person.Orig.fetchL]; decide +kernel
  rcases image with rfl | rfl
  · exact left
  · rw [bindB_eq] at left ⊢
    rw [bindF_congr (g := Person.Orig.imgL.fetch), left]
    intro k hk
    have checked : (List.range code.words.size).all (fun k =>
      let p := code.base + BitVec.ofNat 64 (4*k)
      decide (¬ Person.ConvHot.Dc.mem p ∧ ¬ Person.ConvHot.Dq.mem p)) = true := by decide
    have ok := of_decide_eq_true (List.all_eq_true.mp checked k (List.mem_range.mpr hk))
    exact (Person.ConvHot.hfetch _ ok.1 ok.2).symm

private def resolver : Tm := .rop .add (.var 2) (.lit 240)
private def method : Tm := .ld .ld (.mvar 0) (.ld .ld (.mvar 0) resolver)

structure Ready (s t : State) : Prop where
  pc : t.pc = 0x836bc
  live : t.exit = none
  sp : t.reg 2 = s.reg 2
  mem : t.mem = s.mem
  resolver : t.reg 10 = s.reg 2 + 240
  tag : t.reg 11 = 3
  target : t.reg 12 = loadVal .ld s.mem (loadVal .ld s.mem (s.reg 2 + 240))

private theorem setup {s t : State} (pc : s.pc = 0x836ac) (live : s.exit = none)
    (link : aligned (s.reg 1) 4)
    (run : Core.Run (ReplaceCtxRV64.stepOf code) (inDom domain) s t) : Ready s t := by
  have plan : ((play code domain cuts 4 0x836ac [] tree).getD []).all (fun o =>
      o.1.pc == some 0x836bc && Gen.get o.1 2 == .var 2 && o.1.mem == .mvar 0 &&
      Gen.get o.1 10 == resolver && Gen.get o.1 11 == .lit 3 && Gen.get o.1 12 == method) = true := by
    decide +kernel
  have rep := Gen.entrySide_rep (M := mach code) 1 s 0x836ac pc live trivial
  obtain ⟨_, n⟩ := Core.Run.toN run
  obtain ⟨u, _, result, _, tail, _⟩ := applyPlan (fun _ _ h => h)
    (full := code) (slice := code) (D := domain) (cuts := cuts) (entry := 0x836ac) (seed := [])
    (fuel := 4) (tree := tree) (by decide +kernel) rep link (by simp [Path.Holds]) n
    (Post := Ready s) (fun o member _ v represented => by
      have facts := List.all_eq_true.mp plan o member
      simp only [Bool.and_eq_true, beq_iff_eq] at facts
      obtain ⟨⟨⟨⟨⟨next, sp⟩, mem⟩, obj⟩, tag⟩, fn⟩ := facts
      have a := represented.2.2.1 2 (by decide)
      have b := represented.2.2.2.2.1
      have c := represented.2.2.1 10 (by decide)
      have d := represented.2.2.1 11 (by decide)
      have e := represented.2.2.1 12 (by decide)
      rw [sp] at a
      rw [mem] at b
      rw [obj] at c
      rw [tag] at d
      rw [fn] at e
      exact ⟨pc_of_output represented next, represented.2.1, a, b, c, d, e⟩)
  have outside : ¬ inDom domain u := fun h => (by decide : ¬ domain.mem 0x836bc) (result.pc ▸ h.1)
  have final := tail.final outside
  subst t
  exact result

def CallPC (s : State) : Prop := inDom domain s ∨ s.pc = 0x836bc

theorem call {OS : Type} {img : RV64Mixed.Image}
    {perm : OS → Perm} {exec : OS → Word → RV64Mixed.Width → Prop}
    {syscall : OS → State → LinuxProcess.Outcome OS → Prop} {s t : LinuxProcess.Config OS}
    (image : img = Person.Orig.imgL ∨ img = Person.ConvHot.imgR)
    (pc : s.cpu.integer.pc = 0x836ac) (live : s.cpu.integer.exit = none)
    (link : aligned (s.cpu.integer.reg 1) 4)
    (target : loadVal .ld s.cpu.integer.mem (loadVal .ld s.cpu.integer.mem
      (s.cpu.integer.reg 2 + 240)) = Lookup.entry)
    (run : Core.Run (LinuxProcess.Next (LinuxProcess.Step img perm exec syscall))
      (fun c => CallPC c.cpu.integer) s t) :
    t.cpu.integer.pc = Lookup.entry ∧ t.cpu.integer.exit = none ∧ t.cpu.integer.reg 1 = 0x836c0 ∧
      t.cpu.integer.reg 2 = s.cpu.integer.reg 2 ∧ t.cpu.integer.mem = s.cpu.integer.mem ∧
      t.cpu.integer.reg 10 = s.cpu.integer.reg 2 + 240 ∧ t.cpu.integer.reg 11 = 3 := by
  obtain ⟨_, n⟩ := Core.Run.toN run
  obtain ⟨a, _, body, rest, _, _⟩ := n.split (inner := fun c : LinuxProcess.Config OS => inDom domain c.cpu.integer)
    (fun _ h => Or.inl h)
  have plain := contiguous_aligned_process_run (n := 4)
    (binding image) (by decide) (by decide +kernel) body (by rw [pc]; decide)
  have ready := setup pc live link plain
  obtain ⟨b, enters, tail⟩ := take (Core.Run.ofN rest) (Or.inr ready.pc)
  have effect := ordinary_process_effect image ready.pc (raw := 0x000600e7)
    (by rw [Person.Orig.fetchL]; decide +kernel) (by decide) (by decide)
    (show RV64Mixed.decodeFetched (.ordinary, 0x000600e7) =
      some (.integer (.jalr 1 12 0)) by decide) (by decide)
    (endState := (a.cpu.integer.setReg 1 0x836c0).setPc Lookup.entry)
    (by simp only [RV64Mixed.execInteger, ready.pc, ready.target.trans target]; rfl) enters
  have atLookup : b.cpu.integer.pc = Lookup.entry := congrArg State.pc effect
  have outside : ¬ CallPC b.cpu.integer := by
    intro active
    rcases active with h | h
    · exact (by decide : ¬ domain.mem Lookup.entry) (atLookup ▸ h.1)
    · exact (by decide : Lookup.entry ≠ 0x836bc) (atLookup.symm.trans h)
  have final := (Core.Run.toN tail).choose_spec.final outside
  subst t
  refine ⟨atLookup, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [effect, State.setPc_exit, State.setReg_exit, ready.live]
  · rw [effect, State.setPc_reg, State.reg_setReg_same _ _ _ (by decide)]
  · rw [effect, State.setPc_reg, State.reg_setReg_other _ 1 _ 2 (by decide), ready.sp]
  · rw [effect, State.setPc_mem, State.setReg_mem, ready.mem]
  · rw [effect, State.setPc_reg, State.reg_setReg_other _ 1 _ 10 (by decide), ready.resolver]
  · rw [effect, State.setPc_reg, State.reg_setReg_other _ 1 _ 11 (by decide), ready.tag]

#print axioms call

end ConvLookupCaller

def ConvInsertGuardPC (s : State) : Prop :=
  s.pc ∈ ([0x836c0, 0x836ec, 0x836f0, 0x836f4] : List Word)

/-- The concrete no-match edge and the count guard reach the linked Conv2D
insertion, with the incoming count loaded as the insertion index. -/
theorem conv_insert_guard {OS : Type} {img : RV64Mixed.Image}
    {perm : OS → Perm} {exec : OS → Word → RV64Mixed.Width → Prop}
    {syscall : OS → State → LinuxProcess.Outcome OS → Prop}
    {s t : LinuxProcess.Config OS} {n : Nat}
    (image : img = Person.Orig.imgL ∨ img = Person.ConvHot.imgR)
    (pc : s.cpu.integer.pc = 0x836c0) (live : s.cpu.integer.exit = none)
    (null : s.cpu.integer.reg 10 = 0)
    (alignedCount : aligned (s.cpu.integer.reg 2 + 528) 4)
    (count : loadVal .lwu s.cpu.integer.mem (s.cpu.integer.reg 2 + 528) = BitVec.ofNat 64 n)
    (bounded : n < 5)
    (run : Core.Run (LinuxProcess.Next (LinuxProcess.Step img perm exec syscall))
      (fun c => ConvInsertGuardPC c.cpu.integer) s t) :
    t.cpu.integer.pc = AddSite.copyPC .conv2d ∧ t.cpu.integer.exit = none ∧
      t.cpu.integer.reg 2 = s.cpu.integer.reg 2 ∧ t.cpu.integer.reg 1 = s.cpu.integer.reg 1 ∧
      t.cpu.integer.mem = s.cpu.integer.mem ∧ t.cpu.integer.reg 10 = BitVec.ofNat 64 n := by
  obtain ⟨a, branch, tail⟩ := take run (by unfold ConvInsertGuardPC; rw [pc]; decide)
  have aEq := ordinary_process_effect image pc (raw := 0x02050663)
    (by rw [Person.Orig.fetchL]; decide +kernel) (by decide) (by decide)
    (show RV64Mixed.decodeFetched (.ordinary, 0x02050663) =
      some (.integer (.branch .beq 10 0 44)) by decide) (by decide)
    (endState := s.cpu.integer.setPc 0x836ec)
    (by simp only [RV64Mixed.execInteger, pc, State.reg_zero, null]; rfl) branch
  have aPc : a.cpu.integer.pc = 0x836ec := congrArg State.pc aEq
  have aAligned : aligned (a.cpu.integer.reg 2 + 528) 4 := by rw [aEq, State.setPc_reg]; exact alignedCount
  have aCount : loadVal .lw a.cpu.integer.mem (a.cpu.integer.reg 2 + 528) = BitVec.ofNat 64 n := by
    rw [aEq, State.setPc_reg, State.setPc_mem]
    have c : readLE s.cpu.integer.mem (s.cpu.integer.reg 2 + 528) 4 < 2^32 :=
      Shared.readLE_lt _ _ 4
    have low : (BitVec.ofNat 64 n).toNat = n := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n < 2^64)]
    have raw : readLE s.cpu.integer.mem (s.cpu.integer.reg 2 + 528) 4 = n := by
      have value := congrArg BitVec.toNat count
      change (BitVec.ofNat 64 (readLE s.cpu.integer.mem (s.cpu.integer.reg 2 + 528) 4)).toNat =
        (BitVec.ofNat 64 n).toNat at value
      rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : readLE s.cpu.integer.mem
        (s.cpu.integer.reg 2 + 528) 4 < 2^64), low] at value
    change (BitVec.ofNat 32 (readLE s.cpu.integer.mem (s.cpu.integer.reg 2 + 528) 4)).signExtend 64 = _
    rw [raw]
    have casesN : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 := by omega
    rcases casesN with rfl | rfl | rfl | rfl | rfl <;> decide
  obtain ⟨b, load, tail⟩ := take tail (by unfold ConvInsertGuardPC; rw [aPc]; decide)
  have bEq := ordinary_process_effect image aPc (raw := 0x21012503)
    (by rw [Person.Orig.fetchL]; decide +kernel) (by decide) (by decide)
    (show RV64Mixed.decodeFetched (.ordinary, 0x21012503) =
      some (.integer (.load .lw 10 2 528)) by decide) (by decide)
    (endState := (a.cpu.integer.setReg 10 (BitVec.ofNat 64 n)).setPc 0x836f0)
    (by
      simp only [RV64Mixed.execInteger, NoCompiler.exec, aPc]
      have align : aligned (ea a.cpu.integer 2 528) LdOp.lw.width := aAligned
      rw [ite_eq_left align]
      change some ((a.cpu.integer.setReg 10
        (loadVal .lw a.cpu.integer.mem (a.cpu.integer.reg 2 + 528))).setPc 0x836f0) = _
      rw [aCount]) load
  have bPc : b.cpu.integer.pc = 0x836f0 := congrArg State.pc bEq
  obtain ⟨c, limit, tail⟩ := take tail (by unfold ConvInsertGuardPC; rw [bPc]; decide)
  have cEq := ordinary_process_effect image bPc (raw := 0x00500593)
    (by rw [Person.Orig.fetchL]; decide +kernel) (by decide) (by decide)
    (show RV64Mixed.decodeFetched (.ordinary, 0x00500593) =
      some (.integer (.iop .addi 11 0 5)) by decide) (by decide)
    (endState := (b.cpu.integer.setReg 11 5).setPc 0x836f4)
    (by simp only [RV64Mixed.execInteger, NoCompiler.exec, bPc, State.reg_zero]; rfl) limit
  have cPc : c.cpu.integer.pc = 0x836f4 := congrArg State.pc cEq
  have cCount : c.cpu.integer.reg 10 = BitVec.ofNat 64 n := by
    rw [cEq, State.setPc_reg, State.reg_setReg_other _ 11 _ 10 (by decide),
      bEq, State.setPc_reg, State.reg_setReg_same _ _ _ (by decide)]
  have cLimit : c.cpu.integer.reg 11 = 5 := by rw [cEq, State.setPc_reg, State.reg_setReg_same _ _ _ (by decide)]
  obtain ⟨d, test, tail⟩ := take tail (by unfold ConvInsertGuardPC; rw [cPc]; decide)
  have guard : evalBr .bltu (BitVec.ofNat 64 n) 5 = true := by
    change (BitVec.ofNat 64 n).ult 5 = true
    apply BitVec.ult_iff_toNat_lt.mpr
    rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n < 2^64)]
  have dEq := ordinary_process_effect image cPc (raw := 0x02b56863)
    (by rw [Person.Orig.fetchL]; decide +kernel) (by decide) (by decide)
    (show RV64Mixed.decodeFetched (.ordinary, 0x02b56863) =
      some (.integer (.branch .bltu 10 11 48)) by decide) (by decide)
    (endState := c.cpu.integer.setPc 0x83724)
    (by simp only [RV64Mixed.execInteger, cPc, cCount, cLimit, guard]; rfl) test
  have dPc : d.cpu.integer.pc = 0x83724 := congrArg State.pc dEq
  have outside : ¬ ConvInsertGuardPC d.cpu.integer := by unfold ConvInsertGuardPC; rw [dPc]; decide
  have final := (Core.Run.toN tail).choose_spec.final outside
  subst t
  refine ⟨dPc, ?_, ?_, ?_, ?_, ?_⟩
  · rw [dEq, State.setPc_exit, cEq, State.setPc_exit, State.setReg_exit,
      bEq, State.setPc_exit, State.setReg_exit, aEq, State.setPc_exit, live]
  · rw [dEq, State.setPc_reg, cEq, State.setPc_reg, State.reg_setReg_other _ 11 _ 2 (by decide),
      bEq, State.setPc_reg, State.reg_setReg_other _ 10 _ 2 (by decide), aEq, State.setPc_reg]
  · rw [dEq, State.setPc_reg, cEq, State.setPc_reg, State.reg_setReg_other _ 11 _ 1 (by decide),
      bEq, State.setPc_reg, State.reg_setReg_other _ 10 _ 1 (by decide), aEq, State.setPc_reg]
  · rw [dEq, State.setPc_mem, cEq, State.setPc_mem, State.setReg_mem,
      bEq, State.setPc_mem, State.setReg_mem, aEq, State.setPc_mem]
  · rw [dEq, State.setPc_reg, cCount]

#print axioms conv_insert_guard

/-- Each of the five inlined builtin insertions preserves the live
resolver entry, by consuming the copy and metadata writes in one run. -/
theorem add_resolution_exact {site : AddSite} {OS : Type} {img : RV64Mixed.Image}
    {perm : OS → Perm} {exec : OS → Word → RV64Mixed.Width → Prop}
    {syscall : OS → State → LinuxProcess.Outcome OS → Prop}
    {s t : LinuxProcess.Config OS} {n : Nat}
    (image : img = Person.Orig.imgL ∨ img = Person.ConvHot.imgR)
    (pc : s.cpu.integer.pc = site.copyPC) (live : s.cpu.integer.exit = none)
    (link : aligned (s.cpu.integer.reg 1) 4)
    (bound : n < 5) (index : s.cpu.integer.reg 10 = BitVec.ofNat 64 n)
    (count : loadVal .lwu s.cpu.integer.mem (s.cpu.integer.reg 2 + 528) = BitVec.ofNat 64 n)
    (temporary : site = .conv2d → Registered s.cpu.integer.mem (s.cpu.integer.reg 2))
    (previous : Lookup.registeredConv (s.cpu.integer.setReg 10 (s.cpu.integer.reg 2 + 240)))
    (run : Core.Run (LinuxProcess.Next (LinuxProcess.Step img perm exec syscall))
      (fun c => inDom (copyDomain site) c.cpu.integer ∨ inDom (Stamp.stampDomain site) c.cpu.integer) s t) :
    t.cpu.integer.pc = site.finishedPC ∧
      (loadVal .lwu t.cpu.integer.mem (s.cpu.integer.reg 2 + 528)).toNat = n+1 ∧
      Lookup.registeredConv (t.cpu.integer.setReg 10 (s.cpu.integer.reg 2 + 240)) ∧
      loadVal .lw t.cpu.integer.mem (resolverSlot (s.cpu.integer.reg 2 + 240) (BitVec.ofNat 64 n) + 40) =
        site.tag ∧
      ∀ k < n, let offset := resolverSlot (s.cpu.integer.reg 2 + 240) (BitVec.ofNat 64 k) + 40
        loadVal .lw t.cpu.integer.mem offset = loadVal .lw s.cpu.integer.mem offset := by
  obtain ⟨_, counted⟩ := Core.Run.toN run
  obtain ⟨a, _, copy, suffix, _, _⟩ := counted.split
    (inner := fun c : LinuxProcess.Config OS => inDom (copyDomain site) c.cpu.integer)
    (fun _ active => Or.inl active)
  have indexBound : (s.cpu.integer.reg 10).toNat < 5 := by
    rw [index, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n < 2^64)]
    exact bound
  have pieces := copy_at_site image pc live link indexBound temporary copy
  obtain ⟨b, _, stamp, tail, _, _⟩ := suffix.split
    (inner := fun c : LinuxProcess.Config OS => inDom (Stamp.stampDomain site) c.cpu.integer)
    (fun _ active => Or.inr active)
  have result := Stamp.finish_insert_exact image pieces pieces.live (by rwa [pieces.ra]) bound index count previous stamp
  have beforeStamp : ¬ (copyDomain site).mem site.finishedPC := by cases site <;> decide
  have afterStamp : ¬ (Stamp.stampDomain site).mem site.finishedPC := by cases site <;> decide
  have outside : ¬ (inDom (copyDomain site) b.cpu.integer ∨ inDom (Stamp.stampDomain site) b.cpu.integer) := by
    intro active
    rcases active with h | h
    · exact beforeStamp (result.1 ▸ h.1)
    · exact afterStamp (result.1 ▸ h.1)
  have final := tail.final outside
  subst t
  exact result

theorem add_resolution {site : AddSite} {OS : Type} {img : RV64Mixed.Image}
    {perm : OS → Perm} {exec : OS → Word → RV64Mixed.Width → Prop}
    {syscall : OS → State → LinuxProcess.Outcome OS → Prop}
    {s t : LinuxProcess.Config OS} {n : Nat}
    (image : img = Person.Orig.imgL ∨ img = Person.ConvHot.imgR)
    (pc : s.cpu.integer.pc = site.copyPC) (live : s.cpu.integer.exit = none)
    (link : aligned (s.cpu.integer.reg 1) 4)
    (bound : n < 5) (index : s.cpu.integer.reg 10 = BitVec.ofNat 64 n)
    (count : loadVal .lwu s.cpu.integer.mem (s.cpu.integer.reg 2 + 528) = BitVec.ofNat 64 n)
    (temporary : site = .conv2d → Registered s.cpu.integer.mem (s.cpu.integer.reg 2))
    (previous : Lookup.registeredConv (s.cpu.integer.setReg 10 (s.cpu.integer.reg 2 + 240)))
    (run : Core.Run (LinuxProcess.Next (LinuxProcess.Step img perm exec syscall))
      (fun c => inDom (copyDomain site) c.cpu.integer ∨ inDom (Stamp.stampDomain site) c.cpu.integer) s t) :
    t.cpu.integer.pc = site.finishedPC ∧
      (loadVal .lwu t.cpu.integer.mem (s.cpu.integer.reg 2 + 528)).toNat = n+1 ∧
      Lookup.registeredConv (t.cpu.integer.setReg 10 (s.cpu.integer.reg 2 + 240)) := by
  obtain ⟨next, length, kept, _, _⟩ := add_resolution_exact image pc live link bound index count temporary previous run
  exact ⟨next, length, kept⟩

#print axioms add_resolution_exact

theorem add_conv_resolution {OS : Type} {img : RV64Mixed.Image}
    {perm : OS → Perm} {exec : OS → Word → RV64Mixed.Width → Prop}
    {syscall : OS → State → LinuxProcess.Outcome OS → Prop}
    {s t : LinuxProcess.Config OS} {n : Nat}
    (image : img = Person.Orig.imgL ∨ img = Person.ConvHot.imgR)
    (pc : s.cpu.integer.pc = entry) (live : s.cpu.integer.exit = none)
    (link : aligned (s.cpu.integer.reg 1) 4)
    (bound : n < 5) (index : s.cpu.integer.reg 10 = BitVec.ofNat 64 n)
    (count : loadVal .lwu s.cpu.integer.mem (s.cpu.integer.reg 2 + 528) = BitVec.ofNat 64 n)
    (temporary : Registered s.cpu.integer.mem (s.cpu.integer.reg 2))
    (previous : Lookup.registeredConv (s.cpu.integer.setReg 10 (s.cpu.integer.reg 2 + 240)))
    (run : Core.Run (LinuxProcess.Next (LinuxProcess.Step img perm exec syscall))
      (fun c => inDom domain c.cpu.integer ∨ inDom Stamp.domain c.cpu.integer) s t) :
    t.cpu.integer.pc = 0x83788 ∧
      (loadVal .lwu t.cpu.integer.mem (s.cpu.integer.reg 2 + 528)).toNat = n+1 ∧
      Lookup.registeredConv (t.cpu.integer.setReg 10 (s.cpu.integer.reg 2 + 240)) :=
  add_resolution (site := .conv2d) image pc live link bound index count (fun _ => temporary) previous run

#print axioms add_resolution
#print axioms add_conv_resolution

/-- A real FindOp miss, followed by count validation and the insertion's
copy and stamp, publishes the ConvEval callback in the live resolver. -/
theorem add_conv_from_temp {OS : Type} {img : RV64Mixed.Image}
    {perm : OS → Perm} {exec : OS → Word → RV64Mixed.Width → Prop}
    {syscall : OS → State → LinuxProcess.Outcome OS → Prop}
    {s entry ret checked insertion t : LinuxProcess.Config OS} {n : Nat}
    (image : img = Person.Orig.imgL ∨ img = Person.ConvHot.imgR)
    (pc : s.cpu.integer.pc = 0x836ac) (live : s.cpu.integer.exit = none)
    (link : aligned (s.cpu.integer.reg 1) 4)
    (target : loadVal .ld s.cpu.integer.mem (loadVal .ld s.cpu.integer.mem
      (s.cpu.integer.reg 2 + 240)) = Lookup.entry)
    (alignedCount : aligned (s.cpu.integer.reg 2 + 528) 4)
    (count : loadVal .lwu s.cpu.integer.mem (s.cpu.integer.reg 2 + 528) = BitVec.ofNat 64 n)
    (bound : n < 5)
    (temporary : Registered s.cpu.integer.mem (s.cpu.integer.reg 2))
    (previous : Lookup.registeredConv (s.cpu.integer.setReg 10 (s.cpu.integer.reg 2 + 240)))
    (absent : ∀ k < n, loadVal .lw s.cpu.integer.mem
      (resolverSlot (s.cpu.integer.reg 2 + 240) (BitVec.ofNat 64 k) + 40) ≠ 3)
    (call : Core.Run (LinuxProcess.Next (LinuxProcess.Step img perm exec syscall))
      (fun c => ConvLookupCaller.CallPC c.cpu.integer) s entry)
    (lookup : Core.Run (LinuxProcess.Next (LinuxProcess.Step img perm exec syscall))
      (fun c => inDom Lookup.domain c.cpu.integer) entry ret)
    (returned : LinuxProcess.Next (LinuxProcess.Step img perm exec syscall) ret checked)
    (guard : Core.Run (LinuxProcess.Next (LinuxProcess.Step img perm exec syscall))
      (fun c => ConvInsertGuardPC c.cpu.integer) checked insertion)
    (insert : Core.Run (LinuxProcess.Next (LinuxProcess.Step img perm exec syscall))
      (fun c => inDom (copyDomain .conv2d) c.cpu.integer ∨
        inDom (Stamp.stampDomain .conv2d) c.cpu.integer) insertion t) :
    t.cpu.integer.pc = AddSite.finishedPC .conv2d ∧
      (loadVal .lwu t.cpu.integer.mem (s.cpu.integer.reg 2 + 528)).toNat = n+1 ∧
      Lookup.registeredConv (t.cpu.integer.setReg 10 (s.cpu.integer.reg 2 + 240)) ∧
      loadVal .lw t.cpu.integer.mem (resolverSlot (s.cpu.integer.reg 2 + 240) (BitVec.ofNat 64 n) + 40) =
        3 := by
  obtain ⟨entryPc, entryLive, entryLink, entrySP, entryMem, resolver, opcode⟩ :=
    ConvLookupCaller.call image pc live link target call
  have countAddress : s.cpu.integer.reg 2 + 240 + 288 = s.cpu.integer.reg 2 + 528 := by bv_omega
  have reflIndex : (BitVec.ofNat 64 n).toNat = n := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n < 2^64)]
  have loadedCount : (loadVal .lwu entry.cpu.integer.mem (entry.cpu.integer.reg 10 + 288)).toNat = n := by
    rw [entryMem, resolver, countAddress, count, reflIndex]
  obtain ⟨checkPc, checkMem, _, checkSP, checkLive, checkLink, result⟩ :=
    Lookup.lookup_tag_process image entryPc entryLive (by rw [entryLink]; decide)
      (by rw [loadedCount]; omega) lookup returned
  have miss : checked.cpu.integer.reg 10 = 0 := by
    rcases result with noMatch | ⟨k, hk, ptr, tag⟩
    · exact noMatch.1
    · rw [loadedCount] at hk
      rw [entryMem, ptr, resolver, opcode] at tag
      exact (absent k hk tag).elim
  have checkSP' := checkSP.trans entrySP
  have checkMem' := checkMem.trans entryMem
  have checkCount : loadVal .lwu checked.cpu.integer.mem (checked.cpu.integer.reg 2 + 528) =
      BitVec.ofNat 64 n := by rw [checkSP', checkMem', count]
  obtain ⟨insertPC, insertLive, insertSP, insertLink, insertMem, index⟩ :=
    conv_insert_guard image (checkPc.trans entryLink) checkLive miss (by rwa [checkSP']) checkCount bound guard
  have insertSP' := insertSP.trans checkSP'
  have insertMem' := insertMem.trans checkMem'
  have stored : loadVal .lwu insertion.cpu.integer.mem (insertion.cpu.integer.reg 2 + 528) =
      BitVec.ofNat 64 n := by rw [insertSP', insertMem', count]
  have known : Registered insertion.cpu.integer.mem (insertion.cpu.integer.reg 2) :=
    insertMem'.symm ▸ (insertSP'.symm ▸ temporary)
  have old : Lookup.registeredConv
      (insertion.cpu.integer.setReg 10 (insertion.cpu.integer.reg 2 + 240)) := by
    apply Lookup.registeredConv_transport previous
    · rw [State.reg_setReg_same _ _ _ (by decide), State.reg_setReg_same _ _ _ (by decide), insertSP']
    · intro i _
      exact congrFun insertMem' _
    · intro k _ _ i _
      exact congrFun insertMem' _
    · intro k _ _ i _
      exact congrFun insertMem' _
  obtain ⟨finished, total, kept, exactTag, _⟩ := add_resolution_exact image insertPC insertLive
    (by rw [insertLink, checkLink, entryLink]; decide) bound index stored (fun _ => known) old insert
  have total' := congrArg (fun sp => (loadVal .lwu t.cpu.integer.mem (sp + 528)).toNat) insertSP'
  have kept' := congrArg (fun sp => Lookup.registeredConv (t.cpu.integer.setReg 10 (sp + 240))) insertSP'
  have tagAddress := congrArg (fun sp => loadVal .lw t.cpu.integer.mem
    (resolverSlot (sp + 240) (BitVec.ofNat 64 n) + 40)) insertSP'
  exact ⟨finished, total'.symm.trans total, kept' ▸ kept, tagAddress.symm.trans exactTag⟩

#print axioms add_conv_from_temp

end Person.Program.Dispatch.ResolverRegistration
