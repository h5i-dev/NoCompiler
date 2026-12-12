import Person.Program.Dispatch.Process
open NoCompiler.ISA.RV64.Rel

/-! # The op resolver's registration records and its lookup

The five registration sites (`AddSite`), the linked resolver's 56-byte records, the inlined
insertion that copies the ConvEval callback, and a live resolver lookup (`Lookup`: the tag found,
the callback returned, `lookup_process`). -/

namespace Person.Program.Dispatch.ResolverRegistration
open NoCompiler NoCompiler.Rel NoCompiler.Rel.Gen NoCompiler.ISA.RV64.Rel.Gen NoCompiler.Deployment.RV64 NoCompiler.Deployment.RV64.Elf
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

def tree (site : AddSite) : Gen.Replay :=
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

theorem plan (site : AddSite) : (resultPaths site).isSome = true := by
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
    (run : Core.Run (NoCompiler.ISA.RV64.Rel.Replacement.Context.stepOf (codeAt site)) (inDom (copyDomain site)) s t) :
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

theorem binding {img : NoCompiler.ISA.RV64.Mixed.Image} (site : AddSite)
    (image : img = Person.Program.Original.imgL ∨ img = Person.ConvHot.imgR) : bindB img (codeAt site) = true := by
  have left : bindB Person.Program.Original.imgL (codeAt site) = true := by
    rw [bindB_eq, Person.Program.Original.fetchL]
    cases site <;> decide +kernel
  rcases image with rfl | rfl
  · exact left
  · rw [bindB_eq] at left ⊢
    rw [bindF_congr (g := Person.Program.Original.imgL.fetch), left]
    intro k hk
    have unchanged : (List.range (codeAt site).words.size).all (fun k =>
      let p := (codeAt site).base + BitVec.ofNat 64 (4*k)
      decide (¬ Person.ConvHot.Dc.mem p ∧ ¬ Person.ConvHot.Dq.mem p)) = true := by
      cases site <;> decide
    have safe := of_decide_eq_true (List.all_eq_true.mp unchanged k (List.mem_range.mpr hk))
    exact (Person.ConvHot.hfetch _ safe.1 safe.2).symm

theorem copy_at_site {OS : Type} {img : NoCompiler.ISA.RV64.Mixed.Image}
    {perm : OS → Perm} {exec : OS → Word → NoCompiler.ISA.RV64.Mixed.Width → Prop}
    {syscall : OS → State → NoCompiler.Deployment.Linux.Outcome OS → Prop} {s t : NoCompiler.Deployment.Linux.Config OS}
    {site : AddSite}
    (image : img = Person.Program.Original.imgL ∨ img = Person.ConvHot.imgR)
    (pc : s.cpu.integer.pc = site.copyPC) (live : s.cpu.integer.exit = none)
    (link : aligned (s.cpu.integer.reg 1) 4)
    (bounded : (s.cpu.integer.reg 10).toNat < 5)
    (known : site = .conv2d → Registered s.cpu.integer.mem (s.cpu.integer.reg 2))
    (run : Core.Run (NoCompiler.Deployment.Linux.Next (NoCompiler.Deployment.Linux.Step img perm exec syscall))
      (fun c => inDom (copyDomain site) c.cpu.integer) s t) :
    CopiedAt site s.cpu.integer t.cpu.integer := by
  have align : aligned site.copyPC 4 := by cases site <;> decide
  have rows : (List.range 18).all (alignedCodeRow (codeAt site)) = true := by
    cases site <;> decide +kernel
  exact copy_replay pc live link bounded known (contiguous_aligned_process_run (n := 18)
    (binding site image) align rows run (pc.symm ▸ align))

/-- The inlined resolver insertion copies the actual ConvEval callback
from the temporary record into the allocated 56-byte registration slot. -/
theorem copy_into_resolver {OS : Type} {img : NoCompiler.ISA.RV64.Mixed.Image}
    {perm : OS → Perm} {exec : OS → Word → NoCompiler.ISA.RV64.Mixed.Width → Prop}
    {syscall : OS → State → NoCompiler.Deployment.Linux.Outcome OS → Prop} {s t : NoCompiler.Deployment.Linux.Config OS}
    (image : img = Person.Program.Original.imgL ∨ img = Person.ConvHot.imgR)
    (pc : s.cpu.integer.pc = entry) (live : s.cpu.integer.exit = none)
    (link : aligned (s.cpu.integer.reg 1) 4)
    (bounded : (s.cpu.integer.reg 10).toNat < 5)
    (known : Registered s.cpu.integer.mem (s.cpu.integer.reg 2))
    (run : Core.Run (NoCompiler.Deployment.Linux.Next (NoCompiler.Deployment.Linux.Step img perm exec syscall))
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

def noMatch : Gen.Replay := .next 0x84db8 0x00000513 (.stop (some 0x84dbc))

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

def count : Tm := .ld .lwu (.mvar 0) (.rop .add (.var 10) (.lit 288))

private def remaining (n : Nat) : Tm :=
  let lhs := if n = 0 then count else .rop .add count (.lit (-(BitVec.ofNat 64 n)))
  .br .beq lhs (.lit 0)

private def compares (i : Nat) : Tm :=
  let op := .ld .lw (.mvar 0) (.rop .add (.var 10) (.lit (BitVec.ofNat 64 (48+56*i))))
  .br .beq (.rop .add (.var 11) (.rop .mul (.lit (-1)) op)) (.lit 0)

def found (p : Path) (value : Tm) (i : Nat) : Bool :=
  value == .rop .add (.var 10) (.lit (BitVec.ofNat 64 (8+56*i))) && p.contains (compares i, true) &&
    (List.range (i+1)).all (fun n => p.contains (remaining n, false))

def reserved : Tm :=
  .br .beq (.rop .add (.var 11) (.lit 0xffffffffffffffe0#64)) (.lit 0)

private def fails (p : Path) : Bool :=
  p.contains (reserved, true) ||
    (List.range 6).any (fun n =>
      p.contains (remaining n, true) && (List.range n).all (fun k => p.contains (compares k, false)))

def NotPresent (s : State) : Prop :=
  s.reg 11 = 32 ∨ ∀ k < (loadVal .lwu s.mem (s.reg 10 + 288)).toNat,
    loadVal .lw s.mem (resolverSlot (s.reg 10) (BitVec.ofNat 64 k) + 40) ≠ s.reg 11

private def outputs := (play code domain cuts fuel entry [] tree).getD []

theorem checked : (play code domain cuts fuel entry [] tree).isSome = true := by decide +kernel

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
    (run : Core.Run (NoCompiler.ISA.RV64.Rel.Replacement.Context.stepOf code) (inDom domain) s t) :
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
    (run : Core.Run (NoCompiler.ISA.RV64.Rel.Replacement.Context.stepOf code) (inDom domain) s t) :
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
    simpa [Machine.Dom.mem, Machine.Region.mem, domain, code, d] using active.1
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

private theorem bindLookup {img : NoCompiler.ISA.RV64.Mixed.Image}
    (image : img = Person.Program.Original.imgL ∨ img = Person.ConvHot.imgR) : bindB img code = true := by
  have source : bindB Person.Program.Original.imgL code = true := by
    rw [bindB_eq, Person.Program.Original.fetchL]
    decide +kernel
  rcases image with rfl | rfl
  · exact source
  · rw [bindB_eq] at source ⊢
    rw [bindF_congr (g := Person.Program.Original.imgL.fetch), source]
    intro k hk
    have unchanged : (List.range code.words.size).all (fun k =>
      let p := code.base + BitVec.ofNat 64 (4*k)
      decide (¬ Person.ConvHot.Dc.mem p ∧ ¬ Person.ConvHot.Dq.mem p)) = true := by decide
    have safe := of_decide_eq_true (List.all_eq_true.mp unchanged k (List.mem_range.mpr hk))
    exact (Person.ConvHot.hfetch _ safe.1 safe.2).symm

/-- Complete a live resolver call including its exact return to whichever
linked caller supplied the aligned continuation. -/
theorem lookup_tag_process {OS : Type} {img : NoCompiler.ISA.RV64.Mixed.Image}
    {perm : OS → Perm} {exec : OS → Word → NoCompiler.ISA.RV64.Mixed.Width → Prop}
    {syscall : OS → State → NoCompiler.Deployment.Linux.Outcome OS → Prop} {s ret t : NoCompiler.Deployment.Linux.Config OS}
    (image : img = Person.Program.Original.imgL ∨ img = Person.ConvHot.imgR)
    (pc : s.cpu.integer.pc = entry) (live : s.cpu.integer.exit = none)
    (link : aligned (s.cpu.integer.reg 1) 4)
    (size : (loadVal .lwu s.cpu.integer.mem (s.cpu.integer.reg 10 + 288)).toNat ≤ 5)
    (run : Core.Run (NoCompiler.Deployment.Linux.Next (NoCompiler.Deployment.Linux.Step img perm exec syscall))
      (fun c => inDom domain c.cpu.integer) s ret)
    (edge : NoCompiler.Deployment.Linux.Next (NoCompiler.Deployment.Linux.Step img perm exec syscall) ret t) :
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
      (fetched : Person.Program.Original.imgL.fetch addr = some (.ordinary, 0x00008067))
      (conv : ¬ Person.ConvHot.Dc.mem addr) (requant : ¬ Person.ConvHot.Dq.mem addr) :
      t.cpu.integer = ret.cpu.integer.setPc (s.cpu.integer.reg 1) :=
    ordinary_process_effect image here fetched conv requant
      (show NoCompiler.ISA.RV64.Mixed.decodeFetched (.ordinary, 0x00008067) =
        some (.integer (.jalr 0 1 0)) by decide) (by decide)
      (by
        simp only [NoCompiler.ISA.RV64.Mixed.execInteger, ra, NoCompiler.ISA.RV64.Lowering.setReg_zero]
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
      exact retStep _ stopped (by rw [Person.Program.Original.fetchL]; decide +kernel) (by decide) (by decide)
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
theorem lookup_process {OS : Type} {img : NoCompiler.ISA.RV64.Mixed.Image}
    {perm : OS → Perm} {exec : OS → Word → NoCompiler.ISA.RV64.Mixed.Width → Prop}
    {syscall : OS → State → NoCompiler.Deployment.Linux.Outcome OS → Prop} {s ret t : NoCompiler.Deployment.Linux.Config OS}
    (image : img = Person.Program.Original.imgL ∨ img = Person.ConvHot.imgR)
    (pc : s.cpu.integer.pc = entry) (live : s.cpu.integer.exit = none)
    (link : s.cpu.integer.reg 1 = 0x8a844)
    (key : s.cpu.integer.reg 11 = 3)
    (size : (loadVal .lwu s.cpu.integer.mem (s.cpu.integer.reg 10 + 288)).toNat ≤ 5)
    (registry : registeredConv s.cpu.integer)
    (run : Core.Run (NoCompiler.Deployment.Linux.Next (NoCompiler.Deployment.Linux.Step img perm exec syscall))
      (fun c => inDom domain c.cpu.integer) s ret)
    (edge : NoCompiler.Deployment.Linux.Next (NoCompiler.Deployment.Linux.Step img perm exec syscall) ret t) :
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

end Person.Program.Dispatch.ResolverRegistration
