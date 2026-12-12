import Person.Program.Caller.ReturnEvidence
import NoCompiler.Deployment.Linux.Brk
open NoCompiler.ISA.RV64
open NoCompiler.ISA.RV64.Rel

/-! The fixed original ELF reaches its first `brk` before any syscall.
The computation uses the file tree and exact mixed decoder in the kernel. -/
namespace Person.Program.Startup.Evidence
set_option Elab.async false
open NoCompiler NoCompiler.Deployment NoCompiler.Rel NoCompiler.Deployment.RV64
open NoCompiler.Deployment.RV64.Elf

def layout : Linux.Layout := {
  stackLo := 0x3f0000, stackHi := 0x410000, sp := 0x400000,
  strings := 0x408000, random := 0x407000,
  auxiliary := [(3, 0x10040), (4, 56), (5, 10), (6, 4096),
    (9, 0x8341c), (11, 1000), (12, 1000), (13, 1000), (14, 1000),
    (23, 0), (25, 0x407000)],
  slack := fun _ => 0, mappings := [] }
def choice : LinuxRV64.Choice := ⟨layout, fun _ => 0⟩
def input : Linux.Input := ⟨[[]], [], 0⟩
noncomputable def init := initM Person.ConvHot.elfP input choice (fun _ => 0)

private noncomputable def fileByte (i : Nat) : Option UInt8 :=
  if 0x238 ≤ i ∧ i < 0x238 + 56 then Person.ConvHot.phdrBytes[i - 0x238]?
  else if i < Person.Program.Original.origSize then getP 17 Person.Program.Original.origTree i else none

private theorem fileByte_eq (i : Nat) : Person.ConvHot.elfP.bytes.data[i]? = fileByte i := by
  rw [Person.ConvHot.getP0]
  unfold fileByte
  split
  · rfl
  · exact treeBytes_get _ _ _ _

private noncomputable def elfByte (a : Word) : Option Byte :=
  match Person.ConvHot.elfP.segmentAt a with
  | none => none
  | some seg =>
    let lead := seg.address % Person.ConvHot.elfP.page.size
    let offset := seg.fileOffset - lead + (a.toNat - seg.pageStart Person.ConvHot.elfP.page)
    if seg.fileSize != 0 && (seg.fileSize == seg.memorySize || offset < seg.fileOffset + seg.fileSize)
    then some (BitVec.ofNat 8 ((fileByte offset).getD 0).toNat)
    else some 0

private theorem elfByte_eq (a : Word) : Person.ConvHot.elfP.byte a = elfByte a := by
  simp only [Elf.byte, elfByte, fileByte_eq]
  rfl

private noncomputable def fastInit : NoCompiler.ISA.RV64.Mixed.State :=
  { init with integer := { init.integer with mem := (fun a =>
      (elfByte a).getD (Linux.initialBacking input layout a)) } }

private theorem init_eq : init = fastInit := by
  unfold fastInit
  have mem : init.integer.mem = fun a => (elfByte a).getD (Linux.initialBacking input layout a) := by
    funext a
    change (Person.ConvHot.elfP.byte a).getD _ = _
    rw [elfByte_eq]
    rfl
  rw [← mem]

private def syscallOp : NoCompiler.ISA.RV64.Mixed.Operation → Bool
  | .integer .ecall => true
  | _ => false

private noncomputable def walk
    (stop : NoCompiler.ISA.RV64.Mixed.Width × BitVec 32)
    (checks : NoCompiler.ISA.RV64.Mixed.Width → NoCompiler.ISA.RV64.Mixed.Operation → NoCompiler.ISA.RV64.Mixed.State → Bool) :
    Nat → NoCompiler.ISA.RV64.Mixed.State → Option NoCompiler.ISA.RV64.Mixed.State
  | 0, _ => none
  | n + 1, s =>
    if s.integer.exit != none then none else
      match fetchG Person.Program.Original.getL 0x8341c#64 s.integer.pc with
      | none => none
      | some raw =>
        if raw == stop then some s else
          match NoCompiler.ISA.RV64.Mixed.decodeFetched raw with
          | none => none
          | some op =>
            if syscallOp op || !checks raw.1 op s then none else
              match NoCompiler.ISA.RV64.Mixed.exec raw.1 op s with
              | none => none
              | some next => walk stop checks n next

private theorem allowed {o : NoCompiler.ISA.RV64.Mixed.Operation} {s : NoCompiler.ISA.RV64.Mixed.State}
    (ok : ¬ syscallOp o = true) : NoCompiler.ISA.RV64.Mixed.Allowed Perm.top o s := by
  cases o with
  | integer i =>
    exact NoCompiler.ISA.RV64.Rel.Lowered.instrOk_top i s.integer (fun h => ok (by subst i; rfl))
  | _ => simp [NoCompiler.ISA.RV64.Mixed.Allowed, Machine.Perm.top_canRead, Machine.Perm.top_canWrite]

private theorem walk_sound
    {stop : NoCompiler.ISA.RV64.Mixed.Width × BitVec 32}
    {checks : NoCompiler.ISA.RV64.Mixed.Width → NoCompiler.ISA.RV64.Mixed.Operation → NoCompiler.ISA.RV64.Mixed.State → Bool}
    {step : NoCompiler.ISA.RV64.Mixed.State → NoCompiler.ISA.RV64.Mixed.State → Prop}
    (sound : ∀ {s t raw op},
      Person.Program.Original.imgL.fetch s.integer.pc = some raw →
      NoCompiler.ISA.RV64.Mixed.decodeFetched raw = some op → s.integer.exit = none →
      ¬ syscallOp op = true → checks raw.1 op s = true →
      NoCompiler.ISA.RV64.Mixed.exec raw.1 op s = some t → step s t)
    (n : Nat) {s t : NoCompiler.ISA.RV64.Mixed.State} (h : walk stop checks n s = some t) :
    Core.Steps step (inP fullDom) s t ∧
      Person.Program.Original.imgL.fetch t.integer.pc = some stop ∧
      t.integer.exit = none := by
  induction n generalizing s t with
  | zero => simp [walk] at h
  | succ n ih =>
    simp only [walk] at h
    by_cases live : s.integer.exit = none
    · simp only [live, bne_self_eq_false, Bool.false_eq_true, ite_false] at h
      cases fetch : fetchG Person.Program.Original.getL 0x8341c#64 s.integer.pc with
      | none => simp [fetch] at h
      | some raw =>
        have actual : Person.Program.Original.imgL.fetch s.integer.pc = some raw :=
          Person.Program.Original.fetchL.symm ▸ fetch
        by_cases isCall : raw = stop
        · simp [fetch, isCall] at h
          subst t
          exact ⟨.refl _, actual.trans (congrArg some isCall), live⟩
        · cases dec : NoCompiler.ISA.RV64.Mixed.decodeFetched raw with
          | none => simp [fetch, isCall, dec] at h
          | some op =>
            by_cases reject : (syscallOp op || !checks raw.1 op s) = true
            · simp [fetch, isCall, dec, reject] at h
            · have good : syscallOp op = false ∧ checks raw.1 op s = true := by
                cases hc : syscallOp op <;> cases hd : checks raw.1 op s <;>
                  simp_all
              cases effect : NoCompiler.ISA.RV64.Mixed.exec raw.1 op s with
              | none => simp [fetch, isCall, dec, reject, effect] at h
              | some u =>
                simp [fetch, isCall, dec, reject, effect] at h
                obtain ⟨steps, call, running⟩ := ih h
                exact ⟨.step ⟨fullDom_mem _, live⟩
                  (sound actual dec live (by simp [good.1]) good.2 effect) steps, call, running⟩
    · have nonempty : (s.integer.exit != none) = true := by
        cases status : s.integer.exit with
        | none => exact (live status).elim
        | some _ => simp
      simp [nonempty] at h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1500000 in
private theorem startupChecked :
    (walk (.ordinary, 0x73) (fun _ _ _ => true) 601 fastInit).map (fun s => (s.integer.pc, s.integer.reg Reg.a7, s.integer.reg Reg.a0)) =
      some (0xd0a6c#64, 214#64, 0#64) := by decide +kernel

/-- Concrete Linux initialization executes a hardware-only prefix to the
original ELF's first `brk`. The current `Sys` relation omits this syscall. -/
theorem reaches_brk_query :
    ∃ s, Core.Steps (NoCompiler.ISA.RV64.Mixed.Step Person.Program.Original.imgL Perm.top) (inP fullDom) init s ∧
      Person.Program.Original.imgL.fetch s.integer.pc = some (.ordinary, 0x00000073#32) ∧
      s.integer.exit = none ∧ s.integer.pc = 0xd0a6c#64 ∧ s.integer.reg Reg.a7 = 214#64 ∧
      s.integer.reg Reg.a0 = 0#64 ∧ ¬ ∃ next, Sys s.integer next := by
  obtain ⟨s, done, result⟩ := Option.map_eq_some_iff.mp startupChecked
  have checkedStep {u v raw op}
      (fetch : Person.Program.Original.imgL.fetch u.integer.pc = some raw)
      (decode : NoCompiler.ISA.RV64.Mixed.decodeFetched raw = some op) (live : u.integer.exit = none)
      (noncall : ¬ syscallOp op = true) (_ : true = true)
      (effect : NoCompiler.ISA.RV64.Mixed.exec raw.1 op u = some v) :
      NoCompiler.ISA.RV64.Mixed.Step Person.Program.Original.imgL Perm.top u v :=
    .exec fetch decode live (allowed noncall) effect
  obtain ⟨steps, fetched, live⟩ := walk_sound checkedStep 601 done
  have pc := congrArg Prod.fst result
  have number := congrArg (fun p => p.2.1) result
  have query := congrArg (fun p => p.2.2) result
  refine ⟨s, init_eq.symm ▸ steps, fetched, live, pc, number, query, ?_⟩
  rintro ⟨t, step⟩
  cases step <;> simp_all [sysRead, sysWrite, sysExit, sysExitGroup]

theorem reaches_brk :
    ∃ s, Core.Steps (NoCompiler.ISA.RV64.Mixed.Step Person.Program.Original.imgL Perm.top) (inP fullDom) init s ∧
      Person.Program.Original.imgL.fetch s.integer.pc = some (.ordinary, 0x00000073#32) ∧
      s.integer.exit = none ∧ s.integer.pc = 0xd0a6c#64 ∧ s.integer.reg Reg.a7 = 214#64 ∧
      ¬ ∃ next, Sys s.integer next := by
  obtain ⟨s, path, fetch, live, pc, number, _, unknown⟩ := reaches_brk_query
  exact ⟨s, path, fetch, live, pc, number, unknown⟩

private def loadRegion (seg : Segment) : Region :=
  ⟨BitVec.ofNat 64 (seg.pageStart linux4K), seg.pageEnd linux4K - seg.pageStart linux4K⟩

/-- The original LOAD grants and the stack described by the layout. -/
def layoutPerm (l : Linux.Layout) : Perm :=
  ⟨(Person.Program.Original.segs.filter fun seg => seg.readable && !seg.writable).map loadRegion,
   ⟨l.stackLo, l.stackHi - l.stackLo⟩ ::
      (Person.Program.Original.segs.filter Segment.writable).map loadRegion⟩

def startupPerm : Perm := layoutPerm layout

def execRanges : List Region := (Person.Program.Original.segs.filter Segment.executable).map loadRegion

private instance (r : Region) (a : Word) : Decidable (r.mem a) :=
  inferInstanceAs (Decidable ((a - r.base).toNat < r.size))

private instance (r : Region) (a : Word) (n : Nat) : Decidable (r.covers a n) :=
  inferInstanceAs (Decidable ((a - r.base).toNat + n ≤ r.size))

private def byteCheck (regions : List Region) (a : Word) (n : Nat) : Bool :=
  (List.range n).all fun i => regions.any fun r => decide (r.mem (a + BitVec.ofNat 64 i))

private theorem byteCheck_sound {regions : List Region} {a : Word} {n : Nat}
    (check : byteCheck regions a n = true) :
    ∀ i < n, ∃ r ∈ regions, r.mem (a + BitVec.ofNat 64 i) := by
  intro i hi
  have each := List.all_eq_true.mp check i (List.mem_range.mpr hi)
  obtain ⟨r, member, ok⟩ := List.any_eq_true.mp each
  exact ⟨r, member, of_decide_eq_true ok⟩

private def intAccess (P : Perm) (s : State) : Instr → Bool
  | .load op _ base off => byteCheck (P.rd ++ P.wr) (ea s base off) op.width
  | .store op base _ off => byteCheck P.wr (ea s base off) op.width
  | .ecall => false
  | _ => true

private theorem intAccess_sound (P : Perm) (s : State) (i : Instr) (safe : intAccess P s i = true) :
    InstrOk P i s := by
  cases i <;> simp only [intAccess, InstrOk] at safe ⊢
  · exact byteCheck_sound safe
  · exact byteCheck_sound safe
  · contradiction
  all_goals trivial

private def checkedFetch (pc : Word) (width : NoCompiler.ISA.RV64.Mixed.Width) : Bool :=
  execRanges.any fun r => decide (r.covers pc width.bytes.toNat)

private def checkInstruction (P : Perm) (width : NoCompiler.ISA.RV64.Mixed.Width) (op : NoCompiler.ISA.RV64.Mixed.Operation)
    (s : NoCompiler.ISA.RV64.Mixed.State) : Bool :=
  checkedFetch s.integer.pc width && (match op with
    | .integer i => intAccess P s.integer i
    | _ => false)

/-- One instruction of the permission-checked startup prefix. The exact
fetch, its executable LOAD region and the decoded operation are retained. -/
def StartupStepOn (P : Perm) (s t : NoCompiler.ISA.RV64.Mixed.State) : Prop :=
  ∃ raw i, Person.Program.Original.imgL.fetch s.integer.pc = some raw ∧
    (∃ r ∈ execRanges, r.covers s.integer.pc raw.1.bytes.toNat) ∧
    NoCompiler.ISA.RV64.Mixed.decodeFetched raw = some (.integer i) ∧
    NoCompiler.ISA.RV64.Mixed.Step Person.Program.Original.imgL P s t

abbrev StartupStep := StartupStepOn startupPerm

private theorem checkedStep {P : Perm} {s t : NoCompiler.ISA.RV64.Mixed.State} {raw op}
    (fetch : Person.Program.Original.imgL.fetch s.integer.pc = some raw)
    (decode : NoCompiler.ISA.RV64.Mixed.decodeFetched raw = some op) (live : s.integer.exit = none)
    (_ : ¬ syscallOp op = true) (check : checkInstruction P raw.1 op s = true)
    (effect : NoCompiler.ISA.RV64.Mixed.exec raw.1 op s = some t) : StartupStepOn P s t := by
  obtain ⟨exe, allowed⟩ := Bool.and_eq_true_iff.mp check
  obtain ⟨r, member, covers⟩ := List.any_eq_true.mp exe
  cases op with
  | integer i =>
    exact ⟨raw, i, fetch, ⟨r, member, of_decide_eq_true covers⟩, decode,
      .exec fetch decode live (intAccess_sound _ _ _ allowed) effect⟩
  | _ => contradiction

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem startupPermissionsChecked :
    (walk (.ordinary, 0x73) (checkInstruction startupPerm) 601 fastInit).map
        (fun s => (s.integer.pc, s.integer.reg Reg.a7, s.integer.reg Reg.a0)) =
      some (0xd0a6c#64, 214#64, 0#64) := by decide +kernel

theorem reaches_brk_checked :
    ∃ s, Core.Steps StartupStep (inP fullDom) init s ∧
      Person.Program.Original.imgL.fetch s.integer.pc = some (.ordinary, 0x73) ∧
      s.integer.exit = none ∧ s.integer.pc = 0xd0a6c#64 ∧
      s.integer.reg Reg.a7 = 214#64 ∧ s.integer.reg Reg.a0 = 0 := by
  obtain ⟨s, done, result⟩ := Option.map_eq_some_iff.mp startupPermissionsChecked
  obtain ⟨path, call, live⟩ := walk_sound checkedStep 601 done
  exact ⟨s, init_eq.symm ▸ path, call, live, congrArg Prod.fst result,
    congrArg (fun p => p.2.1) result, congrArg (fun p => p.2.2) result⟩

/-- A second checked handoff puts SP in the pinned LPS Sv48 stack window.
It is a concrete witness, without a claim about every startup layout. -/
def highLayout : Linux.Layout :=
  { layout with
    stackLo := 0x7fffffef0000, stackHi := 0x7ffffff10000, sp := 0x7ffffff00000
    strings := 0x7ffffff08000, random := 0x7ffffff07000
    auxiliary := layout.auxiliary.map (fun (key, value) =>
      (key, if key = 25 then 0x7ffffff07000 else value)) }

def highChoice : LinuxRV64.Choice := ⟨highLayout, fun _ => 0⟩

noncomputable def highInit := initM Person.ConvHot.elfP input highChoice (fun _ => 0)

private noncomputable def fastHighInit : NoCompiler.ISA.RV64.Mixed.State :=
  { highInit with integer := { highInit.integer with mem := (fun a =>
      (elfByte a).getD (Linux.initialBacking input highLayout a)) } }

private theorem highInit_eq : highInit = fastHighInit := by
  unfold fastHighInit
  have mem : highInit.integer.mem = fun a =>
      (elfByte a).getD (Linux.initialBacking input highLayout a) := by
    funext a
    change (Person.ConvHot.elfP.byte a).getD _ = _
    rw [elfByte_eq]
    rfl
  rw [← mem]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem highStartupChecked :
    (walk (.ordinary, 0x73) (checkInstruction (layoutPerm highLayout)) 601 fastHighInit).map
        (fun s => (s.integer.pc, s.integer.reg Reg.a7, s.integer.reg Reg.a0,
          s.integer.reg 8)) = some (0xd0a6c#64, 214#64, 0#64, 0xb10#64) := by
  decide +kernel

noncomputable def highFirst : NoCompiler.ISA.RV64.Mixed.State :=
  (walk (.ordinary, 0x73) (checkInstruction (layoutPerm highLayout)) 601 fastHighInit).getD fastHighInit

/-- Concrete CPU state after the checked first query and the two arithmetic
instructions that construct the second request. -/
def secondBrkFrom (s : NoCompiler.ISA.RV64.Mixed.State) : NoCompiler.ISA.RV64.Mixed.State :=
  {s with integer := (((s.integer.sysRet 0x110000).setReg 15 0x110000).setReg Reg.a0 0x110b10).setPc 0xd0a74}

def growthEffects : NoCompiler.Deployment.Linux.Effects :=
  ⟨0x110b10, [], NoCompiler.Deployment.Linux.Brk.growPages 0x110000 0x110b10, [], []⟩

noncomputable def highAfterGrowth : NoCompiler.ISA.RV64.Mixed.State :=
  let s := secondBrkFrom highFirst
  {s with integer := NoCompiler.Deployment.Linux.returnState s.integer growthEffects []}

def highGrowthPerm : Perm :=
  let P := layoutPerm highLayout
  { P with wr := NoCompiler.Deployment.Linux.Brk.growPages 0x110000 0x110b10 ++ P.wr }

theorem high_reaches_brk_checked :
    ∃ s, Core.Steps (StartupStepOn (layoutPerm highLayout)) (inP fullDom) highInit s ∧
      Person.Program.Original.imgL.fetch s.integer.pc = some (.ordinary, 0x73) ∧
      s.integer.exit = none ∧ s.integer.pc = 0xd0a6c#64 ∧
      s.integer.reg Reg.a7 = 214#64 ∧ s.integer.reg Reg.a0 = 0 ∧ s.integer.reg 8 = 0xb10 ∧ s = highFirst := by
  obtain ⟨s, done, result⟩ := Option.map_eq_some_iff.mp highStartupChecked
  obtain ⟨path, call, live⟩ := walk_sound checkedStep 601 done
  exact ⟨s, highInit_eq.symm ▸ path, call, live, congrArg Prod.fst result,
    congrArg (fun p => p.2.1) result, congrArg (fun p => p.2.2.1) result,
    congrArg (fun p => p.2.2.2) result, by
      unfold highFirst
      rw [show walk (.ordinary, 0x73) (checkInstruction (layoutPerm highLayout)) 601 fastHighInit =
        some s from done]
      rfl⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3500000 in
private theorem highFenceChecked :
    (walk (.ordinary, 0x0ff0000f) (checkInstruction highGrowthPerm) 600 highAfterGrowth).map
        (fun s => (s.integer.pc, s.integer.reg Reg.a7)) = some (0xcffdc#64, 214#64) := by
  decide +kernel

noncomputable def highFence : NoCompiler.ISA.RV64.Mixed.State :=
  (walk (.ordinary, 0x0ff0000f) (checkInstruction highGrowthPerm) 600 highAfterGrowth).getD highAfterGrowth

def afterFence (s : NoCompiler.ISA.RV64.Mixed.State) : NoCompiler.ISA.RV64.Mixed.State :=
  {s with integer := s.integer.setPc (s.integer.pc + 4)}

/-- Exact checked hardware prefix from the successful growth reply to the
TLS initialization fence. The fence itself is outside the current mixed
ISA's supported instruction set. -/
theorem high_growth_reaches_fence :
    ∃ s, Core.Steps (StartupStepOn highGrowthPerm) (inP fullDom) highAfterGrowth s ∧
      Person.Program.Original.imgL.fetch s.integer.pc = some (.ordinary, 0x0ff0000f) ∧
      s.integer.exit = none ∧ s.integer.pc = 0xcffdc#64 ∧ s = highFence := by
  obtain ⟨s, done, result⟩ := Option.map_eq_some_iff.mp highFenceChecked
  obtain ⟨steps, fetch, live⟩ := walk_sound checkedStep 600 done
  exact ⟨s, steps, fetch, live, congrArg Prod.fst result, by
    unfold highFence
    rw [show walk (.ordinary, 0x0ff0000f) (checkInstruction highGrowthPerm) 600 highAfterGrowth =
      some s from done]
    rfl⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3500000 in
private theorem highTidChecked :
    (walk (.ordinary, 0x73) (checkInstruction highGrowthPerm) 12 (afterFence highFence)).map
        (fun s => (s.integer.pc, s.integer.reg Reg.a7)) = some (0xcffea#64, 96#64) := by
  decide +kernel

theorem high_fence_to_tid :
    ∃ s, Core.Steps (StartupStepOn highGrowthPerm) (inP fullDom) (afterFence highFence) s ∧
      Person.Program.Original.imgL.fetch s.integer.pc = some (.ordinary, 0x73) ∧
      s.integer.exit = none ∧ s.integer.pc = 0xcffea#64 ∧ s.integer.reg Reg.a7 = 96#64 := by
  obtain ⟨s, done, result⟩ := Option.map_eq_some_iff.mp highTidChecked
  obtain ⟨steps, fetch, live⟩ := walk_sound checkedStep 12 done
  exact ⟨s, steps, fetch, live, congrArg Prod.fst result, congrArg Prod.snd result⟩

#print axioms high_fence_to_tid
#print axioms high_growth_reaches_fence
#print axioms high_reaches_brk_checked
#print axioms reaches_brk_checked
#print axioms reaches_brk_query
#print axioms reaches_brk
end Person.Program.Startup.Evidence
