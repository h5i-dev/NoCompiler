import PersonScan.HFastReturnEvidence

/-! The fixed original ELF reaches its first `brk` before any syscall.
The computation uses the file tree and exact mixed decoder in the kernel. -/
namespace PersonScan.HFastStartupEvidence
open NoCompiler NoCompiler.Deployment NoCompiler.Rel NoCompiler.Rel.ReplaceMixed
open NoCompiler.Rel.ReplaceMixedElf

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
  else if i < Person.Orig.origSize then getP 17 Person.Orig.origTree i else none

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

private noncomputable def fastInit : RV64Mixed.State :=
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

private def syscallOp : RV64Mixed.Operation → Bool
  | .integer .ecall => true
  | _ => false

private noncomputable def walk : Nat → RV64Mixed.State → Option RV64Mixed.State
  | 0, _ => none
  | n + 1, s =>
    if s.integer.exit != none then none else
      match fetchG Person.Orig.getL 0x8341c#64 s.integer.pc with
      | none => none
      | some raw =>
        if raw == (.ordinary, 0x00000073#32) then some s else
          match RV64Mixed.decodeFetched raw with
          | none => none
          | some op =>
            if syscallOp op then none else
              match RV64Mixed.exec raw.1 op s with
              | none => none
              | some next => walk n next

private theorem allowed {o : RV64Mixed.Operation} {s : RV64Mixed.State}
    (ok : ¬ syscallOp o = true) : RV64Mixed.Allowed Perm.top o s := by
  cases o with
  | integer i =>
    exact Lowered.instrOk_top i s.integer (fun h => ok (by subst i; rfl))
  | _ => simp [RV64Mixed.Allowed, Shared.Perm.top_canRead, Shared.Perm.top_canWrite]

private theorem walk_sound (n : Nat) {s t : RV64Mixed.State} (h : walk n s = some t) :
    Core.Steps (RV64Mixed.Step Person.Orig.imgL Perm.top) (inP fullDom) s t ∧
      Person.Orig.imgL.fetch t.integer.pc = some (.ordinary, 0x00000073#32) ∧
      t.integer.exit = none := by
  induction n generalizing s t with
  | zero => simp [walk] at h
  | succ n ih =>
    simp only [walk] at h
    by_cases live : s.integer.exit = none
    · simp only [live, bne_self_eq_false, Bool.false_eq_true, ite_false] at h
      cases fetch : fetchG Person.Orig.getL 0x8341c#64 s.integer.pc with
      | none => simp [fetch] at h
      | some raw =>
        have actual : Person.Orig.imgL.fetch s.integer.pc = some raw :=
          Person.Orig.fetchL.symm ▸ fetch
        by_cases isCall : raw = (.ordinary, 0x00000073#32)
        · simp [fetch, isCall] at h
          subst t
          exact ⟨.refl _, actual.trans (congrArg some isCall), live⟩
        · cases dec : RV64Mixed.decodeFetched raw with
          | none => simp [fetch, isCall, dec] at h
          | some op =>
            by_cases check : syscallOp op = true
            · simp [fetch, isCall, dec, check] at h
            · cases effect : RV64Mixed.exec raw.1 op s with
              | none => simp [fetch, isCall, dec, check, effect] at h
              | some u =>
                simp [fetch, isCall, dec, check, effect] at h
                obtain ⟨steps, call, running⟩ := ih h
                exact ⟨.step ⟨fullDom_mem _, live⟩ (.exec actual dec live (allowed check) effect) steps,
                  call, running⟩
    · have nonempty : (s.integer.exit != none) = true := by
        cases status : s.integer.exit with
        | none => exact (live status).elim
        | some _ => simp
      simp [nonempty] at h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1500000 in
private theorem startupChecked :
    (walk 601 fastInit).map (fun s => (s.integer.pc, s.integer.reg Reg.a7, s.integer.reg Reg.a0)) =
      some (0xd0a6c#64, 214#64, 0#64) := by decide +kernel

/-- Concrete Linux initialization executes a hardware-only prefix to the
original ELF's first `brk`. The current `Sys` relation omits this syscall. -/
theorem reaches_brk_query :
    ∃ s, Core.Steps (RV64Mixed.Step Person.Orig.imgL Perm.top) (inP fullDom) init s ∧
      Person.Orig.imgL.fetch s.integer.pc = some (.ordinary, 0x00000073#32) ∧
      s.integer.exit = none ∧ s.integer.pc = 0xd0a6c#64 ∧ s.integer.reg Reg.a7 = 214#64 ∧
      s.integer.reg Reg.a0 = 0#64 ∧ ¬ ∃ next, Sys s.integer next := by
  obtain ⟨s, done, result⟩ := Option.map_eq_some_iff.mp startupChecked
  obtain ⟨steps, fetched, live⟩ := walk_sound 601 done
  have pc := congrArg Prod.fst result
  have number := congrArg (fun p => p.2.1) result
  have query := congrArg (fun p => p.2.2) result
  refine ⟨s, init_eq.symm ▸ steps, fetched, live, pc, number, query, ?_⟩
  rintro ⟨t, step⟩
  cases step <;> simp_all [sysRead, sysWrite, sysExit, sysExitGroup]

theorem reaches_brk :
    ∃ s, Core.Steps (RV64Mixed.Step Person.Orig.imgL Perm.top) (inP fullDom) init s ∧
      Person.Orig.imgL.fetch s.integer.pc = some (.ordinary, 0x00000073#32) ∧
      s.integer.exit = none ∧ s.integer.pc = 0xd0a6c#64 ∧ s.integer.reg Reg.a7 = 214#64 ∧
      ¬ ∃ next, Sys s.integer next := by
  obtain ⟨s, path, fetch, live, pc, number, _, unknown⟩ := reaches_brk_query
  exact ⟨s, path, fetch, live, pc, number, unknown⟩

#print axioms reaches_brk_query
#print axioms reaches_brk
end PersonScan.HFastStartupEvidence
