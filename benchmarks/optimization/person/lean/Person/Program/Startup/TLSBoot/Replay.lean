import Person.Program.Linux.LoadedGrowth
import Person.Program.Linux.TerminalBytes
open NoCompiler.ISA.RV64
open NoCompiler.ISA.RV64.Rel

namespace Person.Program.Linux.TLSBoot

open NoCompiler NoCompiler.Deployment NoCompiler.Rel NoCompiler.Deployment.RV64
open NoCompiler.Deployment.RV64.Elf NoCompiler.Deployment.Linux

set_option Elab.async false
set_option maxRecDepth 100000

noncomputable def image : Bool → NoCompiler.ISA.RV64.Mixed.Image
  | false => Person.Program.Original.imgL
  | true => Person.ConvHot.imgR

noncomputable def fetchByte : Bool → Nat → Option Byte
  | false => Person.Program.Original.getL
  | true => Person.ConvHot.getR

theorem exact_fetch (candidate : Bool) : (image candidate).fetch = fetchG (fetchByte candidate) 0x8341c#64 := by
  cases candidate
  · exact Person.Program.Original.fetchL
  · exact Person.ConvHot.fetchR

noncomputable def boot := loadedWitness 0x1000000

noncomputable def initial : Bool → Config NoCompiler.Deployment.Linux.LPSStartup.OS
  | false => initialLeft boot.inp boot.chL boot.fp boot.osL
  | true => initialRight boot.inr boot.chR boot.fp boot.osR

noncomputable def elf : Bool → Elf
  | false => Person.ConvHot.elfO
  | true => Person.ConvHot.elfR

private noncomputable def originalByte (i : Nat) : Option UInt8 :=
  if i < Person.Program.Original.origSize then getP 17 Person.Program.Original.origTree i else none

private noncomputable def patchedByte (i : Nat) : Option UInt8 :=
  if 0x7c3e8 ≤ i ∧ i < 0x7c3e8 + 4 then Person.ConvHot.jumpBytes[i - 0x7c3e8]?
  else if Person.Program.Original.fo ≤ i ∧ i < Person.Program.Original.fo + 140 then Person.ConvHot.rqBytes[i - Person.Program.Original.fo]?
  else if 0x238 ≤ i ∧ i < 0x238 + 56 then Person.ConvHot.phdrBytes[i - 0x238]?
  else originalByte i

private noncomputable def fileByte (candidate : Bool) (i : Nat) : Option UInt8 :=
  if candidate then
    if i < 1000336 then patchedByte i
    else if i < 0xf5000 then some 0 else Person.ConvHot.segBytes[i - 0xf5000]?
  else originalByte i

private theorem originalByte_eq (i : Nat) : Person.ConvHot.elfO.bytes.data[i]? = originalByte i :=
  treeBytes_get 17 _ _ i

private theorem fileByte_eq (candidate : Bool) (i : Nat) :
    (elf candidate).bytes.data[i]? = fileByte candidate i := by
  cases candidate
  · exact originalByte_eq i
  · change Person.ConvHot.elfR.bytes.data[i]? = _
    unfold Person.ConvHot.elfR
    rw [addSegment_get _ _ _ _ Person.ConvHot.hsoff, Person.ConvHot.size2]
    unfold fileByte
    simp only [ite_true]
    split
    · rw [Person.ConvHot.get2, Person.ConvHot.get1, Person.ConvHot.getP0, originalByte_eq]
      rfl
    · rfl

private noncomputable def backingByte (candidate : Bool) (a : Word) : Option Byte :=
  let e := elf candidate
  match e.segmentAt a with
  | none => none
  | some seg =>
    let lead := seg.address % e.page.size
    let offset := seg.fileOffset - lead + (a.toNat - seg.pageStart e.page)
    if seg.fileSize != 0 && (seg.fileSize == seg.memorySize || offset < seg.fileOffset + seg.fileSize)
    then some (BitVec.ofNat 8 ((fileByte candidate offset).getD 0).toNat)
    else some 0

private theorem backingByte_eq (candidate : Bool) (a : Word) :
    (elf candidate).byte a = backingByte candidate a := by
  simp only [Elf.byte, backingByte, fileByte_eq]
  rfl

private def stackLayout : Linux.Layout :=
  { Person.Program.Startup.Evidence.highLayout with
    auxiliary := Person.Program.Startup.Evidence.highLayout.auxiliary ++ [(7, 0)] }

noncomputable def startCpu (candidate : Bool) : NoCompiler.ISA.RV64.Mixed.State :=
  { integer := { regs := NoCompiler.ISA.RV64.State.upd (fun _ => 0) Reg.sp 0x7ffffff00000
                 pc := 0x8341c
                 mem := (fun a => (backingByte candidate a).getD
                   (Linux.initialBacking Person.Program.Startup.Evidence.input stackLayout a))
                 trace := [], exit := none }
    fp := fun _ => 0 }

theorem startCpu_eq (candidate : Bool) : startCpu candidate = (initial candidate).cpu := by
  have handoff (a : Word) : (initial candidate).cpu.integer.mem a =
      (backingByte candidate a).getD
        (Linux.initialBacking Person.Program.Startup.Evidence.input stackLayout a) := by
    rw [← backingByte_eq]
    cases candidate <;> rfl
  unfold startCpu
  rw [← funext handoff]
  cases candidate <;> rfl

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
  obtain ⟨r, member, ok⟩ := List.any_eq_true.mp (List.all_eq_true.mp check i (List.mem_range.mpr hi))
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

private def canRun (os : NoCompiler.Deployment.Linux.LPSStartup.OS) (s : NoCompiler.ISA.RV64.Mixed.State) (raw : NoCompiler.ISA.RV64.Mixed.Width × BitVec 32)
    (i : Instr) : Bool :=
  os.vm.execRegions.any (fun r => decide (r.covers s.integer.pc raw.1.bytes.toNat)) &&
  intAccess os.vm.perm s.integer i

/-- Follow each actual ELF decode with the active VM permission checks,
stopping at the requested syscall or FENCE boundary. -/
noncomputable def walk (candidate : Bool) (os : NoCompiler.Deployment.Linux.LPSStartup.OS)
    (stop : NoCompiler.ISA.RV64.Mixed.Width × BitVec 32) : Nat → NoCompiler.ISA.RV64.Mixed.State → Option NoCompiler.ISA.RV64.Mixed.State
  | 0, _ => none
  | n + 1, s =>
    if s.integer.exit != none then none else
      match fetchG (fetchByte candidate) 0x8341c#64 s.integer.pc with
      | none => none
      | some raw =>
        if raw == stop then some s else
          match NoCompiler.ISA.RV64.Mixed.decodeFetched raw with
          | some (.integer i) =>
            if canRun os s raw i then
              match NoCompiler.ISA.RV64.Mixed.exec raw.1 (.integer i) s with
              | some next => walk candidate os stop n next
              | none => none
            else none
          | _ => none

theorem walk_sound {candidate : Bool} {os : NoCompiler.Deployment.Linux.LPSStartup.OS} {choose : Selector NoCompiler.Deployment.Linux.LPSStartup.OS}
    {stop : NoCompiler.ISA.RV64.Mixed.Width × BitVec 32} (n : Nat) {s t : NoCompiler.ISA.RV64.Mixed.State}
    (h : walk candidate os stop n s = some t) :
    Core.Steps (Execution.step (machine startupModel (image candidate) choose))
        Execution.running (.current ⟨s, os⟩) (.current ⟨t, os⟩) ∧
      (image candidate).fetch t.integer.pc = some stop ∧ t.integer.exit = none := by
  induction n generalizing s t with
  | zero => simp [walk] at h
  | succ n ih =>
    simp only [walk] at h
    by_cases live : s.integer.exit = none
    · simp only [live, bne_self_eq_false, Bool.false_eq_true, ite_false] at h
      cases fetched : fetchG (fetchByte candidate) 0x8341c#64 s.integer.pc with
      | none => simp [fetched] at h
      | some raw =>
        have actual : (image candidate).fetch s.integer.pc = some raw :=
          (congrFun (exact_fetch candidate) _).trans fetched
        by_cases stopped : raw = stop
        · simp [fetched, stopped] at h
          subst t
          exact ⟨.refl _, actual.trans (congrArg some stopped), live⟩
        · cases decoded : NoCompiler.ISA.RV64.Mixed.decodeFetched raw with
          | none => simp [fetched, stopped, decoded] at h
          | some op =>
            cases op <;> try simp [fetched, stopped, decoded] at h
            rename_i i
            by_cases run : canRun os s raw i = true
            · cases effect : NoCompiler.ISA.RV64.Mixed.exec raw.1 (.integer i) s with
              | none => simp [run, effect] at h
              | some u =>
                simp [run, effect] at h
                obtain ⟨steps, call, running⟩ := ih h
                obtain ⟨exec, allow⟩ := Bool.and_eq_true_iff.mp run
                obtain ⟨r, member, covers⟩ := List.any_eq_true.mp exec
                have edge : machine startupModel (image candidate) choose ⟨s, os⟩ (.next ⟨u, os⟩) :=
                  .hardware actual ⟨r, member, of_decide_eq_true covers⟩ decoded (by intro _ bad; cases bad)
                    (.exec actual decoded live (intAccess_sound _ _ _ allow) effect)
                exact ⟨.step live (.take live edge) steps, call, running⟩
            · simp [run] at h
    · have exited : (s.integer.exit != none) = true := by
        cases status : s.integer.exit with
        | none => exact (live status).elim
        | some _ => simp
      simp [exited] at h

end Person.Program.Linux.TLSBoot
