import PersonScan.HeadsDataView
import Person.Fast.SetupShape
open NoCompiler.ISA.RV64
open NoCompiler.ISA.RV64.Rel

/-! The typed candidate body call supplies the packing prelude in the
physical Linux process. -/
namespace Person.Program.Linux
open NoCompiler NoCompiler.Rel NoCompiler.Deployment.Linux

private theorem region_within_setup {s : State} {off count : Nat} {x : Word}
    (fits : off + count ≤ 2288)
    (hit : (⟨s.reg 2 - 2288 + BitVec.ofNat 64 off, count⟩ : Region).mem x) :
    (NoCompiler.ISA.RV64.Spec.stackRegion s 2288).mem x := by
  change (x - (s.reg 2 - 2288 + BitVec.ofNat 64 off)).toNat < count at hit
  change (x - (s.reg 2 - 2288)).toNat < 2288
  have sum : x - (s.reg 2 - 2288) =
      (x - (s.reg 2 - 2288 + BitVec.ofNat 64 off)) + BitVec.ofNat 64 off := by
    bv_omega
  rw [sum, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : off < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega)]
  omega

/-- The successful path retains the setup's register frame and the
actual stack words saved before MapSpec executes. -/
def CandidateBodyOrigin (entry v : State) : Prop :=
  (∃ u p t, Person.Conv.FastPath.Prelude.InitialMap.Ready p t ∧ Person.Conv.FastPath.Prelude.InitialMap.RankZero p t v ∧
    u.reg 2 = entry.reg 2 - 2288 ∧ t.reg 2 = u.reg 2 ∧
    (∀ i, i < 7 → Rel.regN u (10 + i) = Rel.regN entry (10 + i)) ∧
    (∀ x, ¬ (NoCompiler.ISA.RV64.Spec.stackRegion entry 2288).mem x → u.mem x = entry.mem x) ∧
    Person.Fast.PackSlots.Values u t) ∨ Person.Conv.FastPath.Prelude.InitialMap.Alternate v

theorem candidate_head_of_typed_body {OS : Type} {model : Model OS} {choose : Selector OS}
    {r : Config OS} {finish : State} {n : Nat} {ι : Typed.Val} {F : Typed.TokFp}
    (T : Typed.TokEnv)
    (entry : Entry Person.Conv.FastPath.CandidateBody.DmB 0x10e2e0 r.cpu.integer)
    (pre : Person.Conv.FastPath.CandidatePre.σB.Pre T ι F r.cpu.integer)
    (stackHi : r.cpu.integer.reg 2 ≤ 0x1000000000000000)
    (run : Core.Run.N (NoCompiler.ISA.RV64.Rel.Replacement.Context.stepOf Person.Conv.FinalImage.cRcF)
      (inDom Person.ConvHot.Drc) n r.cpu.integer finish)
    (vm : ReplayAccess Person.Conv.FinalImage.cRcF Person.ConvHot.Drc model.permissions model.executable r)
    (clear : Person.Fast.FilterClear.FilterClear r.cpu.integer) :
    ∃ v : Config OS, v.cpu.integer.pc = 0x10e4a4 ∧
      CandidateHead v.cpu.integer ∧ CandidateBodyOrigin r.cpu.integer v.cpu.integer ∧
      NoCompiler.Machine.MemoryFrame [NoCompiler.ISA.RV64.Spec.stackRegion r.cpu.integer 2288] r.cpu.integer.mem v.cpu.integer.mem ∧
      Core.Steps (Execution.step (machine model Person.ConvHot.imgR choose))
        Execution.running (.current r) (.current v) ∧
      ∃ m < n, Core.Run.N (NoCompiler.ISA.RV64.Rel.Replacement.Context.stepOf Person.Conv.FinalImage.cRcF)
        (inDom Person.ConvHot.Drc) m v.cpu.integer finish := by
  have lo := pre.2.2.2.2.2
  rw [Person.Conv.FastPath.CandidatePre.stackB] at lo
  have stackLo : (2288 : Word) ≤ r.cpu.integer.reg 2 := BitVec.le_def.mpr lo
  obtain ⟨u, m, ⟨bodyPC, live, link, shape, _, sp, args, frame⟩, setup, tail, shorter⟩ :=
    Person.Fast.SetupShape.setup_input_frame entry.pc entry.live entry.retAligned run
  have bodySP : u.reg 2 < 0x1000000000000000 := by rw [sp]; bv_omega
  have bounds := Person.Fast.SetupShape.pack_bounds_after_setup pre shape sp frame bodySP
    (by exact args 6 (by decide)) clear
  let body := {r with cpu := {r.cpu with integer := u}}
  have access : ReplayAccess Person.Conv.FinalImage.cRcF Person.ConvHot.Drc
      model.permissions model.executable body :=
    fun s t reached inside step => vm s t (setup.trans reached) inside step
  have bodyLink : aligned (u.reg 1) 4 := link.symm ▸ entry.retAligned
  obtain ⟨v, result, bodyPath, k, lt, rest⟩ :=
    candidate_body_on_elf (choose := choose) (r := body) bodyPC live bodyLink bodySP bounds tail access
  have setupPath : Core.Steps (Execution.step (machine model Person.ConvHot.imgR choose))
      Execution.running (.current r) (.current body) :=
    lift_bound_steps Person.Conv.FinalImage.bindR setup vm
  have setupFrame : NoCompiler.Machine.MemoryFrame [NoCompiler.ISA.RV64.Spec.stackRegion r.cpu.integer 2288]
      r.cpu.integer.mem u.mem := by
    intro x out
    exact frame x (fun hx => out ⟨_, List.mem_singleton_self _, hx⟩)
  have selection : Person.Fast.CandidateBodyFrame.BodySelection u :=
    Person.Fast.SetupShape.body_selection_after_setup pre shape (args 5 (by decide)) sp frame bodySP
  rcases result with ⟨ρ, t, ready, zero, packSP, values, writes⟩ | ⟨_, excluded, _⟩
  · refine ⟨v, zero.pc, .inl ⟨ρ, t, ready, zero⟩,
      .inl ⟨u, ρ, t, ready, zero, sp, packSP, args, frame, values⟩,
      ?_, setupPath.trans bodyPath, k, Nat.lt_trans lt shorter, rest⟩
    intro x outside
    have noStack (hit : (NoCompiler.ISA.RV64.Spec.stackRegion r.cpu.integer 2288).mem x) : False :=
      outside ⟨_, List.mem_singleton_self _, hit⟩
    have noPrefix (hit : (⟨u.reg 2, 136⟩ : Region).mem x) : False := by
      rw [sp] at hit
      exact noStack (region_within_setup (off := 0) (count := 136) (by decide) (by simpa using hit))
    apply Eq.trans _ (setupFrame x outside)
    apply writes
    rintro ⟨region, member, hit⟩
    change region ∈ (⟨u.reg 2, 136⟩ :: Person.Conv.FastPath.Prelude.InitialMap.scratch (t.reg 2) ++
      Person.Conv.FastPath.Prelude.InitialMap.packRegion ρ) at member
    simp only [List.mem_cons, List.mem_append] at member
    rcases member with (rfl | scratch) | packed
    · exact noPrefix hit
    · cases List.mem_singleton.mp scratch
      rw [packSP, sp] at hit
      exact noStack (region_within_setup (off := 72) (count := 56) (by decide) hit)
    · cases List.mem_singleton.mp packed
      rw [zero.baseEq, packSP, sp] at hit
      exact noStack (region_within_setup (off := 136) (count := 8 * (Person.Conv.FastPath.Prelude.InitialMap.J.NN ρ).toNat)
        (by have := zero.bound; omega) hit)
  · exact (excluded selection).elim

/-- The patch and checked body write only within their combined allocation. -/
theorem candidate_frame_from_patch {s u v : State}
    (patch : Person.ConvGuard.EndFacts s u)
    (body : NoCompiler.Machine.MemoryFrame [NoCompiler.ISA.RV64.Spec.stackRegion u 2288] u.mem v.mem) :
    ∀ x, ¬ (NoCompiler.ISA.RV64.Spec.stackRegion s 2384).mem x → v.mem x = s.mem x := by
  intro x outside
  have sp : u.reg 2 - 2288 = s.reg 2 - 2384 := by
    have h := patch.sp
    change u.reg 2 = s.reg 2 + (0#64 - 96#64) at h
    rw [h]
    bv_omega
  have outsideBody : ¬ NoCompiler.Machine.Footprint.mem [NoCompiler.ISA.RV64.Spec.stackRegion u 2288] x := by
    rintro ⟨region, member, hit⟩
    cases List.mem_singleton.mp member
    apply outside
    change (x - (u.reg 2 - 2288)).toNat < 2288 at hit
    change (x - (s.reg 2 - 2384)).toNat < 2384
    rw [sp] at hit
    omega
  have outsidePatch : ¬ (zoneRegion (regN s 2) 112).mem x := by
    intro hit
    apply outside
    change (x - (s.reg 2 - 112)).toNat < 112 at hit
    change (x - (s.reg 2 - 2384)).toNat < 2384
    have add : x - (s.reg 2 - 2384) = x - (s.reg 2 - 112) + 2272 := by bv_omega
    rw [add, BitVec.toNat_add]
    change ((x - (s.reg 2 - 112)).toNat + 2272) % 2 ^ 64 < 2384
    omega
  exact (body x outsideBody).trans (patch.frame x outsidePatch)

/-- The combined concrete frame discharges the frame argument of the existing
shift-array transport at the candidate loop head. -/
theorem candidate_shifts_after_patch (T : Typed.TokEnv)
    {l r body head : State} {Z : Word → Prop} {ι : Typed.Val} {F : Typed.TokFp}
    (pre : Person.Conv.FastPath.CandidatePre.σL.Pre T ι F l)
    (guard : Person.ConvGuard.Guard l)
    (shiftData : Person.ConvGuard.ShiftData l.mem (regN l 12) (Person.ConvGuard.OD l))
    (readable : ∀ x, ((Person.Conv.FastPath.CandidatePre.σL.spec T).perm (ι, F) l).readable x → ¬ Z x)
    (layout : ∀ c ∈ Person.Conv.FastPath.CandidatePre.σL.entryCaps, ∀ x, c.fp ι F x →
      ¬ (NoCompiler.ISA.RV64.Spec.stackRegion l 2384).mem x)
    (entryAgree : ∀ x, ¬ Z x → r.mem x = l.mem x)
    (entrySP : r.reg 2 = l.reg 2)
    (patch : Person.ConvGuard.EndFacts r body)
    (frame : NoCompiler.Machine.MemoryFrame [NoCompiler.ISA.RV64.Spec.stackRegion body 2288] body.mem head.mem) :
    ∀ i, i < Person.ConvGuard.OD l →
      let shift := loadVal .lw head.mem (regN l 12 + BitVec.ofNat 64 (4 * i))
      (-31 : Int) ≤ shift.toInt ∧ shift.toInt ≤ 31 := by
  apply Person.Conv.FastPath.Prelude.Frame.shifts_at_head T pre guard shiftData readable layout entryAgree
  intro x outside
  apply candidate_frame_from_patch patch frame x
  change ¬ (⟨r.reg 2 - 2384, 2384⟩ : Region).mem x
  rw [entrySP]
  exact outside

#print axioms candidate_shifts_after_patch
#print axioms candidate_frame_from_patch
#print axioms candidate_head_of_typed_body
end Person.Program.Linux
