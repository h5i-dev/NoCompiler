import Person.Program.Startup.TLSBoot.OriginalTermination
import Person.Program.Startup.TLSBoot.CandidateTermination
import Person.Program.Linux.LoadedGrowth
import NoCompiler.Deployment.Linux.AnonymousMmap
import NoCompiler.Rel.Replacement.Composition.OffsetMemory
open NoCompiler.ISA.RV64.Rel

namespace Person.Program.Linux.TLSBoot
open NoCompiler NoCompiler.Rel NoCompiler.Deployment.Linux
set_option maxRecDepth 100000
set_option Elab.async false

/-- Both ELF images can make the same allocation decision at their second
brk, using their own link-time addresses for the request and result. -/
noncomputable def secondResponse (candidate grow : Bool) : Outcome NoCompiler.Deployment.Linux.LPSStartup.OS :=
  if grow then grantReply (initial candidate).os (requestAddress candidate)
  else queryReply (initial candidate).os

theorem firstChecked (candidate : Bool) :
    (firstRequest candidate).map firstRegisters = some firstValues := by
  cases candidate
  · exact originalFirst
  · exact candidateFirst

theorem secondResponse_admitted (candidate grow : Bool) :
    startupModel.admissible (initial candidate).os (secondCpu candidate).integer
      (secondResponse candidate grow) := by
  cases grow
  · obtain ⟨number, arg⟩ := second_shape (firstChecked candidate)
    apply NoCompiler.Deployment.Linux.LPSStartup.Request.brk
    refine NoCompiler.Deployment.Linux.Brk.Call.unchanged number ?_ ?_ ?_ ?_
    all_goals simp only [arg, (initialBreak candidate).1, (initialBreak candidate).2]
    all_goals cases candidate <;> decide
  · apply secondAllowed (firstChecked candidate)
    cases candidate
    · exact loaded_growth_left
    · exact loaded_growth_right

private abbrev IOReply :=
  withWrite (fun os : NoCompiler.Deployment.Linux.LPSStartup.OS => os.vm.perm)
    (NoCompiler.Deployment.Linux.AnonymousMmap.extend NoCompiler.Deployment.Linux.LPSStartup.Request)

private theorem brk_io_iff {os : NoCompiler.Deployment.Linux.LPSStartup.OS} {s : State}
    (number : s.reg Reg.a7 = 214) (out : Outcome NoCompiler.Deployment.Linux.LPSStartup.OS) :
    IOReply os s out ↔ startupModel.admissible os s out := by
  have noWrite : s.reg Reg.a7 ≠ sysWrite := by rw [number]; decide
  have noMmap : ¬ NoCompiler.Deployment.Linux.AnonymousMmap.Request s := by
    intro mmap
    exact (by decide : (214 : Word) ≠ 222) (number.symm.trans mmap.1)
  constructor
  · rintro (write | ⟨_, map | ⟨_, base⟩⟩)
    · cases write <;> exact (noWrite ‹_›).elim
    · cases map <;> exact (noMmap ‹_›).elim
    · exact base
  · intro base
    exact .inr ⟨noWrite, .inr ⟨noMmap, base⟩⟩

private theorem second_io_iff (candidate : Bool) (out : Outcome NoCompiler.Deployment.Linux.LPSStartup.OS) :
    IOReply (initial candidate).os (secondCpu candidate).integer out ↔
    startupModel.admissible (initial candidate).os (secondCpu candidate).integer out :=
  brk_io_iff (second_shape (firstChecked candidate)).1 out

/-- The first brk query has a unique reply on each image, even with the
extended mmap and write cases enabled. -/
theorem first_response_coupling (candidate : Bool) {out : Outcome NoCompiler.Deployment.Linux.LPSStartup.OS}
    (admitted : IOReply (initial candidate).os (firstCpu candidate).integer out) :
    out = queryReply (initial candidate).os ∧
      IOReply (initial (!candidate)).os (firstCpu (!candidate)).integer
        (queryReply (initial (!candidate)).os) := by
  have number (side : Bool) : (firstCpu side).integer.reg Reg.a7 = 214 :=
    congrArg (fun x => x.2.1) (firstPrefix (choose := fun _ _ => .fault) (firstChecked side)).2.2.2
  exact ⟨queryForces (firstChecked candidate) ((brk_io_iff (number candidate) _).mp admitted),
    (brk_io_iff (number (!candidate)) _).mpr (queryAdmitted (firstChecked (!candidate)))⟩

/-- The two-way response check holds for every admitted reply at this
boundary, including the refusal that sends the process to mmap. -/
theorem second_response_coupling (candidate : Bool) {out : Outcome NoCompiler.Deployment.Linux.LPSStartup.OS}
    (admitted : IOReply (initial candidate).os (secondCpu candidate).integer out) :
    ∃ grow, out = secondResponse candidate grow ∧
      IOReply (initial (!candidate)).os (secondCpu (!candidate)).integer
        (secondResponse (!candidate) grow) := by
  rcases classifySecond (firstChecked candidate) ((second_io_iff candidate out).mp admitted) with
    grow | refuse
  · exact ⟨true, grow, (second_io_iff _ _).mpr (secondResponse_admitted _ true)⟩
  · exact ⟨false, refuse, (second_io_iff _ _).mpr (secondResponse_admitted _ false)⟩

def IOAdmitted (choose : Selector NoCompiler.Deployment.Linux.LPSStartup.OS) : Prop :=
  ∀ os s, IOReply os s (choose os s)

private theorem io_reply_exists (os : NoCompiler.Deployment.Linux.LPSStartup.OS) (s : State) :
    ∃ out, IOReply os s out := by
  by_cases write : s.reg Reg.a7 = sysWrite
  · exact (withWrite_covered
      (permissions := fun os : NoCompiler.Deployment.Linux.LPSStartup.OS => os.vm.perm)
      (base := NoCompiler.Deployment.Linux.AnonymousMmap.extend NoCompiler.Deployment.Linux.LPSStartup.Request) (os := os) write).1
  · by_cases map : NoCompiler.Deployment.Linux.AnonymousMmap.Request s
    · exact ⟨_, .inr ⟨write, .inl (.failure map)⟩⟩
    · obtain ⟨out, reply⟩ := startup_response_exists os s
      exact ⟨out, .inr ⟨write, .inr ⟨map, reply⟩⟩⟩

private noncomputable def selectSecond (candidate grow : Bool) : Selector NoCompiler.Deployment.Linux.LPSStartup.OS :=
  fun os s => by
    classical
    exact if os = (initial candidate).os ∧ s = (secondCpu candidate).integer
      then secondResponse candidate grow else Classical.choose (io_reply_exists os s)

private theorem selectSecond_admitted (candidate grow : Bool) :
    IOAdmitted (selectSecond candidate grow) := by
  intro os s
  unfold selectSecond
  split
  · rename_i h
    rw [h.1, h.2]
    exact (second_io_iff _ _).mpr (secondResponse_admitted candidate grow)
  · exact Classical.choose_spec (io_reply_exists os s)

/-- Total selector coupling for the second brk decision. This relation
synchronizes only that boundary and can be strengthened at later calls. -/
def SameSecond (l r : Selector NoCompiler.Deployment.Linux.LPSStartup.OS) : Prop :=
  ∃ grow, l (initial false).os (secondCpu false).integer = secondResponse false grow ∧
    r (initial true).os (secondCpu true).integer = secondResponse true grow

theorem second_selector_complete : PairComplete IOAdmitted IOAdmitted SameSecond := by
  have selected (candidate grow : Bool) :
      selectSecond candidate grow (initial candidate).os (secondCpu candidate).integer =
        secondResponse candidate grow := by
    simp [selectSecond]
  refine ⟨⟨selectSecond false false, selectSecond_admitted false false⟩, ?_, ?_⟩
  · intro l valid
    obtain ⟨grow, matched, _⟩ := second_response_coupling false (valid _ _)
    exact ⟨selectSecond true grow, selectSecond_admitted true grow, grow, matched, selected true grow⟩
  · intro r valid
    obtain ⟨grow, matched, _⟩ := second_response_coupling true (valid _ _)
    exact ⟨selectSecond false grow, selectSecond_admitted false grow, grow, selected false grow, matched⟩

private theorem growth_page (candidate : Bool) :
    NoCompiler.Deployment.Linux.Brk.growPages (initial candidate).os.vm.currentBrk (requestAddress candidate) =
      [⟨breakBase candidate, 4096⟩] := by
  rw [(initialBreak candidate).1]
  cases candidate <;> rfl

private theorem growth_byte (candidate : Bool) {i : Nat} (inside : i < 4096) :
    (afterGrowth candidate).cpu.integer.mem (breakBase candidate + BitVec.ofNat 64 i) = 0 := by
  dsimp only [afterGrowth]
  rw [growth_page]
  simp only [returnState, Effects.apply, List.nil_append, List.foldl_cons, List.foldl_nil]
  change (if (breakBase candidate).toNat ≤ (breakBase candidate + BitVec.ofNat 64 i).toNat ∧
      (breakBase candidate + BitVec.ofNat 64 i).toNat < (breakBase candidate).toNat + 4096
    then 0 else (secondCpu candidate).integer.mem (breakBase candidate + BitVec.ofNat 64 i)) = 0
  have addr : (breakBase candidate + BitVec.ofNat 64 i).toNat =
      (breakBase candidate).toNat + i := by
    apply NoCompiler.Machine.toNat_add_ofNat
    cases candidate <;> simp [breakBase] <;> omega
  rw [addr, ite_eq_left (by omega)]

/-- The newly mapped pages agree bytewise at corresponding offsets. -/
theorem growth_pages_related :
    OffsetAgreement (breakBase false) (breakBase true) 4096
      (afterGrowth false).cpu.integer.mem (afterGrowth true).cpu.integer.mem := by
  intro i inside
  rw [growth_byte false inside, growth_byte true inside]

/-- The same TLS field stores a pointer at offset 0xc0 into each heap.
The heap bases come from the two independently checked ELF layouts. -/
theorem tls_link_at_fence (candidate : Bool) :
    ∃ s, growthWalk candidate = some s ∧ s.integer.pc = 0xcffdc ∧
      read64 s.integer.mem 0x10c650 = breakBase candidate + 0xc0 := by
  have check : (growthWalk candidate).map fenceWords =
      some (0xcffdc, breakBase candidate + 0xc0) := by
    cases candidate
    · exact originalGrowth
    · exact candidateGrowth
  obtain ⟨s, found, facts⟩ := Option.map_eq_some_iff.mp check
  exact ⟨s, found, congrArg Prod.fst facts, congrArg Prod.snd facts⟩

/-- Both growth traces reach a permitted FENCE in the extended model.
The instruction preserves the relocated link while advancing to the
same next PC on the two images. -/
theorem relocated_fence_step (candidate : Bool) (pick : Selector NoCompiler.Deployment.Linux.LPSStartup.OS) :
    ∃ s, growthWalk candidate = some s ∧
      let c : Config NoCompiler.Deployment.Linux.LPSStartup.OS := ⟨s, (afterGrowth candidate).os⟩
      let t := fenceSuccessor c
      Next (NoCompiler.Deployment.Linux.AnonymousMmap.ioMachine (image candidate) pick) c t ∧
      t.cpu.integer.pc = 0xcffe0 ∧
      read64 t.cpu.integer.mem 0x10c650 = breakBase candidate + 0xc0 := by
  obtain ⟨s, found, pc, tls⟩ := tls_link_at_fence candidate
  obtain ⟨_, fetch, live⟩ := walk_sound (choose := pick) 120 found
  refine ⟨s, found, ?_, ?_, tls⟩
  · apply SequentialFence.fence ⟨_, fetch, rfl⟩ _ live
    change (initial candidate).os.vm.canFetch s.integer.pc .ordinary
    apply executable
    rw [pc]
    decide
  · change s.integer.pc + 4 = _
    rw [pc]
    rfl

set_option maxHeartbeats 4000000 in
/-- If brk growth is refused, both images reach a request supported by
the anonymous mmap fragment. The proof checks the size is nonzero and
the protection, sharing and offset arguments on the exact replay. -/
theorem refusal_mmap_profile (candidate : Bool) :
    ∃ s, refusalWalk candidate = some s ∧ NoCompiler.Deployment.Linux.AnonymousMmap.Request s.integer ∧
      NoCompiler.Deployment.Linux.AnonymousMmap.mappingSize s.integer = 4096 := by
  have check : (refusalWalk candidate).map (fun s =>
      (s.integer.reg 17, s.integer.reg 11 != 0, s.integer.reg 12, s.integer.reg 13,
        s.integer.reg 15, NoCompiler.Deployment.Linux.AnonymousMmap.mappingSize s.integer)) =
      some (222, true, 3, 0x22, 0, 4096) := by
    cases candidate <;> decide +kernel
  obtain ⟨s, reached, values⟩ := Option.map_eq_some_iff.mp check
  refine ⟨s, reached, ⟨congrArg Prod.fst values,
    bne_iff_ne.mp (congrArg (fun p => p.2.1) values),
    congrArg (fun p => p.2.2.1) values,
    congrArg (fun p => p.2.2.2.1) values,
    congrArg (fun p => p.2.2.2.2.1) values⟩,
    congrArg (fun p => p.2.2.2.2.2) values⟩

private theorem refusal_has_space (candidate : Bool) {s : State}
    (size : NoCompiler.Deployment.Linux.AnonymousMmap.mappingSize s = 4096) :
    NoCompiler.Deployment.Linux.AnonymousMmap.CanMap (afterRefusal candidate).os.vm s 0x200000 := by
  unfold NoCompiler.Deployment.Linux.AnonymousMmap.CanMap
  dsimp only
  rw [size]
  cases candidate <;> refine ⟨by decide, by decide, by decide +kernel, by decide +kernel, ?_⟩
  all_goals
    refine fun r hr => of_decide_eq_true ((List.all_eq_true (p := fun x =>
      decide (¬ ((0x200000 : Nat) < x.base.toNat + x.size ∧ x.base.toNat < 0x201000)))).mp ?_ r hr)
    decide +kernel

/-- Refusal on either ELF reaches mmap. Match every admitted mmap reply
at that boundary with an allocation or error of the same class on the
other ELF, allowing the allocated pages to have different bases. -/
theorem refusal_mmap_coupling (candidate : Bool) {s : NoCompiler.ISA.RV64.Mixed.State}
    {out : Outcome NoCompiler.Deployment.Linux.LPSStartup.OS} (reached : refusalWalk candidate = some s)
    (reply : IOReply (afterRefusal candidate).os s.integer out) :
    ∃ t out', refusalWalk (!candidate) = some t ∧
      IOReply (afterRefusal (!candidate)).os t.integer out' ∧
      NoCompiler.Deployment.Linux.AnonymousMmap.MatchingMap 4096 out out' := by
  obtain ⟨u, found, request, size⟩ := refusal_mmap_profile candidate
  have same : s = u := Option.some.inj (reached.symm.trans found)
  subst u
  obtain ⟨t, found', request', size'⟩ := refusal_mmap_profile (!candidate)
  have number : s.integer.reg 17 = 222 := request.1
  have call : NoCompiler.Deployment.Linux.AnonymousMmap.Call (afterRefusal candidate).os s.integer out := by
    rcases reply with write | ⟨_, call | ⟨other, _⟩⟩
    · cases write <;> simp_all [sysWrite]
    · exact call
    · exact (other request).elim
  obtain ⟨out', call', paired⟩ := NoCompiler.Deployment.Linux.AnonymousMmap.match_call call request'
    (size.trans size'.symm) ⟨_, refusal_has_space _ size'⟩
  have noWrite : t.integer.reg Reg.a7 ≠ sysWrite := by
    rw [show t.integer.reg Reg.a7 = 222 from request'.1]
    decide
  exact ⟨t, out', found', .inr ⟨noWrite, .inl call'⟩, size ▸ paired⟩

#print axioms first_response_coupling
#print axioms second_response_coupling
#print axioms second_selector_complete
#print axioms growth_pages_related
#print axioms tls_link_at_fence
#print axioms relocated_fence_step
#print axioms refusal_mmap_profile
#print axioms refusal_mmap_coupling

end Person.Program.Linux.TLSBoot
