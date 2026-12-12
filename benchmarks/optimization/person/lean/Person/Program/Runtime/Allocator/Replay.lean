import Person.Program.Linux.RandomProcess

namespace Person.Program.Linux.TLSBoot
open NoCompiler NoCompiler.Rel NoCompiler.Deployment.Linux NoCompiler.Deployment.RV64.Elf

private def covers (regions : List Region) (a : Word) (size : Nat) : Bool :=
  regions.any fun r => decide ((a - r.base).toNat + size ≤ r.size)

private theorem covers_sound {regions : List Region} {a : Word} {size : Nat}
    (yes : covers regions a size = true) : ∃ r ∈ regions, r.covers a size := by
  obtain ⟨r, member, ok⟩ := List.any_eq_true.mp yes
  exact ⟨r, member, of_decide_eq_true ok⟩

private def intOK (p : Perm) (s : State) : Instr → Bool
  | .load op _ rs off => covers (p.rd ++ p.wr) (ea s rs off) op.width
  | .store op rs _ off => covers p.wr (ea s rs off) op.width
  | .ecall => false
  | _ => true

private theorem int_sound {p : Perm} {s : State} {i : Instr} (ok : intOK p s i = true) :
    InstrOk p i s := by
  cases i <;> simp only [intOK, InstrOk] at ok ⊢
  · obtain ⟨_, member, spans⟩ := covers_sound ok
    exact Machine.Perm.canRead_of_covers member spans
  · obtain ⟨_, member, spans⟩ := covers_sound ok
    exact Machine.Perm.canWrite_of_covers member spans
  · contradiction
  all_goals trivial

private def opOK (p : Perm) (s : NoCompiler.ISA.RV64.Mixed.State) : NoCompiler.ISA.RV64.Mixed.Operation → Bool
  | .integer i => intOK p s.integer i
  | .lr double _ rs => covers (p.rd ++ p.wr) (s.integer.reg rs) (NoCompiler.ISA.RV64.Mixed.amoBytes double)
  | .sc double _ rs _ => covers p.wr (s.integer.reg rs) (NoCompiler.ISA.RV64.Mixed.amoBytes double)
  | .amo _ double _ rs _ => covers p.wr (s.integer.reg rs) (NoCompiler.ISA.RV64.Mixed.amoBytes double)
  | _ => false

private theorem op_sound {p : Perm} {s : NoCompiler.ISA.RV64.Mixed.State} {op : NoCompiler.ISA.RV64.Mixed.Operation}
    (ok : opOK p s op = true) : NoCompiler.ISA.RV64.Mixed.Allowed p op s := by
  cases op <;> simp only [opOK, NoCompiler.ISA.RV64.Mixed.Allowed] at ok ⊢
  · exact int_sound ok
  all_goals try contradiction
  · obtain ⟨_, member, spans⟩ := covers_sound ok
    exact Machine.Perm.canRead_of_covers member spans
  · obtain ⟨_, member, spans⟩ := covers_sound ok
    exact fun _ _ => Machine.Perm.canWrite_of_covers member spans
  · obtain ⟨_, member, spans⟩ := covers_sound ok
    exact ⟨Machine.Perm.canRead_of_covers (List.mem_append_right _ member) spans,
      fun _ => Machine.Perm.canWrite_of_covers member spans⟩

/-- Replay a VM-checked allocator interval, including RISC-V AMO and
LR/SC instructions and the reservation maintained by the machine state. -/
noncomputable def allocatorWalkUntil (candidate : Bool) (os : NoCompiler.Deployment.Linux.LPSStartup.OS)
    (stopAt : Word → NoCompiler.ISA.RV64.Mixed.Width × BitVec 32 → Bool) :
    Nat → NoCompiler.ISA.RV64.Mixed.State → Option NoCompiler.ISA.RV64.Mixed.State
  | 0, _ => none
  | n + 1, s =>
    if s.integer.exit != none then none else
      match fetchG (fetchByte candidate) 0x8341c#64 s.integer.pc with
      | none => none
      | some raw =>
        if stopAt s.integer.pc raw then some s
        else
          match NoCompiler.ISA.RV64.Mixed.decodeFetched raw with
          | none => none
          | some op =>
            if covers os.vm.execRegions s.integer.pc raw.1.bytes.toNat && opOK os.vm.perm s op then
              match NoCompiler.ISA.RV64.Mixed.exec raw.1 op s with
              | none => none
              | some u => allocatorWalkUntil candidate os stopAt n u
            else none

theorem allocator_walk_until_sound {candidate : Bool} {os : NoCompiler.Deployment.Linux.LPSStartup.OS}
    {stopAt : Word → NoCompiler.ISA.RV64.Mixed.Width × BitVec 32 → Bool}
    {pick : Selector NoCompiler.Deployment.Linux.LPSStartup.OS} {s t : NoCompiler.ISA.RV64.Mixed.State} (fuel : Nat)
    (checked : allocatorWalkUntil candidate os stopAt fuel s = some t) :
    Core.Steps (Execution.step (machine startupModel (image candidate) pick)) Execution.running
      (.current ⟨s, os⟩) (.current ⟨t, os⟩) ∧
    (∃ raw, (image candidate).fetch t.integer.pc = some raw ∧ stopAt t.integer.pc raw = true) ∧
    t.integer.exit = none := by
  induction fuel generalizing s t with
  | zero => simp [allocatorWalkUntil] at checked
  | succ n ih =>
    simp only [allocatorWalkUntil] at checked
    by_cases live : s.integer.exit = none
    · simp only [live, bne_self_eq_false, Bool.false_eq_true, ite_false] at checked
      cases fetched : fetchG (fetchByte candidate) 0x8341c#64 s.integer.pc with
      | none => simp [fetched] at checked
      | some raw =>
        have actual := (congrFun (exact_fetch candidate) s.integer.pc).trans fetched
        by_cases stop : stopAt s.integer.pc raw = true
        · simp [fetched, stop] at checked
          subst t
          exact ⟨.refl _, ⟨raw, actual, stop⟩, live⟩
        · cases decoded : NoCompiler.ISA.RV64.Mixed.decodeFetched raw with
          | none => simp only [fetched, ite_eq_right stop, decoded, reduceCtorEq] at checked
          | some op =>
            by_cases allowed : (covers os.vm.execRegions s.integer.pc raw.1.bytes.toNat &&
                opOK os.vm.perm s op) = true
            · cases effect : NoCompiler.ISA.RV64.Mixed.exec raw.1 op s with
              | none => simp only [fetched, ite_eq_right stop, decoded, ite_eq_left allowed, effect, reduceCtorEq] at checked
              | some u =>
                simp only [fetched, ite_eq_right stop, decoded, ite_eq_left allowed, effect, reduceCtorEq] at checked
                obtain ⟨rest, word, active⟩ := ih checked
                obtain ⟨exec, ok⟩ := Bool.and_eq_true_iff.mp allowed
                have supported : ∀ word, op ≠ .unmodeled word := by
                  intro word same
                  subst op
                  contradiction
                exact ⟨.step live (.take live (.hardware actual (covers_sound exec) decoded supported
                  (.exec actual decoded live (op_sound ok) effect))) rest, word, active⟩
            · simp only [fetched, ite_eq_right stop, decoded, ite_eq_right allowed, reduceCtorEq] at checked
    · have exited : (s.integer.exit != none) = true := by
        cases h : s.integer.exit with
        | none => exact (live h).elim
        | some _ => rfl
      simp [exited] at checked

noncomputable def allocatorWalk (candidate : Bool) (os : NoCompiler.Deployment.Linux.LPSStartup.OS) :=
  allocatorWalkUntil candidate os (fun _ raw => raw == (.ordinary, 0x73#32))

theorem allocator_walk_sound {candidate : Bool} {os : NoCompiler.Deployment.Linux.LPSStartup.OS}
    {pick : Selector NoCompiler.Deployment.Linux.LPSStartup.OS} {s t : NoCompiler.ISA.RV64.Mixed.State} (fuel : Nat)
    (checked : allocatorWalk candidate os fuel s = some t) :
    Core.Steps (Execution.step (machine startupModel (image candidate) pick)) Execution.running
      (.current ⟨s, os⟩) (.current ⟨t, os⟩) ∧
    (image candidate).fetch t.integer.pc = some (.ordinary, 0x73#32) ∧ t.integer.exit = none := by
  obtain ⟨path, ⟨raw, fetched, stop⟩, live⟩ := allocator_walk_until_sound fuel checked
  exact ⟨path, fetched.trans (congrArg some (beq_iff_eq.mp stop)), live⟩

#print axioms allocator_walk_until_sound
#print axioms allocator_walk_sound

end Person.Program.Linux.TLSBoot
