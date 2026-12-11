import PersonScan.ShapeModel

namespace PersonScan.ConvEvalPrefix

open NoCompiler NoCompiler.Rel NoCompiler.Rel.ReplaceMixed
open PersonScan.CallerProvenance PersonScan.CallerPlans PersonScan.ConvEvalFrame
open PersonScan.MemcpyWordcopy PersonScan.ShapeModel

set_option maxRecDepth 12000
set_option maxHeartbeats 800000

def localPc (s : State) : Prop := PrefixPC s.pc ∨ HelperPC s.pc

def boundary (s : State) : Prop := localPc s ∨ s.pc = 0x909c8 ∨ s.pc = 0x8dd8c

def domain (s : RV64Mixed.State) : Prop := localPc s.integer ∨ ShapeCallPC s ∨ QuantizedPC s.integer

/-- Concrete runtime facts feeding the checked GetTensorShape summary. The
call-site pins come from the actual ConvEval argument setup. The heap and
readonly mapping facts come from the interpreter's lifecycle invariant. -/
structure ShapeEvidence (s : State) where
  call : HelperCall
  site : call ∈ helperCalls
  target : call.target = 0x909c8
  args : HelperEntry call s s
  offset : call.outputOffset ≤ 192
  rank : EvalTensorRank s.mem (s.reg 11)
  pointerSep : ∀ i < 8, 8 ≤ (s.reg 11 + 8 + BitVec.ofNat 64 i - (s.reg 2 - 8)).toNat
  rankSep : ∀ i < 4, let dims := loadVal .ld s.mem (s.reg 11 + 8)
    8 ≤ (dims + BitVec.ofNat 64 i - (s.reg 2 - 8)).toNat
  table : ∀ u, ShapeMemcpyEntry s u →
    ∀ j < 32, let x := (0x7d460 : Word) + BitVec.ofNat 64 j
    u.mem x = (Person.Orig.elfL.byte x).getD 0 ∧
    48 ≤ (x - (u.reg 2 - 48)).toNat ∧ (u.reg 12).toNat ≤ (x - u.reg 10).toNat

private def continuation (c : HelperCall) := c.code.base + BitVec.ofNat 64 (4 * c.code.words.size)

private def continuationCheck (c : HelperCall) : Bool :=
  let k := (continuation c - 0x8b900).toNat / 4
  decide ((k < 312 ∧ continuation c = 0x8b900 + BitVec.ofNat 64 (4*k)) ∨ continuation c = 0x8bde0)

private theorem continuation_prefix {c : HelperCall} (site : c ∈ helperCalls) :
    PrefixPC (continuation c) ∨ continuation c = 0x8bde0 := by
  have checked : helperCalls.all continuationCheck = true := by decide +kernel
  have bounds := of_decide_eq_true (List.all_eq_true.mp checked _ site)
  exact bounds.imp (fun good => ⟨_, good.1, good.2⟩) id

private theorem finished_at_conv_setup {s : RV64Mixed.State} (pc : s.integer.pc = 0x8bde0) :
    ¬ domain s := by
  intro active
  rcases active with (regular | helper) | shape | params
  · obtain ⟨k, hi, same⟩ := regular
    rw [pc] at same
    have n : (BitVec.ofNat 64 (4*k)).toNat = 4*k := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    bv_omega
  · obtain ⟨r, inside, k, hk, atPc⟩ := helper
    rw [pc] at atPc
    simp only [helperSlices, List.mem_cons, List.not_mem_nil, or_false] at inside
    rcases inside with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      dsimp at hk atPc <;>
      have n : (BitVec.ofNat 64 (4*k)).toNat = 4*k := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    all_goals bv_omega
  · rcases shape with h | h | h | h | h | h | h
    · exact (by decide : ¬ ShapeEnter.domain.mem 0x8bde0) (pc ▸ h.1)
    · exact (by decide : (0x8bde0 : Word) ≠ 0x909f4) (pc.symm.trans h)
    · have m : isMemcpyPC s.integer.pc = true := List.contains_iff_mem.mpr h.1
      rw [pc] at m
      exact (by decide : isMemcpyPC 0x8bde0 ≠ true) m
    · exact (by decide : (0x8bde0 : Word) ≠ 0xc9ab0) (pc.symm.trans h)
    · unfold ShapeResumePC at h
      rw [pc] at h
      exact (by decide : ¬ (0x8bde0 : Word) ∈ _) h
    · exact (by decide : (0x8bde0 : Word) ≠ 0x90a00) (pc.symm.trans h)
    · exact (by decide : (0x8bde0 : Word) ≠ 0x90a10) (pc.symm.trans h)
  · rcases params with h | h | h | h | h
    · exact (by decide : ¬ QuantizedSetup.domain.mem 0x8bde0) (pc ▸ h.1)
    · exact (by decide : (0x8bde0 : Word) ≠ 0x8dde8) (pc.symm.trans h)
    · exact (by decide : ¬ RuntimePadding.domain.mem 0x8bde0) (pc ▸ h.1)
    · exact (by decide : (0x8bde0 : Word) ≠ 0x90a2c) (pc.symm.trans h)
    · exact (by decide : ¬ QuantizedRestore.domain.mem 0x8bde0) (pc ▸ h.1)

private theorem local_boundary_step {OS : Type} {img : RV64Mixed.Image}
    {perm : OS → Perm} {exec : OS → Word → RV64Mixed.Width → Prop}
    {syscall : OS → State → LinuxProcess.Outcome OS → Prop} {u v : LinuxProcess.Config OS}
    (image : img = Person.Orig.imgL ∨ img = Person.ConvHot.imgR)
    (pc : localPc u.cpu.integer)
    (step : LinuxProcess.Next (LinuxProcess.Step img perm exec syscall) u v) :
    KeepsWindow u.cpu.integer v.cpu.integer :=
  process_prefix_frame image (.step pc step (.refl _))

private theorem prefix_steps {σ : Type} {step : σ → σ → Prop} {P Q : σ → Prop} {s t : σ}
    (run : Core.Run step P s t) (sub : ∀ c, P c → Q c) : Core.Steps step Q s t := by
  induction run with
  | done => exact .refl _
  | step active one _ ih => exact .step (sub _ active) one ih

private theorem quantized_exit_local {s : State} (pc : s.pc = 0x8de44) : localPc s := by
  exact Or.inr ⟨(0x8de44, 1), by decide, 0, by decide, pc⟩

/-- Consume a real ConvEval prefix which enters the linked helpers, rather
than verifying a hypothetical schedule of their executions. The proof
splits the actual process run at each helper boundary and transports the
two saved caller words through the checked helper frames. -/
theorem preserves_saved_caller {OS : Type} {img : RV64Mixed.Image}
    {perm : OS → Perm} {exec : OS → Word → RV64Mixed.Width → Prop}
    {syscall : OS → State → LinuxProcess.Outcome OS → Prop} {s t : LinuxProcess.Config OS}
    (image : img = Person.Orig.imgL ∨ img = Person.ConvHot.imgR)
    (entry : s.cpu.integer.pc = 0x8b900)
    (run : Core.Run (LinuxProcess.Next (LinuxProcess.Step img perm exec syscall))
      (fun c => domain c.cpu) s t)
    (ordinaryTargets : ∀ {u v}, Core.Steps (LinuxProcess.Next (LinuxProcess.Step img perm exec syscall))
        (fun c => domain c.cpu) s u →
      localPc u.cpu.integer → LinuxProcess.Next (LinuxProcess.Step img perm exec syscall) u v →
      domain v.cpu → boundary v.cpu.integer)
    (tensor : ∀ {u}, Core.Steps (LinuxProcess.Next (LinuxProcess.Step img perm exec syscall))
        (fun c => domain c.cpu) s u →
      u.cpu.integer.pc = 0x909c8 → Nonempty (ShapeEvidence u.cpu.integer))
    (quantized : ∀ {u}, Core.Steps (LinuxProcess.Next (LinuxProcess.Step img perm exec syscall))
        (fun c => domain c.cpu) s u →
      u.cpu.integer.pc = 0x8dd8c → u.cpu.integer.exit = none ∧
      aligned (u.cpu.integer.reg 1) 4 ∧ u.cpu.integer.reg 10 = u.cpu.integer.reg 2 + 192) :
    KeepsWindow s.cpu.integer t.cpu.integer := by
  let next := LinuxProcess.Next (LinuxProcess.Step img perm exec syscall)
  let within := fun c : LinuxProcess.Config OS => domain c.cpu
  have consume (n : Nat) : ∀ u, Core.Steps next within s u →
      Core.Run.N next within n u t → (within u → boundary u.cpu.integer) →
      KeepsWindow u.cpu.integer t.cpu.integer := by
    induction n using Nat.strongRecOn with
    | ind n smaller =>
      intro u reached path classify
      by_cases active : within u
      · rcases classify active with ordinary | shape | params
        · cases path with
          | done outside => exact (outside active).elim
          | @step k u v _ _ one tail =>
            have reachedV := reached.trans (.step active one (.refl _))
            have rest := smaller k (by omega) v reachedV tail (ordinaryTargets reached ordinary one)
            exact (local_boundary_step image ordinary one).trans rest
        · obtain ⟨facts⟩ := tensor reached shape
          have sub (c : LinuxProcess.Config OS) (h : ShapeCallPC c.cpu) : within c := Or.inr (Or.inl h)
          obtain ⟨v, m, call, tail, _, shrink⟩ := path.split sub
          have starts : ShapeCallPC u.cpu := Or.inl ⟨by rw [shape]; decide, facts.args.live⟩
          have old := facts.args
          have length (v : State) (prep : ShapeMemcpyEntry u.cpu.integer v) :
              facts.call.outputOffset + 4 + (v.reg 12).toNat ≤ 304 :=
            shape_length_fits prep rfl rfl facts.pointerSep facts.rankSep
              (Nat.le_trans facts.rank (by decide)) facts.offset
          obtain ⟨ret, _, kept⟩ := shape_call_at_site image facts.site facts.target old length facts.table call
          have reachedV := reached.trans (prefix_steps call sub)
          have resumed : within v → boundary v.cpu.integer := by
            intro activeV
            rcases continuation_prefix facts.site with regular | finished
            · exact Or.inl (Or.inl ((ret.trans old.link).symm ▸ regular))
            · exact (finished_at_conv_setup ((ret.trans old.link).trans finished) activeV).elim
          have rest := smaller m (shrink starts) v reachedV tail resumed
          exact kept.trans rest
        · obtain ⟨live, link, out⟩ := quantized reached params
          have sub (c : LinuxProcess.Config OS) (h : QuantizedPC c.cpu.integer) : within c :=
            Or.inr (Or.inr h)
          obtain ⟨v, m, call, tail, _, shrink⟩ := path.split sub
          have starts : QuantizedPC u.cpu.integer := Or.inl ⟨by rw [params]; decide, live⟩
          have kept := quantized_process_frame image params live link call
          have reachedV := reached.trans (prefix_steps call sub)
          have rest := smaller m (shrink starts) v reachedV tail (fun _ =>
            Or.inl (quantized_exit_local kept.pc))
          exact (kept.keepsWindow out).trans rest
      · have endState := path.final active
        subst t
        exact ⟨rfl, fun _ _ => rfl⟩
  obtain ⟨n, path⟩ := Core.Run.toN run
  exact consume n s (.refl _) path (fun _ => Or.inl (Or.inl ⟨0, by decide, entry⟩))

#print axioms preserves_saved_caller

end PersonScan.ConvEvalPrefix
