import PersonScan.ShapeModel

namespace PersonScan.ConvEvalPrefix

open NoCompiler NoCompiler.Rel NoCompiler.Rel.ReplaceMixed NoCompiler.Rel.ReplaceMixedElf
open PersonScan.CallerProvenance PersonScan.CallerPlans PersonScan.ConvEvalFrame
open PersonScan.MemcpyWordcopy PersonScan.ShapeModel

set_option maxRecDepth 12000
set_option maxHeartbeats 800000

def localPc (s : State) : Prop := PrefixPC s.pc ∨ HelperPC s.pc

def boundary (s : State) : Prop := localPc s ∨ s.pc = 0x909c8 ∨ s.pc = 0x8dd8c

def domain (s : RV64Mixed.State) : Prop := localPc s.integer ∨ ShapeCallPC s ∨ QuantizedPC s.integer

private def addresses (base : Word) (n : Nat) : List Word :=
  (List.range n).map (fun k => base + BitVec.ofNat 64 (4*k))

private def localWords : List Word :=
  addresses 0x8b900 312 ++ helperSlices.flatMap (fun r => addresses r.1 r.2)

private theorem localWords_correct {s : State} : s.pc ∈ localWords ↔ localPc s := by
  unfold localWords addresses localPc PrefixPC HelperPC
  simp only [List.mem_append, List.mem_map, List.mem_flatMap, List.mem_range, eq_comm]
  rfl

private def nestedWord (pc : Word) : Bool :=
  decide (ShapeEnter.domain.mem pc ∨ pc = 0x909f4) ||
    isMemcpyPC pc || decide (pc ∈ ([0xc9ab0, 0x909f8, 0x909fc, 0x90a00, 0x90a10] : List Word)) ||
    decide (QuantizedSetup.domain.mem pc ∨ pc = 0x8dde8 ∨ RuntimePadding.domain.mem pc ∨
      pc = 0x90a2c ∨ QuantizedRestore.domain.mem pc)

private theorem nestedWord_shape {s : RV64Mixed.State} (call : ShapeCallPC s) : nestedWord s.integer.pc = true := by
  unfold nestedWord
  simp only [Bool.or_eq_true, decide_eq_true_eq]
  rcases call with enter | memcpyCall | body | memcpyRet | resumed | normalRet | nullRet
  · exact Or.inl (Or.inl (Or.inl (Or.inl enter.1)))
  · exact Or.inl (Or.inl (Or.inl (Or.inr memcpyCall)))
  · exact Or.inl (Or.inl (Or.inr (List.contains_iff_mem.mpr body.1)))
  · exact Or.inl (Or.inr (by simp [memcpyRet]))
  · have wherePc : s.integer.pc ∈ ([0x909f8, 0x909fc] : List Word) := resumed
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at wherePc
    rcases wherePc with h | h <;> exact Or.inl (Or.inr (by simp [h]))
  · exact Or.inl (Or.inr (by simp [normalRet]))
  · exact Or.inl (Or.inr (by simp [nullRet]))

private theorem nestedWord_quantized {s : State} (call : QuantizedPC s) : nestedWord s.pc = true := by
  unfold nestedWord
  simp only [Bool.or_eq_true, decide_eq_true_eq]
  rcases call with start | padCall | pad | padRet | ready
  · exact Or.inr (Or.inl start.1)
  · exact Or.inr (Or.inr (Or.inl padCall))
  · exact Or.inr (Or.inr (Or.inr (Or.inl pad.1)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl padRet))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ready.1))))

private def landing (pc : Word) : Bool :=
  localWords.contains pc || pc == 0x909c8 || pc == 0x8dd8c || !nestedWord pc

private theorem landing_correct {s : RV64Mixed.State} (allow : landing s.integer.pc = true)
    (inside : domain s) : boundary s.integer := by
  simp only [landing, Bool.or_eq_true, beq_iff_eq, List.contains_iff_mem] at allow
  rcases allow with ((within | shape) | quantized) | outside
  · exact Or.inl (localWords_correct.mp within)
  · exact Or.inr (Or.inl shape)
  · exact Or.inr (Or.inr quantized)
  · rcases inside with within | shape | quantized
    · exact Or.inl within
    · rw [nestedWord_shape shape] at outside
      contradiction
    · rw [nestedWord_quantized quantized] at outside
      contradiction

noncomputable def localSuccessors (pc : Word) : Option (List Word) := do
  let raw ← fetchG Person.Orig.getL 0x8341c pc
  let op ← RV64Mixed.decodeFetched raw
  staticSuccs pc raw.1 op

private theorem checkedLandings :
    localWords.all (fun p => ((localSuccessors p).getD []).all landing) = true := by decide +kernel

/-- Every static ConvEval edge entering the checked domain reaches a valid
proof boundary. Only actual indirect edges need dynamic target provenance. -/
theorem ordinary_target_of_indirect {OS : Type} {img : RV64Mixed.Image}
    {perm : OS → Perm} {exec : OS → Word → RV64Mixed.Width → Prop}
    {syscall : OS → State → LinuxProcess.Outcome OS → Prop} {u v : LinuxProcess.Config OS}
    (image : img = Person.Orig.imgL ∨ img = Person.ConvHot.imgR)
    (start : localPc u.cpu.integer)
    (step : LinuxProcess.Next (LinuxProcess.Step img perm exec syscall) u v)
    (inside : domain v.cpu)
    (indirect : localSuccessors u.cpu.integer.pc = none → boundary v.cpu.integer) :
    boundary v.cpu.integer := by
  cases successors : localSuccessors u.cpu.integer.pc with
  | none => exact indirect successors
  | some next =>
    obtain ⟨raw, op, fetched, decoded, targets⟩ :
        ∃ raw op, Person.Orig.imgL.fetch u.cpu.integer.pc = some raw ∧
          RV64Mixed.decodeFetched raw = some op ∧ staticSuccs u.cpu.integer.pc raw.1 op = some next := by
      unfold localSuccessors at successors
      obtain ⟨raw, f, rest⟩ := Option.bind_eq_some_iff.mp successors
      obtain ⟨op, d, targets⟩ := Option.bind_eq_some_iff.mp rest
      exact ⟨raw, op, (congrFun Person.Orig.fetchL _).trans f, d, targets⟩
    have currentFetch : img.fetch u.cpu.integer.pc = some raw := by
      rcases image with rfl | rfl
      · exact fetched
      · have ⟨low, high⟩ : ¬ Person.ConvHot.Dc.mem u.cpu.integer.pc ∧ ¬ Person.ConvHot.Dq.mem u.cpu.integer.pc := by
          have all : localWords.all (fun p =>
            decide (¬ Person.ConvHot.Dc.mem p ∧ ¬ Person.ConvHot.Dq.mem p)) = true := by decide +kernel
          exact of_decide_eq_true (List.all_eq_true.mp all _ (localWords_correct.mpr start))
        exact (Person.ConvHot.hfetch _ low high).symm.trans fetched
    have ordinary : img.fetch u.cpu.integer.pc ≠ some (.ordinary, 0x73) := by
      rw [currentFetch]
      intro eq
      have rawEq := Option.some.inj eq
      subst raw
      have ecall : op = .integer .ecall := Option.some.inj (decoded.symm.trans rfl)
      subst op
      simp [staticSuccs, succI] at targets
    have hw := (LinuxProcess.hardware_projection ordinary step).1
    have reaches := step_succ hw currentFetch decoded targets
    have proof := List.all_eq_true.mp checkedLandings _ (localWords_correct.mpr start)
    rw [successors, Option.getD_some] at proof
    exact landing_correct (List.all_eq_true.mp proof _ reaches) inside

#print axioms ordinary_target_of_indirect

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
