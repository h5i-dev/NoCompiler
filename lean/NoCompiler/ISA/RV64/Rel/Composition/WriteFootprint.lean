import NoCompiler.Machine.Memory.Frame
import NoCompiler.ISA.RV64.Rel.Composition.Refinement
open NoCompiler.ISA.RV64

namespace NoCompiler.ISA.RV64.Rel
open NoCompiler.Rel

/-- The memory frame at two concrete machine states. -/
def WriteFrame (writes : NoCompiler.Machine.Footprint) (s u : State) : Prop :=
  NoCompiler.Machine.MemoryFrame writes s.mem u.mem

theorem WriteFrame.transport {reads writes : NoCompiler.Machine.Footprint} {s u : State}
    {P : Mem → Prop} (frame : WriteFrame writes s u)
    (locality : NoCompiler.Machine.ReadsOnly reads P) (disjoint : NoCompiler.Machine.Footprint.Disjoint reads writes)
    (initial : P s.mem) : P u.mem :=
  NoCompiler.Machine.MemoryFrame.transport frame locality disjoint initial

/-- The whole write range of a decoded ordinary instruction, evaluated at
    its concrete source. An undecoded instruction, fault opcode, or environment
    step has no summary here. A jump accounts only for the jump itself. -/
def instructionWrites (c : Code) (s : State) : Option NoCompiler.Machine.Footprint :=
  match c.instr s.pc with
  | some (.store op rs _ off) => some [⟨ea s rs off, op.width⟩]
  | some .ecall | some .unimp | none => none
  | some _ => some []

theorem Step.frame_of_instructionWrites {c : Code} {P : Perm} {s u : State}
    {writes : NoCompiler.Machine.Footprint} (step : Step c P s u)
    (computed : instructionWrites c s = some writes) : WriteFrame writes s u := by
  intro x outside
  cases step with
  | exec _ hi _ hex =>
    rcases exec_frame hex with same | ⟨op, rs, src, off, rfl, stored⟩
    · exact congrFun same x
    · have eq : [⟨ea s rs off, op.width⟩] = writes := by
        simpa [instructionWrites, hi] using computed
      rw [stored]
      apply writeLE_other
      exact Nat.le_of_not_lt fun hit =>
        outside (eq ▸ ⟨⟨ea s rs off, op.width⟩, List.mem_singleton_self _, hit⟩)
  | sys _ hi _ _ => simp [instructionWrites, hi] at computed

/-- Explicit all-writes evidence for the chosen concrete prefix. An unsupported
    transition cannot be added using the ordinary instruction rule. -/
inductive CoveredPrefix (c : Code) (D : Dom) (writes : NoCompiler.Machine.Footprint) : State → State → Prop
  | refl (s : State) : CoveredPrefix c D writes s s
  | step {s v u : State} {actual : NoCompiler.Machine.Footprint} :
      D.mem s.pc → Step c Perm.top s v → instructionWrites c s = some actual →
      NoCompiler.Machine.Footprint.Sub actual writes → CoveredPrefix c D writes v u → CoveredPrefix c D writes s u

theorem CoveredPrefix.frame {c : Code} {D : Dom} {writes : NoCompiler.Machine.Footprint} {s u : State}
    (path : CoveredPrefix c D writes s u) : WriteFrame writes s u := by
  induction path with
  | refl => exact fun _ _ => rfl
  | step _ next computed sub _ ih =>
    exact fun x hx => (ih x hx).trans
      (Step.frame_of_instructionWrites next computed x (fun h => hx (sub x h)))

theorem WriteFrame.append {a b : NoCompiler.Machine.Footprint} {s t u : State}
    (first : WriteFrame a s t) (second : WriteFrame b t u) : WriteFrame (b ++ a) s u :=
  NoCompiler.Machine.MemoryFrame.append first second

theorem WriteFrame.after_cut {s t u : State} {reads beforeWrites suffix : NoCompiler.Machine.Footprint}
    {P : Mem → Prop} (before : WriteFrame beforeWrites s t)
    (after : WriteFrame suffix t u) (locality : NoCompiler.Machine.ReadsOnly reads P)
    (disjoint : NoCompiler.Machine.Footprint.Disjoint reads suffix) (fresh : P t.mem) :
    P u.mem ∧ WriteFrame (suffix ++ beforeWrites) s u :=
  NoCompiler.Machine.MemoryFrame.after_cut before after locality disjoint fresh

/-- Compose certified transitions with branch-dependent endpoint effects.
    A continuing branch supplies a frame for its prefix and one for the
    selected suffix. Their union frames the whole execution. Either phase
    can instead report a separate outcome with its own checked continuation.
    A suffix that does so carries only the already established prefix frame. -/
theorem reach_effect_bind {σ κ δ : Type} {step : σ → σ → Prop} {inside : σ → Prop}
    {memory : σ → Mem} {s : σ} {Cut : κ → σ → Prop} {Other Q : σ → Prop}
    {End : κ → δ → σ → σ → Prop} {OtherEnd : κ → σ → σ → Prop}
    {beforeWrites : κ → σ → NoCompiler.Machine.Footprint} {afterWrites : κ → δ → σ → σ → NoCompiler.Machine.Footprint}
    (first : Core.Reach step inside (fun t =>
      (∃ k, Cut k t ∧ NoCompiler.Machine.MemoryFrame (beforeWrites k t) (memory s) (memory t)) ∨ Other t) s)
    (next : ∀ k t, Cut k t → Core.Reach step inside (fun u =>
      (∃ l, End k l t u ∧ NoCompiler.Machine.MemoryFrame (afterWrites k l t u) (memory t) (memory u)) ∨
      OtherEnd k t u) t)
    (finish : ∀ k l t u, Cut k t → End k l t u →
      NoCompiler.Machine.MemoryFrame (afterWrites k l t u) (memory t) (memory u) →
      NoCompiler.Machine.MemoryFrame (afterWrites k l t u ++ beforeWrites k t) (memory s) (memory u) → Q u)
    (other : ∀ t, Other t → Core.Reach step inside Q t)
    (otherEnd : ∀ k t u, Cut k t → OtherEnd k t u →
      NoCompiler.Machine.MemoryFrame (beforeWrites k t) (memory s) (memory t) → Core.Reach step inside Q u) :
    Core.Reach step inside Q s :=
  first.trans fun t outcome =>
    match outcome with
    | Or.inl ⟨k, cut, before⟩ =>
      (next k t cut).trans fun u ended =>
        match ended with
        | Or.inl ⟨l, result, after⟩ => .done (finish k l t u cut result after (before.append after))
        | Or.inr stopped => otherEnd k t u cut stopped before
    | Or.inr stopped => other t stopped

/-- Compose two certified cutpoint executions under the caller's permissions.
    The suffix may have a state-dependent footprint and its own result. -/
theorem reach_after_cut {c : Code} {P : Perm} {D : Dom} {s : State}
    {Cut Post : State → Prop} {Fresh : Mem → Prop} {reads beforeWrites : NoCompiler.Machine.Footprint}
    {suffix : State → NoCompiler.Machine.Footprint}
    (first : Reach c P D (fun t => Cut t ∧ Fresh t.mem ∧ WriteFrame beforeWrites s t) s)
    (locality : NoCompiler.Machine.ReadsOnly reads Fresh)
    (next : ∀ t, Cut t → Fresh t.mem →
      NoCompiler.Machine.Footprint.Disjoint reads (suffix t) ∧
      Reach c P D (fun u => Post u ∧ WriteFrame (suffix t) t u) t) :
    Reach c P D (fun u => Post u ∧ Fresh u.mem ∧
      ∃ t, Cut t ∧ WriteFrame (suffix t ++ beforeWrites) s u) s :=
  reach_effect_bind (memory := NoCompiler.ISA.RV64.State.mem) (Cut := fun (_ : Unit) t => Cut t ∧ Fresh t.mem)
    (Other := fun _ => False) (beforeWrites := fun _ _ => beforeWrites)
    (End := fun (_ : Unit) (_ : Unit) _ u => Post u)
    (OtherEnd := fun _ _ _ => False) (afterWrites := fun _ _ t _ => suffix t)
    (first.mono fun _ ⟨cut, fresh, before⟩ => Or.inl ⟨(), ⟨cut, fresh⟩, before⟩)
    (fun _ t ⟨cut, fresh⟩ => (next t cut fresh).2.mono fun _ ⟨post, after⟩ => Or.inl ⟨(), post, after⟩)
    (fun _ _ t _ ⟨cut, fresh⟩ post after frame =>
      ⟨post, after.transport locality (next t cut fresh).1 fresh, t, cut, frame⟩)
    (fun _ impossible => impossible.elim)
    (fun _ _ _ _ impossible _ => impossible.elim)

/-- A one-instruction segment of a concrete run. Using the instruction's
    exact footprint avoids imposing coverage obligations on the later suffix. -/
theorem step_segment_frame {c : Code} {D : Dom} {s sf : State} {n : Nat} {writes : NoCompiler.Machine.Footprint}
    (inside : (traceMach s.trace).inD D s)
    (computed : instructionWrites c s = some writes)
    (run : Gen.RunN (M := traceMach s.trace) c D n s sf) :
    ∃ u m, Step c Perm.top s u ∧ WriteFrame writes s u ∧ m < n ∧
      Gen.RunN (M := traceMach u.trace) c D m u sf := by
  cases run with
  | done hf => exact (hf inside).elim
  | @step m s u sf _ step rest =>
    exact ⟨u, m, step, Step.frame_of_instructionWrites step computed, Nat.lt_succ_self _, rest⟩

end NoCompiler.ISA.RV64.Rel

namespace NoCompiler.ISA.RV64

open NoCompiler.Rel NoCompiler.ISA.RV64.Rel

/-- A summarized call uses the complete callee write permission, including
    its stack region. A smaller claimed footprint requires a checked proof
    that the entire permission is included. -/
theorem VerifiedImg.call_with_write_frame {α : Type} {c : Code} {Dg D : Dom}
    {entry : Word} {sp : Spec α} {P : Perm} {Q : State → Prop} {s : State}
    {writes : NoCompiler.Machine.Footprint} (verified : VerifiedImg c Dg entry sp) (a : α)
    (he : Entry Dg entry s) (pre : sp.pre a s) (sub : Dg.sub D) (perm : (sp.perm a s).le P)
    (cover : NoCompiler.Machine.Footprint.Sub (sp.perm a s).wr writes)
    (next : ∀ u, sp.Done a s u → WriteFrame writes s u → Reach c P D Q u) :
    Reach c P D Q s :=
  verified.call a he pre sub perm fun u done frame =>
    next u done (fun x hx => frame x (fun h => hx (cover x h)))

/-- A normal-return endpoint frame is supplied by the strengthened postcondition.
    The exit continuation still receives the ordinary checked permission frame. -/
theorem VerifiedImg.call_with_return_frame {α : Type} {c : Code} {Dg D : Dom}
    {entry : Word} {sp : Spec α} {P : Perm} {Q : State → Prop} {s : State}
    {writes : State → NoCompiler.Machine.Footprint} {Post : α → State → State → Prop}
    (verified : VerifiedImg c Dg entry
      (sp.refineReturn (fun a s u => Post a s u ∧ WriteFrame (writes s) s u))) (a : α)
    (he : Entry Dg entry s) (pre : sp.pre a s) (sub : Dg.sub D) (perm : (sp.perm a s).le P)
    (ret : ∀ u, u.exit = none → u.pc = s.reg Reg.ra → Preserved s u → sp.post a s u →
      Post a s u → WriteFrame (writes s) s u → Reach c P D Q u)
    (exit : ∀ u, u.exit ≠ none → sp.onExit a s u → WriteFrame (sp.perm a s).wr s u →
      Reach c P D Q u) : Reach c P D Q s :=
  verified.call a he pre sub perm fun u done frame =>
    match done with
    | Or.inl ⟨live, pc, keep, old, post, narrow⟩ => ret u live pc keep old post narrow
    | Or.inr ⟨exited, policy⟩ => exit u exited policy frame

/-- A summarized normal return can create fresh contents and establish a narrow
    endpoint frame. A certified suffix can preserve those contents. Only the
    summary is required for the callee; early exit has its own continuation. -/
theorem VerifiedImg.call_then_frame {α : Type} {c : Code} {Dg D : Dom}
    {entry : Word} {sp : Spec α} {P : Perm} {Q : State → Prop} {s : State}
    {writes : State → NoCompiler.Machine.Footprint} {Post : α → State → State → Prop}
    {Fresh : Mem → Prop} {reads : NoCompiler.Machine.Footprint} {suffix : State → NoCompiler.Machine.Footprint}
    (verified : VerifiedImg c Dg entry
      (sp.refineReturn (fun a s u => Post a s u ∧ WriteFrame (writes s) s u))) (a : α)
    (he : Entry Dg entry s) (pre : sp.pre a s) (sub : Dg.sub D) (perm : (sp.perm a s).le P)
    (locality : NoCompiler.Machine.ReadsOnly reads Fresh)
    (next : ∀ t, t.exit = none → t.pc = s.reg Reg.ra → Preserved s t → sp.post a s t → Post a s t →
      Fresh t.mem ∧ NoCompiler.Machine.Footprint.Disjoint reads (suffix t))
    (rest : ∀ t, t.exit = none → t.pc = s.reg Reg.ra → Preserved s t → sp.post a s t → Post a s t →
      Reach c P D (fun u => WriteFrame (suffix t) t u ∧
        (Fresh u.mem → WriteFrame (suffix t ++ writes s) s u → Q u)) t)
    (exit : ∀ t, t.exit ≠ none → sp.onExit a s t → WriteFrame (sp.perm a s).wr s t →
      Reach c P D Q t) :
    Reach c P D Q s :=
  let Returned (t : State) :=
    t.exit = none ∧ t.pc = s.reg Reg.ra ∧ Preserved s t ∧ sp.post a s t ∧ Post a s t
  let Exited (t : State) :=
    t.exit ≠ none ∧ sp.onExit a s t ∧ WriteFrame (sp.perm a s).wr s t
  reach_effect_bind (memory := NoCompiler.ISA.RV64.State.mem) (Cut := fun (_ : Unit) => Returned)
    (Other := Exited) (beforeWrites := fun _ _ => writes s)
    (End := fun (_ : Unit) (_ : Unit) t u =>
      Fresh u.mem → WriteFrame (suffix t ++ writes s) s u → Q u)
    (OtherEnd := fun _ _ _ => False) (afterWrites := fun _ _ t _ => suffix t)
    (verified.call_with_return_frame a he pre sub perm
      (fun _ live pc kept old post frame =>
        .done (Or.inl ⟨(), ⟨live, pc, kept, old, post⟩, frame⟩))
      (fun _ exited policy frame => .done (Or.inr ⟨exited, policy, frame⟩)))
    (fun _ t ⟨live, pc, kept, old, post⟩ =>
      (rest t live pc kept old post).mono fun _ ⟨frame, finish⟩ => Or.inl ⟨(), finish, frame⟩)
    (fun _ _ t _ ⟨live, pc, kept, old, post⟩ finish after frame =>
      let ⟨fresh, disjoint⟩ := next t live pc kept old post
      finish (after.transport locality disjoint fresh) frame)
    (fun t ⟨exited, policy, frame⟩ => exit t exited policy frame)
    (fun _ _ _ _ impossible _ => impossible.elim)

end NoCompiler.ISA.RV64
