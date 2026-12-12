import Person.Program.Caller.Provenance
import Person.Program.Linux.Final
open NoCompiler.ISA.RV64.Rel

/-! Use the real dispatcher edge and a protected ConvEval frame to supply
the link required by the Linux return rule. -/
namespace Person.Program.Caller.Linux

open NoCompiler NoCompiler.Rel NoCompiler.Deployment.Linux
open NoCompiler.Deployment.RV64
open Person.Program.Caller.Provenance
open Person.Program.Linux

private abbrev callerMap := Person.Program.Caller.ReturnEvidence.Kdead

/-- Lift the existing per-instruction dead-register check to the whole
ConvEval epilogue. The incoming a1 need not agree. -/
theorem paired_epilogue {Z : Word → Prop} {l r finish : NoCompiler.ISA.RV64.Mixed.State}
    (path : Core.Steps (NoCompiler.ISA.RV64.Mixed.Step Person.Program.Original.imgL Perm.top)
      (fun s => s.integer.pc ∈ Person.Program.Caller.Evidence.epilogue ∧
        s.integer.exit = none) l finish)
    (reads : ∀ s, Core.Steps (NoCompiler.ISA.RV64.Mixed.Step Person.Program.Original.imgL Perm.top) (inP fullDom) l s →
      s.integer.pc ∈ Person.Program.Caller.Evidence.epilogue →
      ∀ raw op, Person.Program.Original.imgL.fetch s.integer.pc = some raw →
        NoCompiler.ISA.RV64.Mixed.decodeFetched raw = some op →
        ∀ e ∈ NoCompiler.ISA.RV64.Lowering.Mixed.evs (raw.1, op) s, NoCompiler.Rel.Replacement.MissesRd Z e)
    (agree : AgV (vAt callerMap l.integer.pc) Z l r) :
    ∃ u, Core.Steps (NoCompiler.ISA.RV64.Mixed.Step Person.ConvHot.imgR Perm.top) (inP fullDom) r u ∧
      AgV (vAt callerMap finish.integer.pc) Z finish u := by
  have go {s t : NoCompiler.ISA.RV64.Mixed.State}
      (steps : Core.Steps (NoCompiler.ISA.RV64.Mixed.Step Person.Program.Original.imgL Perm.top)
        (fun s => s.integer.pc ∈ Person.Program.Caller.Evidence.epilogue ∧
          s.integer.exit = none) s t) :
      Core.Steps (NoCompiler.ISA.RV64.Mixed.Step Person.Program.Original.imgL Perm.top) (inP fullDom) l s →
      ∀ v, AgV (vAt callerMap s.integer.pc) Z s v →
        ∃ u, Core.Steps (NoCompiler.ISA.RV64.Mixed.Step Person.ConvHot.imgR Perm.top) (inP fullDom) v u ∧
          AgV (vAt callerMap t.integer.pc) Z t u := by
    induction steps with
    | refl => exact fun _ _ related => ⟨_, .refl _, related⟩
    | @step s s' t inside edge rest ih =>
      intro reached v related
      obtain ⟨v', edgeR, next⟩ := Person.Program.Caller.Evidence.paired_caller_prefix_step
        (.inl ⟨rfl, inside.1⟩) edge (reads s reached inside.1) related
      have insideL : inP fullDom s := ⟨fullDom_mem _, inside.2⟩
      have insideR : inP fullDom v :=
        ⟨fullDom_mem _, (agV_parts related).2.2.1.symm.trans inside.2⟩
      obtain ⟨u, tail, post⟩ := ih (reached.trans (.step insideL edge (.refl _))) v' next
      exact ⟨u, .step insideR edgeR tail, post⟩
  exact go path (.refl _) r agree

/-- The ConvEval save window is above the callee stack pointer and outside
the complete convolution stack, including the packed candidate frame. -/
theorem save_window_outside_conv_stack (s : State) {i : Nat} (hi : i < 16) :
    ¬ (Spec.stackRegion s 2384).mem (s.reg 2 + 304 + BitVec.ofNat 64 i) := by
  change ¬ (s.reg 2 + 304 + BitVec.ofNat 64 i - (s.reg 2 - 2384)).toNat < 2384
  rw [show s.reg 2 + 304 + BitVec.ofNat 64 i - (s.reg 2 - 2384) =
      2688#64 + BitVec.ofNat 64 i by bv_omega]
  have bound : i < 2 ^ 64 := by omega
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt bound, show 2688 % 2 ^ 64 = 2688 by decide,
    Nat.mod_eq_of_lt (show 2688 + i < 2 ^ 64 by omega)]
  omega

/-- Separate the remaining output-buffer disjointness obligation from the
stack geometry, which follows from the actual offsets. -/
theorem conv_frame_on_save_window {s t : State} {output : Word → Prop}
    (frame : ∀ a, ¬ (Spec.stackRegion s 2384).mem a → ¬ output a → t.mem a = s.mem a)
    (outputDisjoint : ∀ i < 16, ¬ output (s.reg 2 + 304 + BitVec.ofNat 64 i)) :
    ∀ i < 16, t.mem (s.reg 2 + 304 + BitVec.ofNat 64 i) =
      s.mem (s.reg 2 + 304 + BitVec.ofNat 64 i) :=
  fun i hi => frame _ (save_window_outside_conv_stack s hi) (outputDisjoint i hi)

/-- The incoming link was created by the actual Linux dispatcher step and
restored from the protected frame. The dispatcher object in s0 is recovered
from the adjacent slot. -/
theorem returned_link {OS : Type} {model : Model OS} {choose : Selector OS}
    {call entry : Config OS} {saved before after : State}
    (callPc : call.cpu.integer.pc = 0x89f40)
    (edge : Next (machine model Person.Program.Original.imgL choose) call entry)
    (save : SavedConv entry.cpu.integer saved) (sp : before.reg 2 = saved.reg 2)
    (frame : ∀ i < 16, before.mem (saved.reg 2 + 304 + BitVec.ofNat 64 i) =
      saved.mem (saved.reg 2 + 304 + BitVec.ofNat 64 i))
    (restore : RestoredConv before after) :
    after.reg 1 = 0x89f44 ∧ after.reg 8 = call.cpu.integer.reg 8 ∧
      after.reg 2 = call.cpu.integer.reg 2 := by
  have ordinary : Person.Program.Original.imgL.fetch call.cpu.integer.pc ≠ some (.ordinary, 0x00000073) := by
    rw [callPc, dispatcher_link_words.1]
    decide
  have hw := (hardware_projection ordinary edge).1
  obtain ⟨link, object, stack⟩ := dispatcher_link_step dispatcher_link_words.1 callPc hw
  obtain ⟨ra, obj, frameBase⟩ := restored_from_saved save sp frame restore
  exact ⟨ra.trans link, obj.trans object, frameBase.trans stack⟩

/-- The indirect return rule uses provenance, so its caller need not assume
the value of ra at the return instruction. -/
theorem caller_return_from_dispatch {OS : Type} {model : Model OS}
    {chooseL chooseR : Selector OS} {call entry l r : Config OS} {saved before : State}
    {Z : Word → Prop} {Inv : Execution OS → Execution OS → Prop}
    (callPc : call.cpu.integer.pc = 0x89f40)
    (edge : Next (machine model Person.Program.Original.imgL chooseL) call entry)
    (save : SavedConv entry.cpu.integer saved) (sp : before.reg 2 = saved.reg 2)
    (frame : ∀ i < 16, before.mem (saved.reg 2 + 304 + BitVec.ofNat 64 i) =
      saved.mem (saved.reg 2 + 304 + BitVec.ofNat 64 i))
    (restore : RestoredConv before l.cpu.integer)
    (agree : AgV (vAt Person.Program.Caller.ReturnEvidence.Kdead 0x8be48) Z l.cpu r.cpu)
    (exeL : model.executable l.os l.cpu.integer.pc .ordinary)
    (exeR : model.executable r.os r.cpu.integer.pc .ordinary)
    (post : let l' := {l with cpu := {l.cpu with integer := l.cpu.integer.setPc 0x89f44}}
            let r' := {r with cpu := {r.cpu with integer := r.cpu.integer.setPc 0x89f44}}
            AgV (vAt Person.Program.Caller.Evidence.dispatcherMap 0x89f44) Z l'.cpu r'.cpu →
              Inv (.current l') (.current r')) :
    BoundaryRule (machine model Person.Program.Original.imgL chooseL)
      (machine model Person.ConvHot.imgR chooseR) Inv (.current l) (.current r) :=
  caller_return_rule restore.pc (returned_link callPc edge save sp frame restore).1
    restore.live agree exeL exeR post

/-- The restored s0 makes the resumed dispatcher read the same address
computed from its original caller object. The checked load reintroduces
agreement on a1 after the indirect return. -/
theorem dispatcher_load_from_restored {OS : Type} {model : Model OS}
    {chooseL chooseR : Selector OS} {l r : Config OS}
    {restored caller : State} {Z : Word → Prop} {Inv : Execution OS → Execution OS → Prop}
    (resumed : l.cpu.integer = restored.setPc 0x89f44)
    (base : restored.reg 8 = caller.reg 8) (live : restored.exit = none)
    (agree : AgV (vAt Person.Program.Caller.Evidence.dispatcherMap 0x89f44) Z l.cpu r.cpu)
    (align : aligned (ea caller 8 24) 8)
    (frame : ∀ i < 8, ¬ Z (ea caller 8 24 + BitVec.ofNat 64 i))
    (exeL : model.executable l.os l.cpu.integer.pc .ordinary)
    (exeR : model.executable r.os r.cpu.integer.pc .ordinary)
    (accessL : NoCompiler.ISA.RV64.Mixed.Allowed (model.permissions l.os) (.integer (.load .ld 11 8 24)) l.cpu)
    (accessR : NoCompiler.ISA.RV64.Mixed.Allowed (model.permissions r.os) (.integer (.load .ld 11 8 24)) r.cpu)
    (post : ∀ l' r', NoCompiler.ISA.RV64.Mixed.Step Person.Program.Original.imgL Perm.top l.cpu l' →
      NoCompiler.ISA.RV64.Mixed.Step Person.ConvHot.imgR Perm.top r.cpu r' →
      l'.integer.pc = 0x89f48 → r'.integer.pc = 0x89f48 →
      l'.integer.reg Reg.a1 = r'.integer.reg Reg.a1 →
      Inv (.current {l with cpu := l'}) (.current {r with cpu := r'})) :
    BoundaryRule (machine model Person.Program.Original.imgL chooseL)
      (machine model Person.ConvHot.imgR chooseR) Inv (.current l) (.current r) := by
  have addr : ea l.cpu.integer 8 24 = ea caller 8 24 := by
    rw [resumed]
    unfold ea
    rw [State.setPc_reg, base]
  exact dispatcher_load_rule (congrArg State.pc resumed)
    ((congrArg State.exit resumed).trans live) agree (addr ▸ align)
    (fun i hi => by rw [addr]; exact frame i hi) exeL exeR accessL accessR post

#print axioms paired_epilogue
#print axioms conv_frame_on_save_window
#print axioms returned_link
#print axioms caller_return_from_dispatch
#print axioms dispatcher_load_from_restored
end Person.Program.Caller.Linux
