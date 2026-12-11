import PersonScan.CallerPlans
import PersonScan.HFastCallerEvidence
import NoCompiler.Core.ReplaySummary
import NoCompiler.Rel.Replacement.Mixed.LinuxObservable

/-! The local provenance edges for ConvEval's return link and the registered
callback. The interpreter's graph invariant connects these checked edges
across calls and protects the two saved words. -/
namespace PersonScan.CallerProvenance

open NoCompiler NoCompiler.Rel NoCompiler.Rel.Gen
open NoCompiler.Rel.ReplaceMixed NoCompiler.Rel.ReplaceMixedElf
open Person.Fast.PersonFullUse Person.Fast.PersonEndpointUse
open PersonScan.CallerPlans

set_option maxRecDepth 12000
set_option maxHeartbeats 3000000

private def unpatched (c : Code) : Bool :=
  (List.range c.words.size).all fun i =>
    let p := c.base + BitVec.ofNat 64 (4 * i)
    decide (¬ Person.ConvHot.Dc.mem p ∧ ¬ Person.ConvHot.Dq.mem p)

private theorem bindFinal {c : Code}
    (orig : bindB Person.Orig.imgL c = true) (same : unpatched c = true) :
    bindB Person.ConvHot.imgR c = true := by
  rw [bindB_eq] at orig ⊢
  rw [bindF_congr (g := Person.Orig.imgL.fetch) (fun i hi => ?_), orig]
  have h := of_decide_eq_true (List.all_eq_true.mp same i (List.mem_range.mpr hi))
  exact (Person.ConvHot.hfetch _ h.1 h.2).symm

def bound (code : Code) : Prop :=
  bindB Person.Orig.imgL code = true ∧ bindB Person.ConvHot.imgR code = true

theorem convSave_bound : bound ConvSave.code := by
  have h : bindB Person.Orig.imgL ConvSave.code = true := by
    rw [bindB_eq, Person.Orig.fetchL]
    decide +kernel
  exact ⟨h, bindFinal h (by decide +kernel)⟩

theorem convRestore_bound : bound ConvRestore.code := by
  have h : bindB Person.Orig.imgL ConvRestore.code = true := by
    rw [bindB_eq, Person.Orig.fetchL]
    decide +kernel
  exact ⟨h, bindFinal h (by decide +kernel)⟩

theorem selectRegistration_bound : bound SelectRegistration.code := by
  have h : bindB Person.Orig.imgL SelectRegistration.code = true := by
    rw [bindB_eq, Person.Orig.fetchL]
    decide +kernel
  exact ⟨h, bindFinal h (by decide +kernel)⟩

theorem dispatcherCallback_bound : bound DispatcherCallback.code := by
  have h : bindB Person.Orig.imgL DispatcherCallback.code = true := by
    rw [bindB_eq, Person.Orig.fetchL]
    decide +kernel
  exact ⟨h, bindFinal h (by decide +kernel)⟩

theorem registerConv_bound : bound RegisterConv.code := by
  have h : bindB Person.Orig.imgL RegisterConv.code = true := by
    rw [bindB_eq, Person.Orig.fetchL]
    decide +kernel
  exact ⟨h, bindFinal h (by decide +kernel)⟩

theorem storeCallback_bound : bound StoreCallback.code := by
  have h : bindB Person.Orig.imgL StoreCallback.code = true := by
    rw [bindB_eq, Person.Orig.fetchL]
    decide +kernel
  exact ⟨h, bindFinal h (by decide +kernel)⟩

theorem convCallSetup_bound : bound ConvCallSetup.code := by
  have h : bindB Person.Orig.imgL ConvCallSetup.code = true := by
    rw [bindB_eq, Person.Orig.fetchL]
    decide +kernel
  exact ⟨h, bindFinal h (by decide +kernel)⟩

abbrev Prefix (code : Code) (domain : Dom) :=
  Core.ReplayPrefixOn (ReplaceCtxRV64.stepOf code) (inDom domain) (inDom domain)

private def outs (c : Code) (D : Dom) (cuts : List (Word × Nat)) (fuel : Nat)
    (entry : Word) (tree : Replay) : List (Side × Path) :=
  (play c D cuts fuel entry [] tree).getD []

private theorem consume {c : Code} {D : Dom} {cuts : List (Word × Nat)} {fuel : Nat}
    {entry : Word} {tree : Replay} {s : State} {Post : State → Prop}
    (checked : (play c D cuts fuel entry [] tree).isSome = true)
    (pc : s.pc = entry) (live : s.exit = none) (link : aligned (s.reg 1) 4)
    (verify : ∀ o ∈ outs c D cuts fuel entry tree, ∀ t,
      Rep (mach c) 1 (Gen.entryEnv (M := mach c) s) o.1 t → Post t) :
    Prefix c D s Post := by
  intro n f run
  have rep := Gen.entrySide_rep (M := mach c) 1 s entry pc live trivial
  obtain ⟨u, m, post, taken, tail, lt⟩ := applyPlan
    (fun _ _ h => h) checked rep link (by simp [Path.Holds]) run
    (fun o ho _ t h => verify o ho t h)
  exact ⟨u, m, post, taken, lt, tail⟩

private theorem reg_of {c : Code} {o : Side × Path} {s t : State}
    (rep : Rep (mach c) 1 (Gen.entryEnv (M := mach c) s) o.1 t)
    (r : Reg) {value : Tm} (eq : Gen.get o.1 r.val = value) :
    t.reg r = value.W (Gen.entryEnv (M := mach c) s) := by
  have h := rep.2.2.1 _ r.isLt
  rw [eq] at h
  change NoCompiler.Rel.regN t r.val = _ at h
  simpa only [NoCompiler.Rel.regN, r.isLt, dite_true] using h

private def addr (reg : Nat) (off : Word) : Tm := .rop .add (.var reg) (.lit off)
private def ld (reg : Nat) (off : Word) : Tm := .ld .ld (.mvar 0) (addr reg off)

structure SavedConv (caller u : State) : Prop where
  pc : u.pc = 0x8b900
  live : u.exit = none
  sp : u.reg 2 = caller.reg 2 - 320
  link : read64 u.mem (u.reg 2 + 312) = caller.reg 1
  object : read64 u.mem (u.reg 2 + 304) = caller.reg 8

/-- The prologue stores the link and the dispatcher's s0 in distinct slots. -/
theorem conv_save {s : State} (pc : s.pc = 0x8b8f4) (live : s.exit = none)
    (link : aligned (s.reg 1) 4) : Prefix ConvSave.code ConvSave.domain s (SavedConv s) := by
  let mem : Tm := .st 8 (.st 8 (.mvar 0) (addr 2 0xfffffffffffffff8) (.var 1))
    (addr 2 0xfffffffffffffff0) (.var 8)
  have shape : (outs ConvSave.code ConvSave.domain ConvSave.cuts ConvSave.fuel ConvSave.entry
      ConvSave.tree).all (fun o => o.1.pc == some 0x8b900 && o.1.mem == mem &&
        Gen.get o.1 2 == addr 2 0xfffffffffffffec0) = true := by decide +kernel
  refine fun _ _ run => consume (c := ConvSave.code) (D := ConvSave.domain) (cuts := ConvSave.cuts) (tree := ConvSave.tree) (fuel := ConvSave.fuel)
    (by decide +kernel) pc live link ?_ run
  intro o member u rep
  have checked := List.all_eq_true.mp shape o member
  simp only [Bool.and_eq_true, beq_iff_eq] at checked
  obtain ⟨⟨atPc, memory⟩, stack⟩ := checked
  have stack' : u.reg 2 = s.reg 2 - 320 :=
    (reg_of rep 2 stack).trans (by
      change s.reg 2 + 0xfffffffffffffec0#64 = s.reg 2 - 320
      bv_omega)
  have saved : u.mem = writeLE (writeLE s.mem (s.reg 2 - 320 + BitVec.ofNat 64 312)
      (s.reg 1).toNat 8) (s.reg 2 - 320 + BitVec.ofNat 64 304) (s.reg 8).toNat 8 := by
    have h := rep.2.2.2.2.1
    rw [memory] at h
    change u.mem = writeLE (writeLE s.mem (s.reg 2 + 0xfffffffffffffff8#64)
      (s.reg 1).toNat 8) (s.reg 2 + 0xfffffffffffffff0#64) (s.reg 8).toNat 8 at h
    rw [h, show s.reg 2 + 0xfffffffffffffff8#64 = s.reg 2 - 320 + 312#64 by bv_omega,
      show s.reg 2 + 0xfffffffffffffff0#64 = s.reg 2 - 320 + 304#64 by bv_omega]
  refine ⟨pc_of_output rep atPc, rep.2.1, stack', ?_, ?_⟩
  · rw [saved, stack']
    change read64 (writeLE _ (s.reg 2 - 320 + BitVec.ofNat 64 304) _ 8)
      (s.reg 2 - 320 + BitVec.ofNat 64 312) = _
    rw [read64_writeLE_other _ _ _ (i := 312) (j := 304) (by decide) (by decide) (by decide)]
    exact read64_writeLE_same _ _ _
  · rw [saved, stack']
    exact read64_writeLE_same _ _ _

structure HotCall (s t : State) : Prop where
  pc : t.pc = 0x8d3e8
  live : t.exit = none
  link : t.reg 1 = 0x8be18
  sp : t.reg 2 = s.reg 2
  frame : ∀ i < 16, t.mem (s.reg 2 + 304 + BitVec.ofNat 64 i) =
    s.mem (s.reg 2 + 304 + BitVec.ofNat 64 i)

/-- The final call setup in ConvEval writes only the outgoing argument
slots and establishes the return link for conv's typed entry. -/
theorem conv_call_setup {s : State} (pc : s.pc = 0x8bde0) (live : s.exit = none)
    (link : aligned (s.reg 1) 4) :
    Prefix ConvCallSetup.code ConvCallSetup.domain s (HotCall s) := by
  have shape : (outs ConvCallSetup.code ConvCallSetup.domain ConvCallSetup.cuts ConvCallSetup.fuel
    ConvCallSetup.entry ConvCallSetup.tree).all (fun o =>
      o.1.pc == some 0x8d3e8 && Gen.get o.1 1 == .lit 0x8be18 && Gen.get o.1 2 == .var 2 &&
      base o.1.mem == .mvar 0 && stores o.1.mem == [(.var 2, 8), (addr 2 8, 8), (addr 2 16, 8)]) =
      true := by decide +kernel
  refine fun _ _ run => consume (c := ConvCallSetup.code) (D := ConvCallSetup.domain)
    (cuts := ConvCallSetup.cuts) (fuel := ConvCallSetup.fuel) (tree := ConvCallSetup.tree)
    (by decide +kernel) pc live link ?_ run
  intro o member u rep
  have checked := List.all_eq_true.mp shape o member
  simp only [Bool.and_eq_true, beq_iff_eq] at checked
  obtain ⟨⟨⟨⟨pc', ra⟩, sp⟩, baseEq⟩, footprint⟩ := checked
  refine ⟨pc_of_output rep pc', rep.2.1, reg_of rep 1 ra, reg_of rep 2 sp, ?_⟩
  intro i hi
  have hm : u.mem = o.1.mem.M (Gen.entryEnv (M := mach ConvCallSetup.code) s) := rep.2.2.2.2.1
  rw [hm, M_of_not_stores, baseEq]
  · rfl
  · intro p hp
    rw [footprint] at hp
    have hnat : (BitVec.ofNat 64 i).toNat < 16 := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2 ^ 64)]
      exact hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · change 8 ≤ (s.reg 2 + 304 + BitVec.ofNat 64 i - s.reg 2).toNat
      bv_omega
    · change 8 ≤ (s.reg 2 + 304 + BitVec.ofNat 64 i - (s.reg 2 + 8)).toNat
      bv_omega
    · change 8 ≤ (s.reg 2 + 304 + BitVec.ofNat 64 i - (s.reg 2 + 16)).toNat
      bv_omega

structure RestoredConv (s u : State) : Prop where
  pc : u.pc = 0x8be48
  live : u.exit = none
  mem : u.mem = s.mem
  sp : u.reg 2 = s.reg 2 + 320
  link : u.reg 1 = read64 s.mem (s.reg 2 + 312)
  object : u.reg 8 = read64 s.mem (s.reg 2 + 304)
  a1 : u.reg 11 = s.reg 11

/-- The full epilogue restores the two words, and never assigns a1. -/
theorem conv_restore {s : State} (pc : s.pc = 0x8be18) (live : s.exit = none)
    (link : aligned (s.reg 1) 4) :
    Prefix ConvRestore.code ConvRestore.domain s (RestoredConv s) := by
  have shape : (outs ConvRestore.code ConvRestore.domain ConvRestore.cuts ConvRestore.fuel
    ConvRestore.entry ConvRestore.tree).all (fun o =>
      o.1.pc == some 0x8be48 && o.1.mem == .mvar 0 && Gen.get o.1 2 == addr 2 320 &&
      Gen.get o.1 1 == ld 2 312 && Gen.get o.1 8 == ld 2 304 &&
      Gen.get o.1 11 == .var 11) = true := by decide +kernel
  refine fun _ _ run => consume (c := ConvRestore.code) (D := ConvRestore.domain) (cuts := ConvRestore.cuts) (fuel := ConvRestore.fuel) (tree := ConvRestore.tree)
    (by decide +kernel) pc live link ?_ run
  intro o member u rep
  have checked := List.all_eq_true.mp shape o member
  simp only [Bool.and_eq_true, beq_iff_eq] at checked
  obtain ⟨⟨⟨⟨⟨atPc, memEq⟩, sp⟩, ra⟩, base⟩, a1⟩ := checked
  have mem := rep.2.2.2.2.1
  rw [memEq] at mem
  exact ⟨pc_of_output rep atPc, rep.2.1, mem, reg_of rep 2 sp, reg_of rep 1 ra,
    reg_of rep 8 base, reg_of rep 11 a1⟩

/-- A saved caller slot is an exact eight-byte dependency of the restored
register. The intervening summary needs a frame only on these bytes. -/
theorem preserves_saved_word {before after : Mem} {a : Word}
    (frame : ∀ i < 8, after (a + BitVec.ofNat 64 i) = before (a + BitVec.ofNat 64 i)) :
    read64 after a = read64 before a := by
  unfold read64
  exact congrArg (BitVec.ofNat 64) (Shared.readLE_congr frame)

theorem restored_from_saved {caller saved before after : State}
    (push : SavedConv caller saved) (sameSp : before.reg 2 = saved.reg 2)
    (frame : ∀ i < 16, before.mem (saved.reg 2 + 304 + BitVec.ofNat 64 i) =
      saved.mem (saved.reg 2 + 304 + BitVec.ofNat 64 i))
    (pop : RestoredConv before after) :
    after.reg 1 = caller.reg 1 ∧ after.reg 8 = caller.reg 8 ∧ after.reg 2 = caller.reg 2 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [pop.link, sameSp, ← push.link]
    apply preserves_saved_word
    intro i hi
    have atSlot : saved.reg 2 + 312 + BitVec.ofNat 64 i =
        saved.reg 2 + 304 + BitVec.ofNat 64 (8 + i) := by
      rw [BitVec.ofNat_add]
      bv_omega
    rw [atSlot]
    exact frame _ (by omega)
  · rw [pop.object, sameSp, ← push.object]
    exact preserves_saved_word (fun i hi => frame i (by omega))
  · rw [pop.sp, sameSp, push.sp]
    bv_omega

/-- The graph loop selects the registration from the actual node field. -/
theorem select_registration {s : State} (pc : s.pc = 0x89ee8) (live : s.exit = none)
    (link : aligned (s.reg 1) 4) :
    Prefix SelectRegistration.code SelectRegistration.domain s (fun t =>
      t.pc = 0x89eec ∧ t.exit = none ∧ t.mem = s.mem ∧
      t.reg 26 = read64 s.mem (s.reg 20 + 56)) := by
  have shape : (outs SelectRegistration.code SelectRegistration.domain SelectRegistration.cuts
    SelectRegistration.fuel SelectRegistration.entry SelectRegistration.tree).all (fun o =>
      o.1.pc == some 0x89eec && o.1.mem == .mvar 0 && Gen.get o.1 26 == ld 20 56) = true := by
    decide +kernel
  refine fun _ _ run => consume (c := SelectRegistration.code) (D := SelectRegistration.domain) (cuts := SelectRegistration.cuts) (fuel := SelectRegistration.fuel)
    (tree := SelectRegistration.tree) (by decide +kernel) pc live link ?_ run
  intro o member t rep
  have checked := List.all_eq_true.mp shape o member
  simp only [Bool.and_eq_true, beq_iff_eq] at checked
  obtain ⟨⟨atPc, memEq⟩, target⟩ := checked
  have mem := rep.2.2.2.2.1
  rw [memEq] at mem
  exact ⟨pc_of_output rep atPc, rep.2.1, mem, reg_of rep 26 target⟩

/-- At the dispatcher call, a2 holds the callback word of that registration. -/
theorem dispatcher_callback {s : State} (pc : s.pc = 0x89f34) (live : s.exit = none)
    (link : aligned (s.reg 1) 4) :
    Prefix DispatcherCallback.code DispatcherCallback.domain s (fun t =>
      t.pc = 0x89f40 ∧ t.exit = none ∧ t.mem = s.mem ∧
      t.reg 12 = read64 s.mem (s.reg 26 + 24)) := by
  have shape : (outs DispatcherCallback.code DispatcherCallback.domain DispatcherCallback.cuts
    DispatcherCallback.fuel DispatcherCallback.entry DispatcherCallback.tree).all (fun o =>
      o.1.pc == some 0x89f40 && o.1.mem == .mvar 0 && Gen.get o.1 12 == ld 26 24) = true := by
    decide +kernel
  refine fun _ _ run => consume (c := DispatcherCallback.code) (D := DispatcherCallback.domain) (cuts := DispatcherCallback.cuts) (fuel := DispatcherCallback.fuel)
    (tree := DispatcherCallback.tree) (by decide +kernel) pc live link ?_ run
  intro o member t rep
  have checked := List.all_eq_true.mp shape o member
  simp only [Bool.and_eq_true, beq_iff_eq] at checked
  obtain ⟨⟨atPc, memEq⟩, target⟩ := checked
  have mem := rep.2.2.2.2.1
  rw [memEq] at mem
  exact ⟨pc_of_output rep atPc, rep.2.1, mem, reg_of rep 12 target⟩

/-- Register_CONV_2D supplies ConvEval as the actual RegisterOp argument. -/
theorem register_conv {s : State} (pc : s.pc = 0x8b8d0) (live : s.exit = none)
    (link : aligned (s.reg 1) 4) :
    Prefix RegisterConv.code RegisterConv.domain s (fun t =>
      t.pc = 0x9095c ∧ t.exit = none ∧ t.reg 1 = 0x8b8e8 ∧
      t.reg 10 = s.reg 10 ∧ t.reg 13 = 0x8b8f4) := by
  have shape : (outs RegisterConv.code RegisterConv.domain RegisterConv.cuts RegisterConv.fuel
    RegisterConv.entry RegisterConv.tree).all (fun o => o.1.pc == some 0x9095c &&
      Gen.get o.1 1 == .lit 0x8b8e8 && Gen.get o.1 10 == .var 10 &&
      Gen.get o.1 13 == .lit 0x8b8f4) = true := by decide +kernel
  refine fun _ _ run => consume (c := RegisterConv.code) (D := RegisterConv.domain) (cuts := RegisterConv.cuts) (fuel := RegisterConv.fuel)
    (tree := RegisterConv.tree) (by decide +kernel) pc live link ?_ run
  intro o member t rep
  have checked := List.all_eq_true.mp shape o member
  simp only [Bool.and_eq_true, beq_iff_eq] at checked
  obtain ⟨⟨⟨atPc, ra⟩, obj⟩, callback⟩ := checked
  exact ⟨pc_of_output rep atPc, rep.2.1, reg_of rep 1 ra, reg_of rep 10 obj, reg_of rep 13 callback⟩

def Registered (m : Mem) (object : Word) : Prop :=
  read64 m (object + 24) = 0x8b8f4

/-- RegisterOp returns with ConvEval installed in the registration's offset
24. The stores after the callback field do not overlap that word. -/
theorem store_callback {s : State} (pc : s.pc = 0x9095c) (live : s.exit = none)
    (link : aligned (s.reg 1) 4) (fn : s.reg 13 = 0x8b8f4) :
    Prefix StoreCallback.code StoreCallback.domain s (fun t =>
      t.pc = s.reg 1 ∧ t.exit = none ∧ Registered t.mem (s.reg 10)) := by
  let stored : Tm := .st 8 (.st 8 (.st 8 (.st 8 (.mvar 0) (.var 10) (.var 11))
      (addr 10 8) (.var 14)) (addr 10 16) (.var 12)) (addr 10 24) (.var 13)
  let mem : Tm := .st 8 (.st 4 (.st 8 stored (addr 10 32) (.var 15))
      (addr 10 40) (.lit 0)) (addr 10 48) (.lit 0)
  have shape : (outs StoreCallback.code StoreCallback.domain StoreCallback.cuts StoreCallback.fuel
    StoreCallback.entry StoreCallback.tree).all (fun o =>
      o.1.pc == none && o.1.mem == mem) = true := by decide +kernel
  refine fun _ _ run => consume (c := StoreCallback.code) (D := StoreCallback.domain) (cuts := StoreCallback.cuts) (fuel := StoreCallback.fuel) (tree := StoreCallback.tree)
    (by decide +kernel) pc live link ?_ run
  intro o member t rep
  have checked := List.all_eq_true.mp shape o member
  simp only [Bool.and_eq_true, beq_iff_eq] at checked
  have eq := rep.2.2.2.2.1
  rw [checked.2] at eq
  have ret := rep.1
  rw [checked.1] at ret
  refine ⟨ret, rep.2.1, ?_⟩
  unfold Registered
  change t.mem = mem.M (Gen.entryEnv (M := mach StoreCallback.code) s) at eq
  rw [eq]
  let base := s.reg 10
  change read64 (writeLE (writeLE (writeLE (writeLE _ (base + BitVec.ofNat 64 24)
    (s.reg 13).toNat 8) (base + BitVec.ofNat 64 32) (s.reg 15).toNat 8)
    (base + BitVec.ofNat 64 40) 0 4) (base + BitVec.ofNat 64 48) 0 8)
    (base + BitVec.ofNat 64 24) = _
  rw [read64_writeLE_other _ _ _ (i := 24) (j := 48) (by decide) (by decide) (by decide)]
  have outside {m : Mem} :
      read64 (writeLE m (base + BitVec.ofNat 64 40) 0 4) (base + BitVec.ofNat 64 24) =
        read64 m (base + BitVec.ofNat 64 24) := by
    unfold read64
    rw [readLE_writeLE_out]
    intro i hi
    have off : base + BitVec.ofNat 64 24 + BitVec.ofNat 64 i - (base + BitVec.ofNat 64 40) =
        BitVec.ofNat 64 i - 16#64 := by bv_omega
    rw [off, BitVec.toNat_sub]
    have small : i < 2 ^ 64 := by omega
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt small]
    omega
  rw [outside, read64_writeLE_other _ _ _ (i := 24) (j := 32) (by decide) (by decide) (by decide)]
  exact (read64_writeLE_same _ _ _).trans fn

theorem dispatcher_link_words :
    Person.Orig.imgL.fetch 0x89f40 = some (.ordinary, 0x000600e7) ∧
    Person.ConvHot.imgR.fetch 0x89f40 = some (.ordinary, 0x000600e7) := by
  have old : Person.Orig.imgL.fetch 0x89f40 = some (.ordinary, 0x000600e7) := by
    rw [Person.Orig.fetchL]
    decide +kernel
  exact ⟨old, (Person.ConvHot.hfetch _ (by decide +kernel) (by decide +kernel)).symm.trans old⟩

/-- Any genuine graph-dispatcher call establishes the same link. Its target
does not participate in computing that link or changing s0. -/
theorem dispatcher_link_step {img : RV64Mixed.Image} {s t : RV64Mixed.State} {P : Perm}
    (fetch : img.fetch 0x89f40 = some (.ordinary, 0x000600e7))
    (pc : s.integer.pc = 0x89f40) (step : RV64Mixed.Step img P s t) :
    t.integer.reg 1 = 0x89f44 ∧ t.integer.reg 8 = s.integer.reg 8 ∧
      t.integer.reg 2 = s.integer.reg 2 := by
  have read : img.fetch s.integer.pc = some (.ordinary, 0x000600e7) := pc ▸ fetch
  cases step with
  | @exec raw op fetched decoded live allowed effect =>
    have rawEq := Option.some.inj (fetched.symm.trans read)
    subst raw
    have opEq : op = .integer (.jalr 1 12 0) := Option.some.inj (decoded.symm.trans rfl)
    subst op
    let target := (s.integer.reg 12 + (0 : BitVec 12).signExtend 64) &&& ~~~(1 : Word)
    have align : aligned target 2 := RV64.Lower.Mixed.aligned_and_not1 _
    have execCall : RV64Mixed.exec .ordinary (.integer (.jalr 1 12 0)) s =
        some {s with integer := (s.integer.setReg 1 0x89f44).setPc target} := by
      simp only [RV64Mixed.exec, RV64Mixed.execInteger, pc]
      rw [ite_eq_left align]
      rfl
    have same := Option.some.inj (effect.symm.trans execCall)
    subst t
    simp [State.reg, State.setReg, State.setPc, State.upd]

theorem registered_frame {before after : Mem} {object : Word}
    (registered : Registered before object)
    (frame : ∀ i < 8, after (object + 24 + BitVec.ofNat 64 i) =
      before (object + 24 + BitVec.ofNat 64 i)) :
    Registered after object :=
  (preserves_saved_word frame).trans registered

#print axioms convSave_bound
#print axioms convRestore_bound
#print axioms selectRegistration_bound
#print axioms dispatcherCallback_bound
#print axioms registerConv_bound
#print axioms storeCallback_bound
#print axioms convCallSetup_bound
#print axioms conv_call_setup
#print axioms conv_save
#print axioms conv_restore
#print axioms restored_from_saved
#print axioms select_registration
#print axioms dispatcher_callback
#print axioms register_conv
#print axioms store_callback
#print axioms registered_frame
#print axioms dispatcher_link_step

end PersonScan.CallerProvenance
