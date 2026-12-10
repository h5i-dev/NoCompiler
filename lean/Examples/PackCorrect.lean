import NoCompiler.Typed.Checker.Soundness
import NoCompiler.Rel.Composition.WriteFootprint
import NoCompiler.ISA.RV64.Mem

/-! Pack two words into the first 16 bytes of a stack frame. The subsequent scratch
    write at offset 16 shares the frame but is disjoint from the packed words. -/
namespace Examples.PackCorrect
open NoCompiler NoCompiler.Typed NoCompiler.Rel

/-- `addi sp,sp,-32; sd a0,0(sp); sd a1,8(sp); sd zero,16(sp); addi sp,sp,32; ret;
    j pack`. The last instruction is the caller's tail call. -/
def code : Code := ⟨0x2000, #[0xfe010113, 0x00a13023, 0x00b13423, 0x00013823,
  0x02010113, 0x00008067, 0xfe9ff06f]⟩

def sig : Sig where
  params := [0, 1]
  inRegs := [(10, .var 0), (11, .var 1)]
  stack := 32

def fn : Fn := Id.run do
  let regVar := keptRegs.zipIdx.map fun (r, i) => (r, 10 + i)
  let sp : IExpr := .var 11
  let args : List (Reg × IExpr) := [(10, .var 0), (11, .var 1)]
  let kept := regVar.map fun (r, x) => (r, IExpr.var x)
  let base := sp.add (.lit (-32))
  let facts : List Constr := [.le (.lit 32) sp, .lt sp (.lit (2 ^ 64)), .dvd 16 sp]
  let buf : HCap := ⟨5, ⟨.tt, .bytes ⟨base, .lit 24, .rw, false, []⟩⟩, none⟩
  let entry : STy := { regs := kept ++ args, facts := facts }
  let body : STy :=
    { regs := (2, base) :: (kept.filter (·.1 != 2) ++ args),
      facts := facts, caps := [buf], depth := 32 }
  return {
    sig := sig, entry := 0x2000, size := 6, regVar := regVar, fresh := 30
    frame := some { size := 32, slots := [], addr := [(0, 24)] }
    types := [(0, entry), (1, body), (2, body), (3, body), (4, body), (5, entry)] }

abbrev D : Dom := [(fn.entry, 4 * fn.size)]

theorem checked : fn.check code = true := by decide

private def base (s : State) : Word := s.reg Reg.sp - 32

private def packedMem (s : State) (mem : Word → Byte) : Prop :=
  read64 mem (base s) = s.reg 10 ∧ read64 mem (base s + 8) = s.reg 11

def Packed (s u : State) : Prop := packedMem s u.mem

private def buffer (s : State) : Footprint := [⟨base s, 16⟩]
private def scratch (s : State) : Footprint := [⟨base s + 16, 8⟩]

private theorem packed_reads_only (s : State) : ReadsOnly (buffer s) (packedMem s) := by
  intro m m' agree packed
  have word (off : Nat) (bound : off + 8 ≤ 16) :
      read64 m' (base s + BitVec.ofNat 64 off) = read64 m (base s + BitVec.ofNat 64 off) := by
    apply Typed.read64_congr
    intro i hi
    apply agree
    refine ⟨⟨base s, 16⟩, List.mem_singleton_self _, ?_⟩
    change ((base s + BitVec.ofNat 64 off + BitVec.ofNat 64 i) - base s).toNat < 16
    rw [show (base s + BitVec.ofNat 64 off + BitVec.ofNat 64 i) - base s =
      BitVec.ofNat 64 (off + i) by bv_omega, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega
  have first := word 0 (by decide)
  rw [show base s + BitVec.ofNat 64 0 = base s from BitVec.add_zero _] at first
  exact ⟨first.trans packed.1,
    (word 8 (by decide)).trans packed.2⟩

private theorem buffer_misses_scratch (s : State) : Footprint.Disjoint (buffer s) (scratch s) := by
  intro x hr hw
  obtain ⟨r, hr, hrx⟩ := hr
  obtain ⟨w, hw, hwx⟩ := hw
  have er := List.mem_singleton.mp hr
  have ew := List.mem_singleton.mp hw
  subst r
  subst w
  change (x - base s).toNat < 16 at hrx
  change (x - (base s + 16)).toNat < 8 at hwx
  rw [← BitVec.sub_sub, BitVec.toNat_sub] at hwx
  change (2 ^ 64 - 16 + (x - base s).toNat) % (2 ^ 64) < 8 at hwx
  rw [Nat.mod_eq_of_lt (by omega)] at hwx
  omega

private abbrev scratchPC : Word := 0x200c
private abbrev epiloguePC : Word := 0x2010

private def packPaths := (exploreSegment code D [(scratchPC, 1)] 3 fn.entry).getD []
private def exitPaths := (exploreSegment code D [] 2 epiloguePC).getD []

private def packOutput : SegmentObservation :=
  let a : Tm := .rop .add (.var 2) (.lit 0xffffffffffffffe0)
  let b : Tm := .rop .add (.var 2) (.lit 0xffffffffffffffe8)
  ⟨some scratchPC, [(1, .var 1), (2, a)], .st 8 (.st 8 (.mvar 0) a (.var 10)) b (.var 11), []⟩

private theorem packed_after_stores (s u : State) (hm :
    u.mem = writeLE (writeLE s.mem (base s) (s.reg 10).toNat 8)
      (base s + 8) (s.reg 11).toNat 8) : Packed s u := by
  let a := base s
  let first := writeLE s.mem a (s.reg 10).toNat 8
  have separate : read64 (writeLE first (a + 8) (s.reg 11).toNat 8) a = read64 first a := by
    have h := read64_writeLE_other first a (s.reg 11).toNat (i := 0) (j := 8) (by decide) (by decide) (by decide)
    rw [show a + BitVec.ofNat 64 0 = a from BitVec.add_zero a] at h
    exact h
  exact ⟨(congrArg (fun m => read64 m a) hm).trans
      (separate.trans (read64_writeLE_same s.mem a (s.reg 10))),
    (congrArg (fun m => read64 m (a + 8)) hm).trans (read64_writeLE_same first (a + 8) (s.reg 11))⟩

private theorem pack_paths (s : State) :
    ∀ o ∈ packPaths, o.2.Holds (entryEnv s) → ∀ u,
      o.1.Rep (entryEnv s) s.trace u →
      u.pc = scratchPC ∧ u.exit = none ∧ u.reg 1 = s.reg 1 ∧
      u.reg 2 = base s ∧ Packed s u := by
  refine segment_paths (regs := [1, 2]) (expected := [packOutput]) (by decide) ?_
  intro o ho u rep
  have eq := List.mem_singleton.mp ho
  subst o
  have mem := rep.mem
  change u.mem = writeLE (writeLE s.mem (s.reg 2 + 0xffffffffffffffe0#64)
    (s.reg 10).toNat 8) (s.reg 2 + 0xffffffffffffffe8#64) (s.reg 11).toNat 8 at mem
  have a : s.reg 2 + 0xffffffffffffffe0#64 = base s := by unfold base; change _ = s.reg 2 - 32; bv_omega
  have b : s.reg 2 + 0xffffffffffffffe8#64 = base s + 8 := by unfold base; change _ = s.reg 2 - 32 + 8; bv_omega
  have sp : u.reg 2 = s.reg 2 + 0xffffffffffffffe0#64 :=
    rep.reg 2 (.rop .add (.var 2) (.lit 0xffffffffffffffe0)) (by decide)
  rw [a, b] at mem
  exact ⟨rep.pc, rep.live, rep.reg 1 (.var 1) (by decide), sp.trans a, packed_after_stores s u mem⟩

private theorem exit_paths (s : State) :
    ∀ o ∈ exitPaths, o.2.Holds (entryEnv s) → ∀ u,
      o.1.Rep (entryEnv s) s.trace u → u.pc = s.reg Reg.ra ∧ u.mem = s.mem := by
  refine segment_paths (regs := []) (expected := [⟨none, [], .mvar 0, []⟩]) (by decide) ?_
  intro o ho u rep
  have eq := List.mem_singleton.mp ho
  subst o
  exact ⟨rep.pc, rep.mem⟩

theorem pack_correct (T : TokEnv) (a : Val × TokFp) (s : State) (he : Entry D fn.entry s)
    (pre : (sig.spec T).pre a s) :
    Exec code ((sig.spec T).perm a s) D (fun u => (sig.spec T).Done a s u ∧ Packed s u) s := by
  apply (Fn.check_sound_leaf fn code T checked rfl rfl a s he pre).refine_of_run
  intro u run
  obtain ⟨n, run⟩ := (run_gen (tr := s.trace) run).toN
  obtain ⟨v, _, ⟨pc, live, ra, sp, packed⟩, _, _, rest⟩ :=
    segment_refine (cuts := [(scratchPC, 1)]) (fuel := 3)
      (exploreSegment_eq_some (pc := fn.entry) (by decide)) he.pc he.live he.retAligned run
      (fun o ho cond v _ rep => pack_paths s o ho cond v rep)
  have inside : (traceMach v.trace).inD D v := by
    change D.mem v.pc ∧ v.exit = none
    exact ⟨pc ▸ (by decide : D.mem scratchPC), live⟩
  have instr : code.instr v.pc = some (.store .sd 2 0 16) := by rw [pc]; decide
  have footprint : instructionWrites code v = some (scratch s) := by
    simp [instructionWrites, instr, scratch, ea, sp] <;> rfl
  obtain ⟨w, _, step, frame, _, suffix⟩ := step_segment_frame inside footprint rest
  have saved : Packed s w :=
    frame.transport (packed_reads_only s) (buffer_misses_scratch s) packed
  have control : w.pc = epiloguePC ∧ w.exit = none ∧ w.reg 1 = s.reg 1 := by
    cases step with
    | exec _ hi _ hex =>
      rw [instr] at hi
      cases hi
      simp only [NoCompiler.exec] at hex
      split at hex
      · cases hex
        exact ⟨by rw [State.setPc_pc, pc]; rfl, live, ra⟩
      · cases hex
    | sys _ hi _ _ => rw [instr] at hi; cases hi
  obtain ⟨epc, elive, era⟩ := control
  obtain ⟨z, _, ⟨ret, mem⟩, _, _, finalRun⟩ :=
    segment_refine (cuts := []) (fuel := 2) (exploreSegment_eq_some (pc := epiloguePC) (by decide))
      epc elive (era ▸ he.retAligned) suffix (fun o ho cond z _ rep => exit_paths w o ho cond z rep)
  have eq : u = z := finalRun.final (fun h => he.ret (ret.trans era ▸ h.1))
  subst u
  change packedMem s z.mem
  rw [mem]
  exact saved

def packSpec (T : TokEnv) : Spec (Val × TokFp) :=
  (sig.spec T).refineReturn (fun _ => Packed)

theorem pack_verified (T : TokEnv) : VerifiedImg code D fn.entry (packSpec T) :=
  VerifiedImg.refine_return fun a s he pre =>
    (pack_correct T a s he pre).mono (fun _ h => ⟨h.1, fun _ => h.2⟩)

abbrev callerEntry : Word := 0x2018
abbrev callerDom : Dom := [(callerEntry, 4), (0x2000, 24)]

/-- The tail caller receives the packed words through the strengthened callee contract. -/
theorem caller_verified (T : TokEnv) : VerifiedImg code callerDom callerEntry (packSpec T) := by
  intro a s he pre
  let t := s.setPc fn.entry
  have sub : D.sub callerDom := Shared.Dom.sub_of_ranges (by decide)
  have ent : Entry D fn.entry t := ⟨rfl, he.live, fun h => he.ret (sub _ h), he.retAligned, he.sp⟩
  refine Reach.exec_step (i := .jal 0 0x1fffe8#21) (he.pc ▸ (by decide : callerDom.mem callerEntry))
    he.live (by rw [he.pc]; decide) trivial ?_
  have jump : NoCompiler.exec (.jal 0 0x1fffe8#21) s = some t := by
    have target : s.pc + BitVec.signExtend 64 0x1fffe8#21 = fn.entry := by rw [he.pc]; decide
    rw [NoCompiler.exec, target]
    rfl
  rw [jump, Reach.opt_some]
  refine (pack_verified T).call_with_write_frame a ent pre sub (Shared.Perm.le_refl _)
    (writes := ((packSpec T).perm a t).wr) (fun _ h => h) ?_
  intro u done _
  rcases done with ⟨live, pc, kept, old, packed⟩ | ⟨exited, policy⟩
  · exact .done ⟨Or.inl (fun h => he.ret (pc ▸ h)), Or.inl ⟨live, pc, kept, old, packed⟩⟩
  · exact .done ⟨Or.inr exited, Or.inr ⟨exited, policy⟩⟩

theorem caller_correct (T : TokEnv) (a : Val × TokFp) (s : State)
    (entry : Entry callerDom callerEntry s) (pre : (sig.spec T).pre a s) :
    Exec code ((sig.spec T).perm a s) callerDom
      (fun u => (sig.spec T).Done a s u ∧ Packed s u) s :=
  (caller_verified T a s entry pre).mono fun _ done => by
    rcases done with ⟨live, pc, kept, old, packed⟩ | ⟨_, impossible⟩
    · exact ⟨Or.inl ⟨live, pc, kept, old⟩, packed⟩
    · exact False.elim impossible

end Examples.PackCorrect
