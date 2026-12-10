import NoCompiler.Typed.Checker.Soundness
import NoCompiler.Tactic.SegmentVC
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

private def scratchAddress (sp : Tm) : Tm := .rop .add sp (.lit 16)

-- The second case of the checker's region-separation query orders the packed
-- range before scratch, and requires both relevant address additions not to wrap.
private def scratchFacts : List Tm :=
  let savedSP := Tm.rop .sub (.var 2) (.lit 16)
  (disjLits (.hv false 2) savedSP 16 8)[1]!

private def beforeAllocation (r : Nat) : Tm :=
  if r = 2 then .rop .add (.var 2) (.lit 32) else .var r

private abbrev scratchPC : Word := 0x200c
private abbrev epiloguePC : Word := 0x2010

set_option maxRecDepth 3000 in
private theorem scratchFacts_checked : uniCheck false fn scratchPC scratchFacts = true := by decide

private theorem scratch_separated :
    disjointFootprints Path.lookup (pointSeed beforeAllocation scratchFacts)
      [(.var 2, 16)] [(scratchAddress (.var 2), 8)] = true := by decide

private def pairWrites (s : State) : Footprint := [⟨base s + 8, 8⟩, ⟨base s, 8⟩]
def packWrites (s : State) : Footprint := scratch s ++ pairWrites s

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

private theorem pack_effects (T : TokEnv) (a : Val × TokFp) (s : State) (he : Entry D fn.entry s)
    (pre : (sig.spec T).pre a s) :
    Exec code ((sig.spec T).perm a s) D
      (fun u => (sig.spec T).Done a s u ∧ Packed s u ∧ WriteFrame (packWrites s) s u) s := by
  have points := pointsHold_of_check checked rfl rfl
    (fun k hk => fn.pcOf_mem (check_struct checked) hk) he pre
  apply (Fn.check_sound_leaf fn code T checked rfl rfl a s he pre).refine_of_run
  intro final run
  obtain ⟨n, counted⟩ := (run_gen (tr := s.trace) run).toN
  obtain ⟨v, _, ⟨vpc, vlive, vra, vsp, packed, written⟩, path, _, rest⟩ :=
    consume_segment (Post := fun v => v.pc = scratchPC ∧ v.exit = none ∧ v.reg 1 = s.reg 1 ∧
        v.reg 2 = base s ∧ Packed s v ∧ WriteFrame (pairWrites s) s v)
      (cuts := [(scratchPC, 1)]) (fuel := 3)
      [1, 2] (by decide) he.pc he.live he.retAligned counted (by
        segment_vcs
        have a : s.reg 2 + 0xffffffffffffffe0#64 = base s := by unfold base; change _ = s.reg 2 - 32; bv_omega
        have b : s.reg 2 + 0xffffffffffffffe8#64 = base s + 8 := by unfold base; change _ = s.reg 2 - 32 + 8; bv_omega
        change u.mem = writeLE (writeLE s.mem (s.reg 2 + 0xffffffffffffffe0#64)
          (s.reg 10).toNat 8) (s.reg 2 + 0xffffffffffffffe8#64) (s.reg 11).toNat 8 at mem
        rw [a, b] at mem
        change WriteFrame [⟨s.reg 2 + 0xffffffffffffffe8#64, 8⟩,
          ⟨s.reg 2 + 0xffffffffffffffe0#64, 8⟩] s u at frame
        rw [a, b] at frame
        exact ⟨pc, live, r0, r1.trans a, packed_after_stores s u mem, frame⟩)
  have facts := pointSeed_of_point points path (check_struct checked) vpc vlive
    (side := false) (entry := beforeAllocation) (facts := scratchFacts) scratchFacts_checked (by decide)
    (by
      intro t ht r hr
      have reg : r = 2 := by
        simp only [scratchFacts, disjLits, List.getElem!_cons_succ, List.getElem!_cons_zero,
          List.mem_cons, List.not_mem_nil, or_false] at ht
        rcases ht with rfl | rfl | rfl <;> simp [tmVars] at hr <;> exact hr
      subst r
      refine ⟨rfl, ?_⟩
      change v.reg 2 + 32 = s.reg 2
      rw [vsp]
      unfold base
      change s.reg 2 - 32 + 32 = s.reg 2
      bv_omega)
  have disjoint : Footprint.Disjoint (buffer s) (scratch s) := by
    have separated := disjointFootprints_sound lookup_sound facts scratch_separated
    change Footprint.Disjoint [⟨v.reg 2, 16⟩] [⟨v.reg 2 + 16, 8⟩] at separated
    simpa only [vsp, buffer, scratch] using separated
  obtain ⟨w, _, ⟨wpc, wlive, wra, saved, totalFrame⟩, _, _, suffix⟩ :=
    consume_segment (Post := fun w => w.pc = epiloguePC ∧ w.exit = none ∧
        w.reg 1 = s.reg 1 ∧ Packed s w ∧ WriteFrame (packWrites s) s w)
      (cuts := [(epiloguePC, 1)]) (fuel := 1)
      [1] (by decide) vpc vlive (vra ▸ he.retAligned) rest (by
        segment_vcs
        change WriteFrame [⟨v.reg 2 + 16, 8⟩] v u at frame
        rw [vsp] at frame
        exact ⟨pc, live, r0.trans vra, written.after_cut frame (packed_reads_only s) disjoint packed⟩)
  obtain ⟨z, _, ⟨ret, same⟩, _, _, finalRun⟩ :=
    consume_segment (Post := fun z => z.pc = w.reg 1 ∧ z.mem = w.mem)
      (cuts := []) (fuel := 2) [] (by decide) wpc wlive (wra ▸ he.retAligned) suffix (by
        segment_vcs
        exact ⟨pc, mem⟩)
  have eq : final = z := finalRun.final (fun h => he.ret (ret.trans wra ▸ h.1))
  subst final
  exact ⟨(show packedMem s z.mem from same.symm ▸ saved),
    fun x outside => (congrFun same x).trans (totalFrame x outside)⟩

theorem pack_correct (T : TokEnv) (a : Val × TokFp) (s : State) (he : Entry D fn.entry s)
    (pre : (sig.spec T).pre a s) :
    Exec code ((sig.spec T).perm a s) D (fun u => (sig.spec T).Done a s u ∧ Packed s u) s :=
  (pack_effects T a s he pre).mono (fun _ h => ⟨h.1, h.2.1⟩)

def packSpec (T : TokEnv) : Spec (Val × TokFp) :=
  (sig.spec T).refineReturn (fun _ => Packed)

theorem pack_verified (T : TokEnv) : VerifiedImg code D fn.entry (packSpec T) :=
  VerifiedImg.refine_return fun a s he pre =>
    (pack_correct T a s he pre).mono (fun _ h => ⟨h.1, fun _ => h.2⟩)

abbrev callerEntry : Word := 0x2018
abbrev callerDom : Dom := [(callerEntry, 4), (0x2000, 24)]

/-- The tail caller receives the packed words through the strengthened callee contract. -/
def effectSpec (T : TokEnv) : Spec (Val × TokFp) :=
  (sig.spec T).refineReturn (fun _ s u => Packed s u ∧ WriteFrame (packWrites s) s u)

theorem effects_verified (T : TokEnv) : VerifiedImg code D fn.entry (effectSpec T) :=
  VerifiedImg.refine_return fun a s he pre =>
    (pack_effects T a s he pre).mono (fun _ h => ⟨h.1, fun _ => h.2⟩)

theorem caller_effects (T : TokEnv) : VerifiedImg code callerDom callerEntry (effectSpec T) := by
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
  refine VerifiedImg.call_with_return_frame (sp := sig.spec T) (Post := fun _ => Packed)
    (writes := packWrites) (effects_verified T) a ent pre sub (Shared.Perm.le_refl _) ?_ ?_
  · intro u live pc kept old packed narrow
    exact .done ⟨Or.inl (fun h => he.ret (pc ▸ h)), Or.inl ⟨live, pc, kept, old, packed, narrow⟩⟩
  · intro u exited policy _
    exact .done ⟨Or.inr exited, Or.inr ⟨exited, policy⟩⟩

theorem caller_verified (T : TokEnv) : VerifiedImg code callerDom callerEntry (packSpec T) := by
  intro a s entry pre
  exact (caller_effects T a s entry pre).mono fun _ done => by
    rcases done with ⟨live, pc, kept, old, packed, _⟩ | exited
    · exact Or.inl ⟨live, pc, kept, old, packed⟩
    · exact Or.inr exited

theorem caller_correct (T : TokEnv) (a : Val × TokFp) (s : State)
    (entry : Entry callerDom callerEntry s) (pre : (sig.spec T).pre a s) :
    Exec code ((sig.spec T).perm a s) callerDom
      (fun u => (sig.spec T).Done a s u ∧ Packed s u) s :=
  (caller_verified T a s entry pre).mono fun _ done => by
    rcases done with ⟨live, pc, kept, old, packed⟩ | ⟨_, impossible⟩
    · exact ⟨Or.inl ⟨live, pc, kept, old⟩, packed⟩
    · exact False.elim impossible

end Examples.PackCorrect
