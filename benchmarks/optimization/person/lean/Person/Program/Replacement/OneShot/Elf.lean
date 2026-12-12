import Person.Program.Replacement.OneShot.Basic
import NoCompiler.Core.RefineTrans
import NoCompiler.Deployment.RV64.Miss
open NoCompiler.ISA.RV64

/-!
# conv + requant in one step, from the files

`conv_rq_elf`: the original file (`elfO`) to the file with both changes (`Person.ConvHot.elfR`:
the rewritten program header, requant in place, the entry jump, the new segment). Two steps:
- H-phdr, conditional (`PhdrHypC`): the original runs from the file with only the program header
  entry rewritten (`elfP`) as from `elfO`, agreeing but for that entry (`Zp`);
- from `elfP` to `elfR`, `conv_rq_oneshot` (one simulation for conv and requant): the two files
  agree but for the changed bytes `Zall` (requant's 140 bytes, the jump's 4, the new segment's
  page).
Both are `CondTotalRefine`, which compose (`Core.CondTotalRefine.trans`).
-/

set_option maxRecDepth 200000

namespace Person.Program.Replacement.OneShot.Elf
open NoCompiler NoCompiler.Deployment NoCompiler.Rel NoCompiler.ISA.RV64.Rel.Replacement.Context
open NoCompiler.Deployment.RV64 NoCompiler.Deployment.RV64.Elf
open Person.Program.Original (imgL)
open Person.ConvHot (elfO elfP elf1 elf2 elfR rqBytes jumpBytes newSeg hs1 hs2 hsoff size2
  rqBytes_length jumpBytes_length)

/-- The changed bytes: requant's, the jump's, the new segment's page. -/
abbrev Zall (x : Word) : Prop :=
  inRegion 0x8dbf4 (0x8dbf4 + 140) x.toNat = true ∨ inRegion 0x8d3e8 0x8d3ec x.toNat = true ∨
    inRegion 0x10e000 0x10f000 x.toNat = true

/-- The rewritten program header entry. -/
abbrev Zp (x : Word) : Prop := inRegion 0x10238 (0x10238 + 56) x.toNat = true

theorem patch_okQ : patchOkB elfP Person.Program.Original.fo rqBytes.length 0x8dbf4 = true := by
  rw [rqBytes_length]; decide +kernel

theorem patch_okJ : patchOkB elf1 0x7c3e8 jumpBytes.length 0x8d3e8 = true := by
  rw [jumpBytes_length]; decide +kernel

theorem old_in_file : oldInFile elf2 0xf5000 = true := by
  unfold oldInFile; rw [size2]; decide +kernel

theorem newSeg_pages (x : Word) (h : x.toNat < 0x10e000 ∨ 0x10f000 ≤ x.toNat) :
    newSeg.pagesContain linux4K x.toNat = false := by
  have hp : (linux4K).size = 4096 := rfl
  simp only [newSeg, Segment.pagesContain, Segment.pageStart, Segment.pageEnd, Segment.endAddress,
    hp, decide_eq_false_iff_not]
  omega

theorem same_bytes (x : Word) (hx : ¬ Zall x) : elfP.byte x = elfR.byte x := by
  simp only [Zall, not_or, inRegion, decide_eq_true_eq] at hx
  have e1 : elfP.byte x = elf1.byte x :=
    byte_patch patch_okQ hs1 x (by rw [rqBytes_length]; omega)
  have e2 : elf1.byte x = elf2.byte x :=
    byte_patch patch_okJ hs2 x (by rw [jumpBytes_length]; omega)
  have e3 : elfR.byte x = elf2.byte x :=
    addSegment_byte_old hsoff old_in_file x (newSeg_pages x (by omega))
  exact e1.trans (e2.trans e3.symm)

/-- Rewriting the program header changes the Linux handoff's memory only in `Zp`. -/
theorem phdr_initial (inp : Linux.Input) (ch : LinuxRV64.Choice) (fp : NoCompiler.Reg → Word) :
    AgM Zp (initM elfO inp ch fp) (initM elfP inp ch fp) := by
  have hok : patchOkB elfO 0x238 Person.ConvHot.phdrBytes.length 0x10238 = true := by
    rw [Person.ConvHot.phdrBytes_length]; decide +kernel
  refine agm_initial ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ h => (h rfl).elim⟩,
    rfl⟩ rfl (patchElf_entry _ _ _).symm ?_ fp
  intro x hx
  apply byte_patch hok Person.ConvHot.hs0 x
  simpa only [Zp, inRegion, decide_eq_true_eq, Person.ConvHot.phdrBytes_length] using hx

/-- The ELF's program-header pointer and count occur in the legal handoff's auxiliary vector. -/
theorem phdr_aux {policy : Linux.Policy} {inp : Linux.Input} {ch : LinuxRV64.Choice}
    (h : Linux.Legal policy elfO inp ch.toLayout) :
    (3#64, 0x10040#64) ∈ Linux.auxEntries ch.toLayout ∧
      (5#64, 10#64) ∈ Linux.auxEntries ch.toLayout := by
  constructor
  · apply List.mem_append_left _ (h.hasRequiredAux _ ?_)
    exact List.mem_cons_self ..
  · apply List.mem_append_left _ (h.hasRequiredAux _ ?_)
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))

/-- The AT_PHDR and AT_PHNUM words occur in the startup stack's auxiliary vector. -/
theorem phdr_aux_bytes {policy : Linux.Policy} {inp : Linux.Input} {ch : LinuxRV64.Choice}
    (h : Linux.Legal policy elfO inp ch.toLayout) (fp : NoCompiler.Reg → Word)
    {entry : Word × Word} (which : entry = (3#64, 0x10040#64) ∨ entry = (5#64, 10#64)) :
    ∃ off, ∀ i (inside : i < (Linux.wordBytes entry.1 ++ Linux.wordBytes entry.2).length),
      (initM elfO inp ch fp).integer.mem
        (Linux.auxBase inp ch.toLayout + BitVec.ofNat 64 (off + i)) =
        (Linux.wordBytes entry.1 ++ Linux.wordBytes entry.2)[i] := by
  obtain ⟨pointer, count⟩ := phdr_aux h
  rcases which with rfl | rfl
  · exact Linux.auxEntryBytes h pointer
  · exact Linux.auxEntryBytes h count

private theorem tls_type_miss {i j : Nat} (hi : i ≤ 5) (hj : j < 4) :
    ¬ Zp (0x10040#64 + BitVec.ofNat 64 (56 * i) + BitVec.ofNat 64 j) := by
  have addr : (0x10040#64 + BitVec.ofNat 64 (56 * i) + BitVec.ofNat 64 j).toNat =
      0x10040 + 56 * i + j := by
    rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    change (((65600 + (56 * i) % 2^64) % 2^64) + j % 2^64) % 2^64 = _
    rw [Nat.mod_eq_of_lt (show 56 * i < 2^64 by omega),
      Nat.mod_eq_of_lt (show 65600 + 56 * i < 2^64 by omega),
      Nat.mod_eq_of_lt (show j < 2^64 by omega),
      Nat.mod_eq_of_lt (show 65600 + 56 * i + j < 2^64 by omega)]
  simp only [Zp, inRegion, decide_eq_true_eq, addr]
  omega

/-- The TLS search's header-type loads agree up to and including the TLS entry. -/
theorem tls_type_agree {s t : NoCompiler.ISA.RV64.Mixed.State} (ag : AgM Zp s t) {i : Nat} (hi : i ≤ 5) :
    NoCompiler.read32 s.integer.mem (0x10040#64 + BitVec.ofNat 64 (56 * i)) =
      NoCompiler.read32 t.integer.mem (0x10040#64 + BitVec.ofNat 64 (56 * i)) := by
  unfold NoCompiler.read32
  congr 1
  exact Machine.readLE_congr fun _ hj => agm_mem ag _ (tls_type_miss hi hj)

private theorem phdr_byte (a : Word)
    (h : elfO.segmentAt a = some ⟨0x10000, 0, 0x7241c, 0x7241c, 4⟩) :
    elfO.byte a = some (BitVec.ofNat 8
      ((if a.toNat - 0x10000 < 1000336
        then getP 17 Person.Program.Original.origTree (a.toNat - 0x10000) else none).getD 0).toNat) := by
  unfold Elf.byte
  rw [h]
  have hb : elfO.bytes = treeBytes 17 1000336 Person.Program.Original.origTree := rfl
  have hg : elfO.page = linux4K := rfl
  rw [hb, hg]
  simp only [Segment.pageStart, linux4K, Nat.reduceMod, Nat.reduceSub, Nat.zero_add,
    Nat.reduceBEq, bne, Bool.not_false, Bool.true_and, Bool.true_or, ite_true, treeBytes_get]

private theorem init_type (inp : Linux.Input) (ch : LinuxRV64.Choice)
    (fp : NoCompiler.Reg → Word) (a : Word) (k : Byte)
    (h0 : elfO.byte a = some k)
    (h1 : elfO.byte (a + 1#64) = some 0)
    (h2 : elfO.byte (a + 2#64) = some 0)
    (h3 : elfO.byte (a + 3#64) = some 0) :
    NoCompiler.read32 (initM elfO inp ch fp).integer.mem a = BitVec.ofNat 64 k.toNat := by
  change NoCompiler.read32 (Linux.memory elfO inp ch.toLayout) a = _
  simp only [NoCompiler.read32, Machine.readLE, Linux.memory, Elf.overlay, BitVec.ofNat_eq_ofNat,
    BitVec.add_assoc, BitVec.reduceAdd, h0, h1, h2, h3, Option.getD_some,
    BitVec.toNat_zero, Nat.mul_zero, Nat.add_zero]

/-- The sixth program header at both Linux handoffs has type `PT_TLS`. -/
theorem phdr_tls_initial (inp : Linux.Input) (ch : LinuxRV64.Choice) (fp : NoCompiler.Reg → Word) :
    NoCompiler.read32 (initM elfO inp ch fp).integer.mem 0x10158#64 = 7#64 ∧
    NoCompiler.read32 (initM elfP inp ch fp).integer.mem 0x10158#64 = 7#64 := by
  have original : NoCompiler.read32 (initM elfO inp ch fp).integer.mem 0x10158#64 = 7#64 := by
    apply init_type inp ch fp 0x10158#64 7#8
    all_goals rw [phdr_byte _ (by rfl)]; decide +kernel
  have same := tls_type_agree (phdr_initial inp ch fp) (i := 5) (by decide)
  change NoCompiler.read32 (initM elfO inp ch fp).integer.mem 0x10158#64 =
    NoCompiler.read32 (initM elfP inp ch fp).integer.mem 0x10158#64 at same
  exact ⟨original, same.symm.trans original⟩

/-- The ELF header fields read by the libc fallback when it sets the program-header pointer
    and count from `__ehdr_start`. -/
theorem phdr_fallback_initial (inp : Linux.Input) (ch : LinuxRV64.Choice)
    (fp : NoCompiler.Reg → Word) :
    ∀ e ∈ [elfO, elfP],
      Machine.readLE (initM e inp ch fp).integer.mem 0x10020#64 8 = 64 ∧
      Machine.readLE (initM e inp ch fp).integer.mem 0x10036#64 2 = 56 ∧
      Machine.readLE (initM e inp ch fp).integer.mem 0x10038#64 2 = 10 := by
  have loaded (a : Word) (b : Byte) (h : elfO.byte a = some b) :
      (initM elfO inp ch fp).integer.mem a = b := by
    change Linux.memory elfO inp ch.toLayout a = b
    simp [Linux.memory, Elf.overlay, h]
  have offsets : Machine.readLE (initM elfO inp ch fp).integer.mem 0x10020#64 8 = 64 ∧
      Machine.readLE (initM elfO inp ch fp).integer.mem 0x10036#64 2 = 56 ∧
      Machine.readLE (initM elfO inp ch fp).integer.mem 0x10038#64 2 = 10 := by
    have b20 := loaded 0x10020#64 64#8 (by rw [phdr_byte _ (by rfl)]; decide +kernel)
    have b21 := loaded 0x10021#64 0#8 (by rw [phdr_byte _ (by rfl)]; decide +kernel)
    have b22 := loaded 0x10022#64 0#8 (by rw [phdr_byte _ (by rfl)]; decide +kernel)
    have b23 := loaded 0x10023#64 0#8 (by rw [phdr_byte _ (by rfl)]; decide +kernel)
    have b24 := loaded 0x10024#64 0#8 (by rw [phdr_byte _ (by rfl)]; decide +kernel)
    have b25 := loaded 0x10025#64 0#8 (by rw [phdr_byte _ (by rfl)]; decide +kernel)
    have b26 := loaded 0x10026#64 0#8 (by rw [phdr_byte _ (by rfl)]; decide +kernel)
    have b27 := loaded 0x10027#64 0#8 (by rw [phdr_byte _ (by rfl)]; decide +kernel)
    have b36 := loaded 0x10036#64 56#8 (by rw [phdr_byte _ (by rfl)]; decide +kernel)
    have b37 := loaded 0x10037#64 0#8 (by rw [phdr_byte _ (by rfl)]; decide +kernel)
    have b38 := loaded 0x10038#64 10#8 (by rw [phdr_byte _ (by rfl)]; decide +kernel)
    have b39 := loaded 0x10039#64 0#8 (by rw [phdr_byte _ (by rfl)]; decide +kernel)
    simp [Machine.readLE, BitVec.reduceAdd, b20, b21, b22, b23, b24, b25, b26, b27,
      b36, b37, b38, b39]
  have unchanged (a : Word) (n : Nat) (bound : a.toNat + n ≤ 0x10238) :
      Machine.readLE (initM elfO inp ch fp).integer.mem a n =
        Machine.readLE (initM elfP inp ch fp).integer.mem a n := by
    apply Machine.readLE_congr
    intro i hi
    apply agm_mem (phdr_initial inp ch fp)
    simp only [Zp, inRegion, decide_eq_true_eq, BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (show i < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (show a.toNat + i < 2 ^ 64 by omega)]
    omega
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact offsets
  · rw [← unchanged 0x10020#64 8 (by decide), ← unchanged 0x10036#64 2 (by decide),
        ← unchanged 0x10038#64 2 (by decide)]
    exact offsets

open NoCompiler.ISA.RV64.Mixed (decodeFetched) in
open NoCompiler.Rel.Replacement (MissesRd) in
/-- The four instructions of the TLS search preserve agreement at a header up to
    the TLS entry. The index premise is needed at the load instruction. -/
theorem tls_scan_step {s t s' : NoCompiler.ISA.RV64.Mixed.State}
    (pc : s.integer.pc = 0xa0fd4#64 ∨ s.integer.pc = 0xa0fd8#64 ∨
      s.integer.pc = 0xa0fdc#64 ∨ s.integer.pc = 0xa0fde#64)
    (index : s.integer.pc = 0xa0fdc#64 → ∃ i ≤ 5,
      s.integer.reg 15 = 0x10040#64 + BitVec.ofNat 64 (56 * i))
    (step : NoCompiler.ISA.RV64.Mixed.Step imgL Perm.top s s') (ag : AgM Zp s t) :
    ∃ t', NoCompiler.ISA.RV64.Mixed.Step imgL Perm.top t t' ∧ AgM Zp s' t' := by
  have f0 : imgL.fetch 0xa0fd4#64 = some (.ordinary, 0x03878793#32) := by
    rw [Person.Program.Original.fetchL]; decide +kernel
  have f1 : imgL.fetch 0xa0fd8#64 = some (.ordinary, 0x12d7ff63#32) := by
    rw [Person.Program.Original.fetchL]; decide +kernel
  have f2 : imgL.fetch 0xa0fdc#64 = some (.compressed, 0x4398#32) := by
    rw [Person.Program.Original.fetchL]; decide +kernel
  have f3 : imgL.fetch 0xa0fde#64 = some (.ordinary, 0xfec71be3#32) := by
    rw [Person.Program.Original.fetchL]; decide +kernel
  refine step_congrM step rfl ?_ ag
  intro raw op fetch decoded event member
  cases event with
  | wr => trivial
  | rd a n =>
    obtain ⟨base, off, load, rfl⟩ := evs_rd member
    rcases pc with pc | pc | pc | pc
    all_goals rw [pc] at fetch
    all_goals first | rw [f0] at fetch | rw [f1] at fetch | rw [f2] at fetch | rw [f3] at fetch
    all_goals cases fetch
    all_goals
      first
      | (have effect := congrArg (Option.map loadBase) decoded
         change some none = some (loadBase op) at effect
         rw [load] at effect
         cases effect)
      | skip
    case rd.inr.inr.inl.refl =>
      have d : decodeFetched (.compressed, 0x4398#32) =
          some (.integer (.load .lw 14 15 0)) := by decide
      rw [d] at decoded
      cases decoded
      simp only [loadBase, LdOp.width, Option.some.injEq, Prod.mk.injEq] at load
      obtain ⟨rfl, rfl, rfl⟩ := load
      obtain ⟨i, hi, ri⟩ := index pc
      intro j hj
      simpa only [ea, ri, BitVec.reduceSignExtend, BitVec.add_zero] using tls_type_miss hi hj

/-- When the pointer is at the sixth header, its four 64-bit field loads preserve
    agreement, using the original instructions for the addresses and access widths. -/
theorem tls_field_step {s t s' : NoCompiler.ISA.RV64.Mixed.State}
    (pc : s.integer.pc = 0xa0fe6#64 ∨ s.integer.pc = 0xa0fe8#64 ∨
      s.integer.pc = 0xa0ff0#64 ∨ s.integer.pc = 0xa0ff4#64)
    (header : s.integer.reg 15 = 0x10158#64)
    (step : NoCompiler.ISA.RV64.Mixed.Step imgL Perm.top s s') (ag : AgM Zp s t) :
    ∃ t', NoCompiler.ISA.RV64.Mixed.Step imgL Perm.top t t' ∧ AgM Zp s' t' := by
  have f0 : imgL.fetch 0xa0fe6#64 = some (.compressed, 0x6b90#32) := by
    rw [Person.Program.Original.fetchL]; decide +kernel
  have f1 : imgL.fetch 0xa0fe8#64 = some (.ordinary, 0x0307bc03#32) := by
    rw [Person.Program.Original.fetchL]; decide +kernel
  have f2 : imgL.fetch 0xa0ff0#64 = some (.ordinary, 0x0287ba83#32) := by
    rw [Person.Program.Original.fetchL]; decide +kernel
  have f3 : imgL.fetch 0xa0ff4#64 = some (.ordinary, 0x0207bb03#32) := by
    rw [Person.Program.Original.fetchL]; decide +kernel
  have miss (a : Word) (lo : 0x10158 ≤ a.toNat) (hi : a.toNat ≤ 0x10188)
      {j : Nat} (hj : j < 8) : ¬ Zp (a + BitVec.ofNat 64 j) := by
    simp only [Zp, inRegion, decide_eq_true_eq, BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (show j < 2^64 by omega),
      Nat.mod_eq_of_lt (show a.toNat + j < 2^64 by omega)]
    omega
  refine step_congrM step rfl ?_ ag
  intro raw op fetch decoded event member
  cases event with
  | wr => trivial
  | rd a n =>
    obtain ⟨base, off, load, rfl⟩ := evs_rd member
    rcases pc with pc | pc | pc | pc
    all_goals rw [pc] at fetch
    all_goals first | rw [f0] at fetch | rw [f1] at fetch | rw [f2] at fetch | rw [f3] at fetch
    all_goals cases fetch
    all_goals
      first
      | (have d : NoCompiler.ISA.RV64.Mixed.decodeFetched (.compressed, 0x6b90#32) =
            some (.integer (.load .ld 12 15 16)) := by decide
         rw [d] at decoded)
      | (have d : NoCompiler.ISA.RV64.Mixed.decodeFetched (.ordinary, 0x0307bc03#32) =
            some (.integer (.load .ld 24 15 48)) := by decide
         rw [d] at decoded)
      | (have d : NoCompiler.ISA.RV64.Mixed.decodeFetched (.ordinary, 0x0287ba83#32) =
            some (.integer (.load .ld 21 15 40)) := by decide
         rw [d] at decoded)
      | (have d : NoCompiler.ISA.RV64.Mixed.decodeFetched (.ordinary, 0x0207bb03#32) =
            some (.integer (.load .ld 22 15 32)) := by decide
         rw [d] at decoded)
    all_goals cases decoded
    all_goals
      simp only [loadBase, LdOp.width, Option.some.injEq, Prod.mk.injEq] at load
      obtain ⟨rfl, rfl, rfl⟩ := load
      intro j hj
      rw [ea, header]
      exact miss _ (by decide) (by decide) hj

/-- States within the TLS header search whose type load reads at or before the TLS entry. -/
def InTlsScan (s : NoCompiler.ISA.RV64.Mixed.State) : Prop :=
  (s.integer.pc = 0xa0fd4#64 ∨ s.integer.pc = 0xa0fd8#64 ∨
    s.integer.pc = 0xa0fdc#64 ∨ s.integer.pc = 0xa0fde#64) ∧
  (s.integer.pc = 0xa0fdc#64 → ∃ i ≤ 5,
    s.integer.reg 15 = 0x10040#64 + BitVec.ofNat 64 (56 * i))

/-- An original run through the bounded header search is matched through its exit. -/
theorem tls_scan_run {s t s' : NoCompiler.ISA.RV64.Mixed.State}
    (run : Core.Run (NoCompiler.ISA.RV64.Mixed.Step imgL Perm.top) InTlsScan s s') (ag : AgM Zp s t) :
    ∃ t', Core.Run (NoCompiler.ISA.RV64.Mixed.Step imgL Perm.top) InTlsScan t t' ∧ AgM Zp s' t' := by
  have sameDomain {a b : NoCompiler.ISA.RV64.Mixed.State} (h : AgM Zp a b) :
      InTlsScan a ↔ InTlsScan b := by
    unfold InTlsScan
    rw [agm_pc h, agm_reg h 15]
  induction run generalizing t with
  | done outside => exact ⟨t, .done (fun hd => outside ((sameDomain ag).mpr hd)), ag⟩
  | step inside st _ ih =>
    obtain ⟨u, su, ag'⟩ := tls_scan_step inside.1 inside.2 st ag
    obtain ⟨t', rt, he⟩ := ih ag'
    exact ⟨t', .step ((sameDomain ag).mp inside) su rt, he⟩

/-- The process-level run through the TLS search preserves the same state agreement. -/
theorem tls_scan_runM {E : SysEnv} {s t s' : NoCompiler.ISA.RV64.Mixed.State}
    (run : Core.Run (stepM E imgL) InTlsScan s s') (ag : AgM Zp s t) :
    ∃ t', Core.Run (stepM E imgL) InTlsScan t t' ∧ AgM Zp s' t' := by
  have noEcall {u : NoCompiler.ISA.RV64.Mixed.State} (inside : InTlsScan u) :
      imgL.fetch u.integer.pc ≠ some (.ordinary, 0x00000073#32) := by
    rcases inside.1 with pc | pc | pc | pc
    all_goals rw [pc, Person.Program.Original.fetchL]; decide +kernel
  have hardware : Core.Run (NoCompiler.ISA.RV64.Mixed.Step imgL Perm.top) InTlsScan s s' := by
    clear ag
    induction run with
    | done outside => exact .done outside
    | step inside st _ ih =>
      rcases st with hw | sys
      · exact .step inside hw ih
      · exact absurd sys.1 (noEcall inside)
  obtain ⟨t', matched, agreed⟩ := tls_scan_run hardware ag
  refine ⟨t', ?_, agreed⟩
  clear agreed ag hardware run
  induction matched with
  | done outside => exact .done outside
  | step inside hw _ ih => exact .step inside (stepM_of_step hw) ih

/-- **H-phdr, conditional**: when the original terminates from `elfO`, it terminates from `elfP`
    (the rewritten program header entry), each result agreeing but for that entry. Weaker than
    `PhdrHyp` (no termination or safety of the original is implied). -/
def PhdrHypC (E : SysEnv) (o0 p0 : NoCompiler.ISA.RV64.Mixed.State) : Prop :=
  Core.CondTotalRefine (stepM E imgL) (stepM E imgL) (inP fullDom) (inP fullDom) (AgM Zp) o0 p0

theorem zall_below (y : Word) (h : Zall y) : y.toNat < 0x10f000 := by
  simp only [Zall, inRegion, decide_eq_true_eq] at h; omega

open Person.ConvHot (Dc Dq Dch Drc ec Prc FastEquiv)
open Person.Generated.HotPatch.ScansRequant (K S Xd Xr Xj)
open Person.RqFastL4 (fnL)

/-- **conv + requant, from the files**: for coupled Linux handoffs of the file with the rewritten
    program header (`elfP`) and the final file (`elfR`), and under the conditional H-phdr from the
    original's Linux handoff: when the original terminates from that handoff, the final file terminates, each
    result agreeing with an original result but for the program header entry (`Zp`) and, by the
    simulation's invariant, the changed bytes. Hypotheses as `conv_rq_oneshot`, at `elfP`'s start. -/
theorem conv_rq_elf (E : SysEnv) {inp inr : Linux.Input} {chP chR : LinuxRV64.Choice}
    (h : Linux.Coupled inp inr chP chR) (aux : chP.auxiliary = chR.auxiliary)
    (fp : NoCompiler.Reg → Word) (T : Typed.TokEnv)
    (Pt : (Word → Prop) → NoCompiler.ISA.RV64.State → Prop)
    (foot : NoCompiler.ISA.RV64.State → Word → Prop) (regs : NoCompiler.ISA.RV64.State → List NoCompiler.Reg)
    (hdead : deadOkXO imgL.fetch Dc Dq K Xd = true)
    (hstack : stackOk imgL.fetch Dc K S Xr Xj = true)
    (hno : ∀ pc, Dch.mem pc → noEcall imgL.fetch pc = true)
    (hK0 : K.lookup ec = none) (hS0 : S.lookup ec = none)
    (hK1 : ∀ x : NoCompiler.Reg, x ≠ 0 → vAt K 0x8d3ec#64 (some x) = true →
      x ∈ Person.ConvGuard.certAlI.outs)
    (hS1 : ∀ (s : NoCompiler.ISA.RV64.State) (x : Word), (NoCompiler.ISA.RV64.Spec.stackRegion s 104).mem x →
      inWin (wAt S 0x8d3ec#64) ((Person.ConvGuard.stepA s).reg Reg.sp) x)
    (hfast : FastEquiv E imgL Person.ConvHot.imgR fullDom (initM elfP inp chP fp) Zall K S
      (Prc Pt))
    (hspPt : ∀ s, Pt Zall s → Person.ConvGuard.SpHigh s)
        (hdyn : DynHyp E imgL fullDom (initM elfP inp chP fp) (regionDL fnL []) fnL.entry)
    (hcall : CallHyp E imgL fullDom (initM elfP inp chP fp) (regionDL fnL []) fnL.entry
      Person.Generated.Scan.Hyps.callSites)
    (hcallsp : CallSpHyp E imgL fullDom (initM elfP inp chP fp) Person.Generated.Scan.Hyps.callSites)
    (hpre : PreHyp E imgL fullDom (initM elfP inp chP fp) fnL T)
    (hcfic : CfiHyp E imgL fullDom (initM elfP inp chP fp) Dc ec)
    (hcallc : CallHyp E imgL fullDom (initM elfP inp chP fp) Dc ec Person.Program.Replacement.NoReenter.convCalls)
    (hentryc : EntryHypE E imgL fullDom (initM elfP inp chP fp) Dc ec (Prc Pt) Zall)
    (hmiss : MissHypM E imgL fullDom (initM elfP inp chP fp) [] Zall)
    (hjump : DeadJumpHyp E imgL fullDom (initM elfP inp chP fp) K Xd)
    (hrd : DeadStackReadHyp E imgL fullDom (initM elfP inp chP fp) S Xr)
    (hjs : DeadStackJumpHyp E imgL fullDom (initM elfP inp chP fp) S Xj)
    (hloc : EnvRegs E foot regs)
    (hsm : SysMissHyp E imgL fullDom (initM elfP inp chP fp) foot Zall)
    (hsd : SysDeadHyp E imgL fullDom (initM elfP inp chP fp) regs K)
    (hss : SysStackHyp E imgL fullDom (initM elfP inp chP fp) foot S)
    (hphdr : PhdrHypC E (initM elfO inp chP fp) (initM elfP inp chP fp)) :
    ∃ gs : List (SegW E imgL Person.ConvHot.imgR fullDom (initM elfP inp chP fp) Zall K S),
      Core.CondTotalRefine (stepM E imgL) (stepM E Person.ConvHot.imgR) (inP fullDom)
        (inP fullDom)
        (fun o r => ∃ l, AgM Zp o l ∧
          InvMW E imgL fullDom (initM elfP inp chP fp) Zall K S gs l r)
        (initM elfO inp chP fp) (initM elfR inr chR fp) := by
  have hadd : ∀ (e : Elf) (so : Nat) (c : List UInt8) (g : Segment),
      (addSegment e so c g).entry = e.entry := fun _ _ _ _ => rfl
  have hent : elfP.entry = elfR.entry := by
    unfold elfR elf2 elf1
    rw [hadd, patchElf_entry, patchElf_entry]
  obtain ⟨gs, hr⟩ := Person.Program.Replacement.OneShot.Basic.conv_rq_oneshot E (initM elfP inp chP fp) rfl
    (initM elfR inr chR fp) Zall T Pt foot regs hdead hstack hno hK0 hS0 hK1 hS1 hfast
    zall_below hspPt (agm_initial h aux hent same_bytes fp) hdyn hcall hcallsp hpre hcfic hcallc
    hentryc hmiss hjump hrd hjs hloc hsm hsd hss
  unfold PhdrHypC at hphdr
  exact ⟨gs, Core.CondTotalRefine.trans (o1 := AgM Zp) hphdr hr⟩

end Person.Program.Replacement.OneShot.Elf
