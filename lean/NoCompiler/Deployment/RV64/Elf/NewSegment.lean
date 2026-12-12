import NoCompiler.Deployment.RV64.Elf.Basic
open NoCompiler.ISA.RV64

/-!
# A code image over `.text` and a new segment

When no unused text holds an out-of-place candidate, `nocompiler-rel` places it in a new
executable segment above the others (crates/nocompiler-rel/src/l4gen/place.rs, `new_segment`). The
mixed machine fetches from one contiguous image (`NoCompiler.ISA.RV64.Mixed.Image`). `joinImage` puts the `.text`
bytes at `base`, then `0xff` bytes up to the new segment's address, then its bytes. A halfword
`0xffff` fetches nothing (`low % 32 = 31`), so no pc between the two parts has an instruction, as
on the machine, where those pages are not executable.

- `joinImage_get`: the image's bytes, part by part.
- `fetch_gap`: no fetch at a pc whose first halfword lies in the gap.
- `joinImage_loaded`: the image's two parts are loaded (`ImageLoaded` of each `textImage`) when the
  ELF maps them; the gap is not claimed to be in memory.
-/

namespace NoCompiler.Deployment.RV64.Elf
open NoCompiler.Rel
open NoCompiler NoCompiler.Deployment NoCompiler.Deployment.RV64
open NoCompiler.ISA.RV64.Rel.Replacement.Context (SysEnv)

/-- The byte filling the gap: `0xffff` is no instruction. -/
def gapByte : Byte := 0xff#8

/-- `.text` (`n` bytes at file offset `off`, at `base`), `0xff` up to `vaddr`, then the new
    segment (`sn` bytes at file offset `soff`). -/
def joinImage (b : ByteArray) (base : Word) (off n : Nat) (vaddr : Word) (soff sn : Nat) :
    NoCompiler.ISA.RV64.Mixed.Image :=
  ⟨base, ((textImage b base off n).bytes ++
    Array.replicate (vaddr.toNat - base.toNat - n) gapByte) ++ (textImage b vaddr soff sn).bytes⟩

theorem joinImage_get (b : ByteArray) (base : Word) (off n : Nat) (vaddr : Word) (soff sn : Nat)
    (ht : off + n ≤ b.size) (hs : soff + sn ≤ b.size) (hgap : n ≤ vaddr.toNat - base.toNat)
    (i : Nat) :
    (joinImage b base off n vaddr soff sn).bytes[i]? =
      if i < n then (textImage b base off n).bytes[i]?
      else if i < vaddr.toNat - base.toNat then some gapByte
      else (textImage b vaddr soff sn).bytes[i - (vaddr.toNat - base.toNat)]? := by
  have hn := textImage_size b base off n ht
  have hV : n + (vaddr.toNat - base.toNat - n) = vaddr.toNat - base.toNat := by omega
  simp only [joinImage]
  rw [Array.getElem?_append, Array.size_append, Array.size_replicate, hn, hV]
  by_cases h1 : i < n
  · simp only [h1, if_true, show i < vaddr.toNat - base.toNat by omega]
    rw [Array.getElem?_append, hn, if_pos h1]
  · simp only [h1, if_false]
    by_cases h2 : i < vaddr.toNat - base.toNat
    · simp only [h2, if_true]
      rw [Array.getElem?_append, hn, if_neg h1, Array.getElem?_replicate, if_pos (by omega)]
    · simp only [h2, if_false]

/-- **No fetch in the gap**: a pc whose halfword lies between the two parts fetches nothing. -/
theorem fetch_gap (b : ByteArray) (base : Word) (off n : Nat) (vaddr : Word) (soff sn : Nat)
    (ht : off + n ≤ b.size) (hs : soff + sn ≤ b.size) (hgap : n ≤ vaddr.toNat - base.toNat)
    (pc : Word) (hb : ¬ pc < base)
    (h1 : n ≤ (pc - base).toNat) (h2 : (pc - base).toNat + 2 ≤ vaddr.toNat - base.toNat) :
    (joinImage b base off n vaddr soff sn).fetch pc = none := by
  have g0 := joinImage_get b base off n vaddr soff sn ht hs hgap (pc - base).toNat
  have g1 := joinImage_get b base off n vaddr soff sn ht hs hgap ((pc - base).toNat + 1)
  rw [if_neg (by omega), if_pos (by omega)] at g0 g1
  have hbase : (joinImage b base off n vaddr soff sn).base = base := rfl
  unfold NoCompiler.ISA.RV64.Mixed.Image.fetch
  rw [hbase]
  split
  · rfl
  · simp only [g0, g1, Option.bind_eq_bind, Option.bind_some, gapByte]
    rw [if_neg (by decide), if_pos (by decide)]

/-- **The two parts are loaded**: the Linux loader maps both cuts of the file. -/
theorem joinImage_loaded {elf : Elf} {s : NoCompiler.ISA.RV64.Mixed.State} {base vaddr : Word} {off n soff sn : Nat}
    (ht : ImageLoaded (textImage elf.bytes base off n) s)
    (hs : ImageLoaded (textImage elf.bytes vaddr soff sn) s) :
    ImageLoaded (textImage elf.bytes base off n) s ∧ ImageLoaded (textImage elf.bytes vaddr soff sn) s :=
  ⟨ht, hs⟩


/-! ## The file with a new segment -/

/-- `elf` with `code` appended at file offset `soff` (zero padding before it) and the segment `seg`
    mapped after the others (`segmentAt` finds it first). Entry, phdr and phnum stay: the file's
    `PT_NOTE` header becomes `seg`'s `PT_LOAD` (`l4gen/place.rs`, `write_new_segment`), which the
    header bytes patch (`patchElf`) records. -/
def addSegment (elf : Elf) (soff : Nat) (code : List UInt8) (seg : Segment) : Elf :=
  { elf with
    bytes := ⟨(elf.bytes.data.toList ++ List.replicate (soff - elf.bytes.size) 0 ++ code).toArray⟩
    segments := elf.segments ++ [seg] }

theorem addSegment_get (elf : Elf) (soff : Nat) (code : List UInt8) (seg : Segment)
    (hs : elf.bytes.size ≤ soff) (i : Nat) :
    (addSegment elf soff code seg).bytes.data[i]? =
      if i < elf.bytes.size then elf.bytes.data[i]?
      else if i < soff then some 0 else code[i - soff]? := by
  have hl : elf.bytes.data.toList.length = elf.bytes.size :=
    (by simp : elf.bytes.data.toList.length = elf.bytes.data.size).trans rfl
  show (elf.bytes.data.toList ++ List.replicate (soff - elf.bytes.size) 0 ++ code).toArray[i]? = _
  rw [List.getElem?_toArray, List.getElem?_append, List.length_append, List.length_replicate, hl,
    List.getElem?_append, hl]
  by_cases h1 : i < elf.bytes.size
  · rw [if_pos (by omega), if_pos h1, if_pos h1, Array.getElem?_toList]
  · rw [if_neg h1]
    by_cases h2 : i < soff
    · rw [if_pos (by omega), if_neg h1, List.getElem?_replicate, if_pos (by omega), if_pos h2]
    · rw [if_neg (by omega), show elf.bytes.size + (soff - elf.bytes.size) = soff by omega]
      simp only [h1, h2, if_false]

theorem addSegment_size (elf : Elf) (soff : Nat) (code : List UInt8) (seg : Segment)
    (hs : elf.bytes.size ≤ soff) : (addSegment elf soff code seg).bytes.size = soff + code.length := by
  show (elf.bytes.data.toList ++ List.replicate (soff - elf.bytes.size) 0 ++ code).toArray.size = _
  have hl : elf.bytes.data.toList.length = elf.bytes.size :=
    (by simp : elf.bytes.data.toList.length = elf.bytes.data.size).trans rfl
  simp only [List.size_toArray, List.length_append, List.length_replicate, hl]
  omega

/-- Outside the new segment's pages the old mapping is found. -/
theorem addSegment_segmentAt_old (elf : Elf) (soff : Nat) (code : List UInt8) (seg : Segment)
    (x : Word) (hx : seg.pagesContain elf.page x.toNat = false) :
    (addSegment elf soff code seg).segmentAt x = elf.segmentAt x := by
  simp only [Elf.segmentAt, addSegment, List.reverse_append, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.singleton_append, List.find?_cons, hx]

/-- Inside the new segment's pages the new segment is found. -/
theorem addSegment_segmentAt_new (elf : Elf) (soff : Nat) (code : List UInt8) (seg : Segment)
    (x : Word) (hx : seg.pagesContain elf.page x.toNat = true) :
    (addSegment elf soff code seg).segmentAt x = some seg := by
  simp only [Elf.segmentAt, addSegment, List.reverse_append, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.singleton_append, List.find?_cons, hx]

/-- No old segment reads an appended byte: a segment whose file bytes cover its memory reads
    its pages' bytes, which end before `soff` (past the old file's end they are the zero padding,
    as the loader reads zeros there); one with a bss reads only its file bytes, in the old file. -/
def oldInFile (elf : Elf) (soff : Nat) : Bool :=
  elf.segments.all fun s =>
    if s.fileSize == s.memorySize then
      decide (s.fileOffset - s.address % elf.page.size + (s.pageEnd elf.page - s.pageStart elf.page)
        ≤ soff)
    else decide (s.fileOffset + s.fileSize ≤ elf.bytes.size)

/-- **The old bytes stay**: outside the new segment's pages the file with the new segment maps
    what the old one did. -/
theorem addSegment_byte_old {elf : Elf} {soff : Nat} {code : List UInt8} {seg : Segment}
    (hs : elf.bytes.size ≤ soff) (hin : oldInFile elf soff = true) (x : Word)
    (hx : seg.pagesContain elf.page x.toNat = false) :
    (addSegment elf soff code seg).byte x = elf.byte x := by
  unfold Elf.byte
  rw [addSegment_segmentAt_old elf soff code seg x hx]
  cases hsx : elf.segmentAt x with
  | none => rfl
  | some t =>
    have hmem : t ∈ elf.segments := List.mem_reverse.mp (List.mem_of_find?_eq_some hsx)
    have hc := List.find?_some hsx
    simp only [Segment.pagesContain, decide_eq_true_eq] at hc
    have h1 := List.all_eq_true.mp hin t hmem
    have hpg : (addSegment elf soff code seg).page = elf.page := rfl
    simp only [hpg]
    split
    · rename_i hrd
      congr 2
      rw [addSegment_get elf soff code seg hs]
      split
      · rfl
      · split
        · rename_i hge _
          rw [Array.getElem?_eq_none (by show elf.bytes.size ≤ _; omega)]
          rfl
        · exfalso
          rename_i hge hge2
          simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.or_eq_true, beq_iff_eq,
            decide_eq_true_eq] at hrd
          by_cases hfm : t.fileSize = t.memorySize
          · simp only [hfm, beq_self_eq_true, if_true, decide_eq_true_eq] at h1
            have := hc.1; have := hc.2; omega
          · simp only [show (t.fileSize == t.memorySize) = false by simpa using hfm,
              Bool.false_eq_true, if_false, decide_eq_true_eq] at h1
            rcases hrd.2 with h | h
            · exact hfm h
            · omega
    · rfl

/-- **The new segment maps the appended code**: a page-aligned segment `⟨vaddr, soff, n, n, f⟩`
    with `n` the code's length maps byte `k < n` of the code at `vaddr + k`. -/
theorem addSegment_byte_new {elf : Elf} {soff vaddr : Nat} {code : List UInt8} {f : Nat}
    (hs : elf.bytes.size ≤ soff) (hal : vaddr % elf.page.size = 0) (hn : code.length ≠ 0)
    {k : Nat} (hk : k < code.length) (hw : vaddr + code.length ≤ 2 ^ 64) :
    (addSegment elf soff code ⟨vaddr, soff, code.length, code.length, f⟩).byte
        (BitVec.ofNat 64 (vaddr + k)) = (code[k]?).map toByte := by
  have hx : (BitVec.ofNat 64 (vaddr + k)).toNat = vaddr + k := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have hpc : Segment.pagesContain ⟨vaddr, soff, code.length, code.length, f⟩ elf.page
      (BitVec.ofNat 64 (vaddr + k)).toNat = true := by
    simp only [Segment.pagesContain, Segment.pageStart, Segment.pageEnd, Segment.endAddress, hx,
      hal, decide_eq_true_eq]
    omega
  unfold Elf.byte
  rw [addSegment_segmentAt_new elf soff code _ _ hpc]
  have hpg : (addSegment elf soff code ⟨vaddr, soff, code.length, code.length, f⟩).page =
    elf.page := rfl
  simp only [hpg, Segment.pageStart, hal, hx, Nat.sub_zero, bne_iff_ne, ne_eq, beq_self_eq_true,
    or_true, and_true, hn, not_false_eq_true, if_true]
  have hne : (code.length != 0) = true := by simpa using hn
  rw [if_pos (by rw [hne]; rfl), show soff + (vaddr + k - vaddr) = soff + k by omega,
    addSegment_get elf soff code _ hs, if_neg (by omega), if_neg (by omega),
    show soff + k - soff = k by omega, List.getElem?_eq_getElem hk]
  rfl




/-- The new segment's bytes, cut from the file, are what it maps (`imageLoaded_of`). -/
theorem addSegment_image_byte {elf : Elf} {soff vaddr : Nat} {code : List UInt8} {f : Nat}
    (hs : elf.bytes.size ≤ soff) (hal : vaddr % elf.page.size = 0) (hn : code.length ≠ 0)
    (hw : vaddr + code.length ≤ 2 ^ 64) {i : Nat} (hi : i < code.length) :
    (addSegment elf soff code ⟨vaddr, soff, code.length, code.length, f⟩).byte
        (BitVec.ofNat 64 vaddr + BitVec.ofNat 64 i) =
      (textImage (addSegment elf soff code ⟨vaddr, soff, code.length, code.length, f⟩).bytes
        (BitVec.ofNat 64 vaddr) soff code.length).bytes[i]? := by
  rw [show BitVec.ofNat 64 vaddr + BitVec.ofNat 64 i = BitVec.ofNat 64 (vaddr + i) by
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega,
    addSegment_byte_new hs hal hn hi hw, textImage_get, if_pos hi, addSegment_get _ _ _ _ hs,
    if_neg (by omega), if_neg (by omega), show soff + i - soff = i by omega]

/-! ## Fetching outside the domain -/

/-- **The two images fetch the same outside the new segment's part**: `g` (the original's text
    reader, `h`'s bytes below `TS`, nothing above) and `h` (`.text`, then `0xff` up to `V`, then
    the segment, nothing past `V + SL`) fetch the same at every pc outside `[V, V + SL)` (offsets
    from `base`); the text's last halfword, where a fetch could cross into the gap, is checked. -/
theorem fetchG_join {g h : Nat → Option Byte} {base : Word} {TS V SL : Nat}
    (hbase : base.toNat % 2 = 0) (hTS : TS % 2 = 0) (hV : V % 2 = 0) (hTV : TS ≤ V) (hTS2 : 2 ≤ TS)
    (hgL : ∀ j, TS ≤ j → g j = none)
    (hgap : ∀ j, TS ≤ j → j < V → h j = some gapByte)
    (hend : ∀ j, V + SL ≤ j → h j = none)
    (hin : ∀ j, j < TS → g j = h j)
    (hlast : ∀ pc : Word, (pc - base).toNat = TS - 2 → fetchG g base pc = fetchG h base pc)
    (pc : Word) (hpc : ¬ (V ≤ (pc - base).toNat ∧ (pc - base).toNat < V + SL)) :
    fetchG g base pc = fetchG h base pc := by
  by_cases hl : (pc - base).toNat = TS - 2
  · exact hlast pc hl
  unfold fetchG
  split
  · rfl
  rename_i hc
  have hc' : aligned pc 2 ∧ ¬ pc < base := by simpa [Bool.or_eq_true] using hc
  have hal : (pc - base).toNat % 2 = 0 := by
    have h1 : pc.toNat % 2 = 0 := hc'.1
    have h2 := hc'.2
    rw [BitVec.lt_def] at h2
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; omega)]
    omega
  dsimp only
  generalize (pc - base).toNat = i at hl hal hpc ⊢
  by_cases hlow : i + 4 ≤ TS
  · rw [hin i (by omega), hin (i + 1) (by omega), hin (i + 2) (by omega), hin (i + 3) (by omega)]
  · have hi : TS ≤ i := by omega
    rw [hgL i hi]
    by_cases hg : i < V
    · rw [hgap i hi hg, hgap (i + 1) (by omega) (by omega)]
      simp only [Option.bind_eq_bind, Option.bind_some, Option.bind_none, gapByte]
      rw [if_neg (by decide), if_pos (by decide)]
    · rw [hend i (by omega)]
      rfl

/-! ## The program header the original reads -/

/-- **Refinement composes**: the original against the original with its program header entry
    rewritten (`PhdrHyp`), then that against the candidate. -/
theorem totalRefine_trans {σ : Type} {stepA stepB stepC : σ → σ → Prop} {inA inB inC : σ → Prop}
    {o1 o2 : σ → σ → Prop} {a0 b0 c0 : σ}
    (h1 : Core.TotalRefine stepA stepB inA inB o1 a0 b0)
    (h2 : Core.TotalRefine stepB stepC inB inC o2 b0 c0) :
    Core.TotalRefine stepA stepC inA inC (fun a c => ∃ b, o1 a b ∧ o2 b c) a0 c0 :=
  ⟨fun c rc => by
    obtain ⟨b, rb, ob⟩ := h2.1 c rc
    obtain ⟨a, ra, oa⟩ := h1.1 b rb
    exact ⟨a, ra, b, oa, ob⟩,
   fun ea => h2.2 (h1.2 ea)⟩

/-- **H-phdr** (an environment hypothesis): the original's process started from `elfL` with its
    program header entry rewritten (`elfP`: the `PT_NOTE` that became the new segment's `PT_LOAD`)
    runs as from `elfL`. Static glibc reads every entry's `p_type` (`__libc_setup_tls`,
    `_dl_non_dynamic_init`) and compares it with types other than `PT_NOTE` and `PT_LOAD`; no scan
    of the image checks this (the loop reads through `AT_PHDR`). The final states agree but for
    memory in `Zp`, the rewritten entry. The code images may differ there too (`img` from the
    rewritten file: a file whose program headers lie in its executable segment). -/
def PhdrHyp (E : SysEnv) (imgO img : NoCompiler.ISA.RV64.Mixed.Image) (Zp : Word → Prop)
    (o0 p0 : NoCompiler.ISA.RV64.Mixed.State) : Prop :=
  Core.TotalRefine (stepM E imgO) (stepM E img) (inP fullDom) (inP fullDom) (AgM Zp) o0 p0

end NoCompiler.Deployment.RV64.Elf
