import NoCompiler.Deployment.Binding

/-!
A partial view of an ELF file, for binding proofs to large executables.

`Deployment.codeCheck elf c` reads `elf.byte`, which needs the whole file as a `ByteArray` term
(`Elf.bytes`). For a program of hundreds of kilobytes (unzip, about 300 KB) that term is too large
for `decide +kernel` under the 8 GB cap. An `ElfView` keeps what `Elf.byte` depends on (page rules
and LOAD segments) and only the *chunks* of the file a check reads: `(file offset, bytes)`.

* `ElfView.byte` is `Elf.byte` with the file byte read from a chunk (`none` where no chunk holds
  it): a plain function of the page rules, the segments and the chunks.
* `ElfView.Of v e`: the ELF `e` has the view's page rules and LOAD segments, and its file bytes
  contain every chunk at its offset.
* `ElfView.byte_eq`: then `e.byte a = v.byte a` wherever the view knows the byte.
* `ElfView.codeCheck_of`: the view's `codeCheck` (the same formula, with the view's bytes) gives
  `codeCheck e c`, so `codeCheck_loaded` / `codeCheck_exec` apply to `e` unchanged.

What is **not** proved here and stays a stated hypothesis of every theorem built on a view: that
the actual file is an `e` with `v.Of e` (the file is these bytes: its program headers give these
segments and it holds these chunks). The tool checks it on the file (its SHA-256, the program
headers and the chunk bytes) and says so in its verdict. Nothing here depends on the ELF type, so
a view describes an ET_DYN (PIE) file as well, at its link-time addresses (load bias 0).
-/
namespace NoCompiler.Deployment

/-- Page rules, LOAD segments and some file bytes `(offset, bytes)` of an ELF file. -/
structure ElfView where
  page : PageRules
  segments : List Segment
  chunks : List (Nat × ByteArray)

namespace ElfView

/-- The file byte at `off`, from the first chunk holding it. -/
def fileByte (v : ElfView) (off : Nat) : Option UInt8 :=
  (v.chunks.find? fun ch => decide (ch.1 ≤ off ∧ off < ch.1 + ch.2.size)).bind
    fun ch => ch.2.data[off - ch.1]?

def executable (v : ElfView) (addr : Word) : Bool :=
  v.segments.any fun s => s.executable && s.pagesContain v.page addr.toNat

/-- `Elf.byte`, reading the file byte from the chunks. -/
def byte (v : ElfView) (addr : Word) : Option Byte :=
  match v.segments.find? (fun s => s.pagesContain v.page addr.toNat) with
  | none => none
  | some s =>
    let lead := s.address % v.page.size
    let offset := s.fileOffset - lead + (addr.toNat - s.pageStart v.page)
    if s.fileSize != 0 && (s.fileSize == s.memorySize || offset < s.fileOffset + s.fileSize)
    then (v.fileByte offset).map fun b => BitVec.ofNat 8 b.toNat
    else some 0

def overlay (v : ElfView) (other : Word → Byte) (a : Word) : Byte := (v.byte a).getD (other a)

def execByte (v : ElfView) (a : Word) : Bool := v.executable a && (v.byte a).isSome

/-- `codeCheck` on the view. -/
def codeCheck (v : ElfView) (c : Code) : Bool :=
  decide (aligned c.base 4) &&
  (List.range c.words.size).all (fun i =>
    fetchMem (v.overlay (fun _ => 0)) (c.base + BitVec.ofNat 64 (4*i)) ==
      c.words[i]?.getD 0) &&
  (List.range (4*c.words.size)).all (fun i => v.execByte (c.base + BitVec.ofNat 64 i))

/-- **The trusted step, as a proposition**: `e` has the view's page rules and LOAD segments, and
    its file bytes contain every chunk at its offset. -/
structure Of (v : ElfView) (e : Elf) : Prop where
  page : e.page = v.page
  segments : e.segments = v.segments
  chunks : ∀ ch ∈ v.chunks, ∀ i (hi : i < ch.2.size), e.bytes.data[ch.1 + i]? = some ch.2.data[i]

theorem fileByte_of {v : ElfView} {e : Elf} (h : v.Of e) {off : Nat} {b : UInt8}
    (hb : v.fileByte off = some b) : e.bytes.data[off]? = some b := by
  unfold fileByte at hb
  cases hf : v.chunks.find? (fun ch => decide (ch.1 ≤ off ∧ off < ch.1 + ch.2.size)) with
  | none => rw [hf] at hb; cases hb
  | some ch =>
    rw [hf] at hb
    have hin := List.mem_of_find?_eq_some hf
    have hp := List.find?_some hf
    simp only [decide_eq_true_eq] at hp
    simp only [Option.bind_some] at hb
    have hi : off - ch.1 < ch.2.size := by omega
    have e1 := h.chunks ch hin (off - ch.1) hi
    rw [show ch.1 + (off - ch.1) = off by omega] at e1
    rw [e1]
    rw [Array.getElem?_eq_getElem (by exact hi)] at hb
    exact hb

/-- **Where the view knows a byte, the ELF has it.** -/
theorem byte_eq {v : ElfView} {e : Elf} (h : v.Of e) {a : Word} (hs : (v.byte a).isSome) :
    e.byte a = v.byte a := by
  unfold byte at hs ⊢
  unfold Elf.byte
  rw [h.segments, h.page]
  cases hf : v.segments.find? (fun s => s.pagesContain v.page a.toNat) with
  | none => rfl
  | some s =>
    rw [hf] at hs
    simp only at hs ⊢
    split
    · rename_i hc
      rw [if_pos hc] at hs
      cases hb : v.fileByte (s.fileOffset - s.address % v.page.size + (a.toNat - s.pageStart v.page)) with
      | none => rw [hb] at hs; cases hs
      | some b => rw [fileByte_of h hb]; simp
    · rfl

theorem executable_eq {v : ElfView} {e : Elf} (h : v.Of e) (a : Word) :
    e.executable a = v.executable a := by
  unfold executable Elf.executable
  rw [h.segments, h.page]

theorem execByte_eq {v : ElfView} {e : Elf} (h : v.Of e) {a : Word} (hx : v.execByte a = true) :
    e.execByte a = true := by
  unfold execByte at hx
  simp only [Bool.and_eq_true] at hx
  unfold Elf.execByte
  rw [executable_eq h, byte_eq h hx.2, hx.1, hx.2]
  rfl

/-- **The view's `codeCheck` is the ELF's.** -/
theorem codeCheck_of {v : ElfView} {e : Elf} (h : v.Of e) {c : Code}
    (ok : v.codeCheck c = true) : Deployment.codeCheck e c = true := by
  simp only [codeCheck, Deployment.codeCheck, Bool.and_eq_true, List.all_eq_true,
    List.mem_range] at ok ⊢
  obtain ⟨⟨al, words⟩, bytes⟩ := ok
  have hx : ∀ i < 4 * c.words.size, e.execByte (c.base + BitVec.ofNat 64 i) = true :=
    fun i hi => execByte_eq h (bytes i hi)
  refine ⟨⟨al, fun i hi => ?_⟩, hx⟩
  have w := words i hi
  have agree : fetchMem (e.overlay fun _ => 0) (c.base + BitVec.ofNat 64 (4 * i)) =
      fetchMem (v.overlay fun _ => 0) (c.base + BitVec.ofNat 64 (4 * i)) := by
    unfold fetchMem read32
    congr 2
    apply readLE_congr
    intro j hj
    have hb := bytes (4 * i + j) (by omega)
    rw [BitVec.ofNat_add, ← BitVec.add_assoc] at hb
    unfold execByte at hb
    simp only [Bool.and_eq_true] at hb
    unfold Elf.overlay overlay
    rw [byte_eq h hb.2]
  rw [agree]
  exact w

end ElfView

end NoCompiler.Deployment
