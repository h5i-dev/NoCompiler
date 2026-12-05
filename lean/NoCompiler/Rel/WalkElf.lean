import NoCompiler.Rel.WalkChunks
import NoCompiler.Deployment.Binding

/-
Binding the walker's image to ELF bytes (review of #82, P0-1).

The walker states its theorems about `image b segs` (and the candidate `image b (segs.set k s')`).
Here: if every segment passes `Deployment.codeCheck elf` (one kernel `decide` per segment), the
whole image is what the ELF loads (`Code.Loaded` in `elf.overlay other`, for every `other`) and
every fetched byte is executable in the ELF. A certificate for one ELF therefore says nothing
about another: `codeCheck` of a segment against different bytes is `false`.

Proved for any property of fetched words (`FetchOk`), by splitting the image at segment
boundaries (`fetchOk_append`).
-/
namespace NoCompiler.Rel.Walk
open NoCompiler NoCompiler.Deployment

/-- Every word `c` fetches satisfies `P` (at its address). -/
def FetchOk (c : Code) (P : Word → BitVec 32 → Prop) : Prop :=
  ∀ pc w, c.fetch pc = some w → P pc w

theorem fetchOk_append {P : Word → BitVec 32 → Prop} {b : Word} {w1 w2 : Array (BitVec 32)}
    (h1 : FetchOk ⟨b, w1⟩ P) (h2 : FetchOk ⟨b + BitVec.ofNat 64 (4 * w1.size), w2⟩ P)
    (hs : 4 * (w1.size + w2.size) < 2 ^ 64) : FetchOk ⟨b, w1 ++ w2⟩ P := by
  intro pc w hf
  unfold Code.fetch at hf
  dsimp only at hf
  split at hf
  · rename_i h4
    by_cases hl : (pc - b).toNat / 4 < w1.size
    · rw [Array.getElem?_append_left hl] at hf
      exact h1 pc w (by unfold Code.fetch; dsimp only; rw [if_pos h4]; exact hf)
    · have hge : w1.size ≤ (pc - b).toNat / 4 := by omega
      rw [Array.getElem?_append_right hge] at hf
      have hlt : (pc - b).toNat / 4 - w1.size < w2.size := by
        rcases Nat.lt_or_ge ((pc - b).toNat / 4 - w1.size) w2.size with h | h
        · exact h
        · rw [Array.getElem?_eq_none h] at hf; cases hf
      have h4w : (BitVec.ofNat 64 (4 * w1.size)).toNat = 4 * w1.size := by
        rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
      have eo : (pc - (b + BitVec.ofNat 64 (4 * w1.size))).toNat = (pc - b).toNat - 4 * w1.size := by
        have e : pc - (b + BitVec.ofNat 64 (4 * w1.size)) = (pc - b) - BitVec.ofNat 64 (4 * w1.size) := by
          bv_omega
        rw [e, BitVec.toNat_sub_of_le (by rw [BitVec.le_def, h4w]; omega), h4w]
      apply h2 pc w
      unfold Code.fetch
      dsimp only
      rw [eo, if_pos (by omega)]
      have : ((pc - b).toNat - 4 * w1.size) / 4 = (pc - b).toNat / 4 - w1.size := by omega
      rw [this]; exact hf
  · cases hf

theorem flatW_size_le : ∀ (segs : List Seg) (b : Word) (room : Nat),
    laid b room segs = true → AllP (fun s => s.words.size = s.n) segs → 4 * (flatW segs).size ≤ room
  | [], _, _, _, _ => by simp [flatW]
  | s0 :: rest, b, room, hl, ⟨sz0, szs⟩ => by
    simp only [laid, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hl
    have ih := flatW_size_le rest _ _ hl.2 szs
    simp only [flatW, Array.size_append, sz0]
    omega

/-- **Per-segment facts give the whole image.** -/
theorem image_fetchOk {P : Word → BitVec 32 → Prop} : ∀ (segs : List Seg) (b : Word) (room : Nat),
    room < 2 ^ 64 → laid b room segs = true → AllP (fun s => s.words.size = s.n) segs →
    AllP (fun s => FetchOk s.code P) segs → FetchOk (image b segs) P
  | [], _, _, _, _, _, _ => by
    intro pc w hf
    unfold image Code.fetch at hf
    simp [flatW] at hf
  | s0 :: rest, b, room, hr, hl, ⟨sz0, szs⟩, ⟨ok0, oks⟩ => by
    have hl' := hl
    simp only [laid, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hl'
    obtain ⟨⟨hb, hn⟩, hrest⟩ := hl'
    have ih := image_fetchOk rest _ _ (by omega) hrest szs oks
    have hsz := flatW_size_le (s0 :: rest) b room hl ⟨sz0, szs⟩
    unfold image
    simp only [flatW]
    apply fetchOk_append
    · have : (⟨b, s0.words⟩ : Code) = s0.code := by rw [← hb]; rfl
      rw [this]; exact ok0
    · rw [sz0]; exact ih
    · simp only [flatW, Array.size_append] at hsz; omega

theorem fetchOk_of_codeCheck {elf : Elf} {c : Code} (ok : codeCheck elf c = true) (other : Word → Byte) :
    FetchOk c (fun pc w => (read32 (elf.overlay other) pc).setWidth 32 = w ∧
      ∀ j < 4, elf.execByte (pc + BitVec.ofNat 64 j) = true) :=
  fun pc w hf => ⟨codeCheck_loaded ok other pc w hf,
    fun _ hj => codeCheck_exec ok (fetch_byte_mem hf hj)⟩

/-- **The image is the ELF's code**: loaded in `elf.overlay other` (any other memory) and executable,
    from one `codeCheck` per segment. -/
theorem image_of_elf {elf : Elf} {segs : List Seg} {b : Word} {room : Nat} (hr : room < 2 ^ 64)
    (hl : laid b room segs = true) (sz : AllP (fun s => s.words.size = s.n) segs)
    (ok : AllP (fun s => codeCheck elf s.code = true) segs) (other : Word → Byte) :
    (image b segs).Loaded (elf.overlay other) ∧
      ∀ pc w, (image b segs).fetch pc = some w → ∀ j < 4, elf.execByte (pc + BitVec.ofNat 64 j) = true := by
  have h := image_fetchOk segs b room hr hl sz (P := fun pc w =>
    (read32 (elf.overlay other) pc).setWidth 32 = w ∧
      ∀ j < 4, elf.execByte (pc + BitVec.ofNat 64 j) = true) (by
    clear hl sz hr
    induction segs with
    | nil => trivial
    | cons s rest ih => exact ⟨fetchOk_of_codeCheck ok.1 other, ih ok.2⟩)
  exact ⟨fun pc w hf => (h pc w hf).1, fun pc w hf => (h pc w hf).2⟩

/-- The row checks do not look at the memory zone: a table with zones passes the zone-free table's
    `chunkOk` (one kernel check of `TabM`, `chunkOkM_sound`). -/
theorem rowsAll_withZ (T : Tab) (Z : Word → Int × Nat) (zr zi : Nat) :
    ∀ (p : Word) (ws : List (BitVec 32)),
      rowsAll { T with Z := Z, Zret := zr, Zin := zi } p ws = rowsAll T p ws
  | _, [] => rfl
  | p, w :: ws => by
    show (rowCore _ p w && _) = (rowCore T p w && _)
    rw [rowsAll_withZ T Z zr zi (p + 4) ws]
    rfl

theorem chunkOk_withZ (T : Tab) (Z : Word → Int × Nat) (zr zi : Nat) (s : Seg) :
    chunkOk { T with Z := Z, Zret := zr, Zin := zi } s = chunkOk T s := by
  unfold chunkOk; rw [rowsAll_withZ]

end NoCompiler.Rel.Walk
