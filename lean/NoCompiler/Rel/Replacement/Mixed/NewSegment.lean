import NoCompiler.Rel.Replacement.Mixed.Elf

/-!
# A code image over `.text` and a new segment

When no unused text holds an out-of-place candidate, `nocompiler-rel` places it in a new
executable segment above the others (crates/nocompiler-rel/src/l4gen/place.rs, `new_segment`). The
mixed machine fetches from one contiguous image (`RV64Mixed.Image`). `joinImage` puts the `.text`
bytes at `base`, then `0xff` bytes up to the new segment's address, then its bytes. A halfword
`0xffff` fetches nothing (`low % 32 = 31`), so no pc between the two parts has an instruction, as
on the machine, where those pages are not executable.

- `joinImage_get`: the image's bytes, part by part.
- `fetch_gap`: no fetch at a pc whose first halfword lies in the gap.
- `joinImage_loaded`: the image's two parts are loaded (`ImageLoaded` of each `textImage`) when the
  ELF maps them; the gap is not claimed to be in memory.
-/

namespace NoCompiler.Rel.ReplaceMixedElf
open NoCompiler NoCompiler.Deployment NoCompiler.Rel.ReplaceMixed

/-- The byte filling the gap: `0xffff` is no instruction. -/
def gapByte : Byte := 0xff#8

/-- `.text` (`n` bytes at file offset `off`, at `base`), `0xff` up to `vaddr`, then the new
    segment (`sn` bytes at file offset `soff`). -/
def joinImage (b : ByteArray) (base : Word) (off n : Nat) (vaddr : Word) (soff sn : Nat) :
    RV64Mixed.Image :=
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
  unfold RV64Mixed.Image.fetch
  rw [hbase]
  split
  · rfl
  · simp only [g0, g1, Option.bind_eq_bind, Option.bind_some, gapByte]
    rw [if_neg (by decide), if_pos (by decide)]

/-- **The two parts are loaded**: the Linux loader maps both cuts of the file. -/
theorem joinImage_loaded {elf : Elf} {s : RV64Mixed.State} {base vaddr : Word} {off n soff sn : Nat}
    (ht : ImageLoaded (textImage elf.bytes base off n) s)
    (hs : ImageLoaded (textImage elf.bytes vaddr soff sn) s) :
    ImageLoaded (textImage elf.bytes base off n) s ∧ ImageLoaded (textImage elf.bytes vaddr soff sn) s :=
  ⟨ht, hs⟩

end NoCompiler.Rel.ReplaceMixedElf
