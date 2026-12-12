import Person.Conv.FastPath.Prelude.ReplayUse

set_option maxHeartbeats 2500000

namespace Person.Fast

namespace PersonFinalMatches
set_option maxRecDepth 12000
open NoCompiler NoCompiler.Rel NoCompiler.Rel.Gen NoCompiler.ISA.RV64.Rel.Gen PersonReplayChecks
open Person.Conv.FinalImage

theorem fetchIndex {c : Code} {pc : Word} {word : BitVec 32}
    (read : c.fetch pc = some word) :
    ∃ k, k < c.words.size ∧ c.words[k]? = some word ∧
      pc = c.base + BitVec.ofNat 64 (4*k) := by
  unfold Code.fetch at read
  dsimp only at read
  split at read
  next align =>
    let k := (pc - c.base).toNat / 4
    have kw : c.words[k]? = some word := read
    refine ⟨k, ?_, kw, ?_⟩
    · rcases Nat.lt_or_ge k c.words.size with inside | outside
      · exact inside
      · rw [Array.getElem?_eq_none outside] at kw; cases kw
    · dsimp only [k]
      rw [Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero align), BitVec.ofNat_toNat]
      bv_omega
  next => cases read

theorem matched {big small : Code} (same : sliceMatches big small = true) :
    ∀ pc w, small.fetch pc = some w → big.fetch pc = some w := by
  intro pc w read
  obtain ⟨k, hk, kw, atK⟩ := fetchIndex read
  have h := List.all_eq_true.mp same k (List.mem_range.mpr hk)
  rw [kw] at h
  simp only [Bool.and_eq_true] at h
  rw [atK]
  exact beq_iff_eq.mp h.1

theorem base_le {small : Code} (safe : small.base.toNat + 4*small.words.size < 2^64)
    {pc w} (read : small.fetch pc = some w) : small.base.toNat ≤ pc.toNat := by
  obtain ⟨k, hk, _, atK⟩ := fetchIndex read
  rw [atK, BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

private def pad : Array (BitVec 32) :=
  #[Person.Conv.Code.jumpW] ++ Array.replicate 514 0#32 ++
    Person.RqFastL4.codeR.words ++ Array.replicate 131296 0#32

private theorem pad_size : pad.size = 131846 := by
  simp only [pad, Array.size_append, Array.size_replicate]
  decide +kernel

theorem rightFetch {pc : Word} (above : 0x10e000 ≤ pc.toNat) :
    cRcF.fetch pc = Person.ConvGuard.codeI.fetch pc := by
  have lo : (0x8d3e8#64 : Word) ≤ pc := by
    apply BitVec.le_def.mpr
    change 0x8d3e8 ≤ pc.toNat
    omega
  have hi : (0x10e000#64 : Word) ≤ pc := BitVec.le_def.mpr above
  have diff : (pc - 0x8d3e8#64).toNat = 527384 + (pc - 0x10e000#64).toNat := by
    rw [BitVec.toNat_sub_of_le lo, BitVec.toNat_sub_of_le hi]
    change pc.toNat - 0x8d3e8 = 527384 + (pc.toNat - 0x10e000)
    omega
  let d := (pc - 0x10e000#64).toNat
  change (if (pc - 0x8d3e8#64).toNat % 4 = 0 then
      (pad ++ Person.ConvGuard.codeI.words)[(pc - 0x8d3e8#64).toNat / 4]? else none) =
    (if d % 4 = 0 then Person.ConvGuard.codeI.words[d / 4]? else none)
  rw [diff]
  change (if (527384 + d) % 4 = 0 then
      (pad ++ Person.ConvGuard.codeI.words)[(527384+d)/4]? else none) = _
  rw [show (527384+d)%4 = d%4 by omega]
  rw [Array.getElem?_append_right (by rw [pad_size]; omega), pad_size]
  rw [show (527384+d)/4 - 131846 = d/4 by omega]

theorem rightMatched {c : Code} (same : sliceMatches Person.ConvGuard.codeI c = true)
    (above : 0x10e000 ≤ c.base.toNat) (safe : c.base.toNat + 4*c.words.size < 2^64) :
    ∀ pc w, c.fetch pc = some w → cRcF.fetch pc = some w := by
  intro pc w read
  rw [rightFetch (Nat.le_trans above (base_le safe read))]
  exact matched same pc w read

theorem left : ∀ pc w, LPrelude.code.fetch pc = some w → cLc.fetch pc = some w :=
  matched (by decide +kernel)

theorem patch : ∀ pc w, RPatch.code.fetch pc = some w → cRcF.fetch pc = some w :=
  rightMatched (by decide +kernel) (by decide) (by decide)

theorem mapStep : ∀ pc w, RRepackStep.code.fetch pc = some w → cRcF.fetch pc = some w :=
  rightMatched (by decide +kernel) (by decide) (by decide)

theorem post : ∀ pc w, RPostMapGuarded.code.fetch pc = some w → cRcF.fetch pc = some w :=
  rightMatched (by decide +kernel) (by decide) (by decide)

theorem setup : ∀ pc w, RSetup.code.fetch pc = some w → cRcF.fetch pc = some w :=
  rightMatched (by decide +kernel) (by decide) (by decide)

theorem splitBody : ∀ pc w, RBody.code.fetch pc = some w → cRcF.fetch pc = some w :=
  rightMatched (by decide +kernel) (by decide) (by decide)

#print axioms setup
#print axioms splitBody
#print axioms left
#print axioms patch
#print axioms mapStep
#print axioms post
end PersonFinalMatches

end Person.Fast
