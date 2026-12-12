import Person.Conv.FastPath.Prelude.ReplayMatches

set_option maxHeartbeats 2500000

namespace Person.Fast

namespace PersonFinalMatches
open NoCompiler NoCompiler.Rel NoCompiler.Rel.Gen NoCompiler.ISA.RV64.Rel.Gen PersonReplayChecks Person.Conv.FinalImage

private theorem zeroAppend {α : Type} (a b : Array α) (h : 0 < a.size) :
    (a ++ b)[0]? = a[0]? :=
  Array.getElem?_append_left h

private theorem fetchBase (base : Word) (words : Array (BitVec 32)) :
    (Code.mk base words).fetch base = words[0]? := by
  simp [Code.fetch]

private theorem firstOf (w : BitVec 32) (a b c d : Array (BitVec 32)) :
    (#[w] ++ a ++ b ++ c ++ d)[0]? = some w := by
  have h0 : 0 < (#[w]).size := by change 0 < 1; decide
  have add {a b : Array (BitVec 32)} (ha : 0 < a.size) : 0 < (a ++ b).size := by
    rw [Array.size_append]
    omega
  rw [zeroAppend _ _ (add (add (add h0))), zeroAppend _ _ (add (add h0)),
    zeroAppend _ _ (add h0), zeroAppend _ _ h0]
  rfl

private theorem jumpAtEntry : cRcF.fetch 0x8d3e8 = some Person.Conv.Code.jumpW :=
  (fetchBase _ _).trans (firstOf _ _ _ _ _)

theorem jump : ∀ pc w, RJump.code.fetch pc = some w → cRcF.fetch pc = some w := by
  intro pc w read
  obtain ⟨k, hk, kw, atK⟩ := fetchIndex read
  have size : RJump.code.words.size = 1 := by decide
  rw [size] at hk
  have zero : k = 0 := by omega
  subst k
  have pcEq : pc = 0x8d3e8#64 := atK
  have wEq : some Person.Conv.Code.jumpW = some w := kw
  exact pcEq ▸ ((Option.some.inj wEq) ▸ jumpAtEntry)

#print axioms jump
end PersonFinalMatches

end Person.Fast
