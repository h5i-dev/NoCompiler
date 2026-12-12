import NoCompiler.Rel.Symbolic.Sound
import NoCompiler.Rel.Symbolic.Arithmetic.NormSound

/-! A decider that first resolves loads through stores (`simpP`) and normalizes, asks `s` on the
result, and otherwise falls back to `d`: a branch like `a1 + 1 == ld(M, sp + k)` whose slot holds a
constant becomes `1 == 1`. -/
namespace Person.Conv.FastPath.LoadDecision
open NoCompiler NoCompiler.Rel

def decS (s d : Path → Tm → Option Bool) (P : Path) (c : Tm) : Option Bool :=
  match s P (norm (simpP s P c)) with
  | some b => some b
  | none => d P c

theorem decS_sound {s d : Path → Tm → Option Bool} (hs : DecSound s) (hd : DecSound d) :
    DecSound (decS s d) := by
  intro ρ P c b h hP
  unfold decS at h
  cases hb : s P (norm (simpP s P c)) with
  | some b' =>
    rw [hb] at h; cases h
    have := hs ρ P _ _ hb hP
    rw [norm_B, Tm.B, simpP_eval hs hP, ← Tm.B] at this
    exact this
  | none => rw [hb] at h; exact hd ρ P c b h hP

end Person.Conv.FastPath.LoadDecision
