import NoCompiler.ISA.RV64.Typed.Checker.Soundness

open NoCompiler.Logic
open NoCompiler.Typed NoCompiler.ISA.RV64.Typed

/-!
# Residual obligations

A function the checker accepts only with some entailments assumed: the queries `qs`
(`Query`: hypotheses ⊢ goal over the checker's integer variables) are proved outside the
checker (by `omega`, `bv_decide`, a lemma, by hand) and become lemmas of every point
(`Fn.assuming`, `STy.lemmas`); an entailment of the checker then also succeeds by a lemma whose
goal is the goal and whose hypotheses are among the point's (`STy.byLemma`).

`Fn.check_sound_assuming`: if `∀ q ∈ qs, q.Valid` and the checker accepts `f` with the lemmas of
`qs`, `f` meets its signature. The check is stated for every proof of the queries (`∀ hv, …`):
the checker computes with the queries only, so the check is evaluated before the obligations are
proved (`nocompiler_safe … assuming qs` leaves them as goals).
-/
namespace NoCompiler.ISA.RV64.Typed
open NoCompiler.Typed NoCompiler.ISA.RV64.Typed

/-- `f` with the lemmas `ls` at every point of its record. Signature, entry, size and callees
    are `f`'s. -/
def Fn.assuming (f : Fn) (ls : List Lemma) : Fn :=
  { f with types := f.types.map fun p => (p.1, { p.2 with lemmas := p.2.lemmas ++ ls }) }

/-- **Soundness with residual obligations**: `Fn.check_sound` for `f` with the lemmas `qs`. -/
theorem Fn.check_sound_assuming (f : Fn) (c : Code) (T : TokEnv) (qs : List Query)
    (h : ∀ hv : Query.AllValid qs, (f.assuming (Lemma.ofValid qs hv)).check c = true)
    (hv : Query.AllValid qs) (hp : f.sig.isPartial = false) {D : Dom}
    (hDf : ∀ k < f.size, D.mem (f.pcOf k))
    (hcall : ∀ p ∈ f.callees, aligned p.1 4 ∧ ∃ Dg, Meets c Dg p.1 T p.2 ∧ Dg.sub D ∧
      ∀ j < f.callSpan p.2, ¬ Dg.mem (f.pcOf j)) :
    Meets c D f.entry T f.sig :=
  Fn.check_sound (f.assuming (Lemma.ofValid qs hv)) c T (h hv) hp hDf hcall

/-- `Fn.check_sound_leaf` with residual obligations. -/
theorem Fn.check_sound_leaf_assuming (f : Fn) (c : Code) (T : TokEnv) (qs : List Query)
    (h : ∀ hv : Query.AllValid qs, (f.assuming (Lemma.ofValid qs hv)).check c = true)
    (hv : Query.AllValid qs) (hnc : f.callees = []) (hp : f.sig.isPartial = false := by decide) :
    Meets c [(f.entry, 4 * f.size)] f.entry T f.sig :=
  Fn.check_sound_leaf (f.assuming (Lemma.ofValid qs hv)) c T (h hv) hnc hp

/-- `Fn.check_soundP` (partial) with residual obligations. -/
theorem Fn.check_soundP_assuming (f : Fn) (c : Code) (T : TokEnv) (qs : List Query)
    (h : ∀ hv : Query.AllValid qs, (f.assuming (Lemma.ofValid qs hv)).check c = true)
    (hv : Query.AllValid qs) {D : Dom} (hDf : ∀ k < f.size, D.mem (f.pcOf k))
    (hcall : ∀ p ∈ f.callees, aligned p.1 4 ∧ ∃ Dg, MeetsP c Dg p.1 T p.2 ∧ Dg.sub D ∧
      ∀ j < f.callSpan p.2, ¬ Dg.mem (f.pcOf j)) :
    MeetsP c D f.entry T f.sig :=
  Fn.check_soundP (f.assuming (Lemma.ofValid qs hv)) c T (h hv) hDf hcall

/-- `Fn.check_soundP_leaf` with residual obligations. -/
theorem Fn.check_soundP_leaf_assuming (f : Fn) (c : Code) (T : TokEnv) (qs : List Query)
    (h : ∀ hv : Query.AllValid qs, (f.assuming (Lemma.ofValid qs hv)).check c = true)
    (hv : Query.AllValid qs) (hnc : f.callees = []) :
    MeetsP c [(f.entry, 4 * f.size)] f.entry T f.sig :=
  Fn.check_soundP_leaf (f.assuming (Lemma.ofValid qs hv)) c T (h hv) hnc

end NoCompiler.ISA.RV64.Typed
