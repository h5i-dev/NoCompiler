import Person.Fast.DataR
set_option maxRecDepth 200000
set_option maxHeartbeats 0
open NoCompiler NoCompiler.Rel NoCompiler.Rel.Gen NoCompiler.Rel.Reorder Person.Fast.R
namespace Person.Fast.R
def countdown := replaySpec.jumps.flatMap fun J => countdownFacts (.var J.k) J.N
theorem countersValid : TabNOk countdown := by
  intro e he
  obtain ⟨J, _, h⟩ := List.mem_flatMap.mp he
  exact countdownFacts_sound _ _ _ h
def updates : TabN := replaySumUpdates.flatMap Prod.snd
theorem updatesValid : TabNOk updates := decOk_sound lookup_sound sorry
def transitions : TabN := replaySumTransitions.flatMap Prod.snd
theorem transitionsValid : TabNOk transitions :=
  decOk_sound (decTabN_sound countersValid lookup_sound) sorry
def sumDec : Path → Tm → Option Bool :=
  decN (decTabN (updates ++ transitions ++ countdown) Path.lookup)
theorem sumCheck : replaySpec.jumps.all (fun J => J.check Lowered.isa sumDec replayCode Person.ConvHot.Drc) = true := sorry
def baseFacts : TabN := replayFacts.filter (fun e => decOk Path.lookup [e])
def rewriteFacts := replayFacts.filter rewriteCheck
theorem rewriteValid : TabNOk rewriteFacts := rewriteChecks_sound sorry
theorem baseValid : TabNOk baseFacts := decOk_sound lookup_sound sorry
theorem ranksValid : TabNOk (replayRankChecks.map Prod.snd) := hintChecks_sound sorry
def replayTable := updates ++ transitions ++ countdown ++ baseFacts ++ replayRankChecks.map Prod.snd
theorem replayTableValid : TabNOk replayTable :=
  updatesValid.append (transitionsValid.append (countersValid.append (baseValid.append ranksValid)))
def rankFacts := replayRankChecks.map Prod.snd
def hintGroup (ks : List NLemma) : {t : TabN // TabNOk t} :=
  ⟨(replayRankChecks.filter (fun e => ks.contains e.1.lem)).map Prod.snd, by
    intro e he ρ hp
    obtain ⟨row, member, rfl⟩ := List.mem_map.mp he
    exact ranksValid _ (List.mem_map.mpr ⟨row, (List.mem_filter.mp member).1, rfl⟩) ρ hp⟩

def polynomialFacts := replayFacts.filter polyRewriteCheck
theorem polynomialValid : TabNOk polynomialFacts := polyRewriteChecks_sound sorry
def widths := hintGroup [.addwExact, .mulwExact]
def groups : List {t : TabN // TabNOk t} :=
  [⟨baseFacts, baseValid⟩, hintGroup [.diffEq, .ltLeBound, .leLeftEq, .mulBound, .offsetLt, .offsetLeSpan, .offsetLe, .ltOfConstLower, .lastWordIndex, .zeroLtUpper, .ltRightEq, .nonzeroUpper, .signedPositive, .halfIndex, .halfUpper, .doubleLt, .pairEnd, .pairLast]] ++
  List.replicate 6 widths ++
  [⟨polynomialFacts, polynomialValid⟩, ⟨rewriteFacts, rewriteValid⟩, hintGroup [.boundedSlt, .signedLtToUnsigned, .nextIndexLt], ⟨rewriteFacts, rewriteValid⟩, hintGroup [.rowMajor], hintGroup [.rowMajor],
    hintGroup [.indexedSpan], hintGroup [.prefixMono, .prefixEnd], hintGroup [.leTrans], hintGroup [.leTrans], hintGroup [.cellBefore]]

def verifiedSpec : Reorder.Spec := { replaySpec with
  tab := replayTable ++ rewriteFacts ++ polynomialFacts
  tabOk := (replayTableValid.append rewriteValid).append polynomialValid
  layers := groups.map Subtype.val
  layersOk := by
    intro t ht
    obtain ⟨g, _, rfl⟩ := List.mem_map.mp ht
    exact g.property }
abbrev replayDec := decOr sumDec (decN verifiedSpec.decX)
def smtRows : TabN := replayFacts.filter fun e => !(decOk Path.lookup [e]) && !(rewriteCheck e) && !(polyRewriteCheck e)
def certPairs := (smtRows.zip smtCerts).filterMap fun (e, c) => c.map (e, ·)
def certifiedRows : TabN := certPairs.map Prod.fst
theorem certifiedValid : TabNOk certifiedRows :=
  certRowsOk_sound (cs := certPairs.map Prod.snd) sorry
def certSpec : Reorder.Spec := { verifiedSpec with
  tab := verifiedSpec.tab ++ certifiedRows
  tabOk := verifiedSpec.tabOk.append certifiedValid }
#eval! IO.println s!"bad transitions: {(transitions.filter fun e => !(decOk (decTabN countdown Path.lookup) [e])).length} of {transitions.length}"
#eval! IO.println (String.intercalate "
" ((transitions.filter fun e => !(decOk (decTabN countdown Path.lookup) [e])).take 3 |>.map fun e => reprStr e))
def whyR := certSpec.checkW Lowered.isa (decN certSpec.decX) replayCode Person.ConvHot.Drc
#eval! IO.println (String.intercalate "

" (whyR.map Why.show))
end Person.Fast.R
