import Person.Fast.DataLD
open NoCompiler.ISA.RV64.Rel
set_option maxRecDepth 200000
set_option maxHeartbeats 0

/-! The replay check of the original's loop nest under the disjoint layout facts
(`Person.Fast.DataLD`, from Rust's `cert explore --side L --emit-replay`). The same check as
`Person.Fast.CheckR`, with the loads past stores the path separates by modular gaps
(`replayGapRows`, sound by `NoCompiler.Rel.gapRows_ok`) as table rows. -/

open NoCompiler NoCompiler.Rel NoCompiler.Rel.Gen NoCompiler.ISA.RV64.Rel.Gen NoCompiler.Rel.Reorder Person.Fast.LD
namespace Person.Fast.LD
def pool : TabN := replayFacts ++ replayMapChecks.flatMap Prod.snd ++ replayMapUpdates.flatMap Prod.snd ++ replaySumTransitions.flatMap Prod.snd
def countdown := replaySpec.jumps.flatMap fun J => countdownFacts (.var J.k) J.N
theorem countersValid : TabNOk countdown := by
  intro e he
  obtain ⟨J, _, h⟩ := List.mem_flatMap.mp he
  exact countdownFacts_sound _ _ _ h
def updates : TabN := replaySumUpdates.flatMap Prod.snd
theorem updatesValid : TabNOk updates := decOk_sound lookup_sound (by native_decide)
def transitions : TabN := (replaySumTransitions.flatMap Prod.snd).filter fun e => decOk (decTabN countdown Path.lookup) [e]
theorem transitionsValid : TabNOk transitions :=
  decOk_sound (decTabN_sound countersValid lookup_sound) (by native_decide)
def sumDec : Path → Tm → Option Bool :=
  decN (decTabN (updates ++ transitions ++ countdown) Path.lookup)
theorem sumCheck : replaySpec.jumps.all (fun J => J.check NoCompiler.ISA.RV64.Rel.Lowered.isa sumDec replayCode Person.ConvHot.Drc) = true := by
  native_decide
def baseFacts : TabN := pool.filter (fun e => decOk Path.lookup [e])
def rewriteFacts := pool.filter rewriteCheck
theorem rewriteValid : TabNOk rewriteFacts := rewriteChecks_sound (by native_decide)
theorem baseValid : TabNOk baseFacts := decOk_sound lookup_sound (by native_decide)
theorem ranksValid : TabNOk (replayRankChecks.map Prod.snd) := hintChecks_sound (by native_decide)
def gapRows : TabN := replayGapRows.map GapRow.row
theorem gapValid : TabNOk gapRows := gapRows_ok (by native_decide)
def replayTable := updates ++ transitions ++ countdown ++ baseFacts ++ replayRankChecks.map Prod.snd
theorem replayTableValid : TabNOk replayTable :=
  updatesValid.append (transitionsValid.append (countersValid.append (baseValid.append ranksValid)))
def hintGroup (ks : List NLemma) : {t : TabN // TabNOk t} :=
  ⟨(replayRankChecks.filter (fun e => ks.contains e.1.lem)).map Prod.snd, by
    intro e he ρ hp
    obtain ⟨row, member, rfl⟩ := List.mem_map.mp he
    exact ranksValid _ (List.mem_map.mpr ⟨row, (List.mem_filter.mp member).1, rfl⟩) ρ hp⟩

def polynomialFacts := pool.filter polyRewriteCheck
theorem polynomialValid : TabNOk polynomialFacts := polyRewriteChecks_sound (by native_decide)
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
def smtRows : TabN := pool.filter fun e => !(decOk Path.lookup [e]) && !(rewriteCheck e) && !(polyRewriteCheck e)
def certPairs := (smtRows.zip smtCerts).filterMap fun (e, c) => c.map (e, ·)
def certifiedRows : TabN := certPairs.map Prod.fst
theorem certifiedValid : TabNOk certifiedRows :=
  certRowsOk_sound (cs := certPairs.map Prod.snd) (by native_decide)
def certSpec : Reorder.Spec := { verifiedSpec with
  tab := verifiedSpec.tab ++ certifiedRows ++ gapRows ++ signedWord32Facts replayWord32
  tabOk := ((verifiedSpec.tabOk.append certifiedValid).append gapValid).append
    (signedWord32Facts_sound replayWord32) }
theorem runsCert : (certSpec.runs NoCompiler.ISA.RV64.Rel.Lowered.isa (decN certSpec.decX) replayCode Person.ConvHot.Drc).isSome = true := by native_decide
end Person.Fast.LD
