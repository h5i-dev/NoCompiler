import Person.Generated.Replay.Right
import Person.Conv.FastPath.Right.Frame
set_option maxRecDepth 200000
set_option maxHeartbeats 0
open NoCompiler NoCompiler.Rel NoCompiler.Rel.Gen NoCompiler.ISA.RV64.Rel.Gen NoCompiler.Rel.Reorder Person.Generated.Replay.Right
namespace Person.Conv.FastPath.Right.Check
set_option profiler true
set_option profiler.threshold 100
def pool : TabN := replayFacts ++ replayMapChecks.flatMap Prod.snd ++ replayMapUpdates.flatMap Prod.snd ++ replaySumTransitions.flatMap Prod.snd
def countdown := replaySpec.jumps.flatMap fun J => countdownFacts (.var J.k) J.N
theorem countersValid : TabNOk countdown := by
  intro e he
  obtain ⟨J, _, h⟩ := List.mem_flatMap.mp he
  exact countdownFacts_sound _ _ _ h
def updates : TabN := replaySumUpdates.flatMap Prod.snd
theorem updatesValid : TabNOk updates := decOk_sound lookup_sound (Pool.checked (valid := dataValid) (by native_decide))
def transitions : TabN := (replaySumTransitions.flatMap Prod.snd).filter fun e => decOk (decTabN countdown Path.lookup) [e]
theorem transitionsValid : TabNOk transitions :=
  decOk_sound (decTabN_sound countersValid lookup_sound) (Pool.checked (valid := dataValid) (by native_decide))
def sumDec : Path → Tm → Option Bool :=
  decN (decTabN (updates ++ transitions ++ countdown) Path.lookup)
theorem sumCheck : replaySpec.jumps.all (fun J => J.check NoCompiler.ISA.RV64.Rel.Lowered.isa sumDec replayCode Person.ConvHot.Drc) = true :=
  Pool.checked (valid := dataValid) (by native_decide)
def baseFacts : TabN := pool.filter (fun e => decOk Path.lookup [e])
def rewriteFacts := pool.filter rewriteCheck
theorem rewriteValid : TabNOk rewriteFacts := rewriteChecks_sound (Pool.checked (valid := dataValid) (by native_decide))
theorem baseValid : TabNOk baseFacts := decOk_sound lookup_sound (Pool.checked (valid := dataValid) (by native_decide))
theorem ranksValid : TabNOk (replayRankChecks.map Prod.snd) := hintChecks_sound (Pool.checked (valid := dataValid) (by native_decide))
def replayTable := updates ++ transitions ++ countdown ++ baseFacts ++ replayRankChecks.map Prod.snd
theorem replayTableValid : TabNOk replayTable :=
  updatesValid.append (transitionsValid.append (countersValid.append (baseValid.append ranksValid)))
def rankFacts := replayRankChecks.map Prod.snd
def hintGroup (ks : List NLemma) : {t : TabN // TabNOk t} :=
  ⟨(replayRankChecks.filter (fun e => ks.contains e.1.lem)).map Prod.snd, by
    intro e he ρ hp
    obtain ⟨row, member, rfl⟩ := List.mem_map.mp he
    exact ranksValid _ (List.mem_map.mpr ⟨row, (List.mem_filter.mp member).1, rfl⟩) ρ hp⟩

def polynomialFacts := pool.filter polyRewriteCheck
theorem polynomialValid : TabNOk polynomialFacts := polyRewriteChecks_sound (Pool.checked (valid := dataValid) (by native_decide))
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
/-- The rows certified by `smtCerts` (`cert queries --refute`: one entry per row of `pool`). -/
def smtRow (e : Path × Tm × Bool) : Bool :=
  !(decOk Path.lookup [e]) && !(rewriteCheck e) && !(polyRewriteCheck e)
def certPairs := (pool.zip smtCerts).filterMap fun (e, c) => if smtRow e then c.map (e, ·) else none
def certifiedRows : TabN := certPairs.map Prod.fst
theorem certifiedValid : TabNOk certifiedRows :=
  certRowsOk_sound (cs := certPairs.map Prod.snd) (Pool.checked (valid := dataValid) (by native_decide))
def certSpec : Reorder.Spec := { verifiedSpec with
  tab := verifiedSpec.tab ++ certifiedRows ++ signedWord32Facts replayWord32 ++
    Person.Fast.PairCellRightFrame.rows ++ Person.Fast.PairCellRightFrame.pointerRows ++
    Person.Fast.PairCellRightFrame.rankRows
  tabOk := ((((verifiedSpec.tabOk.append certifiedValid).append
    (signedWord32Facts_sound replayWord32)).append Person.Fast.PairCellRightFrame.rows_sound).append
      Person.Fast.PairCellRightFrame.pointerRows_sound).append Person.Fast.PairCellRightFrame.rankRows_sound }
/-- The recorded call sites satisfy the shared requant contract. -/
theorem requant_entries :
    replayCallEntries.all (fun (_, s, P) =>
      let (a, b, x) := Person.RqContract.callR.argT s
      callPreOk (certSpec.cfg NoCompiler.ISA.RV64.Rel.Lowered.isa replayCode Person.ConvHot.Drc).dec P
        (Person.RqContract.preT a b x)) = true :=
  Pool.checked (valid := dataValid) (by native_decide)

/-- Opt-in diagnostic for a rejected end. -/
end Person.Conv.FastPath.Right.Check
