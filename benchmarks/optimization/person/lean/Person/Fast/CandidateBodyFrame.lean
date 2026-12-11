import Person.Fast.InitialMap

/-! Preserve the candidate's original data through the body replay, pack
map, and first-pixel suffix. -/
namespace Person.Fast.CandidateBodyFrame
open NoCompiler NoCompiler.Rel NoCompiler.Rel.Gen NoCompiler.Rel.Reorder
open PersonFullUse PersonEndpointUse
open PersonInitialMap

private theorem outputFrame : bodyOuts.all (fun o =>
    (stackSt 136 o.1.mem == some 0) &&
    (get o.1 2 == .var 2) &&
    (o.1.pc == some 0x10e3f0 || o.1.pc == some 0x10e418 || o.1.pc == some 0x10e518)) =
    true := by
  decide +kernel

/-- The replayed prefix up to the pack cut writes only to the first 136
bytes of the allocated frame. The early body exits keep the same frame. -/
theorem body_prefix {s : State}
    (pc : s.pc = 0x10e31c) (live : s.exit = none) (link : aligned (s.reg 1) 4)
    (nowrap : (s.reg 2).toNat + 136 < 2 ^ 64) (layout : BodyLayout s) :
    Prefix s (fun t => t.reg 2 = s.reg 2 ∧
      (∀ x, x.toNat < (s.reg 2).toNat ∨ (s.reg 2).toNat + 136 ≤ x.toNat →
        t.mem x = s.mem x) ∧ ((∃ ρ, Ready ρ t) ∨ Alternate t)) := by
  intro n sf run
  have rep := Gen.entrySide_rep (M := IM) 1 s RBody.entry pc live trivial
  have checked := Gen.replayOut_eq_some splitBodyPlan
  obtain ⟨o, member, facts, t, m, atCut, tail, progress, took⟩ :=
    consumePrefix PersonFinalMatches.splitBody checked rep link (by simp [Path.Holds]) run
  have shape := List.all_eq_true.mp outputFrame o member
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at shape
  obtain ⟨⟨stack, spTerm⟩, endpoint⟩ := shape
  have sp := atCut.2.2.1 2 (by decide)
  rw [spTerm] at sp
  have frame (x : Word) (outside : x.toNat < (s.reg 2).toNat ∨
      (s.reg 2).toNat + 136 ≤ x.toNat) : t.mem x = s.mem x := by
    have mem : t.mem = o.1.mem.M (Gen.entryEnv (M := IM) s) := atCut.2.2.2.2.1
    rw [mem]
    exact stackSt_M_outside (ρ := Gen.entryEnv (M := IM) s) outside nowrap stack
  refine ⟨t, m, ⟨sp, frame, ?_⟩, took, progress, tail⟩
  rcases endpoint with (pack | skip) | done
  · exact .inl (layout o member pack facts t atCut)
  · exact .inr (.inl (pc_of_output atCut skip))
  · exact .inr (.inr (pc_of_output atCut done))

/-- The first successful body path retains the exact pack result and the
combined write frame measured from body entry. Early exits preserve the
body prefix's smaller frame. -/
theorem body_to_rank_zero {s : State}
    (pc : s.pc = 0x10e31c) (live : s.exit = none) (link : aligned (s.reg 1) 4)
    (nowrap : (s.reg 2).toNat + 136 < 2 ^ 64) (layout : BodyLayout s) :
    Prefix s (fun v =>
      (∃ ρ t, Ready ρ t ∧ RankZero ρ t v ∧
        MemoryFrame (⟨s.reg 2, 136⟩ :: scratch (t.reg 2) ++ packRegion ρ) s.mem v.mem) ∨
      (Alternate v ∧ MemoryFrame [⟨s.reg 2, 136⟩] s.mem v.mem)) := by
  intro n sf run
  obtain ⟨t, m, ⟨_, bodyFrame, cut⟩, took, shorter, tail⟩ := body_prefix pc live link nowrap layout run
  have bodyBytes (x : Word) (outside : ¬ (⟨s.reg 2, 136⟩ : Region).mem x) :
      t.mem x = s.mem x := by
    apply bodyFrame
    by_cases below : x.toNat < (s.reg 2).toNat
    · exact .inl below
    · refine .inr (Nat.le_of_not_gt ?_)
      intro within
      apply outside
      change (x - s.reg 2).toNat < 136
      rw [BitVec.toNat_sub, show 2 ^ 64 - (s.reg 2).toNat + x.toNat =
        2 ^ 64 + (x.toNat - (s.reg 2).toNat) by omega, Nat.add_mod, Nat.mod_self, Nat.zero_add,
        Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
      omega
  rcases cut with ⟨ρ, ready⟩ | alternate
  · obtain ⟨v, k, rank, pack, smaller, rest⟩ := firstRankZero ready tail
    refine ⟨v, k, .inl ⟨ρ, t, ready, rank, ?_⟩, took.trans pack, Nat.lt_trans smaller shorter, rest⟩
    intro x outside
    have packOutside : ¬ Footprint.mem (scratch (t.reg 2) ++ packRegion ρ) x := by
      rintro ⟨r, member, hit⟩
      exact outside ⟨r, List.mem_cons_of_mem _ member, hit⟩
    exact (rank.frame x packOutside).trans (bodyBytes x fun hit => outside
      ⟨_, List.mem_cons_self, hit⟩)
  · exact ⟨t, m, .inr ⟨alternate, fun x outside =>
      bodyBytes x fun hit => outside ⟨_, List.mem_singleton_self _, hit⟩⟩, took, shorter, tail⟩

#print axioms body_prefix
#print axioms body_to_rank_zero
end Person.Fast.CandidateBodyFrame
