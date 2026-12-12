import NoCompiler.ISA.RV64.Rel.Checker.Soundness
import NoCompiler.Rel.Symbolic.Arithmetic.BvTerm
open NoCompiler.ISA.RV64
open NoCompiler.ISA.RV64.Rel

/-!
# Loop-free functions by symbolic execution and `bv_decide`

For small functions with forward branches only (e.g. TFLite Micro's requantization), each side is
explored with the sound symbolic explorer (`explore`, `explore_sound`). Every finished path gives
the terms of the observed registers and its path condition. `bv_equiv` reduces `PartialEquiv` to:
for every pair of paths whose conditions hold on an entry state satisfying the precondition, the
observed registers' terms agree. `lean/scripts/relcheck.py --bv` states one such goal per pair,
over the entry registers, and proves it with `bv_decide` (lemmas `bv_simps` turn the machine's
shifts by `toNat % 64` into shifts by a bit-vector amount, which `bv_decide` supports).
-/
namespace NoCompiler.ISA.RV64.Rel.Bv
open NoCompiler.Rel.Bv
open NoCompiler.Rel
open NoCompiler NoCompiler.Rel

/-- The explorer's configuration for one side: no cut points, conditions decided syntactically. -/
def cfgOf (c : Code) (D : Dom) : Gen.Cfg Code Dom where
  c := c
  D := D
  inDom := NoCompiler.ISA.RV64.Rel.Lowered.isa.inDom
  cuts := []
  dec := Path.lookup

/-- Every finished path of the function at `e`: the terms of the registers `outs`, and the path
    condition. `none` unless every path returns (to the entry `ra`) with the entry memory. -/
def exploreOut (c : Code) (D : Dom) (e : Word) (fuel : Nat) (outs : List Reg) :
    Option (List (List Tm × Path)) :=
  match Gen.explore NoCompiler.ISA.RV64.Rel.Lowered.isa (cfgOf c D) fuel [] (entrySide e) [] with
  | some l =>
    if l.all (fun o => o.1.pc == none && o.1.mem == .mvar 0) then
      some (l.map fun o => (outs.map o.1.get, o.2))
    else none
  | none => none

theorem exploreOut_spec {c : Code} {D : Dom} {e : Word} {fuel : Nat} {outs : List Reg}
    {S : List (List Tm × Path)} (h : exploreOut c D e fuel outs = some S) :
    ∃ l, Gen.explore NoCompiler.ISA.RV64.Rel.Lowered.isa (cfgOf c D) fuel [] (entrySide e) [] = some l ∧
      (∀ o ∈ l, o.1.pc = none ∧ o.1.mem = .mvar 0) ∧ S = l.map fun o => (outs.map o.1.get, o.2) := by
  unfold exploreOut at h
  split at h
  · rename_i l hl
    split at h
    · rename_i ha
      refine ⟨l, hl, fun o ho => ?_, (Option.some.inj h).symm⟩
      have := List.all_eq_true.1 ha o ho
      simp only [Bool.and_eq_true, beq_iff_eq] at this
      exact this
    · cases h
  · cases h

theorem lookup_zip_get {f : Reg → Tm} : ∀ {outs : List Reg} {r : Reg} {t : Tm},
    (outs.zip (outs.map f)).lookup r = some t → t = f r
  | [], _, _, h => by simp at h
  | q :: rest, r, t, h => by
    simp only [List.map_cons, List.zip_cons_cons, List.lookup_cons] at h
    split at h
    · rename_i hq; simp only [beq_iff_eq] at hq; subst hq; exact (Option.some.inj h).symm
    · exact lookup_zip_get h

/-- A finished run from an entry state is represented by one of the explored paths, whose
    condition holds. -/
theorem reached {c : Code} {D : Dom} {e : Word} {fuel : Nat} {outs : List Reg}
    {S : List (List Tm × Path)} (h : exploreOut c D e fuel outs = some S)
    {s sf : State} (hpc : s.pc = e) (hlive : s.exit = none) (hal : aligned (s.reg Reg.ra) 4)
    (hout : ¬ D.mem (s.reg Reg.ra)) (hrun : Run c D s sf) :
    ∃ o ∈ S, o.2.Holds (entryEnv s) ∧ sf.pc = s.reg Reg.ra ∧ sf.exit = none ∧ sf.trace = s.trace ∧
      (∀ r ∈ outs, ∀ t, (outs.zip o.1).lookup r = some t → sf.reg r = t.W (entryEnv s)) ∧
      sf.mem = s.mem := by
  obtain ⟨l, hl, hall, hS⟩ := exploreOut_spec h
  obtain ⟨n, hn⟩ := (run_gen (tr := s.trace) hrun).toN
  have hLoad : LdSound (cfgOf c D).ldf := by
    intro ρ _ op m a _
    exact nf_eval ρ (.ld op m a)
  have hrep : Gen.Rep (traceMach s.trace) NoCompiler.ISA.RV64.Rel.Lowered.isa.ra (entryEnv s) (entrySide e) s :=
    ⟨hpc, hlive, fun _ _ => rfl, fun _ hk => absurd hk (Nat.not_lt_zero _), rfl, trivial, rfl⟩
  have r := Gen.explore_sound (traceSym s.trace) (cfgOf c D) rfl lookup_sound hLoad (Gen.callsOk_nil rfl)
    (show aligned ((entryEnv s).w 1) 4 from hal) rfl
    _ _ _ _ _ hl s n hrep (by simp [Path.Holds]) rfl hn
  obtain ⟨o, ho, hP, u, m, hRep', hRest, _, _⟩ := r
  have hRep := sideRep_of_rep hRep'
  obtain ⟨hret, hmem⟩ := hall o ho
  have hpcu : u.pc = s.reg Reg.ra := by
    have hp := hRep.1
    rw [hret] at hp
    exact hp
  have hfin : ¬ (traceMach s.trace).inD D u := fun h => hout (hpcu ▸ h.1)
  rw [Core.Run.N.final hRest hfin] at *
  refine ⟨(outs.map o.1.get, o.2), hS ▸ List.mem_map_of_mem ho, hP, hpcu, hRep.2.1, hRep.2.2.1, ?_, ?_⟩
  · intro r _ t ht
    have : t = o.1.get r := lookup_zip_get ht
    rw [this]
    exact hRep.2.2.2.1 r
  · rw [hRep.2.2.2.2, hmem]; rfl

/-- The observed registers agree on every pair of paths whose conditions hold. -/
def PairsAgree (pre : State → Prop) (SL SR : List (List Tm × Path)) : Prop :=
  ∀ s, pre s → ∀ oL ∈ SL, ∀ oR ∈ SR, oL.2.Holds (entryEnv s) → oR.2.Holds (entryEnv s) →
    oL.1.map (·.W (entryEnv s)) = oR.1.map (·.W (entryEnv s))

theorem lookup_zip_map {outs : List Reg} {ts us : List Tm} {f : Tm → Word}
    (hlen : ts.length = outs.length) (hlen' : us.length = outs.length)
    (h : ts.map f = us.map f) {r : Reg} (hr : r ∈ outs) :
    ∃ t u, (outs.zip ts).lookup r = some t ∧ (outs.zip us).lookup r = some u ∧ f t = f u := by
  induction outs generalizing ts us with
  | nil => cases hr
  | cons q rest ih =>
    cases ts with
    | nil => simp at hlen
    | cons t ts =>
      cases us with
      | nil => simp at hlen'
      | cons u us =>
        simp only [List.map_cons, List.cons.injEq] at h
        simp only [List.zip_cons_cons, List.lookup_cons]
        by_cases hq : r = q
        · subst hq; simp [h.1]
        · have hr' : r ∈ rest := by simpa [hq] using hr
          have := ih (by simpa using hlen) (by simpa using hlen') h.2 hr'
          have hb : (r == q) = false := by simpa using hq
          simpa [hb] using this

theorem exploreOut_len {c : Code} {D : Dom} {e : Word} {fuel : Nat} {outs : List Reg}
    {S : List (List Tm × Path)} (h : exploreOut c D e fuel outs = some S) :
    ∀ o ∈ S, o.1.length = outs.length := by
  obtain ⟨l, _, _, hS⟩ := exploreOut_spec h
  subst hS
  intro o ho
  obtain ⟨o', _, rfl⟩ := List.mem_map.1 ho
  simp

/-- Loop-free functions whose explored paths agree pairwise are partially equivalent (results
    `outs`; the memory is unchanged on both sides). -/
theorem bv_equiv {cL cR : Code} {DL DR : Dom} {eL eR : Word} {fL fR : Nat} {outs : List Reg}
    {pre : State → Prop} {SL SR : List (List Tm × Path)}
    (hL : exploreOut cL DL eL fL outs = some SL) (hR : exploreOut cR DR eR fR outs = some SR)
    (hres : PairsAgree pre SL SR) :
    PartialEquiv cL DL eL cR DR eR pre ⟨outs, 0⟩ := by
  intro s sL sR hpc hent hpre hrL hrR
  obtain ⟨oL, hoL, hPL, pcL, exL, trL, regL, memL⟩ :=
    reached hL hpc hent.live hent.retAligned hent.retL hrL
  obtain ⟨oR, hoR, hPR, pcR, exR, trR, regR, memR⟩ :=
    reached hR (s := s.setPc eR) rfl hent.live hent.retAligned hent.retR hrR
  have hagree := hres s hpre oL hoL oR hoR hPL hPR
  refine ⟨by rw [pcL, pcR]; rfl, by rw [exL, exR], by rw [trL, trR]; rfl, ?_, ?_⟩
  · intro r hr
    obtain ⟨t, u, ht, hu, htu⟩ :=
      lookup_zip_map (exploreOut_len hL oL hoL) (exploreOut_len hR oR hoR) hagree hr
    rw [regL r hr t ht, regR r hr u hu]
    exact htu
  · intro x _
    rw [memL, memR]; rfl

end NoCompiler.ISA.RV64.Rel.Bv
