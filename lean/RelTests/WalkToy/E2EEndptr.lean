import RelTests.WalkToy.Box
import RelTests.WalkToy.RelEndptr
/-
Candidate `B′` = `sum_endptr` (examples/rel/sum_endptr.s), connected to the one-time facts of the original program
(`Ctx.ok`, `Typed.callPre`, imported as `.olean`). Elaborated per candidate: this file and
`RelEndptr.lean` (B vs B′) only.
-/
namespace RelTests.WalkToy.E2EEndptr
open NoCompiler NoCompiler.Rel NoCompiler.Rel.Agree NoCompiler.Rel.Walk RelTests.WalkToy

/-- The candidate segment: B′'s words at B's place. -/
def seg' : Seg := { base := 0x11120#64, n := 9, words := RelEndptr.codeR.words, ctx := false }

/-- The candidate's whole image: the original with `sum` replaced. -/
def W' : Code := image 0x11100#64 (segs.set 1 seg')

theorem seg_sz : seg'.words.size = seg'.n := by decide
theorem seg_code : seg'.code = RelEndptr.codeR := rfl

/-- Registers known equal along B′ from entry states agreeing on `E` (its run-transport
    certificate). -/
def tbl : List (Word × (Reg → Bool)) := [(0x11120, E), (0x11124, ofList (saved ++ [1, 10, 11, 12])),
   (0x11128, ofList (saved ++ [1, 10, 11, 12])), (0x1112c, ofList (saved ++ [1, 10, 11, 12])),
   (0x11130, ofList (saved ++ [1, 10, 11, 12, 13])), (0x11134, ofList (saved ++ [1, 10, 11, 12, 13])),
   (0x11138, ofList (saved ++ [1, 10, 11, 12, 13])), (0x1113c, ofList (saved ++ [1, 10, 11, 12])),
   (0x11140, ofList (saved ++ [1, 10, 11, 12]))]
def VR (q : Word) : Reg → Bool := match tbl.lookup q with | some v => v | none => Eret

theorem lookup_mem {α β : Type} [BEq α] [LawfulBEq α] {l : List (α × β)} {a : α} {b : β}
    (h : l.lookup a = some b) : (a, b) ∈ l := by
  induction l with
  | nil => simp at h
  | cons p t ih =>
    rcases p with ⟨k, v⟩
    simp only [List.lookup] at h
    by_cases e : a = k
    · subst e; simp at h; subst h; simp
    · have : (a == k) = false := by simpa using e
      rw [this] at h; exact List.mem_cons_of_mem _ (ih h)

theorem cand : Cand RelEndptr.codeR VR RelEndptr.fnR.sig RelEndptr.cert.obs where
  certR := by decide +kernel
  outsideR := by
    intro q hq
    unfold VR
    cases hl : tbl.lookup q with
    | none => rfl
    | some v =>
      exfalso
      have keys : tbl.all (fun e => RelEndptr.codeR.entries.any (·.1 == e.1)) = true := by decide +kernel
      obtain ⟨e, he, hk⟩ := List.any_eq_true.1 (List.all_eq_true.1 keys (q, v) (lookup_mem hl))
      exact hq e.2 (by simp only [beq_iff_eq] at hk; rw [← hk]; exact he)
  VR_ret := by
    intro q
    unfold VR
    cases hl : tbl.lookup q with
    | none => decide
    | some v =>
      have all : tbl.all (fun e => sub Eret e.2) = true := by decide +kernel
      exact List.all_eq_true.1 all _ (lookup_mem hl)
  VR0 := rfl
  entries_in := by decide +kernel
  teq := fun TE s a h1 h2 h3 => RelEndptr.total_equiv_left TE s a h1 h2 h3
  out10 := by decide
  zone0 := rfl

/-- **Whole program, partial**: every finished run of the original and of the candidate from an
    admitted start of `main` end alike, in every common environment. -/
theorem e2e (Env : Walk.Env) (TE : Typed.TokEnv) {s0 : State} {a : Typed.Val × Typed.TokFp}
    (he : Entry Typed.Dmain Typed.fn_main.entry s0) (hpre : (Typed.sig_main.spec TE).pre a s0)
    {l r : State} (runL : Core.Run (StepE Env W Perm.top) Live s0 l)
    (runR : Core.Run (StepE Env W' Perm.top) Live s0 r) : l.exit = r.exit ∧ l.trace = r.trace :=
  walk_set (s' := seg') ok rfl rfl seg_sz he.pc (cand.box seg_code TE (Typed.callPre TE he hpre Env)) runL runR

/-- **Whole program: the original finishes ⇒ the candidate finishes alike.** -/
theorem e2e_total (Env : Walk.Env) (TE : Typed.TokEnv) {s0 : State} {a : Typed.Val × Typed.TokFp}
    (he : Entry Typed.Dmain Typed.fn_main.entry s0) (hpre : (Typed.sig_main.spec TE).pre a s0)
    {l : State} (runL : Core.Run (StepE Env W Perm.top) Live s0 l) :
    ∃ r, Core.Run (StepE Env W' Perm.top) Live s0 r ∧ l.exit = r.exit ∧ l.trace = r.trace :=
  walk_total_set (s' := seg') ok rfl rfl seg_sz (by decide +kernel) he.pc
    (cand.box seg_code TE (Typed.callPre TE he hpre Env)) (cand.boxT seg_code TE (Typed.callPre TE he hpre Env))
    runL

end RelTests.WalkToy.E2EEndptr

#print axioms RelTests.WalkToy.E2EEndptr.e2e
#print axioms RelTests.WalkToy.E2EEndptr.e2e_total
