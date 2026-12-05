import RelTests.WalkToy.Box
import RelTests.WalkToy.RelEndptr
/-
Candidate `B′` of `sum`, on its own: its segment (at `sum`'s place) and `Cand` (its register
certificate for run transport and its relational theorem vs `sum`). Independent of the unchanged
code: the toy (`E2EEndptr.lean`) and the generated programs (`walk-gen`) both import it.
-/
namespace RelTests.WalkToy.CandEndptr
open NoCompiler NoCompiler.Rel NoCompiler.Rel.Agree NoCompiler.Rel.Walk RelTests.WalkToy

/-- The candidate segment: B′'s words at B's place. -/
def seg' : Seg := { base := 0x11120#64, n := 9, words := RelEndptr.codeR.words, ctx := false }
theorem seg_sz : seg'.words.size = seg'.n := by decide
theorem seg_code : seg'.code = RelEndptr.codeR := rfl
theorem seg_noEc : seg'.words.toList.all (fun w => decode w != some .ecall) = true := by decide +kernel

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

end RelTests.WalkToy.CandEndptr
