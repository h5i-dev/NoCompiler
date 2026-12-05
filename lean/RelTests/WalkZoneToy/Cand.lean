import RelTests.WalkZoneToy.Box
import RelTests.WalkZoneToy.Rel
/-
Candidate `f′` of `f` (`a1` kept at `0(sp)` instead of `8(sp)`, the load into `t0`), on its own:
its segment at `f`'s place and `CandZ` (its run-transport certificate and its relational theorem
from entries that differ in the 16 bytes below sp, `Rel.total_equiv_left_zone`).
-/
namespace RelTests.WalkZoneToy.Cand
open NoCompiler NoCompiler.Rel NoCompiler.Rel.Agree NoCompiler.Rel.Walk RelTests.WalkZoneToy

/-- The candidate segment: f′'s words at f's place. -/
def seg' : Seg := { base := 0x11120#64, n := 7, words := Rel.codeR.words, ctx := false }
theorem seg_sz : seg'.words.size = seg'.n := by decide
theorem seg_code : seg'.code = Rel.codeR := rfl
theorem seg_noEc : seg'.words.toList.all (fun w => decode w != some .ecall) = true := by decide +kernel

/-- Registers known equal along f′ from entry states agreeing on `E` (and in memory). -/
def tbl : List (Word × (Reg → Bool)) :=
  [(0x11120, E), (0x11124, E), (0x11128, E), (0x1112c, ofList (saved ++ [1, 5, 10, 11])),
   (0x11130, ofList (saved ++ [1, 5, 10, 11])), (0x11134, ofList (saved ++ [1, 5, 10, 11])),
   (0x11138, ofList (saved ++ [1, 5, 10, 11]))]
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

theorem cand : CandZ Rel.codeR VR Rel.fnR.sig Rel.cert.obs 16 where
  certR := by decide +kernel
  outsideR := by
    intro q hq
    unfold VR
    cases hl : tbl.lookup q with
    | none => rfl
    | some v =>
      exfalso
      have keys : tbl.all (fun e => Rel.codeR.entries.any (·.1 == e.1)) = true := by decide +kernel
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
  teq := fun TE s t a h1 h2 h3 h4 => Rel.total_equiv_left_zone TE s t a h1 h2 h3 h4
  out10 := by decide

end RelTests.WalkZoneToy.Cand
