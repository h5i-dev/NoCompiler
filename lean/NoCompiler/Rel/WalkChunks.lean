import NoCompiler.Rel.Walk

/-!
# The rows of the unchanged code, checked chunk by chunk

A whole image is never written as one array: it is a list of segments (`image base segs`), each a
separate constant of at most a few thousand words. The unchanged code's segments carry their
table rows (`Row`: the agreeing registers as a bit mask, the left constants). One kernel `decide`
per segment (`chunkOk`) checks its rows; `rowsOk_of_segs` assembles `Walk.RowsOk` from them
without evaluating the concatenation. Table lookups (`Vof`, `Kof`, `covOf`) find the segment by
its base and length fields only, so a segment's check never unfolds another segment's words.
-/
namespace NoCompiler.Rel.Walk
open NoCompiler NoCompiler.Rel NoCompiler.Rel.Agree

structure Row where
  regs : Nat
  k : Konst := []

structure Seg where
  base : Word
  n : Nat
  words : Array (BitVec 32)
  rows : Array Row := #[]
  /-- Unchanged code (has rows); `false` for the changed region. -/
  ctx : Bool := true

def Seg.code (s : Seg) : Code := ⟨s.base, s.words⟩

def flatW : List Seg → Array (BitVec 32)
  | [] => #[]
  | s :: rest => s.words ++ flatW rest

def image (base : Word) (segs : List Seg) : Code := ⟨base, flatW segs⟩

/-- Bool: the segments are contiguous from `b` and their bytes fit in `room`. -/
def laid : Word → Nat → List Seg → Bool
  | _, _, [] => true
  | b, room, s :: rest => s.base == b && decide (4 * s.n ≤ room) &&
      laid (b + BitVec.ofNat 64 (4 * s.n)) (room - 4 * s.n) rest

/-- A conjunction over a list, proved by one anonymous constructor (no list membership search). -/
def AllP {α : Type} (P : α → Prop) : List α → Prop
  | [] => True
  | a :: l => P a ∧ AllP P l

theorem AllP.mem {α : Type} {P : α → Prop} : ∀ {l : List α}, AllP P l → ∀ a ∈ l, P a
  | [], _, _, h => by cases h
  | _ :: _, ⟨ha, hl⟩, _, h => by
    rcases List.mem_cons.1 h with rfl | h
    · exact ha
    · exact AllP.mem hl _ h

theorem sub_split (x b c : Word) : x - b = (x - (b + c)) + c := by bv_omega
theorem sub_mid (x y z : Word) : x - z = (x - y) + (y - z) := by bv_omega

theorem toNat_add_of_lt {x y : Word} (h : x.toNat + y.toNat < 2 ^ 64) :
    (x + y).toNat = x.toNat + y.toNat := by
  rw [BitVec.toNat_add]; exact Nat.mod_eq_of_lt h

theorem laid_pos : ∀ (segs : List Seg) (b : Word) (room : Nat), room < 2 ^ 64 →
    laid b room segs = true → ∀ (k : Nat) (s : Seg), segs[k]? = some s →
      (s.base - b).toNat + 4 * s.n ≤ room
  | [], _, _, _, _, k, s, h => by simp at h
  | s0 :: rest, b, room, hr, hl, k, s, h => by
    simp only [laid, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hl
    obtain ⟨⟨hb, hn⟩, hl⟩ := hl
    cases k with
    | zero =>
      simp at h; subst h; subst hb; simp; exact hn
    | succ j =>
      simp only [List.getElem?_cons_succ] at h
      have ih := laid_pos rest _ _ (by omega) hl j s h
      have e : s.base - b = (s.base - (b + BitVec.ofNat 64 (4 * s0.n))) +
          BitVec.ofNat 64 (4 * s0.n) := sub_split _ _ _
      have h4 : (BitVec.ofNat 64 (4 * s0.n)).toNat = 4 * s0.n := by
        rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
      rw [e, toNat_add_of_lt (by rw [h4]; omega), h4]
      omega

/-- Inside segment `k`'s bytes, the whole image fetches what the segment fetches. -/
theorem image_fetch : ∀ (segs : List Seg) (b : Word) (room : Nat), room < 2 ^ 64 →
    laid b room segs = true → AllP (fun s => s.words.size = s.n) segs →
    ∀ (k : Nat) (s : Seg), segs[k]? = some s → ∀ pc, (pc - s.base).toNat < 4 * s.n →
      (image b segs).fetch pc = s.code.fetch pc
  | [], _, _, _, _, _, k, s, h, _, _ => by simp at h
  | s0 :: rest, b, room, hr, hl, ⟨sz0, szs⟩, k, s, h, pc, hin => by
    have hpos := laid_pos (s0 :: rest) b room hr hl k s h
    simp only [laid, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hl
    obtain ⟨⟨hb, hn⟩, hl⟩ := hl
    cases k with
    | zero =>
      simp at h; subst h; subst hb
      unfold image Code.fetch Seg.code
      simp only [flatW]
      split
      · rename_i h4
        rw [Array.getElem?_append_left (by rw [sz0]; omega)]
      · rfl
    | succ j =>
      simp only [List.getElem?_cons_succ] at h
      have ih := image_fetch rest _ _ (by omega) hl szs j s h pc hin
      rw [← ih]
      have hpos' := laid_pos rest _ _ (by omega) hl j s h
      have h4 : (BitVec.ofNat 64 (4 * s0.n)).toNat = 4 * s0.n := by
        rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
      -- offsets from the two bases
      have eo : (pc - b).toNat = (pc - (b + BitVec.ofNat 64 (4 * s0.n))).toNat + 4 * s0.n := by
        have e : pc - b = (pc - (b + BitVec.ofNat 64 (4 * s0.n))) +
            BitVec.ofNat 64 (4 * s0.n) := sub_split _ _ _
        have e2 : (pc - (b + BitVec.ofNat 64 (4 * s0.n))).toNat =
            (pc - s.base).toNat + (s.base - (b + BitVec.ofNat 64 (4 * s0.n))).toNat := by
          have : pc - (b + BitVec.ofNat 64 (4 * s0.n)) =
              (pc - s.base) + (s.base - (b + BitVec.ofNat 64 (4 * s0.n))) := sub_mid _ _ _
          rw [this, toNat_add_of_lt (by omega)]
        rw [e, toNat_add_of_lt (by rw [h4, e2]; omega), h4]
      unfold image Code.fetch
      simp only [flatW]
      rw [eo]
      generalize (pc - (b + BitVec.ofNat 64 (4 * s0.n))).toNat = o
      have hm : (o + 4 * s0.n) % 4 = o % 4 := by omega
      have hd : (o + 4 * s0.n) / 4 = o / 4 + s0.n := by omega
      rw [hm, hd]
      split
      · rw [Array.getElem?_append_right (by rw [sz0]; omega), sz0, Nat.add_sub_cancel]
      · rfl

/-! ## Table lookups -/

def Seg.idx (s : Seg) (q : Word) : Option Nat :=
  let off := (q - s.base).toNat
  if off % 4 == 0 && off / 4 < s.n then some (off / 4) else none

/-- The unchanged-code segment holding `q`, and the index. -/
def findSeg : List Seg → Word → Option (Seg × Nat)
  | [], _ => none
  | s :: rest, q =>
    if s.ctx then
      match s.idx q with
      | some i => some (s, i)
      | none => findSeg rest q
    else findSeg rest q

def covOf (segs : List Seg) (q : Word) : Bool := (findSeg segs q).isSome

def mask (n : Nat) : Reg → Bool := fun r => n.testBit r.val

def Vof (segs : List Seg) (dflt : Reg → Bool) (q : Word) : Reg → Bool :=
  match findSeg segs q with
  | some (s, i) => match s.rows[i]? with
    | some row => mask row.regs
    | none => dflt
  | none => dflt

def Kof (segs : List Seg) (q : Word) : Konst :=
  match findSeg segs q with
  | some (s, i) => match s.rows[i]? with
    | some row => row.k
    | none => []
  | none => []

theorem findSeg_some : ∀ {segs : List Seg} {q : Word} {s : Seg} {i : Nat},
    findSeg segs q = some (s, i) →
      ∃ k : Nat, segs[k]? = some s ∧ s.ctx = true ∧ (q - s.base).toNat = 4 * i ∧ i < s.n
  | [], _, _, _, h => by simp [findSeg] at h
  | s0 :: rest, q, s, i, h => by
    unfold findSeg at h
    split at h
    · rename_i hc
      split at h
      · rename_i j hj
        cases h
        unfold Seg.idx at hj
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hj
        split at hj
        · rename_i c
          cases hj
          exact ⟨0, rfl, hc, by omega, c.2⟩
        · cases hj
      · obtain ⟨k, hk, rest'⟩ := findSeg_some h
        exact ⟨k + 1, by simpa using hk, rest'⟩
    · obtain ⟨k, hk, rest'⟩ := findSeg_some h
      exact ⟨k + 1, by simpa using hk, rest'⟩

/-! ## The per-segment check -/

def rowsAll (T : Tab) : Word → List (BitVec 32) → Bool
  | _, [] => true
  | p, w :: ws => rowCore T p w && rowsAll T (p + 4) ws

/-- One kernel `decide` per segment. -/
def chunkOk (T : Tab) (s : Seg) : Bool :=
  s.words.size == s.n && rowsAll T s.base s.words.toList

theorem rowsAll_get {T : Tab} : ∀ {ws : List (BitVec 32)} {p : Word}, rowsAll T p ws = true →
    ∀ i (h : i < ws.length), rowCore T (p + BitVec.ofNat 64 (4 * i)) ws[i] = true
  | [], _, _, i, h => by simp at h
  | w :: ws, p, hr, i, h => by
    simp only [rowsAll, Bool.and_eq_true] at hr
    cases i with
    | zero => simpa using hr.1
    | succ j =>
      have := rowsAll_get hr.2 j (by simpa using h)
      have e : p + 4 + BitVec.ofNat 64 (4 * j) = p + BitVec.ofNat 64 (4 * (j + 1)) := by
        rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
        simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      rw [e] at this
      simpa using this

/-- **The rows of `C` from per-segment checks.** `segsL`, `segsR`: the two images' layouts, the
    same unchanged-code segments at the same positions (`same`). -/
theorem rowsOk_of_segs {T : Tab} {b : Word} {segsL segsR : List Seg}
    (hcov : T.cov = covOf segsL)
    (layL : laid b (2 ^ 64 - 1) segsL = true) (layR : laid b (2 ^ 64 - 1) segsR = true)
    (szL : AllP (fun s => s.words.size = s.n) segsL)
    (szR : AllP (fun s => s.words.size = s.n) segsR)
    (same : ∀ (k : Nat) (s : Seg), segsL[k]? = some s → s.ctx = true → segsR[k]? = some s)
    (ok : AllP (fun s => s.ctx = true → chunkOk T s = true) segsL) :
    RowsOk (image b segsL) (image b segsR) T := by
  intro p w cv hw
  rw [hcov] at cv
  unfold covOf at cv
  cases hf : findSeg segsL p with
  | none => rw [hf] at cv; cases cv
  | some si =>
    obtain ⟨s, i⟩ := si
    obtain ⟨k, hk, hc, off, hi⟩ := findSeg_some hf
    have hin : (p - s.base).toNat < 4 * s.n := by omega
    have fL := image_fetch segsL b _ (by decide) layL szL k s hk p hin
    have fR := image_fetch segsR b _ (by decide) layR szR k s (same k s hk hc) p hin
    have cok := AllP.mem ok s (List.mem_of_getElem? hk) hc
    simp only [chunkOk, Bool.and_eq_true, beq_iff_eq] at cok
    obtain ⟨hsz, rows⟩ := cok
    have hfs : s.code.fetch p = s.words[i]? := by
      unfold Code.fetch Seg.code
      simp only [off, Nat.mul_mod_right, if_pos, Nat.mul_div_cancel_left _ (by decide : 0 < 4)]
    have hiw : i < s.words.size := by omega
    rw [fL, hfs, Array.getElem?_eq_getElem hiw] at hw
    cases hw
    refine ⟨by rw [fR, hfs, Array.getElem?_eq_getElem hiw], ?_⟩
    have := rowsAll_get rows i (by simpa using hiw)
    have ep : s.base + BitVec.ofNat 64 (4 * i) = p := by
      apply BitVec.eq_of_toNat_eq
      have : p = s.base + (p - s.base) := by bv_omega
      conv => rhs; rw [this]
      congr 1
      rw [BitVec.add_comm s.base, BitVec.add_comm s.base]
      congr 1
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ofNat, off]; exact Nat.mod_eq_of_lt (by omega)
    rw [ep] at this
    simpa using this

/-- `C`'s rows never cover a byte of the changed region `[(a, len)]` (Bool, one point each). -/
theorem covD_of_points {T : Tab} {a : Word} {len : Nat} (hD : T.D = [(a, len)])
    (h : (List.range len).all (fun j => !T.cov (a + BitVec.ofNat 64 j)) = true) :
    ∀ q, T.cov q = true → ¬ T.D.mem q := by
  intro q cq hm
  rw [hD] at hm
  simp only [Dom.mem, List.any_cons, List.any_nil, Bool.or_false, decide_eq_true_eq] at hm
  have := List.all_eq_true.1 h _ (List.mem_range.2 hm)
  have e : a + BitVec.ofNat 64 (q - a).toNat = q := by
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]; bv_omega
  rw [e, cq] at this
  cases this

/-- The changed region is segment `k` of the left image: the image fetches like its code there. -/
theorem instr_of_seg {b : Word} {segs : List Seg} {k : Nat} {s : Seg}
    (lay : laid b (2 ^ 64 - 1) segs = true) (sz : AllP (fun s => s.words.size = s.n) segs)
    (hk : segs[k]? = some s) :
    ∀ pc, Dom.mem [(s.base, 4 * s.n)] pc → (image b segs).instr pc = s.code.instr pc := by
  intro pc hm
  simp only [Dom.mem, List.any_cons, List.any_nil, Bool.or_false, decide_eq_true_eq] at hm
  unfold Code.instr
  rw [image_fetch segs b _ (by decide) lay sz k s hk pc hm]

/-- No `jalr` in the unchanged code's segments (per-segment Bool). -/
def noJalrSeg (s : Seg) : Bool :=
  s.words.toList.all fun w => match decode w with
    | some (.jalr ..) => false
    | _ => true

theorem noJalr_of_segs {T : Tab} {b : Word} {segs : List Seg} (hcov : T.cov = covOf segs)
    (lay : laid b (2 ^ 64 - 1) segs = true) (sz : AllP (fun s => s.words.size = s.n) segs)
    (nj : AllP (fun s => s.ctx = true → noJalrSeg s = true) segs) :
    ∀ p w, T.cov p = true → (image b segs).fetch p = some w →
      ∀ rd rs off, decode w ≠ some (.jalr rd rs off) := by
  intro p w cv hw rd rs off hd
  rw [hcov] at cv
  unfold covOf at cv
  cases hf : findSeg segs p with
  | none => rw [hf] at cv; cases cv
  | some si =>
    obtain ⟨s, i⟩ := si
    obtain ⟨k, hk, hc, off', hi⟩ := findSeg_some hf
    have fL := image_fetch segs b _ (by decide) lay sz k s hk p (by omega)
    rw [fL] at hw
    have hm : w ∈ s.words.toList := by
      have hfs : s.code.fetch p = s.words[i]? := by
        unfold Code.fetch Seg.code
        simp only [off', Nat.mul_mod_right, if_pos, Nat.mul_div_cancel_left _ (by decide : 0 < 4)]
      rw [hfs] at hw
      exact Array.mem_toList_iff.2 (Array.mem_of_getElem? hw)
    have := List.all_eq_true.1 (AllP.mem nj s (List.mem_of_getElem? hk) hc) w hm
    rw [hd] at this
    cases this

end NoCompiler.Rel.Walk

namespace NoCompiler.Rel.Walk
open NoCompiler NoCompiler.Rel NoCompiler.Rel.Agree

theorem chunkOk_size {T : Tab} {s : Seg} (h : chunkOk T s = true) : s.words.size = s.n := by
  simp only [chunkOk, Bool.and_eq_true, beq_iff_eq] at h; exact h.1

/-- Position-wise relation of two lists of equal length. -/
def AllP2 {α : Type} (R : α → α → Prop) : List α → List α → Prop
  | [], [] => True
  | a :: l, b :: m => R a b ∧ AllP2 R l m
  | _, _ => False

/-- The two layouts have the same unchanged-code segments at the same positions. -/
theorem same_of_AllP2 : ∀ {segsL segsR : List Seg},
    AllP2 (fun a b => a.ctx = true → b = a) segsL segsR →
    ∀ (k : Nat) (s : Seg), segsL[k]? = some s → s.ctx = true → segsR[k]? = some s
  | [], [], _, k, s, h, _ => by simp at h
  | a :: l, b :: m, ⟨hab, hr⟩, k, s, h, hc => by
    cases k with
    | zero => simp at h ⊢; subst h; exact hab hc
    | succ j => simpa using same_of_AllP2 hr j s (by simpa using h) hc
  | [], _ :: _, h, _, _, _, _ => h.elim
  | _ :: _, [], h, _, _, _, _ => h.elim

/-- No ECALL in segment `k` of an image, on its bytes. -/
theorem noEcall_of_seg {b : Word} {segs : List Seg} {k : Nat} {s : Seg}
    (lay : laid b (2 ^ 64 - 1) segs = true) (sz : AllP (fun s => s.words.size = s.n) segs)
    (hk : segs[k]? = some s) (h : s.words.toList.all (fun w => decode w != some .ecall) = true) :
    ∀ pc, Dom.mem [(s.base, 4 * s.n)] pc → (image b segs).instr pc ≠ some .ecall := by
  intro pc hm hi
  rw [instr_of_seg lay sz hk pc hm] at hi
  obtain ⟨w, hw, hd⟩ := fetch_of_instr hi
  have hm' : w ∈ s.words.toList := by
    unfold Code.fetch Seg.code at hw
    simp only at hw
    split at hw
    · exact Array.mem_toList_iff.2 (Array.mem_of_getElem? hw)
    · cases hw
  have := List.all_eq_true.1 h w hm'
  rw [hd] at this
  simp at this

theorem k0_of_nil {T : Tab} {s : State} (h : T.K s.pc = []) : KHolds (T.K s.pc) s := by
  rw [h]; intro x hx; cases hx

end NoCompiler.Rel.Walk
