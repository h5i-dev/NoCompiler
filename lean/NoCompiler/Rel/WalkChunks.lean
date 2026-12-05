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
  /-- Targets of an indirect jump at this row (`Tab.J`). -/
  j : List Word := []

/-- Rows by index, split on the low bit at each level: a lookup is O(log n) kernel steps (an
    array literal is O(index)). -/
inductive RTree where
  | nil
  | leaf (r : Row)
  | node (l r : RTree)

def RTree.get : RTree → Nat → Option Row
  | .nil, _ => none
  | .leaf r, i => if i == 0 then some r else none
  | .node l r, i => if i % 2 == 0 then l.get (i / 2) else r.get (i / 2)

structure Seg where
  base : Word
  n : Nat
  words : Array (BitVec 32)
  rows : RTree := .nil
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

/-- A segment search is sound for a layout: what it finds is an unchanged-code segment of the
    layout, and the index is in range. -/
def FindOk (segs : List Seg) (find : Word → Option (Seg × Nat)) : Prop :=
  ∀ q s i, find q = some (s, i) →
    ∃ k : Nat, segs[k]? = some s ∧ s.ctx = true ∧ (q - s.base).toNat = 4 * i ∧ i < s.n

/-- Segments as a search tree on their bases (O(log #segments) per lookup). Soundness does not
    depend on the order: `find` returns only a segment whose range holds `q`. -/
inductive STree where
  | leaf
  | node (s : Seg) (l r : STree)

def STree.find : STree → Word → Option (Seg × Nat)
  | .leaf, _ => none
  | .node s l r, q =>
    match s.idx q with
    | some i => some (s, i)
    | none => if q.toNat < s.base.toNat then l.find q else r.find q

def STree.toList : STree → List Seg
  | .leaf => []
  | .node s l r => l.toList ++ s :: r.toList

def mask (n : Nat) : Reg → Bool := fun r => n.testBit r.val

def Vof (find : Word → Option (Seg × Nat)) (dflt : Reg → Bool) (q : Word) : Reg → Bool :=
  match find q with
  | some (s, i) => match s.rows.get i with
    | some row => mask row.regs
    | none => dflt
  | none => dflt

def Kof (find : Word → Option (Seg × Nat)) (q : Word) : Konst :=
  match find q with
  | some (s, i) => match s.rows.get i with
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

theorem findOk_list (segs : List Seg) : FindOk segs (findSeg segs) := fun _ _ _ h => findSeg_some h

theorem idx_some {s : Seg} {q : Word} {i : Nat} (h : s.idx q = some i) :
    (q - s.base).toNat = 4 * i ∧ i < s.n := by
  unfold Seg.idx at h
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  split at h
  · rename_i c; cases h; exact ⟨by omega, c.2⟩
  · cases h

theorem STree.find_some : ∀ {t : STree} {q : Word} {s : Seg} {i : Nat}, t.find q = some (s, i) →
    s ∈ t.toList ∧ (q - s.base).toNat = 4 * i ∧ i < s.n
  | .leaf, _, _, _, h => by simp [STree.find] at h
  | .node s0 l r, q, s, i, h => by
    simp only [STree.find] at h
    split at h
    · rename_i j hj
      cases h
      exact ⟨by simp [STree.toList], idx_some hj⟩
    · split at h
      · obtain ⟨m, rest⟩ := STree.find_some h
        exact ⟨by simp [STree.toList, m], rest⟩
      · obtain ⟨m, rest⟩ := STree.find_some h
        exact ⟨by simp [STree.toList, m], rest⟩

/-- The tree holds exactly the layout's unchanged-code segments (checked by `rfl`: the leaves are
    the same constants). -/
theorem findOk_tree {segs : List Seg} {t : STree} (ht : t.toList = segs.filter (·.ctx)) :
    FindOk segs t.find := by
  intro q s i h
  obtain ⟨m, off, hi⟩ := STree.find_some h
  rw [ht, List.mem_filter] at m
  obtain ⟨k, hk⟩ := List.mem_iff_getElem?.1 m.1
  exact ⟨k, hk, m.2, off, hi⟩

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
    {find : Word → Option (Seg × Nat)} (hfind : FindOk segsL find)
    (hcov : T.cov = fun q => (find q).isSome)
    (layL : laid b (2 ^ 64 - 1) segsL = true) (layR : laid b (2 ^ 64 - 1) segsR = true)
    (szL : AllP (fun s => s.words.size = s.n) segsL)
    (szR : AllP (fun s => s.words.size = s.n) segsR)
    (same : ∀ (k : Nat) (s : Seg), segsL[k]? = some s → s.ctx = true → segsR[k]? = some s)
    (ok : AllP (fun s => s.ctx = true → chunkOk T s = true) segsL) :
    RowsOk (image b segsL) (image b segsR) T := by
  intro p w cv hw
  rw [hcov] at cv
  simp only at cv
  cases hf : find p with
  | none => rw [hf] at cv; cases cv
  | some si =>
    obtain ⟨s, i⟩ := si
    obtain ⟨k, hk, hc, off, hi⟩ := hfind _ _ _ hf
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

theorem noJalr_of_segs {T : Tab} {b : Word} {segs : List Seg}
    {find : Word → Option (Seg × Nat)} (hfind : FindOk segs find)
    (hcov : T.cov = fun q => (find q).isSome)
    (lay : laid b (2 ^ 64 - 1) segs = true) (sz : AllP (fun s => s.words.size = s.n) segs)
    (nj : AllP (fun s => s.ctx = true → noJalrSeg s = true) segs) :
    ∀ p w, T.cov p = true → (image b segs).fetch p = some w →
      ∀ rd rs off, decode w ≠ some (.jalr rd rs off) := by
  intro p w cv hw rd rs off hd
  rw [hcov] at cv
  simp only at cv
  cases hf : find p with
  | none => rw [hf] at cv; cases cv
  | some si =>
    obtain ⟨s, i⟩ := si
    obtain ⟨k, hk, hc, off', hi⟩ := hfind _ _ _ hf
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

/-! ## Register sets as bit masks (what the kernel evaluates)

`Tab.V` is a function per register; a check written with it evaluates the table lookup once
per register. `TabM` holds the same tables as `Nat` masks; `rowM` uses only `&&&`, `|||`,
`testBit` (accelerated in the kernel), and `rowM_sound` gives `rowCore` of `TabM.tab`. -/
namespace NoCompiler.Rel.Walk
open NoCompiler NoCompiler.Rel NoCompiler.Rel.Agree

structure TabM where
  D : Dom
  e : Word
  V : Word → Nat
  K : Word → Konst
  Ein : Nat
  Eret : Nat
  cov : Word → Bool
  J : Word → List Word

def TabM.tab (T : TabM) : Tab :=
  { D := T.D, e := T.e, V := fun q => mask (T.V q), K := T.K, Ein := mask T.Ein,
    Eret := mask T.Eret, cov := T.cov, J := T.J }

def subM (a b : Nat) : Bool := a &&& b == a

def afterM (m : Nat) (i : Instr) : Nat :=
  match dest i with
  | some rd => m ||| 2 ^ rd.val
  | none => m

def succOkM (T : TabM) (p : Word) (i : Instr) (A : Nat) (Ka : Konst) (q : Word) : Bool :=
  if decide (T.D.mem q) then
    q == T.e && isCallRa i && subM T.Ein A && subM (T.V (p + 4)) T.Eret && T.cov (p + 4) &&
      ((p + 4).toNat % 4 == 0) &&
      (T.K (p + 4)).all (fun x => decide (x.1 ∈ preservedRegs) && Ka.any (· == x))
  else T.cov q && subM (T.V q) A && ksub (T.K q) Ka

def rowM (T : TabM) (p : Word) (w : BitVec 32) : Bool :=
    match decode w with
    | none => true
    | some i =>
      if i == .ecall then
        (T.V p).testBit 10 && (T.V p).testBit 17 &&
          (exitKnown (T.K p) || (sysRegs (mask (T.V p)) &&
            succOkM T p i (T.V p ||| 2 ^ 10) ((T.K p).filter (·.1 != 10)) (p + 4)))
      else
        readsOk (mask (T.V p)) i &&
          (match succs p i with
           | some qs => qs
           | none => T.J p).all (succOkM T p i (afterM (T.V p) i) (kAfter (T.K p) i))

theorem subM_sub {a b : Nat} (h : subM a b = true) : sub (mask a) (mask b) = true := by
  unfold sub
  apply List.all_eq_true.2
  intro r _
  simp only [subM, beq_iff_eq] at h
  have e := congrArg (fun n => n.testBit r.val) h
  simp only [Nat.testBit_and] at e
  simp only [mask, Bool.or_eq_true, Bool.not_eq_true']
  cases ha : a.testBit r.val
  · exact Or.inl rfl
  · rw [ha] at e; simp at e; exact Or.inr e

theorem mask_or_pow (m : Nat) (rd : Reg) : mask (m ||| 2 ^ rd.val) = add (mask m) rd := by
  funext r
  simp only [mask, add, Nat.testBit_or, Nat.testBit_two_pow]
  by_cases h : r = rd
  · subst h; simp
  · have : rd.val ≠ r.val := fun e => h (Fin.ext e.symm)
    simp [h, this, Bool.or_comm]

theorem mask_afterM (m : Nat) (i : Instr) : mask (afterM m i) = after (mask m) i := by
  unfold afterM after
  cases dest i with
  | none => rfl
  | some rd => exact mask_or_pow m rd

theorem succOkM_sound {T : TabM} {p : Word} {i : Instr} {A : Nat} {Ka : Konst} {q : Word}
    (h : succOkM T p i A Ka q = true) : succOk T.tab p i (mask A) Ka q = true := by
  unfold succOkM at h
  unfold succOk
  simp only [TabM.tab]
  by_cases hD : T.D.mem q
  · simp only [hD, decide_true, ite_true, Bool.and_eq_true] at h ⊢
    obtain ⟨⟨⟨⟨⟨⟨a1, a2⟩, a3⟩, a4⟩, a5⟩, a6⟩, a7⟩ := h
    exact ⟨⟨⟨⟨⟨⟨a1, a2⟩, subM_sub a3⟩, subM_sub a4⟩, a5⟩, a6⟩, a7⟩
  · simp only [hD, decide_false, Bool.false_eq_true, ite_false, Bool.and_eq_true] at h ⊢
    obtain ⟨⟨a1, a2⟩, a3⟩ := h
    exact ⟨⟨a1, subM_sub a2⟩, a3⟩

theorem all_mono {α : Type} {P Q : α → Bool} {l : List α} (hpq : ∀ x, P x = true → Q x = true)
    (h : l.all P = true) : l.all Q = true :=
  List.all_eq_true.2 fun x hx => hpq x (List.all_eq_true.1 h x hx)

theorem rowM_sound {T : TabM} {p : Word} {w : BitVec 32} (h : rowM T p w = true) :
    rowCore T.tab p w = true := by
  unfold rowM at h
  unfold rowCore
  simp only [TabM.tab] at *
  cases hd : decode w with
  | none => rfl
  | some i =>
    rw [hd] at h
    simp only at h ⊢
    by_cases he : (i == .ecall) = true
    · rw [if_pos he] at h ⊢
      simp only [Bool.and_eq_true, Bool.or_eq_true] at h ⊢
      obtain ⟨⟨a10, a17⟩, r⟩ := h
      refine ⟨⟨a10, a17⟩, ?_⟩
      rcases r with r | ⟨sr, sc⟩
      · exact Or.inl r
      · refine Or.inr ⟨sr, ?_⟩
        have := succOkM_sound sc
        rwa [show T.V p ||| 2 ^ 10 = T.V p ||| 2 ^ (10 : Reg).val from rfl, mask_or_pow] at this
    · rw [if_neg he] at h ⊢
      simp only [Bool.and_eq_true] at h ⊢
      obtain ⟨rd, sc⟩ := h
      refine ⟨rd, all_mono (fun q hq => ?_) sc⟩
      have := succOkM_sound hq
      rwa [mask_afterM] at this

def rowsAllM (T : TabM) : Word → List (BitVec 32) → Bool
  | _, [] => true
  | p, w :: ws => rowM T p w && rowsAllM T (p + 4) ws

/-- One kernel `decide` per segment, on masks. -/
def chunkOkM (T : TabM) (s : Seg) : Bool :=
  s.words.size == s.n && rowsAllM T s.base s.words.toList

theorem rowsAllM_sound {T : TabM} : ∀ {ws : List (BitVec 32)} {p : Word},
    rowsAllM T p ws = true → rowsAll T.tab p ws = true
  | [], _, _ => rfl
  | w :: ws, p, h => by
    simp only [rowsAllM, rowsAll, Bool.and_eq_true] at h ⊢
    exact ⟨rowM_sound h.1, rowsAllM_sound h.2⟩

theorem chunkOkM_sound {T : TabM} {s : Seg} (h : chunkOkM T s = true) : chunkOk T.tab s = true := by
  simp only [chunkOkM, chunkOk, Bool.and_eq_true] at h ⊢
  exact ⟨h.1, rowsAllM_sound h.2⟩

/-- Mask-valued lookups. -/
def VofM (find : Word → Option (Seg × Nat)) (dflt : Nat) (q : Word) : Nat :=
  match find q with
  | some (s, i) => match s.rows.get i with
    | some row => row.regs
    | none => dflt
  | none => dflt

def Jof (find : Word → Option (Seg × Nat)) (q : Word) : List Word :=
  match find q with
  | some (s, i) => match s.rows.get i with
    | some row => row.j
    | none => []
  | none => []

/-! ## One check of the original, many candidates

A candidate's image is the original layout with the changed (non-`ctx`) segment `k` replaced by a
segment of the same base and size. Everything about the unchanged code is proved once on the
original layout (`rowsOkL_of_segs`); for a candidate, `fetch_set` gives "the covered words are the
same" generically, and only `segs[k]? = some s0` and the new segment's size are evaluated. -/

/-- `RowsOkL` from per-segment checks (the original image alone). -/
theorem rowsOkL_of_segs {T : Tab} {b : Word} {segs : List Seg}
    {find : Word → Option (Seg × Nat)} (hfind : FindOk segs find)
    (hcov : T.cov = fun q => (find q).isSome)
    (lay : laid b (2 ^ 64 - 1) segs = true) (sz : AllP (fun s => s.words.size = s.n) segs)
    (ok : AllP (fun s => s.ctx = true → chunkOk T s = true) segs) :
    RowsOkL (image b segs) T :=
  fun p w cv hw => (rowsOk_of_segs hfind hcov lay lay sz sz (fun _ _ h _ => h) ok p w cv hw).2

theorem laid_set : ∀ (segs : List Seg) (b : Word) (room k : Nat) (s s' : Seg),
    segs[k]? = some s → s'.base = s.base → s'.n = s.n →
    laid b room segs = true → laid b room (segs.set k s') = true
  | [], _, _, _, _, _, h, _, _, _ => by simp at h
  | s0 :: rest, b, room, k, s, s', h, hb, hn, hl => by
    cases k with
    | zero =>
      simp at h; subst h
      simp only [List.set_cons_zero, laid, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hl ⊢
      rw [hb, hn]; exact hl
    | succ j =>
      simp only [List.getElem?_cons_succ] at h
      simp only [List.set_cons_succ, laid, Bool.and_eq_true] at hl ⊢
      exact ⟨hl.1, laid_set rest _ _ j s s' h hb hn hl.2⟩

theorem AllP.set {α : Type} {P : α → Prop} :
    ∀ {l : List α} (k : Nat) {a : α}, AllP P l → P a → AllP P (l.set k a)
  | [], _, _, _, _ => trivial
  | _ :: _, 0, _, ⟨_, hl⟩, ha => ⟨ha, hl⟩
  | _ :: _, k + 1, _, ⟨hx, hl⟩, ha => ⟨hx, AllP.set k hl ha⟩

theorem getElem?_set_ctx {segs : List Seg} {k : Nat} {s0 s' : Seg} (hk : segs[k]? = some s0)
    (hc : s0.ctx = false) : ∀ (j : Nat) (s : Seg), segs[j]? = some s → s.ctx = true →
      (segs.set k s')[j]? = some s := by
  intro j s hj hs
  by_cases e : k = j
  · subst e; rw [hk] at hj; cases hj; rw [hc] at hs; cases hs
  · rw [List.getElem?_set_ne e]; exact hj

/-- **A candidate fetches like the original on every covered address.** -/
theorem fetch_set {b : Word} {segs : List Seg} {find : Word → Option (Seg × Nat)}
    (hfind : FindOk segs find) (lay : laid b (2 ^ 64 - 1) segs = true)
    (sz : AllP (fun s => s.words.size = s.n) segs) {k : Nat} {s0 s' : Seg}
    (hk : segs[k]? = some s0) (hc : s0.ctx = false) (hb : s'.base = s0.base) (hn : s'.n = s0.n)
    (hsz : s'.words.size = s'.n) :
    ∀ p, (find p).isSome = true → (image b (segs.set k s')).fetch p = (image b segs).fetch p := by
  intro p cv
  cases hf : find p with
  | none => rw [hf] at cv; cases cv
  | some si =>
    obtain ⟨s, i⟩ := si
    obtain ⟨j, hj, hcj, off, hi⟩ := hfind _ _ _ hf
    have hin : (p - s.base).toNat < 4 * s.n := by omega
    rw [image_fetch segs b _ (by decide) lay sz j s hj p hin,
      image_fetch (segs.set k s') b _ (by decide) (laid_set segs b _ k s0 s' hk hb hn lay)
        (AllP.set k sz hsz) j s (getElem?_set_ctx hk hc j s hj hcj) p hin]

theorem getElem?_set_same {α : Type} {l : List α} {k : Nat} {a b : α} (hk : l[k]? = some a) :
    (l.set k b)[k]? = some b := by
  have hlt : k < l.length := by
    rcases Nat.lt_or_ge k l.length with h | h
    · exact h
    · rw [List.getElem?_eq_none h] at hk; cases hk
  exact List.getElem?_set_self hlt

/-- In the replaced segment, a candidate's image decodes like the new segment. -/
theorem instr_of_set {b : Word} {segs : List Seg} {k : Nat} {s0 s' : Seg}
    (lay : laid b (2 ^ 64 - 1) segs = true) (sz : AllP (fun s => s.words.size = s.n) segs)
    (hk : segs[k]? = some s0) (hb : s'.base = s0.base) (hn : s'.n = s0.n)
    (hsz : s'.words.size = s'.n) :
    ∀ pc, Dom.mem [(s'.base, 4 * s'.n)] pc → (image b (segs.set k s')).instr pc = s'.code.instr pc :=
  instr_of_seg (laid_set segs b _ k s0 s' hk hb hn lay) (AllP.set k sz hsz) (getElem?_set_same hk)

/-- No ECALL in the replaced segment of a candidate (Bool on its words). -/
theorem noEcall_of_set {b : Word} {segs : List Seg} {k : Nat} {s0 s' : Seg}
    (lay : laid b (2 ^ 64 - 1) segs = true) (sz : AllP (fun s => s.words.size = s.n) segs)
    (hk : segs[k]? = some s0) (hb : s'.base = s0.base) (hn : s'.n = s0.n)
    (hsz : s'.words.size = s'.n)
    (h : s'.words.toList.all (fun w => decode w != some .ecall) = true) :
    ∀ pc, Dom.mem [(s'.base, 4 * s'.n)] pc → (image b (segs.set k s')).instr pc ≠ some .ecall :=
  noEcall_of_seg (laid_set segs b _ k s0 s' hk hb hn lay) (AllP.set k sz hsz) (getElem?_set_same hk) h


/-! ## The zone rows (`RowsZ`) chunk by chunk, like `rowsOkL_of_segs` -/

def rowsAllZ (T : Tab) : Word → List (BitVec 32) → Bool
  | _, [] => true
  | p, w :: ws => rowZ T p w && rowsAllZ T (p + 4) ws

def chunkOkZ (T : Tab) (s : Seg) : Bool :=
  s.words.size == s.n && rowsAllZ T s.base s.words.toList

theorem rowsAllZ_get {T : Tab} : ∀ {ws : List (BitVec 32)} {p : Word}, rowsAllZ T p ws = true →
    ∀ i (h : i < ws.length), rowZ T (p + BitVec.ofNat 64 (4 * i)) ws[i] = true
  | [], _, _, i, h => by simp at h
  | w :: ws, p, hr, i, h => by
    simp only [rowsAllZ, Bool.and_eq_true] at hr
    cases i with
    | zero => simpa using hr.1
    | succ j =>
      have := rowsAllZ_get hr.2 j (by simpa using h)
      have e : p + 4 + BitVec.ofNat 64 (4 * j) = p + BitVec.ofNat 64 (4 * (j + 1)) := by
        rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
        simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      rw [e] at this
      simpa using this

theorem rowsZ_of_segs {T : Tab} {b : Word} {segs : List Seg}
    {find : Word → Option (Seg × Nat)} (hfind : FindOk segs find)
    (hcov : T.cov = fun q => (find q).isSome)
    (lay : laid b (2 ^ 64 - 1) segs = true) (sz : AllP (fun s => s.words.size = s.n) segs)
    (ok : AllP (fun s => s.ctx = true → chunkOkZ T s = true) segs) :
    RowsZ (image b segs) T := by
  intro p w cv hw
  rw [hcov] at cv
  simp only at cv
  cases hf : find p with
  | none => rw [hf] at cv; cases cv
  | some si =>
    obtain ⟨s, i⟩ := si
    obtain ⟨k, hk, hc, off, hi⟩ := hfind _ _ _ hf
    have hin : (p - s.base).toNat < 4 * s.n := by omega
    have fL := image_fetch segs b _ (by decide) lay sz k s hk p hin
    have cok := AllP.mem ok s (List.mem_of_getElem? hk) hc
    simp only [chunkOkZ, Bool.and_eq_true, beq_iff_eq] at cok
    obtain ⟨hsz, rows⟩ := cok
    have hfs : s.code.fetch p = s.words[i]? := by
      unfold Code.fetch Seg.code
      simp only [off, Nat.mul_mod_right, if_pos, Nat.mul_div_cancel_left _ (by decide : 0 < 4)]
    have hiw : i < s.words.size := by omega
    rw [fL, hfs, Array.getElem?_eq_getElem hiw] at hw
    cases hw
    have := rowsAllZ_get rows i (by simpa using hiw)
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

end NoCompiler.Rel.Walk
