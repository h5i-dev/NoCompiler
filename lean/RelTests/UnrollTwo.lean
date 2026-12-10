import NoCompiler.Rel.Composition.Refinement
import NoCompiler.Typed.Checker.Soundness

/-!
# Two RV64 loop iterations against one

Both functions clear `a0`, then add 3 to it once per unit of the unsigned count
in `a1`. The left loop checks for exhaustion after each of its two updates.
The right loop performs one update per trip. Zero skips both loops. A positive
even count finishes after a pair; a positive odd count finishes after the first
update of the last trip.

Lake picks up this module through the existing `RelTests.+` glob. The proof
uses `exploreSegment` and `segment_refine` for local transitions, and
`Fn.check_sound_leaf` for typed safety and termination. The relational
composition is induction on the left run's remaining length.
-/
namespace RelTests.UnrollTwo
open NoCompiler NoCompiler.Typed NoCompiler.Rel

def entry : Word := 0x1000
private def headPC : Word := 0x1008
private def retPC (wide : Bool) : Word := if wide then 0x1020 else 0x1014

-- addi a0,zero,0; beqz a1,ret; addi a1,a1,-1; addi a0,a0,3
-- Left: beqz a1,ret; addi a1,a1,-1; addi a0,a0,3; bnez a1,head; ret
-- Right: bnez a1,head; ret
def code (wide : Bool) : Code :=
  ⟨entry, if wide then
    #[0x00000513, 0x00058e63, 0xfff58593, 0x00350513, 0x00058863,
      0xfff58593, 0x00350513, 0xfe0596e3, 0x00008067]
  else
    #[0x00000513, 0x00058863, 0xfff58593, 0x00350513, 0xfe059ce3, 0x00008067]⟩

def D (wide : Bool) : Dom := [(entry, if wide then 36 else 24)]

private def cuts (wide : Bool) : List (Word × Nat) := [(headPC, 1), (retPC wide, 1)]
private def explore (wide : Bool) (pc : Word) :=
  exploreSegment (code wide) (D wide) (cuts wide) 7 pc
private def paths (wide : Bool) (pc : Word) : List (Side × Path) :=
  (explore wide pc).getD []

private abbrev Suffix (wide : Bool) (n : Nat) (s f : State) :=
  Gen.RunN (M := traceMach s.trace) (code wide) (D wide) n s f

private structure View where
  pc : Option Word
  ra : Tm
  count : Tm
  acc : Tm
  path : Path
  deriving DecidableEq

private def view (o : Side × Path) : View :=
  ⟨o.1.pc, o.1.get 1, o.1.get 11, o.1.get 10, o.2⟩

private structure View.Holds (o : View) (s u : State) : Prop where
  pc : match o.pc with | some pc => u.pc = pc | none => u.pc = s.reg 1
  live : u.exit = none
  ra : u.reg 1 = o.ra.W (entryEnv s)
  count : u.reg 11 = o.count.W (entryEnv s)
  acc : u.reg 10 = o.acc.W (entryEnv s)
  path : o.path.Holds (entryEnv s)

private theorem consume {wide : Bool} {pc : Word} {s f : State} {n : Nat}
    {Post : State → Prop} {expected : List View}
    (ok : (explore wide pc).isSome) (checked : (paths wide pc).map view = expected)
    (atPC : s.pc = pc) (live : s.exit = none) (ra : aligned (s.reg 1) 4)
    (run : Suffix wide n s f)
    (post : ∀ o ∈ expected, ∀ u, o.Holds s u → Post u) :
    ∃ u m, Post u ∧ m < n ∧ Suffix wide m u f := by
  have found : explore wide pc = some (paths wide pc) := by
    unfold paths
    cases h : explore wide pc with
    | none => simp [h] at ok
    | some => rfl
  obtain ⟨u, m, hu, _, smaller, rest⟩ := segment_refine found atPC live ra run
    (fun o ho cond u _ rep =>
      post (view o) (checked ▸ List.mem_map_of_mem ho) u
        ⟨rep.1, rep.2.1, rep.2.2.2.1 1, rep.2.2.2.1 11, rep.2.2.2.1 10, cond⟩)
  exact ⟨u, m, hu, smaller, rest⟩

private def AtCut (wide : Bool) (s : State) : Prop :=
  s.exit = none ∧ s.pc = (if s.reg 11 = 0 then retPC wide else headPC)

private def zero (x : Tm) : Tm := .br .beq x (.lit 0)
private def plus (x : Tm) (k : Word) : Tm := .rop .add x (.lit k)
private def count1 : Tm := plus (.var 11) (-1)
private def count2 : Tm := plus (.var 11) (-2)
private def acc1 : Tm := plus (.var 10) 3
private def acc2 : Tm := plus (.var 10) 6

private def branch (count : Tm) (exhausted : Bool) : Tm × Bool := (zero count, exhausted)

private def cutView (wide : Bool) (count acc : Tm) (exhausted : Bool)
    (earlier : Path := []) : View :=
  ⟨some (if exhausted then retPC wide else headPC), .var 1, count, acc,
    branch count exhausted :: earlier⟩

private theorem branch_fact {s : State} {count : Tm} {exhausted : Bool} {path : Path}
    (holds : path.Holds (entryEnv s)) (mem : branch count exhausted ∈ path) :
    (count.W (entryEnv s) == 0) = exhausted :=
  holds _ mem

private theorem cutView_sound {wide count acc exhausted earlier s u}
    (h : (cutView wide count acc exhausted earlier).Holds s u) :
    AtCut wide u ∧ u.reg 1 = s.reg 1 ∧
      u.reg 11 = count.W (entryEnv s) ∧ u.reg 10 = acc.W (entryEnv s) := by
  have b := branch_fact h.path List.mem_cons_self
  have countEq : u.reg 11 = count.W (entryEnv s) := h.count
  rw [← countEq] at b
  have pc : u.pc = (if exhausted then retPC wide else headPC) := h.pc
  refine ⟨⟨h.live, ?_⟩, h.ra, h.count, h.acc⟩
  cases exhausted
  · have ne : u.reg 11 ≠ 0 := by intro e; rw [e] at b; contradiction
    rw [ite_eq_right ne]
    exact pc
  · have eq := beq_iff_eq.mp b
    rw [ite_eq_left eq]
    exact pc

private theorem init {wide s f n} (he : Entry (D wide) entry s) (run : Suffix wide n s f) :
    ∃ u m, (AtCut wide u ∧ u.reg 1 = s.reg 1 ∧ u.reg 11 = s.reg 11 ∧ u.reg 10 = 0) ∧
      m < n ∧ Suffix wide m u f := by
  let out (b : Bool) := cutView wide (.var 11) (.lit 0) b
  refine consume (expected := [out true, out false]) ?_ ?_ he.pc he.live he.retAligned run ?_
  · cases wide <;> decide
  · cases wide <;> decide
  · intro o ho u h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl <;> exact cutView_sound h

private def pairUpdate (wide : Bool) (count : Word) : Bool := wide && (count != 1)

private def Update (wide : Bool) (s u : State) : Prop :=
  AtCut wide u ∧ u.reg 1 = s.reg 1 ∧
    u.reg 11 = s.reg 11 + (if pairUpdate wide (s.reg 11) then -2 else -1) ∧
    u.reg 10 = s.reg 10 + (if pairUpdate wide (s.reg 11) then 6 else 3)

private theorem advance {wide s f n} (cut : AtCut wide s) (nonzero : s.reg 11 ≠ 0)
    (ra : aligned (s.reg 1) 4) (run : Suffix wide n s f) :
    ∃ u m, Update wide s u ∧ m < n ∧ Suffix wide m u f := by
  have pc : s.pc = headPC := cut.2.trans (ite_eq_right nonzero)
  cases wide
  · let out (b : Bool) := cutView false count1 acc1 b
    refine consume (expected := [out false, out true]) (by decide) (by decide)
      pc cut.1 ra run ?_
    intro o ho u h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl
    · have hv := cutView_sound (wide := false) (count := count1) (acc := acc1)
        (exhausted := false) (earlier := []) h
      exact hv
    · have hv := cutView_sound (wide := false) (count := count1) (acc := acc1)
        (exhausted := true) (earlier := []) h
      exact hv
  · let single := cutView true count1 acc1 true
    let pair (b : Bool) := cutView true count2 acc2 b [branch count1 false]
    refine consume (expected := [single, pair false, pair true]) (by decide) (by decide)
      pc cut.1 ra run ?_
    intro o ho u h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl | rfl
    · have b := branch_fact h.path (List.mem_singleton_self (branch count1 true))
      change (s.reg 11 + (-1 : Word) == 0) = true at b
      have one : s.reg 11 = 1 := by have := beq_iff_eq.mp b; bv_omega
      have flag : pairUpdate true (s.reg 11) = false := by rw [one]; rfl
      unfold Update
      rw [flag]
      have hv := cutView_sound (wide := true) (count := count1) (acc := acc1)
        (exhausted := true) (earlier := []) h
      exact hv
    all_goals
      have b := branch_fact h.path
        (List.mem_cons_of_mem _ (List.mem_singleton_self (branch count1 false)))
      change (s.reg 11 + (-1 : Word) == 0) = false at b
      have notOne : s.reg 11 ≠ 1#64 := by intro eq; rw [eq] at b; contradiction
      have flag : pairUpdate true (s.reg 11) = true := by simp [pairUpdate, bne, notOne]
      unfold Update
      rw [flag]
    · have hv := cutView_sound (wide := true) (count := count2) (acc := acc2)
        (exhausted := false) (earlier := [branch count1 false]) h
      exact hv
    · have hv := cutView_sound (wide := true) (count := count2) (acc := acc2)
        (exhausted := true) (earlier := [branch count1 false]) h
      exact hv

private theorem finish {wide s f n} (cut : AtCut wide s) (empty : s.reg 11 = 0)
    (ra : aligned (s.reg 1) 4) (outside : ¬ (D wide).mem (s.reg 1))
    (run : Suffix wide n s f) :
    f.pc = s.reg 1 ∧ f.exit = none ∧ f.reg 10 = s.reg 10 := by
  have pc : s.pc = retPC wide := cut.2.trans (ite_eq_left empty)
  obtain ⟨u, _, ⟨returned, live, acc⟩, _, rest⟩ :=
    consume (Post := fun u => u.pc = s.reg 1 ∧ u.exit = none ∧ u.reg 10 = s.reg 10)
      (expected := [⟨none, .var 1, .var 11, .var 10, []⟩])
      (by cases wide <;> decide) (by cases wide <;> decide) pc cut.1 ra run
      (by
        intro o ho u h
        rw [List.mem_singleton] at ho
        subst o
        exact ⟨h.pc, h.live, h.acc⟩)
  have final : f = u := rest.final (fun inside => outside (returned ▸ inside.1))
  exact final.symm ▸ ⟨returned, live, acc⟩

-- This sum is invariant under either update, including accumulator wraparound.
private def potential (s : State) : Word := s.reg 10 + 3 * s.reg 11

private theorem update_preserves {s u : State} {wide : Bool} (h : Update wide s u) :
    potential u = potential s := by
  have cancel (x y increment decrement : Word) (eq : increment + 3 * decrement = 0#64) :
      (x + increment) + 3 * (y + decrement) = x + 3 * y := by
    rw [BitVec.mul_add]
    calc
      _ = (x + 3 * y) + (increment + 3 * decrement) := by ac_rfl
      _ = _ := by rw [eq, BitVec.add_zero]
  unfold potential
  rw [h.2.2.1, h.2.2.2]
  generalize pairUpdate wide (s.reg 11) = pair
  cases pair
  · exact cancel (s.reg 10) (s.reg 11) 3 (-1) (by decide)
  · exact cancel (s.reg 10) (s.reg 11) 6 (-2) (by decide)

/-- The PCs can differ at the epilogue. At every paired cut the counter and accumulator agree. -/
private structure Related (l₀ r₀ l r : State) : Prop where
  left : AtCut true l
  right : AtCut false r
  leftRA : l.reg 1 = l₀.reg 1
  rightRA : r.reg 1 = r₀.reg 1
  count : l.reg 11 = r.reg 11
  acc : l.reg 10 = r.reg 10
  value : potential l = 3 * l₀.reg 11

private theorem align_updates {l r u v g : State} {n : Nat}
    (sameCount : l.reg 11 = r.reg 11) (sameAcc : l.reg 10 = r.reg 10)
    (left : Update true l u) (right : Update false r v)
    (ra : aligned (v.reg 1) 4) (rest : Suffix false n v g) :
    ∃ w k, AtCut false w ∧ w.reg 1 = r.reg 1 ∧
      u.reg 11 = w.reg 11 ∧ u.reg 10 = w.reg 10 ∧ Suffix false k w g := by
  obtain ⟨_, _, lc, la⟩ := left
  obtain ⟨vc, vr, rc, a⟩ := right
  change v.reg 11 = r.reg 11 + (-1 : Word) at rc
  change v.reg 10 = r.reg 10 + 3 at a
  by_cases last : r.reg 11 = 1#64
  · have flag : pairUpdate true (l.reg 11) = false := by rw [sameCount, last]; rfl
    rw [flag, sameCount] at lc
    rw [flag, sameAcc] at la
    exact ⟨v, n, vc, vr, lc.trans rc.symm, la.trans a.symm, rest⟩
  · have flag : pairUpdate true (l.reg 11) = true := by
      rw [sameCount]
      simp [pairUpdate, bne, last]
    have more : v.reg 11 ≠ 0 := by bv_omega
    obtain ⟨w, k, ⟨wc, wr, rc', a'⟩, _, tail⟩ := advance vc more ra rest
    change w.reg 11 = v.reg 11 + (-1 : Word) at rc'
    change w.reg 10 = v.reg 10 + 3 at a'
    rw [flag, sameCount] at lc
    rw [flag, sameAcc] at la
    change u.reg 11 = r.reg 11 + (-2 : Word) at lc
    change u.reg 10 = r.reg 10 + 6 at la
    exact ⟨w, k, wc, wr.trans vr,
      by rw [lc, rc', rc, BitVec.add_assoc]; rfl,
      by rw [la, a', a, BitVec.add_assoc]; rfl, tail⟩

private theorem compare_suffixes {l₀ r₀ f g : State}
    (hl : Entry (D true) entry l₀) (hr : Entry (D false) entry r₀) :
    ∀ n m l r, Related l₀ r₀ l r → Suffix true n l f → Suffix false m r g →
      f.pc = l₀.reg 1 ∧ g.pc = r₀.reg 1 ∧ f.exit = none ∧ g.exit = none ∧ f.reg 10 = g.reg 10 ∧
        f.reg 10 = 3 * l₀.reg 11 := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro m l r inv left right
    have lra : aligned (l.reg 1) 4 := inv.leftRA ▸ hl.retAligned
    have rra : aligned (r.reg 1) 4 := inv.rightRA ▸ hr.retAligned
    by_cases empty : l.reg 11 = 0#64
    · obtain ⟨lf, ll, la⟩ := finish inv.left empty lra (inv.leftRA ▸ hl.ret) left
      obtain ⟨rf, rl, ra⟩ :=
        finish inv.right (inv.count ▸ empty) rra (inv.rightRA ▸ hr.ret) right
      have value := inv.value
      rw [potential, empty, BitVec.mul_zero, BitVec.add_zero] at value
      exact ⟨lf.trans inv.leftRA, rf.trans inv.rightRA, ll, rl,
        la.trans (inv.acc.trans ra.symm), la.trans value⟩
    · obtain ⟨u, n', ul, smaller, left'⟩ := advance inv.left empty lra left
      obtain ⟨v, m', vr, _, right'⟩ := advance inv.right (inv.count ▸ empty) rra right
      obtain ⟨w, k, wc, wa, sameCount, sameAcc, tail⟩ :=
        align_updates inv.count inv.acc ul vr (vr.2.1 ▸ rra) right'
      exact ih n' smaller k u w ⟨ul.1, wc, ul.2.1.trans inv.leftRA,
        wa.trans inv.rightRA, sameCount, sameAcc, (update_preserves ul).trans inv.value⟩ left' tail

/-- All pairs of finished runs with equal inputs return normally and agree on `a0`.
The induction consumes a nonempty left segment, matching it against one or two
right segments. The return addresses and memories may differ between entries. -/
theorem runs_agree {l₀ r₀ f g : State}
    (hl : Entry (D true) entry l₀) (hr : Entry (D false) entry r₀)
    (input : l₀.reg 11 = r₀.reg 11)
    (left : Run (code true) (D true) l₀ f) (right : Run (code false) (D false) r₀ g) :
    f.pc = l₀.reg 1 ∧ g.pc = r₀.reg 1 ∧ f.exit = none ∧ g.exit = none ∧ f.reg 10 = g.reg 10 ∧
        f.reg 10 = 3 * l₀.reg 11 := by
  obtain ⟨_, left⟩ := (run_gen (tr := l₀.trace) left).toN
  obtain ⟨_, right⟩ := (run_gen (tr := r₀.trace) right).toN
  obtain ⟨l, n, ⟨lc, la, ln, lx⟩, _, left'⟩ := init hl left
  obtain ⟨r, m, ⟨rc, ra, rn, rx⟩, _, right'⟩ := init hr right
  exact compare_suffixes hl hr n m l r
    ⟨lc, rc, la, ra, ln.trans (input.trans rn.symm), lx.trans rx.symm,
      by
        rw [potential, lx, ln]
        exact BitVec.zero_add _⟩ left' right'

private def inputCount : IExpr := .var 0
private def remaining : IExpr := .var 1
private def belowWord (e : IExpr) : Constr := .lt e (.lit (2 ^ 64))

/-- The ABI signature carries the input and leaves the result unconstrained. -/
def sig : Sig where
  params := [0]
  inRegs := [(11, inputCount)]
  pre := .and (.le (.lit 0) inputCount) (belowWord inputCount)

private def regVar : List (Reg × Var) := keptRegs.zipIdx.map fun (r, i) => (r, 10 + i)
private def kept : List (Reg × IExpr) := regVar.map fun (r, x) => (r, .var x)
private def counterTy (count : IExpr) (facts : List Constr) : STy :=
  { regs := (11, count) :: kept, facts }

private def fn (wide : Bool) : Fn :=
  let initial := counterTy inputCount [.le (.lit 0) inputCount, belowWord inputCount]
  let inv := [.le (.lit 1) remaining, belowWord remaining]
  let minusOne := remaining.sub (.lit 1)
  let body := [(2, counterTy remaining inv), (3, counterTy minusOne inv),
    (4, counterTy minusOne inv)]
  let second := [.le (.lit 2) remaining, belowWord remaining]
  let minusTwo := remaining.sub (.lit 2)
  { sig, entry, size := if wide then 9 else 6, regVar, fresh := 30
    loops := [{ head := 2, last := if wide then 7 else 4, vars := [1], meas := remaining }]
    types := [(0, initial), (1, initial)] ++ body ++
      (if wide then [(5, counterTy minusOne second), (6, counterTy minusTwo second),
        (7, counterTy minusTwo second), (8, { regs := kept, facts := [] })]
       else [(5, { regs := kept, facts := [] })]) }

private theorem fn_checked (wide : Bool) : (fn wide).check (code wide) = true := by
  cases wide <;> decide

private theorem safe (wide : Bool) (T : TokEnv) : Meets (code wide) (D wide) entry T sig := by
  cases wide <;> exact Fn.check_sound_leaf _ _ T (fn_checked _) rfl

/-- Both programs are safe and total under the typed entry conditions, and every
pair of runs returns the same value, three times the input modulo 2^64.
Each side retains its own ABI guarantees. -/
theorem equivalent (T : TokEnv) (aL aR : Val × TokFp) {l r : State}
    (hl : Entry (D true) entry l) (hr : Entry (D false) entry r)
    (preL : (sig.spec T).pre aL l) (preR : (sig.spec T).pre aR r)
    (input : l.reg 11 = r.reg 11) :
    Exec (code true) ((sig.spec T).perm aL l) (D true) ((sig.spec T).Done aL l) l ∧
    Exec (code false) ((sig.spec T).perm aR r) (D false) ((sig.spec T).Done aR r) r ∧
    ∀ f g, Run (code true) (D true) l f → Run (code false) (D false) r g →
      f.pc = l.reg 1 ∧ g.pc = r.reg 1 ∧ f.exit = none ∧ g.exit = none ∧
      f.reg 10 = g.reg 10 ∧ f.reg 10 = 3 * l.reg 11 :=
  ⟨safe true T aL l hl preL, safe false T aR r hr preR,
    fun _ _ => runs_agree hl hr input⟩

#print axioms equivalent

end RelTests.UnrollTwo
