import NoCompiler.Rel.Reorder.Copy
import NoCompiler.Rel.Reorder.Unit
import NoCompiler.Rel.Symbolic.LemmaSound

/-!
Tools for the per-cell comparison of the reorder rule.

* `Tm.relabel`: rename variables, segment-start registers and memories (`relabel_eval`), so the
  two sides' explored terms live in one valuation (left on even, right on odd indices: `joint`).
* `agreeR`: a load from the right start memory at an address whose 8 bytes the path proves
  outside out ∪ zone reads the left start memory instead (`agreeR_eval`, given that the two start
  memories agree there).
-/
set_option linter.unusedSimpArgs false

namespace NoCompiler.Rel.Reorder
open NoCompiler NoCompiler.Rel

structure Lab where
  fw : Nat → Nat
  fh : Bool → Nat → Bool × Nat
  fm : Nat → Nat

def Tm.relabel (L : Lab) : Tm → Tm
  | .var i => .var (L.fw i)
  | .hv s r => .hv (L.fh s r).1 (L.fh s r).2
  | .lit x => .lit x
  | .rop op a b => .rop op (Tm.relabel L a) (Tm.relabel L b)
  | .rwop op a b => .rwop op (Tm.relabel L a) (Tm.relabel L b)
  | .uop op a => .uop op (Tm.relabel L a)
  | .sh op a n => .sh op (Tm.relabel L a) n
  | .shw op a n => .shw op (Tm.relabel L a) n
  | .ld op m a => .ld op (Tm.relabel L m) (Tm.relabel L a)
  | .uf k a b c => .uf k (Tm.relabel L a) (Tm.relabel L b) (Tm.relabel L c)
  | .b2w c => .b2w (Tm.relabel L c)
  | .blit b => .blit b
  | .br op a b => .br op (Tm.relabel L a) (Tm.relabel L b)
  | .bnot c => .bnot (Tm.relabel L c)
  | .ite c a b => .ite (Tm.relabel L c) (Tm.relabel L a) (Tm.relabel L b)
  | .mvar j => .mvar (L.fm j)
  | .st w m a v => .st w (Tm.relabel L m) (Tm.relabel L a) (Tm.relabel L v)

def Env.pull (L : Lab) (ρ : Env) : Env :=
  ⟨fun i => ρ.w (L.fw i), fun s r => ρ.h (L.fh s r).1 (L.fh s r).2, fun j => ρ.m (L.fm j), ρ.u⟩

theorem relabel_eval (L : Lab) (ρ : Env) : ∀ t : Tm, (Tm.relabel L t).eval ρ = t.eval (Env.pull L ρ) := by
  intro t
  induction t with
  | ite c a b ihc iha ihb => simp only [Tm.relabel, Tm.eval, ihc, iha, ihb]
  | _ => simp_all [Tm.relabel, Tm.eval, Env.pull]

/-- Left: even indices; right: odd, except the entry registers (`var i`, `i < 32`), which both
    sides share (they are equal: `pull_joint_R`). -/
def labL : Lab := ⟨fun i => 2 * i, fun s r => (s, 2 * r), fun j => 2 * j⟩
def labR : Lab := ⟨fun i => if i < 32 then 2 * i else 2 * i + 1, fun s r => (s, 2 * r + 1),
  fun j => 2 * j + 1⟩

/-- One valuation holding both. -/
def joint (ρa ρb : Env) : Env :=
  ⟨fun n => if n % 2 = 0 then ρa.w (n / 2) else ρb.w (n / 2),
   fun s n => if n % 2 = 0 then ρa.h s (n / 2) else ρb.h s (n / 2),
   fun n => if n % 2 = 0 then ρa.m (n / 2) else ρb.m (n / 2), ρa.u⟩

theorem pull_joint_L (ρa ρb : Env) : Env.pull labL (joint ρa ρb) = ρa := by
  cases ρa; simp only [Env.pull, joint, labL]; congr <;> funext <;> simp

theorem pull_joint_R (ρa ρb : Env) (hu : ρb.u = ρa.u) (hw : ∀ i < 32, ρb.w i = ρa.w i) :
    Env.pull labR (joint ρa ρb) = ρb := by
  cases ρb; simp only at hu hw; subst hu
  have o1 : ∀ i : Nat, (2 * i + 1) % 2 = 0 ↔ False := fun i => by simp [Nat.add_mod]
  have o2 : ∀ i : Nat, (2 * i + 1) / 2 = i := fun k => by simp [Nat.add_div]
  simp only [Env.pull, joint, labR, o1, o2, ite_false]
  congr 1
  funext i
  by_cases h : i < 32
  · simp [h, hw i h]
  · simp only [h, ite_false, o1, o2]

theorem relabelL_W (ρa ρb : Env) (t : Tm) : (Tm.relabel labL t).W (joint ρa ρb) = t.W ρa := by
  unfold Tm.W; rw [relabel_eval, pull_joint_L]

theorem relabelR_W (ρa ρb : Env) (hu : ρb.u = ρa.u) (hw : ∀ i < 32, ρb.w i = ρa.w i) (t : Tm) :
    (Tm.relabel labR t).W (joint ρa ρb) = t.W ρb := by
  unfold Tm.W; rw [relabel_eval, pull_joint_R _ _ hu hw]

theorem relabelL_B (ρa ρb : Env) (t : Tm) : (Tm.relabel labL t).B (joint ρa ρb) = t.B ρa := by
  unfold Tm.B; rw [relabel_eval, pull_joint_L]

theorem relabelR_B (ρa ρb : Env) (hu : ρb.u = ρa.u) (hw : ∀ i < 32, ρb.w i = ρa.w i) (t : Tm) :
    (Tm.relabel labR t).B (joint ρa ρb) = t.B ρb := by
  unfold Tm.B; rw [relabel_eval, pull_joint_R _ _ hu hw]

theorem relabelL_M (ρa ρb : Env) (t : Tm) : (Tm.relabel labL t).M (joint ρa ρb) = t.M ρa := by
  unfold Tm.M; rw [relabel_eval, pull_joint_L]

theorem relabelR_M (ρa ρb : Env) (hu : ρb.u = ρa.u) (hw : ∀ i < 32, ρb.w i = ρa.w i) (t : Tm) :
    (Tm.relabel labR t).M (joint ρa ρb) = t.M ρb := by
  unfold Tm.M; rw [relabel_eval, pull_joint_R _ _ hu hw]

/-! ## Loads that read agreeing bytes -/

theorem readLE_congr {m m' : Word → Byte} :
    ∀ (n : Nat) (a : Word), (∀ i, i < n → m (a + BitVec.ofNat 64 i) = m' (a + BitVec.ofNat 64 i)) →
      Shared.readLE m a n = Shared.readLE m' a n
  | 0, _, _ => rfl
  | n + 1, a, h => by
    simp only [Shared.readLE]
    have h0 := h 0 (by omega)
    simp only [BitVec.ofNat_eq_ofNat, BitVec.add_zero] at h0
    have ih := readLE_congr (m := m) (m' := m') n (a + 1) fun i hi => by
      have := h (i + 1) (by omega)
      have e : a + 1 + BitVec.ofNat 64 i = a + BitVec.ofNat 64 (i + 1) := by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
        have : (1 : Word).toNat = 1 := rfl
        rw [this]; omega
      rw [e]; exact this
    rw [h0, ih]

theorem loadVal_congr (op : LdOp) {m m' : Word → Byte} (a : Word)
    (h : ∀ i, i < 8 → m (a + BitVec.ofNat 64 i) = m' (a + BitVec.ofNat 64 i)) :
    loadVal op m a = loadVal op m' a := by
  have r : ∀ n, n ≤ 8 → Shared.readLE m a n = Shared.readLE m' a n :=
    fun n hn => readLE_congr n a fun i hi => h i (by omega)
  cases op <;> simp only [loadVal, read64, read8, read16, read32, r 1 (by omega), r 2 (by omega),
    r 4 (by omega), r 8 (by omega)]

/-! ## The rewrite -/

section
variable (dec : Path → Tm → Option Bool) (P : Path) (outT lenT spT : Tm) (z : Nat) (mR mL : Nat)

/-- The 8 bytes at `a` are outside out ∪ zone (the zone: `z` bytes below `spT`). -/
def outside8 (a : Tm) : Bool :=
  (List.range 8).all fun i =>
    let y := Tm.rop .add a (.lit (BitVec.ofNat 64 i))
    (dec P (NLemma.leT lenT (.rop .sub y outT)) == some true ||
      dec P (NLemma.leT outT (.rop .add outT lenT)) == some true &&
        dec P (NLemma.leT (.rop .add outT lenT) y) == some true) &&
      (z == 0 || dec P (NLemma.leT (.lit (BitVec.ofNat 64 z))
        (.rop .sub y (.rop .sub spT (.lit (BitVec.ofNat 64 z))))) == some true)

def agreeR : Tm → Tm
  | .ld op (.mvar j) a =>
    let a' := agreeR a
    if j == mR && outside8 dec P outT lenT spT z a' then .ld op (.mvar mL) a' else .ld op (.mvar j) a'
  | .ld op m a => .ld op (agreeR m) (agreeR a)
  | .rop op a b => .rop op (agreeR a) (agreeR b)
  | .rwop op a b => .rwop op (agreeR a) (agreeR b)
  | .uop op a => .uop op (agreeR a)
  | .sh op a n => .sh op (agreeR a) n
  | .shw op a n => .shw op (agreeR a) n
  | .uf k a b c => .uf k (agreeR a) (agreeR b) (agreeR c)
  | .b2w c => .b2w (agreeR c)
  | .br op a b => .br op (agreeR a) (agreeR b)
  | .bnot c => .bnot (agreeR c)
  | .ite c a b => .ite (agreeR c) (agreeR a) (agreeR b)
  | .st w m a v => .st w (agreeR m) (agreeR a) (agreeR v)
  | t => t

end

theorem sub_ge {o l y : Word} (h1 : o.toNat ≤ (evalR .add o l).toNat)
    (h2 : (evalR .add o l).toNat ≤ y.toNat) : l.toNat ≤ (evalR .sub y o).toNat := by
  simp only [evalR] at *
  bv_omega

theorem agreeR_eval {dec : Path → Tm → Option Bool} (hdec : DecSound dec) {P : Path} {ρ : Env}
    (hP : P.Holds ρ) {outT lenT spT : Tm} {z : Nat} {mR mL : Nat} (hz : z < 2 ^ 64)
    (hag : ∀ y : Word, (lenT.W ρ).toNat ≤ (y - outT.W ρ).toNat →
      z ≤ (y - (spT.W ρ - BitVec.ofNat 64 z)).toNat → ρ.m mR y = ρ.m mL y) :
    ∀ t, (agreeR dec P outT lenT spT z mR mL t).eval ρ = t.eval ρ := by
  intro t
  induction t with
  | ld op m a ihm iha =>
    cases m with
    | mvar j =>
      simp only [agreeR]
      split
      · rename_i hc
        simp only [Bool.and_eq_true, beq_iff_eq] at hc
        obtain ⟨hj, ho⟩ := hc
        simp only [Tm.eval, iha]
        rw [hj]
        have ha' : (agreeR dec P outT lenT spT z mR mL a).W ρ = a.W ρ := by unfold Tm.W; rw [iha]
        refine congrArg _ (loadVal_congr op _ fun i hi => (hag _ ?_ ?_).symm)
        · have this := List.all_eq_true.1 ho i (List.mem_range.2 hi)
          simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at this
          rcases this.1 with h1 | ⟨h1, h2⟩
          · have h := hdec ρ P _ true h1 hP
            rw [NLemma.leT_B, decide_eq_true_eq] at h
            change _ ≤ (evalR .sub (evalR .add ((agreeR dec P outT lenT spT z mR mL a).W ρ)
              (BitVec.ofNat 64 i)) (outT.W ρ)).toNat at h
            rw [ha'] at h; exact h
          · have g1 := hdec ρ P _ true h1 hP
            have g2 := hdec ρ P _ true h2 hP
            rw [NLemma.leT_B, decide_eq_true_eq] at g1 g2
            change (outT.W ρ).toNat ≤ (evalR .add (outT.W ρ) (lenT.W ρ)).toNat at g1
            change (evalR .add (outT.W ρ) (lenT.W ρ)).toNat ≤ (evalR .add
              ((agreeR dec P outT lenT spT z mR mL a).W ρ) (BitVec.ofNat 64 i)).toNat at g2
            rw [ha'] at g2
            exact sub_ge g1 g2
        · have this := List.all_eq_true.1 ho i (List.mem_range.2 hi)
          simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at this
          rcases this.2 with hz0 | hz1
          · subst hz0; exact Nat.zero_le _
          have h := hdec ρ P _ true hz1 hP
          rw [NLemma.leT_B, decide_eq_true_eq] at h
          change (BitVec.ofNat 64 z).toNat ≤ (evalR .sub (evalR .add
            ((agreeR dec P outT lenT spT z mR mL a).W ρ) (BitVec.ofNat 64 i))
            (evalR .sub (spT.W ρ) (BitVec.ofNat 64 z))).toNat at h
          rw [ha', BitVec.toNat_ofNat, Nat.mod_eq_of_lt hz] at h; exact h
      · simp only [Tm.eval, iha]
    | _ => simp_all [agreeR, Tm.eval]
  | ite c a b ihc iha ihb => simp only [agreeR, Tm.eval, ihc, iha, ihb]
  | _ => simp_all [agreeR, Tm.eval]

/-- The decision procedure on the normal form of the query. -/
def decN (dec : Path → Tm → Option Bool) : Path → Tm → Option Bool := fun P t => dec P (norm t)

theorem decN_sound {dec : Path → Tm → Option Bool} (h : DecSound dec) : DecSound (decN dec) := by
  intro ρ P t b hd hP
  rw [← norm_B]; exact h ρ P _ b hd hP

/-! ### Address canonicalization

Loads whose address the path proves equal to a candidate address are rewritten to load at the
candidate, so that the two sides' loads of one byte get one normal form. -/

/-- The addresses of the loads in a term. -/
def ldAddrs : Tm → List Tm
  | .ld _ m a => a :: (ldAddrs m ++ ldAddrs a)
  | .rop _ a b | .rwop _ a b | .br _ a b => ldAddrs a ++ ldAddrs b
  | .uop _ a | .sh _ a _ | .shw _ a _ | .b2w a | .bnot a => ldAddrs a
  | .uf _ a b c | .ite a b c | .st _ a b c => ldAddrs a ++ ldAddrs b ++ ldAddrs c
  | _ => []

section
variable (dec : Path → Tm → Option Bool) (P : Path) (cands : List Tm)

def pickAddr (a : Tm) : Tm :=
  match cands.find? fun c => c == a || dec P (eqT a c) == some true with
  | some c => c
  | none => a

def canon : Tm → Tm
  | .ld op m a => .ld op (canon m) (pickAddr dec P cands (canon a))
  | .rop op a b => .rop op (canon a) (canon b)
  | .rwop op a b => .rwop op (canon a) (canon b)
  | .uop op a => .uop op (canon a)
  | .sh op a n => .sh op (canon a) n
  | .shw op a n => .shw op (canon a) n
  | .uf k a b c => .uf k (canon a) (canon b) (canon c)
  | .b2w c => .b2w (canon c)
  | .br op a b => .br op (canon a) (canon b)
  | .bnot c => .bnot (canon c)
  | .ite c a b => .ite (canon c) (canon a) (canon b)
  | .st w m a v => .st w (canon m) (pickAddr dec P cands (canon a)) (canon v)
  | t => t

end

theorem pickAddr_W {dec : Path → Tm → Option Bool} (hdec : DecSound dec) {P : Path} {ρ : Env}
    (hP : P.Holds ρ) (cands : List Tm) (a : Tm) : (pickAddr dec P cands a).W ρ = a.W ρ := by
  unfold pickAddr
  split
  · rename_i c hc
    have := List.find?_some hc
    simp only [Bool.or_eq_true, beq_iff_eq] at this
    rcases this with rfl | h
    · rfl
    · have := hdec ρ P _ true h hP
      rw [eqT_B] at this; exact (by simpa using this : a.W ρ = c.W ρ).symm
  · rfl

theorem canon_eval {dec : Path → Tm → Option Bool} (hdec : DecSound dec) {P : Path} {ρ : Env}
    (hP : P.Holds ρ) (cands : List Tm) : ∀ t, (canon dec P cands t).eval ρ = t.eval ρ := by
  intro t
  induction t with
  | ld op m a ihm iha =>
    have ha : (pickAddr dec P cands (canon dec P cands a)).W ρ = a.W ρ := by
      rw [pickAddr_W hdec hP]; unfold Tm.W; rw [iha]
    have hm : (canon dec P cands m).M ρ = m.M ρ := by unfold Tm.M; rw [ihm]
    simp only [canon, Tm.eval]
    unfold Tm.W at ha; unfold Tm.M at hm
    rw [ha, hm]
  | st w m a v ihm iha ihv =>
    have ha : (pickAddr dec P cands (canon dec P cands a)).W ρ = a.W ρ := by
      rw [pickAddr_W hdec hP]; unfold Tm.W; rw [iha]
    simp only [canon, Tm.eval, ihm, ihv]
    unfold Tm.W at ha
    rw [ha]
  | ite c a b ihc iha ihb => simp only [canon, Tm.eval, ihc, iha, ihb]
  | _ => simp_all [canon, Tm.eval]

end NoCompiler.Rel.Reorder
