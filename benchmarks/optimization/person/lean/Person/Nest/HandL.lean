import Person.Nest.RankArith
import Person.Nest.TabRL

/-! L's hand table entries (`tabRLHand`) from the hand arithmetic (`RankArith`): each entry's claim is
one of eight, implied by a few of its premises. -/
namespace Person.HandL
open NoCompiler NoCompiler.Rel Person.RankArith

/-- `tab`'s entries each have a hand lemma of `L` with the same claim and premises among its own. -/
def covered (L tab : List (Path × Tm × Bool)) : Bool :=
  tab.all fun e => L.any fun l => decide (l.2 = e.2) && l.1.all (fun q => decide (q ∈ e.1))

theorem covered_ok {L tab : List (Path × Tm × Bool)} (hL : TabOk L) (h : covered L tab = true) :
    TabOk tab := by
  intro e he ρ hP
  obtain ⟨l, hl, hx⟩ := List.any_eq_true.1 (List.all_eq_true.1 h e he)
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hx
  obtain ⟨h2, h1⟩ := hx
  rw [← h2]
  exact hL l hl ρ (fun q hq => hP q (h1 q hq))

abbrev Lit := Tm × Bool
def qb0 : Lit := (.br .beq (.var 32) (.lit 0x0#64), true)
def qy : Lit := (.br .bltu (.var 33) (.var 3), true)
def qx : Lit := (.br .bltu (.var 34) (.var 4), true)
def qoc : Lit := (.br .bltu (.var 35) (.var 30), true)
def qH1 : Lit := (.bnot (.br .bltu (.var 3) (.lit 0x1#64)), true)
def qH : Lit := (.bnot (.br .bltu (.lit 0x80#64) (.var 3)), true)
def qW1 : Lit := (.bnot (.br .bltu (.var 4) (.lit 0x1#64)), true)
def qW : Lit := (.bnot (.br .bltu (.lit 0x80#64) (.var 4)), true)
def qOD2 : Lit := (.bnot (.br .bltu (.var 30) (.lit 0x2#64)), true)
def qOD : Lit := (.bnot (.br .bltu (.lit 0x100#64) (.var 30)), true)
def qL8 : Lit := (.br .beq (.ld .lw (.mvar 1) (.rop .add (.var 38) (.lit 0x8#64))) (.var 3), true)
def qL12 : Lit := (.br .beq (.ld .lw (.mvar 1) (.rop .add (.var 38) (.lit 0xc#64))) (.var 4), true)
def qL16 : Lit := (.br .beq (.ld .lw (.mvar 1) (.rop .add (.var 38) (.lit 0x10#64))) (.var 30), true)
def qocne : Lit := (.bnot (.br .beq (.rop .add (.var 35) (.lit 0x1#64)) (.var 30)), true)
def qoceq : Lit := (.br .beq (.rop .add (.var 35) (.lit 0x1#64)) (.var 30), true)
def qxn : Lit := (.bnot (.br .bge (.rwop .addw (.var 34) (.lit 0x1#64)) (.var 4)), true)
def qxe : Lit := (.br .bge (.rwop .addw (.var 34) (.lit 0x1#64)) (.var 4), true)
def qyn : Lit := (.bnot (.br .bge (.rwop .addw (.var 33) (.lit 0x1#64)) (.var 3)), true)
def qye : Lit := (.br .bge (.rwop .addw (.var 33) (.lit 0x1#64)) (.var 3), true)

/-- The ranges every hand entry has. -/
def Rq : Path := [qy, qx, qoc, qH1, qH, qW1, qW, qOD2, qOD]

theorem rgW {ρ : Env} {P : Path} {b : BitVec 64} (h : P.Holds ρ) (hR : ∀ q ∈ Rq, q ∈ P) (hb : b = 0) :
    RgW (ρ.w 3) (ρ.w 4) (ρ.w 30) b (ρ.w 33) (ρ.w 34) (ρ.w 35) := by
  have g : ∀ q ∈ Rq, q.1.B ρ = q.2 := fun q hq => h q (hR q hq)
  have hy : evalBr .bltu (ρ.w 33) (ρ.w 3) = true := g qy (by simp [Rq])
  have hx : evalBr .bltu (ρ.w 34) (ρ.w 4) = true := g qx (by simp [Rq])
  have hoc : evalBr .bltu (ρ.w 35) (ρ.w 30) = true := g qoc (by simp [Rq])
  have hH1 : (!evalBr .bltu (ρ.w 3) 0x1#64) = true := g qH1 (by simp [Rq])
  have hH : (!evalBr .bltu 0x80#64 (ρ.w 3)) = true := g qH (by simp [Rq])
  have hW1 : (!evalBr .bltu (ρ.w 4) 0x1#64) = true := g qW1 (by simp [Rq])
  have hW : (!evalBr .bltu 0x80#64 (ρ.w 4)) = true := g qW (by simp [Rq])
  have hOD2 : (!evalBr .bltu (ρ.w 30) 0x2#64) = true := g qOD2 (by simp [Rq])
  have hOD : (!evalBr .bltu 0x100#64 (ρ.w 30)) = true := g qOD (by simp [Rq])
  rw [ult_iff] at hy hx hoc
  rw [nult_iff] at hH1 hH hW1 hW hOD2 hOD
  simp only [BitVec.toNat_ofNat] at hH1 hH hW1 hW hOD2 hOD
  exact ⟨hb, hy, hx, hoc, by omega, by omega, by omega, by omega, by omega, by omega⟩

def cBound : Tm := (.br .bltu (.rwop .addw (.rwop .mulw (.rwop .addw (.rwop .mulw (.rwop .addw (.rwop .mulw (.ld .lw (.mvar 1) (.rop .add (.var 38) (.lit 0x8#64))) (.var 32)) (.var 33)) (.ld .lw (.mvar 1) (.rop .add (.var 38) (.lit 0xc#64)))) (.var 34)) (.ld .lw (.mvar 1) (.rop .add (.var 38) (.lit 0x10#64)))) (.var 35)) (.rop .mul (.rop .mul (.var 3) (.var 4)) (.var 30)))
def cExact : Tm := (.br .beq (.rop .add (.var 29) (.rwop .addw (.rwop .mulw (.rwop .addw (.rwop .mulw (.rwop .addw (.rwop .mulw (.var 3) (.lit 0x0#64)) (.var 33)) (.var 4)) (.var 34)) (.var 30)) (.var 35))) (.rop .add (.var 29) (.rop .add (.rop .mul (.rop .add (.rop .mul (.rop .add (.rop .mul (.var 3) (.lit 0x0#64)) (.var 33)) (.var 4)) (.var 34)) (.var 30)) (.var 35))))
def cA : Tm := (.br .bltu (.rop .add (.rop .mul (.rop .add (.rop .mul (.rop .add (.rop .mul (.var 32) (.var 3)) (.var 33)) (.var 4)) (.var 34)) (.var 30)) (.rop .add (.var 35) (.lit 0x1#64))) (.rop .mul (.rop .mul (.var 3) (.var 4)) (.var 30)))
def cB : Tm := (.br .beq (.rop .add (.rop .mul (.rop .add (.rop .mul (.rop .add (.rop .mul (.var 32) (.var 3)) (.var 33)) (.var 4)) (.rwop .addw (.var 34) (.lit 0x1#64))) (.var 30)) (.lit 0x0#64)) (.rop .add (.rop .add (.rop .mul (.rop .add (.rop .mul (.rop .add (.rop .mul (.var 32) (.var 3)) (.var 33)) (.var 4)) (.var 34)) (.var 30)) (.var 35)) (.lit 0x1#64)))
def cC : Tm := (.br .bltu (.rop .add (.rop .mul (.rop .add (.rop .mul (.rop .add (.rop .mul (.var 32) (.var 3)) (.var 33)) (.var 4)) (.rwop .addw (.var 34) (.lit 0x1#64))) (.var 30)) (.lit 0x0#64)) (.rop .mul (.rop .mul (.var 3) (.var 4)) (.var 30)))
def cD : Tm := (.br .beq (.rop .add (.rop .mul (.rop .add (.rop .mul (.rop .add (.rop .mul (.var 32) (.var 3)) (.rwop .addw (.var 33) (.lit 0x1#64))) (.var 4)) (.lit 0x0#64)) (.var 30)) (.lit 0x0#64)) (.rop .add (.rop .add (.rop .mul (.rop .add (.rop .mul (.rop .add (.rop .mul (.var 32) (.var 3)) (.var 33)) (.var 4)) (.var 34)) (.var 30)) (.var 35)) (.lit 0x1#64)))
def cE : Tm := (.br .bltu (.rop .add (.rop .mul (.rop .add (.rop .mul (.rop .add (.rop .mul (.var 32) (.var 3)) (.rwop .addw (.var 33) (.lit 0x1#64))) (.var 4)) (.lit 0x0#64)) (.var 30)) (.lit 0x0#64)) (.rop .mul (.rop .mul (.var 3) (.var 4)) (.var 30)))
def cF : Tm := (.br .beq (.rop .add (.rop .add (.rop .mul (.rop .add (.rop .mul (.rop .add (.rop .mul (.var 32) (.var 3)) (.var 33)) (.var 4)) (.var 34)) (.var 30)) (.var 35)) (.lit 0x1#64)) (.rop .mul (.rop .mul (.var 3) (.var 4)) (.var 30)))

/-- The hand lemmas: premises and claim. -/
def handL : List (Path × Tm × Bool) := [
  (Rq ++ [qb0, qL8, qL12, qL16], cBound, true),
  (Rq ++ [], cExact, true),
  (Rq ++ [qb0, qocne], cA, true),
  (Rq ++ [qb0, qoceq], cB, true),
  (Rq ++ [qb0, qxn], cC, true),
  (Rq ++ [qb0, qoceq, qxe], cD, true),
  (Rq ++ [qb0, qyn], cE, true),
  (Rq ++ [qb0, qoceq, qxe, qye], cF, true)]

theorem mem {P : Path} {q : Lit} (h : q ∈ P) : q ∈ P := h

theorem handL_ok : TabOk handL := by
  intro e he ρ hP
  have hR : ∀ q ∈ Rq, q ∈ e.1 := by
    simp only [handL, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact fun q hq => List.mem_append_left _ hq
  have gx : ∀ q, q ∈ e.1 → q.1.B ρ = q.2 := hP
  simp only [handL, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · -- bound
    have hb : evalBr .beq (ρ.w 32) 0x0#64 = true := gx qb0 (by simp)
    have h8 : evalBr .beq _ (ρ.w 3) = true := gx qL8 (by simp)
    have h12 : evalBr .beq _ (ρ.w 4) = true := gx qL12 (by simp)
    have h16 : evalBr .beq _ (ρ.w 30) = true := gx qL16 (by simp)
    rw [beq_iff] at hb h8 h12 h16
    exact s_bound (rgW hP hR hb) h8 h12 h16
  · -- exact
    exact s_exact (rgW (b := 0) hP hR rfl)
  · have hb : evalBr .beq (ρ.w 32) 0x0#64 = true := gx qb0 (by simp)
    have hne : (!evalBr .beq (evalR .add (ρ.w 35) 0x1#64) (ρ.w 30)) = true := gx qocne (by simp)
    rw [beq_iff] at hb; rw [nbeq_iff] at hne
    exact s_a (rgW hP hR hb) hne
  · have hb : evalBr .beq (ρ.w 32) 0x0#64 = true := gx qb0 (by simp)
    have he : evalBr .beq (evalR .add (ρ.w 35) 0x1#64) (ρ.w 30) = true := gx qoceq (by simp)
    rw [beq_iff] at hb he
    exact s_b (rgW hP hR hb) he
  · have hb : evalBr .beq (ρ.w 32) 0x0#64 = true := gx qb0 (by simp)
    have r := rgW (b := ρ.w 32) hP hR (beq_iff.1 hb)
    have hxn : (!evalBr .bge (evalRW .addw (ρ.w 34) 0x1#64) (ρ.w 4)) = true := gx qxn (by simp)
    exact s_c r ((bge1 r.hx (by have := r.hW; omega)).2.1 hxn)
  · have hb : evalBr .beq (ρ.w 32) 0x0#64 = true := gx qb0 (by simp)
    have he : evalBr .beq (evalR .add (ρ.w 35) 0x1#64) (ρ.w 30) = true := gx qoceq (by simp)
    have r := rgW (b := ρ.w 32) hP hR (beq_iff.1 hb)
    have hxe : evalBr .bge (evalRW .addw (ρ.w 34) 0x1#64) (ρ.w 4) = true := gx qxe (by simp)
    rw [beq_iff] at he
    exact s_d r he ((bge1 r.hx (by have := r.hW; omega)).1.1 hxe)
  · have hb : evalBr .beq (ρ.w 32) 0x0#64 = true := gx qb0 (by simp)
    have r := rgW (b := ρ.w 32) hP hR (beq_iff.1 hb)
    have hyn : (!evalBr .bge (evalRW .addw (ρ.w 33) 0x1#64) (ρ.w 3)) = true := gx qyn (by simp)
    exact s_e r ((bge1 r.hy (by have := r.hH; omega)).2.1 hyn)
  · have hb : evalBr .beq (ρ.w 32) 0x0#64 = true := gx qb0 (by simp)
    have he : evalBr .beq (evalR .add (ρ.w 35) 0x1#64) (ρ.w 30) = true := gx qoceq (by simp)
    have r := rgW (b := ρ.w 32) hP hR (beq_iff.1 hb)
    have hxe : evalBr .bge (evalRW .addw (ρ.w 34) 0x1#64) (ρ.w 4) = true := gx qxe (by simp)
    have hye : evalBr .bge (evalRW .addw (ρ.w 33) 0x1#64) (ρ.w 3) = true := gx qye (by simp)
    rw [beq_iff] at he
    exact s_f r he ((bge1 r.hx (by have := r.hW; omega)).1.1 hxe) ((bge1 r.hy (by have := r.hH; omega)).1.1 hye)

theorem tabRLHand_ok : TabOk Person.ConvNest.tabRLHand := covered_ok handL_ok (by native_decide)

end Person.HandL
