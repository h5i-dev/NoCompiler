import NoCompiler.Rel.Checker.Gen.Sound

/-! Check a supplied branch tree using the same decoded one-step semantics as
discovery. Certificates carry no symbolic state assertions or logical terms. -/
namespace NoCompiler.Rel.Gen

/-- A node binds the expected PC and image stamp. A stop records the expected
endpoint PC, with `none` denoting the modeled return. -/
inductive Replay where
  | stop (pc : Option Word)
  | next (pc stamp : Word) (tail : Replay)
  | fork (pc stamp : Word) (taken fallthrough : Replay)
  | pick (pc stamp : Word) (taken : Bool) (tail : Replay)
  | dead (pc stamp : Word)

private def Replay.site : Replay → Option (Word × Word)
  | .stop _ => none
  | .next p k _ | .fork p k .. | .pick p k .. | .dead p k => some (p, k)

abbrev ReplayOut := Option (List (Side × Path))

private def stopReplay (σ : Side) (P : Path) : Replay → ReplayOut
  | .stop p => if σ.pc == p then some [(σ, P)] else none
  | _ => none

private def continueReplay (go : List (Word × Nat) → Side → Path → Replay → ReplayOut)
    (cnt : List (Word × Nat)) (σ : Side) (P : Path) : Replay → ReplayOut
  | .stop _ => none
  | tree => go cnt σ P tree

-- Kept local to replay on this branch, where discovery predates arriveWith.
/-- Cutpoint visit schedule used by replay. The caller handles arrivals
    that end the segment and arrivals that must still take a step. -/
private def arriveWith {Img DomT α : Type} (K : Cfg Img DomT)
    (stop : Side → Path → α) (k : List (Word × Nat) → Side → Path → α)
    (cnt : List (Word × Nat)) (σ : Side) (P : Path) : α :=
  match σ.pc with
  | none => stop σ P
  | some p =>
    match K.cuts.lookup p with
    | some n =>
      let m := (cnt.lookup p).getD 0 + 1
      if n ≤ m then stop σ P else k (bump cnt p m) σ P
    | none => k cnt σ P

private def replayArrival {Img DomT : Type} (K : Cfg Img DomT)
    (go : List (Word × Nat) → Side → Path → Replay → ReplayOut)
    (cnt : List (Word × Nat)) (tree : Replay) (σ : Side) (P : Path) : ReplayOut :=
  arriveWith K (fun σ P => stopReplay σ P tree) (fun c σ P => continueReplay go c σ P tree)
    cnt σ P

private def replayStep {Img DomT : Type} (K : Cfg Img DomT)
    (go : List (Word × Nat) → Side → Path → Replay → ReplayOut)
    (cnt : List (Word × Nat)) (P : Path) (R : Res) (tree : Replay) : ReplayOut :=
  match R, tree with
  | .dead, .dead .. => some []
  | .next s, .next _ _ tail => replayArrival K go cnt tail s P
  | .fork c t f, .pick _ _ b tail =>
    if K.dec P c == some b then replayArrival K go cnt tail (if b then t else f) P else none
  | .fork c t f, .fork _ _ yes no => do
    let l := litOf c
    let a ← replayArrival K go cnt yes t (l :: P)
    let b ← replayArrival K go cnt no f ((l.1, !l.2) :: P)
    if (a ++ b).length ≤ pathCap then some (a ++ b) else none
  | _, _ => none

/-- A supplied derivation is checked against the supplied image and schedule.
    `stamp` can bind raw encoding bits. Local decisions are queried only at a
    certificate's `pick` nodes. A mismatch, exhausted fuel, or an unsupported
    instruction fails even if the supplied tree requests a successful stop. -/
def replay {Img DomT : Type} (I : Isa Img DomT) (K : Cfg Img DomT)
    (stamp : Img → Word → Option Word) :
    Nat → List (Word × Nat) → Side → Path → Replay → ReplayOut
  | 0, _, _, _, _ => none
  | fuel + 1, cnt, σ, P, tree =>
    match σ.pc, tree.site with
    | some pc, some (expected, encoding) =>
      if K.inDom K.D pc && pc == expected && stamp K.c pc == some encoding then
        replayStep K (replay I K stamp fuel) cnt P (I.sym K.c (K.ldf P) pc σ) tree
      else none
    | _, _ => none

theorem replayOut_eq_some {result : ReplayOut} (ok : result.isSome = true) :
    result = some (result.getD []) := by
  cases result with
  | none => cases ok
  | some => rfl

private theorem forkPath_holds {ρ : Env} {P : Path} (hP : P.Holds ρ)
    {c : Tm} {b : Bool} (hb : c.B ρ = b) :
    Path.Holds ρ ((let l := litOf c; (l.1, if b then l.2 else !l.2)) :: P) := by
  intro q hq
  rcases List.mem_cons.mp hq with rfl | hq
  · have hl := litOf_B ρ c
    rw [hb] at hl
    change (litOf c).1.B ρ = if b then (litOf c).2 else !(litOf c).2
    revert hl
    cases b <;> cases (litOf c).1.B ρ <;> cases (litOf c).2 <;> decide
  · exact hP q hq

section
variable {Img DomT : Type} {M : Mach Img DomT}

private theorem stopReplay_sound {ra : Nat} {K : Cfg Img DomT} {ρ : Env} {sf : M.S}
    {σ : Side} {P : Path} {tree : Replay} {outs : List (Side × Path)} {s : M.S} {n : Nat}
    (h : stopReplay σ P tree = some outs) (hr : Rep M ra ρ σ s)
    (hP : P.Holds ρ) (hrun : RunN (M := M) K.c K.D n s sf) :
    Reached ra K ρ outs (n + 1) s sf := by
  cases tree <;> simp only [stopReplay] at h
  case stop =>
    split at h
    next => cases h; exact ⟨_, List.mem_singleton_self _, hP, s, n, hr, hrun, by omega, .refl s⟩
    next => cases h
  all_goals cases h

private theorem continueReplay_checked
    {go : List (Word × Nat) → Side → Path → Replay → ReplayOut}
    {cnt σ P tree outs} (h : continueReplay go cnt σ P tree = some outs) :
    go cnt σ P tree = some outs := by
  cases tree <;> first | exact h | cases h

private theorem replayArrival_sound {ra : Nat} {K : Cfg Img DomT} {ρ : Env} {sf : M.S}
    {go : List (Word × Nat) → Side → Path → Replay → ReplayOut}
    (ih : ∀ cnt σ P tree outs, go cnt σ P tree = some outs → ∀ (s : M.S) n,
      Rep M ra ρ σ s → P.Holds ρ → σ.pc.isSome →
      RunN (M := M) K.c K.D n s sf → Reached ra K ρ outs n s sf)
    {cnt tree σ P outs} (h : replayArrival K go cnt tree σ P = some outs)
    {s : M.S} {n : Nat} (hr : Rep M ra ρ σ s)
    (hP : P.Holds ρ) (hrun : RunN (M := M) K.c K.D n s sf) :
    Reached ra K ρ outs (n + 1) s sf := by
  unfold replayArrival arriveWith at h
  split at h
  · exact stopReplay_sound h hr hP hrun
  · rename_i p hp
    split at h
    · simp only at h
      split at h
      · exact stopReplay_sound h hr hP hrun
      · exact (ih _ _ _ _ _ (continueReplay_checked h) s n hr hP (by simp [hp]) hrun).mono
          (fun _ hz => hz) (by omega)
    · exact (ih _ _ _ _ _ (continueReplay_checked h) s n hr hP (by simp [hp]) hrun).mono
        (fun _ hz => hz) (by omega)

/-- Successful replay guarantees concrete prefix coverage and strictly fewer
    remaining steps, with exactly the path outcomes calculated by replay. -/
theorem replay_sound {I : Isa Img DomT} (hI : Sym M I) (K : Cfg Img DomT)
    (hK : K.inDom = I.inDom) (hdec : DecSound K.dec) (hld : LdSound K.ldf)
    (stamp : Img → Word → Option Word)
    {ρ : Env} (hra : M.retOk (ρ.w I.ra)) (hu : ρ.u = M.uf) {sf : M.S} :
    ∀ fuel cnt σ P tree outs, replay I K stamp fuel cnt σ P tree = some outs →
      ∀ (s : M.S) n, Rep M I.ra ρ σ s → P.Holds ρ →
      RunN (M := M) K.c K.D n s sf → Reached I.ra K ρ outs n s sf := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ _ h; cases h
  | succ fuel ih =>
    intro cnt σ P tree outs h s n hr hP hrun
    unfold replay at h
    split at h
    · rename_i pc expected encoding hpc _
      split at h
      · rename_i inside
        have hD : K.inDom K.D pc = true := ((Bool.and_eq_true_iff.mp inside).1 |> Bool.and_eq_true_iff.mp).1
        have hspc : M.pc s = pc := by simpa only [hpc] using hr.1
        cases hrun with
        | done hf =>
          exact (hf ⟨hspc.symm ▸ (hI.inDom_iff K.D pc).mp (hK ▸ hD), hr.2.1⟩).elim
        | @step n s u sf hdm hst hrun' =>
          have prepend {ends : List (Side × Path)} (reached : Reached I.ra K ρ ends (n + 1) u sf) :
              Reached I.ra K ρ ends (n + 1) s sf := by
            obtain ⟨o, ho, hp, v, m, rep, rest, progress, taken⟩ := reached
            exact ⟨o, ho, hp, v, m, rep, rest, progress, .step hdm hst taken⟩
          have cover := hI.sound K.c (K.ldf P) ρ σ s u pc
            (fun op mem addr => hld ρ P op mem addr hP) hr hpc hra hu hst
          have arrived := fun cnt tree σ P outs =>
            @replayArrival_sound _ _ M I.ra K ρ sf (replay I K stamp fuel)
              (fun c q p t o ok v k rep holds _ run => ih c q p t o ok v k rep holds run)
              cnt tree σ P outs
          generalize I.sym K.c (K.ldf P) pc σ = res at h cover
          cases res with
          | dead => exact cover.elim
          | stuck => cases tree <;> cases h
          | next q =>
            cases tree <;> try cases h
            exact prepend (arrived _ _ _ _ _ h cover hP hrun')
          | fork c t f =>
            cases tree <;> try cases h
            case fork _ _ yes no _ =>
              simp only [replayStep, Option.bind_eq_bind] at h
              cases ht : replayArrival K (replay I K stamp fuel) cnt yes t (litOf c :: P) <;>
                rw [ht] at h
              case none => cases h
              case some a =>
                simp only [Option.bind_some] at h
                cases hf : replayArrival K (replay I K stamp fuel) cnt no f
                    (((litOf c).1, !(litOf c).2) :: P) <;> rw [hf] at h
                case none => cases h
                case some b =>
                  simp only [Option.bind_some] at h
                  split at h
                  · cases h
                    rcases cover with ⟨hc, rep⟩ | ⟨hc, rep⟩
                    · exact (prepend (arrived _ _ _ _ _ ht rep
                        (by simpa using forkPath_holds hP hc) hrun')).mono
                        (fun _ member => List.mem_append_left _ member) (Nat.le_refl _)
                    · exact (prepend (arrived _ _ _ _ _ hf rep
                        (by simpa using forkPath_holds hP hc) hrun')).mono
                        (fun _ member => List.mem_append_right _ member) (Nat.le_refl _)
                  · cases h
            case pick _ _ b tail _ =>
              simp only [replayStep] at h
              split at h
              next chosen =>
                have test := hdec ρ P c b (beq_iff_eq.mp chosen) hP
                cases b
                · rcases cover with ⟨wrong, _⟩ | ⟨_, rep⟩
                  · rw [test] at wrong; cases wrong
                  · exact prepend (arrived _ _ _ _ _ h rep hP hrun')
                · rcases cover with ⟨_, rep⟩ | ⟨wrong, _⟩
                  · exact prepend (arrived _ _ _ _ _ h rep hP hrun')
                  · rw [test] at wrong; cases wrong
              next => cases h
      · cases h
    · cases h

end
end NoCompiler.Rel.Gen
