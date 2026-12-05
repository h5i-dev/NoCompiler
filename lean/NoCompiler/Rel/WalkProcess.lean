import NoCompiler.Rel.WalkElf
import NoCompiler.Rel.RV64MixedProcess
import NoCompiler.Deployment.MixedBinding

/-
The walker's theorems on the Linux process machine (review of #82, P0-1 (c)).

The walker (`Walk.walk_total_set`) is stated on the 32-bit machine `StepE E W` (`Code`: aligned
words). A Linux process executes the ELF's bytes on the mixed-width machine
(`RV64Mixed.ProcessStep`: compressed and ordinary instructions, floating-point registers and
loads/stores, IALIGN = 16). Here, for code whose words are ordinary integer instructions
(`Matches`, one Bool check per segment, `matchAll`):

* the candidate (`run_up`): every 32-bit run is a process run (floating-point registers kept);
* the original (`run_down`): every process run is a 32-bit run, given that every 32-bit path from
  the start has a successor at every live state (`Reach`, what the type checker proves for the
  original program). The two machines differ only where the 32-bit one is stuck (a jump to an
  address that is 2 but not 4 aligned); `Reach` rules that out on the original's paths.

`process_total`: if the original's process run finishes, the candidate's process run finishes
alike (same exit, same trace), in every environment, for all floating-point registers.
-/
namespace NoCompiler.Rel.Walk
open NoCompiler NoCompiler.Rel.RV64Mixed

/-- A process step in environment `E` (the system call's answer is `E`'s, as in `StepE`). -/
def MStepE (E : Env) (I : Image) (P : Perm) (s s' : RV64Mixed.State) : Prop :=
  ProcessStep I P s s' ∧
    (I.fetch s.integer.pc = some (.ordinary, 0x00000073#32) →
      s'.integer = (E.ans s.integer).apply s.integer)

def MLive (s : RV64Mixed.State) : Prop := s.integer.exit = none

/-- Every instruction of `W` is the same ordinary integer instruction in the process image `I`. -/
def Matches (I : Image) (W : Code) : Prop :=
  ∀ pc w, W.fetch pc = some w → ∀ i, decode w = some i →
    I.fetch pc = some (.ordinary, w) ∧ decodeOrdinary w = some (.integer i) ∧
      (i = .ecall → w = 0x00000073#32)

/-- One word (Bool). -/
def wordOk (I : Image) (p : Word) (w : BitVec 32) : Bool :=
  match decode w with
  | none => true
  | some i => I.fetch p == some (.ordinary, w) && decodeOrdinary w == some (.integer i) &&
      (i != .ecall || w == 0x00000073#32)

def matchAll (I : Image) : Word → List (BitVec 32) → Bool
  | _, [] => true
  | p, w :: ws => wordOk I p w && matchAll I (p + 4) ws

/-- One kernel `decide` per segment. -/
def matchSeg (I : Image) (s : Seg) : Bool := matchAll I s.base s.words.toList

theorem matchAll_get {I : Image} : ∀ {ws : List (BitVec 32)} {p : Word}, matchAll I p ws = true →
    ∀ i (h : i < ws.length), wordOk I (p + BitVec.ofNat 64 (4 * i)) ws[i] = true
  | [], _, _, i, h => by simp at h
  | w :: ws, p, hr, i, h => by
    simp only [matchAll, Bool.and_eq_true] at hr
    cases i with
    | zero => simpa using hr.1
    | succ j =>
      have := matchAll_get hr.2 j (by simpa using h)
      have e : p + 4 + BitVec.ofNat 64 (4 * j) = p + BitVec.ofNat 64 (4 * (j + 1)) := by
        rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
        simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      rw [e] at this
      simpa using this

theorem fetchOk_of_get {P : Word → BitVec 32 → Prop} {b : Word} {a : Array (BitVec 32)}
    (h : ∀ k (hk : k < a.size), P (b + BitVec.ofNat 64 (4 * k)) a[k]) : FetchOk ⟨b, a⟩ P := by
  intro pc w hf
  unfold Code.fetch at hf
  dsimp only at hf
  split at hf
  · rename_i h4
    have hk : (pc - b).toNat / 4 < a.size := by
      rcases Nat.lt_or_ge ((pc - b).toNat / 4) a.size with h' | h'
      · exact h'
      · rw [Array.getElem?_eq_none h'] at hf; cases hf
    rw [Array.getElem?_eq_getElem hk] at hf
    cases hf
    have e : b + BitVec.ofNat 64 (4 * ((pc - b).toNat / 4)) = pc := by
      have : 4 * ((pc - b).toNat / 4) = (pc - b).toNat := by omega
      rw [this, BitVec.ofNat_toNat, BitVec.setWidth_eq]; bv_omega
    have := h _ hk
    rw [e] at this
    exact this
  · cases hf

theorem matchSeg_fetchOk {I : Image} {s : Seg} (h : matchSeg I s = true) :
    FetchOk s.code (fun pc w => wordOk I pc w = true) := by
  apply fetchOk_of_get
  intro k hk
  have := matchAll_get h k (by simpa using hk)
  simpa using this

theorem matches_of_fetchOk {I : Image} {W : Code} (h : FetchOk W (fun pc w => wordOk I pc w = true)) :
    Matches I W := by
  intro pc w hf i hd
  have := h pc w hf
  simp only [wordOk, hd, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, bne_iff_ne, ne_eq] at this
  obtain ⟨⟨f, d⟩, e⟩ := this
  exact ⟨f, d, fun hi => e.resolve_left (by simpa using hi)⟩

/-- **The image matches**, from one check per segment. -/
theorem matches_image {I : Image} {segs : List Seg} {b : Word} {room : Nat} (hr : room < 2 ^ 64)
    (hl : laid b room segs = true) (sz : AllP (fun s => s.words.size = s.n) segs)
    (ok : AllP (fun s => matchSeg I s = true) segs) : Matches I (image b segs) :=
  matches_of_fetchOk (image_fetchOk segs b room hr hl sz (by
    clear hl sz hr
    induction segs with
    | nil => trivial
    | cons s rest ih => exact ⟨matchSeg_fetchOk ok.1, ih ok.2⟩))

section
variable {E : Env} {I : Image} {W : Code}

/-- A 32-bit step is a process step (floating-point registers unchanged). -/
theorem step_up (hm : Matches I W) {u u' : State} {fp : Reg → Word}
    (st : StepE E W Perm.top u u') : MStepE E I Perm.top ⟨u, fp⟩ ⟨u', fp⟩ := by
  obtain ⟨i, hi, ok, live⟩ := st.1.instrOk
  obtain ⟨w, hw, hd⟩ := fetch_of_instr hi
  obtain ⟨hf, hdo, hec⟩ := hm _ _ hw i hd
  have ecall_of : I.fetch u.pc = some (.ordinary, 0x00000073#32) → i = .ecall := by
    intro h
    rw [hf] at h
    cases h
    have : decode 0x00000073#32 = some .ecall := by decide
    rw [this] at hd; cases hd; rfl
  refine ⟨?_, fun h => ?_⟩
  · cases st.1 with
    | exec _ hi' _ hx =>
      rw [hi] at hi'; cases hi'
      refine .machine (.exec (raw := (.ordinary, w)) (op := .integer i) hf hdo live ok ?_)
      simp [RV64Mixed.exec, ordinaryAgrees hx]
    | sys _ hi' sok sys =>
      rw [hi] at hi'; cases hi'
      have := hec rfl
      subst this
      exact .syscall hf live sok sys
  · exact st.2 (by rw [hi, ecall_of h])

/-- A process step of the original is a 32-bit step, if a 32-bit step exists there. -/
theorem step_down (hm : Matches I W) {P : Perm} {u t0 : State} {fp : Reg → Word}
    {s1 : RV64Mixed.State} (hex : Step W P u t0) (st : MStepE E I Perm.top ⟨u, fp⟩ s1) :
    StepE E W Perm.top u s1.integer ∧ s1.fp = fp := by
  obtain ⟨i, hi, _, live⟩ := hex.instrOk
  obtain ⟨w, hw, hd⟩ := fetch_of_instr hi
  obtain ⟨hf, hdo, hec⟩ := hm _ _ hw i hd
  cases st.1 with
  | machine ms =>
    cases ms with
    | exec f d _ allowed run =>
      rw [hf] at f; cases f
      simp only [decodeFetched] at d
      rw [hdo] at d; cases d
      cases hex with
      | exec _ hi' _ hx =>
        rw [hi] at hi'; cases hi'
        simp only [RV64Mixed.exec, ordinaryAgrees hx, Option.map_some, Option.some.injEq] at run
        subst run
        refine ⟨⟨.exec live hi allowed hx, fun h => ?_⟩, rfl⟩
        rw [hi] at h; cases h
        simp [exec_ecall] at hx
      | sys _ hi' _ _ =>
        rw [hi] at hi'; cases hi'
        simp [RV64Mixed.exec, execInteger, exec_ecall] at run
  | syscall f _ sok sys =>
    rw [hf] at f; cases f
    obtain rfl : i = .ecall := Option.some.inj (hd.symm.trans (by decide))
    exact ⟨⟨.sys live hi sok sys, fun _ => st.2 hf⟩, rfl⟩

/-- **Candidate**: every 32-bit run is a process run. -/
theorem run_up (hm : Matches I W) {fp : Reg → Word} :
    ∀ {u r : State}, Core.Run (StepE E W Perm.top) Live u r →
      Core.Run (MStepE E I Perm.top) MLive ⟨u, fp⟩ ⟨r, fp⟩ := by
  intro u r run
  induction run with
  | done h => exact .done h
  | step h st _ ih => exact .step h (step_up hm st) ih

/-- **Original**: every process run from a state all of whose 32-bit paths have successors
    (`Reach`, ending only by exiting) is a 32-bit run. -/
theorem run_down (hm : Matches I W) {P : Perm} {D : Dom} {Q : State → Prop}
    (hQ : ∀ m, Q m → m.exit ≠ none) :
    ∀ {s ml : RV64Mixed.State}, Core.Run (MStepE E I Perm.top) MLive s ml →
      NoCompiler.Reach W P D Q s.integer → Core.Run (StepE E W Perm.top) Live s.integer ml.integer ∧ ml.fp = s.fp := by
  intro s ml run
  induction run with
  | done h => exact fun _ => ⟨.done h, rfl⟩
  | @step s s1 ml live st _ ih =>
    intro hR
    cases hR with
    | done hq => exact absurd live (hQ _ hq)
    | step _ hex hall =>
      obtain ⟨t0, h0⟩ := hex
      obtain ⟨u, fp⟩ := s
      obtain ⟨st', hfp⟩ := step_down hm h0 st
      obtain ⟨r, e⟩ := ih (hall _ (h0.restrict st'.1))
      exact ⟨.step live st' r, by rw [e, hfp]⟩

/-- **The walker's conclusion on the process machine.** -/
theorem process_total {IL IR : Image} {WL WR : Code} {P : Perm} {D : Dom} {Q : State → Prop}
    (hmL : Matches IL WL) (hmR : Matches IR WR) (hQ : ∀ m, Q m → m.exit ≠ none) {s0 : State}
    (hR : NoCompiler.Reach WL P D Q s0)
    (walk : ∀ l, Core.Run (StepE E WL Perm.top) Live s0 l →
      ∃ r, Core.Run (StepE E WR Perm.top) Live s0 r ∧ l.exit = r.exit ∧ l.trace = r.trace)
    (fp : Reg → Word) {ml : RV64Mixed.State}
    (runL : Core.Run (MStepE E IL Perm.top) MLive ⟨s0, fp⟩ ml) :
    ∃ mr, Core.Run (MStepE E IR Perm.top) MLive ⟨s0, fp⟩ mr ∧
      ml.integer.exit = mr.integer.exit ∧ ml.integer.trace = mr.integer.trace := by
  obtain ⟨l, _⟩ := run_down (W := WL) hmL hQ runL hR
  obtain ⟨r, runR, ex, tr⟩ := walk _ l
  exact ⟨⟨r, fp⟩, run_up hmR runR, ex, tr⟩

end

end NoCompiler.Rel.Walk
