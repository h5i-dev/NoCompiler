import PersonScan.ConvEvalFrame
import NoCompiler.Rel.Composition.RV64MixedBlock

/-! Frame contracts for the forward word-copy helpers in the linked libc.
The mixed block adapter uses the existing RV64 symbolic semantics to
recover all register and write effects from the bound instructions. -/
namespace PersonScan.MemcpyWordcopy
open NoCompiler NoCompiler.Rel NoCompiler.Rel.ReplaceMixed NoCompiler.Rel.ReplaceMixedElf
open NoCompiler.Rel.RV64MixedBlock

set_option maxHeartbeats 2400000
set_option maxRecDepth 16000

def alignedBurst : List Row :=
  [⟨0xcaa08, (.ordinary, 0x0105b803)⟩,
   ⟨0xcaa0c, (.ordinary, 0x01878693)⟩,
   ⟨0xcaa10, (.compressed, 0x0000e118)⟩,
   ⟨0xcaa12, (.compressed, 0x00006d98)⟩,
   ⟨0xcaa14, (.ordinary, 0x02078513)⟩,
   ⟨0xcaa18, (.ordinary, 0x0106b023)⟩,
   ⟨0xcaa1c, (.ordinary, 0x0205b803)⟩,
   ⟨0xcaa20, (.ordinary, 0x02878693)⟩,
   ⟨0xcaa24, (.compressed, 0x0000e118)⟩,
   ⟨0xcaa26, (.compressed, 0x00007598)⟩,
   ⟨0xcaa28, (.ordinary, 0x03078513)⟩,
   ⟨0xcaa2c, (.ordinary, 0x0106b023)⟩,
   ⟨0xcaa30, (.ordinary, 0x0305b803)⟩,
   ⟨0xcaa34, (.ordinary, 0x03878693)⟩,
   ⟨0xcaa38, (.compressed, 0x0000e118)⟩,
   ⟨0xcaa3a, (.compressed, 0x00007d98)⟩,
   ⟨0xcaa3c, (.ordinary, 0x04078793)⟩,
   ⟨0xcaa40, (.ordinary, 0x0106b023)⟩,
   ⟨0xcaa44, (.compressed, 0x00001661)⟩,
   ⟨0xcaa46, (.compressed, 0x0000853e)⟩,
   ⟨0xcaa48, (.ordinary, 0x04058593)⟩]

def alignedCarry : List Row :=
  [⟨0xcaa4e, (.ordinary, 0x0005b803)⟩,
   ⟨0xcaa52, (.ordinary, 0x00878693)⟩,
   ⟨0xcaa56, (.compressed, 0x0000e118)⟩,
   ⟨0xcaa58, (.compressed, 0x00006598)⟩,
   ⟨0xcaa5a, (.ordinary, 0x01078513)⟩,
   ⟨0xcaa5e, (.ordinary, 0x0106b023)⟩]

def unalignedBurst : List Row :=
  [⟨0xcab26, (.ordinary, 0x00675733)⟩,
   ⟨0xcab2a, (.ordinary, 0x00f69833)⟩,
   ⟨0xcab2e, (.ordinary, 0x01076733)⟩,
   ⟨0xcab32, (.ordinary, 0x0008be03)⟩,
   ⟨0xcab36, (.ordinary, 0x00858e93)⟩,
   ⟨0xcab3a, (.compressed, 0x0000e118)⟩,
   ⟨0xcab3c, (.ordinary, 0x0066d6b3)⟩,
   ⟨0xcab40, (.ordinary, 0x00fe1733)⟩,
   ⟨0xcab44, (.compressed, 0x00008ed9)⟩,
   ⟨0xcab46, (.ordinary, 0x0088b803)⟩,
   ⟨0xcab4a, (.ordinary, 0x01058513)⟩,
   ⟨0xcab4e, (.ordinary, 0x00deb023)⟩,
   ⟨0xcab52, (.ordinary, 0x00f81733)⟩,
   ⟨0xcab56, (.ordinary, 0x006e5e33)⟩,
   ⟨0xcab5a, (.ordinary, 0x00ee6e33)⟩,
   ⟨0xcab5e, (.ordinary, 0x01858e93)⟩,
   ⟨0xcab62, (.ordinary, 0x0108b703)⟩,
   ⟨0xcab66, (.ordinary, 0x01c53023)⟩,
   ⟨0xcab6a, (.ordinary, 0x00f716b3)⟩,
   ⟨0xcab6e, (.ordinary, 0x00685833)⟩,
   ⟨0xcab72, (.ordinary, 0x00d86833)⟩,
   ⟨0xcab76, (.ordinary, 0x02058593)⟩,
   ⟨0xcab7a, (.ordinary, 0x0188b683)⟩,
   ⟨0xcab7e, (.compressed, 0x00001671)⟩,
   ⟨0xcab80, (.ordinary, 0x010eb023)⟩,
   ⟨0xcab84, (.compressed, 0x0000852e)⟩,
   ⟨0xcab86, (.ordinary, 0x02088893)⟩]

private def outsidePatches (rows : List Row) : Bool := rows.all fun r =>
  decide (¬ Person.ConvHot.Dc.mem r.pc ∧ ¬ Person.ConvHot.Dq.mem r.pc)

private theorem checks_both {img : RV64Mixed.Image} {rows : List Row} {stop : Word}
    (which : img = Person.Orig.imgL ∨ img = Person.ConvHot.imgR)
    (source : checked (fetchG Person.Orig.getL 0x8341c) stop rows = true)
    (outside : outsidePatches rows = true) : checked img.fetch stop rows = true := by
  have left : checked Person.Orig.imgL.fetch stop rows = true := by rwa [Person.Orig.fetchL]
  rcases which with rfl | rfl
  · exact left
  · rw [checked_congr (g := Person.Orig.imgL.fetch), left]
    intro row hr
    have bound := of_decide_eq_true (List.all_eq_true.mp outside row hr)
    exact (Person.ConvHot.hfetch _ bound.1 bound.2).symm

private abbrev RegionRun (img : RV64Mixed.Image) (P : Perm) (rows : List Row) :=
  Core.Run (RV64Mixed.Step img P) (fun s => s.integer.pc ∈ rows.map Row.pc)

private theorem observe {img : RV64Mixed.Image} {P : Perm} {rows : List Row} {stop : Word}
    {s t : RV64Mixed.State} {post : Side → Bool}
    (check : checked img.fetch stop rows = true)
    (entry : s.integer.pc = first rows stop) (live : s.integer.exit = none)
    (exit : stop ∉ rows.map Row.pc)
    (plan : confirms rows 300 (first rows stop) post = true)
    (run : RegionRun img P rows s t) :
    ∃ side, post side = true ∧ Gen.Rep Lowered.mach 1 (blockEnv s.integer) side t.integer := by
  obtain ⟨_, counted⟩ := Core.Run.toN run
  obtain ⟨u, _, side, atPc, result, rep, rest⟩ :=
    replay check entry live (fun _ h => h) plan counted
  have who := rest.final (show ¬ u.integer.pc ∈ rows.map Row.pc by rwa [atPc])
  subst t
  exact ⟨side, result, rep⟩

private def plus (r : Nat) (n : Word) : Tm := .rop .add (.var r) (.lit n)

private theorem regOut {σ : Side} {s t : State}
    (rep : Gen.Rep Lowered.mach 1 (blockEnv s) σ t)
    (r : Reg) {F : Tm} (eq : Gen.get σ r.val = F) :
    t.reg r = F.W (blockEnv s) := by
  have seen := rep.2.2.1 r.val r.isLt
  rw [eq] at seen
  change regN t r.val = _ at seen
  simpa only [regN, r.isLt, dite_true] using seen

private theorem limitWord {base x : Word} {index size bound : Nat}
    (fit : index + size ≤ bound) (finite : bound < 2 ^ 64)
    (outside : bound ≤ (x - base).toNat) :
    size ≤ (x - (base + BitVec.ofNat 64 index)).toNat := by
  have off : (BitVec.ofNat 64 index).toNat = index := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have arithmetic : x - (base + BitVec.ofNat 64 index) = (x - base) - BitVec.ofNat 64 index := by
    bv_omega
  rw [arithmetic]
  bv_omega

private theorem memOut {σ : Side} {s t : State} {x : Word}
    (rep : Gen.Rep Lowered.mach 1 (blockEnv s) σ t)
    (root : base σ.mem = .mvar 0)
    (disjoint : ∀ p ∈ stores σ.mem, p.2 ≤ (x - p.1.W (blockEnv s)).toNat) :
    t.mem x = s.mem x := by
  have h : t.mem = σ.mem.M (blockEnv s) := rep.2.2.2.2.1
  rw [h, M_of_not_stores _ _ _ disjoint, root]
  rfl

private def alignedPost (σ : Side) : Bool :=
  Gen.get σ 15 == plus 15 64 && Gen.get σ 10 == plus 15 64 &&
    Gen.get σ 12 == plus 12 (-8) && base σ.mem == .mvar 0 &&
    stores σ.mem == ([56, 48, 40, 32, 24].map (fun n : Nat => (plus 15 (BitVec.ofNat 64 n), 8)) ++
      [(.var 10, 8)])

/-- Six consecutive stores in the aligned word-copy body. Values are
irrelevant to the frame; all addresses and cursor updates are replayed. -/
theorem aligned_burst {img : RV64Mixed.Image} {P : Perm} {s t : RV64Mixed.State}
    (image : img = Person.Orig.imgL ∨ img = Person.ConvHot.imgR)
    (entry : s.integer.pc = 0xcaa08) (live : s.integer.exit = none)
    (cursor : s.integer.reg 10 = s.integer.reg 15 + 16)
    (run : RegionRun img P alignedBurst s t) :
    t.integer.reg 10 = s.integer.reg 10 + 48 ∧
    t.integer.reg 15 = s.integer.reg 10 + 48 ∧
    t.integer.reg 12 = s.integer.reg 12 - 8 ∧ t.integer.exit = none ∧
    ∀ x, 48 ≤ (x - s.integer.reg 10).toNat → t.integer.mem x = s.integer.mem x := by
  have check : checked img.fetch 0xcaa4c alignedBurst = true :=
    checks_both image (by decide +kernel) (by decide +kernel)
  obtain ⟨σ, post, rep⟩ := observe (post := alignedPost) check entry live (by decide +kernel) (by decide +kernel) run
  simp only [alignedPost, Bool.and_eq_true, beq_iff_eq] at post
  obtain ⟨⟨⟨⟨r15, r10⟩, count⟩, root⟩, footprint⟩ := post
  have a0 := regOut rep 10 r10
  have a5 := regOut rep 15 r15
  have a2 := regOut rep 12 count
  change t.integer.reg 10 = s.integer.reg 15 + 64 at a0
  change t.integer.reg 15 = s.integer.reg 15 + 64 at a5
  change t.integer.reg 12 = s.integer.reg 12 + (-8#64) at a2
  refine ⟨by bv_omega, by bv_omega, by bv_omega, rep.2.1, ?_⟩
  intro x outside
  refine memOut rep root (fun p hp => ?_)
  rw [footprint, List.mem_append] at hp
  rcases hp with hp | hp
  · obtain ⟨n, hn, rfl⟩ := List.mem_map.mp hp
    have range : 16 ≤ n ∧ n + 8 ≤ 64 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
      omega
    change 8 ≤ (x - (s.integer.reg 15 + BitVec.ofNat 64 n)).toNat
    have exactAddr : s.integer.reg 15 + BitVec.ofNat 64 n =
        s.integer.reg 10 + BitVec.ofNat 64 (n - 16) := by
      rw [← BitVec.ofNat_sub_ofNat_of_le n 16 (by omega) range.1, cursor]
      bv_omega
    rw [exactAddr]
    exact limitWord (index := n - 16) (by omega) (by decide) outside
  · have eq := List.mem_singleton.mp hp
    subst p
    change 8 ≤ (x - s.integer.reg 10).toNat
    omega

private def unalignedPost (σ : Side) : Bool :=
  Gen.get σ 10 == plus 11 32 && Gen.get σ 11 == plus 11 32 &&
    Gen.get σ 12 == plus 12 (-4) && base σ.mem == .mvar 0 &&
    stores σ.mem == ([24, 16, 8].map (fun n : Nat => (plus 11 (BitVec.ofNat 64 n), 8)) ++
      [(.var 10, 8)])

/-- Four consecutive stores in the unaligned-source word-copy body. -/
theorem unaligned_burst {img : RV64Mixed.Image} {P : Perm} {s t : RV64Mixed.State}
    (image : img = Person.Orig.imgL ∨ img = Person.ConvHot.imgR)
    (entry : s.integer.pc = 0xcab26) (live : s.integer.exit = none)
    (cursor : s.integer.reg 10 = s.integer.reg 11)
    (run : RegionRun img P unalignedBurst s t) :
    t.integer.reg 10 = s.integer.reg 10 + 32 ∧
    t.integer.reg 11 = s.integer.reg 10 + 32 ∧
    t.integer.reg 12 = s.integer.reg 12 - 4 ∧ t.integer.exit = none ∧
    ∀ x, 32 ≤ (x - s.integer.reg 10).toNat → t.integer.mem x = s.integer.mem x := by
  have check : checked img.fetch 0xcab8a unalignedBurst = true :=
    checks_both image (by decide +kernel) (by decide +kernel)
  obtain ⟨σ, post, rep⟩ := observe (post := unalignedPost) check entry live (by decide +kernel) (by decide +kernel) run
  simp only [unalignedPost, Bool.and_eq_true, beq_iff_eq] at post
  obtain ⟨⟨⟨⟨r10, r11⟩, count⟩, root⟩, footprint⟩ := post
  have a0 := regOut rep 10 r10
  have a1 := regOut rep 11 r11
  have a2 := regOut rep 12 count
  change t.integer.reg 10 = s.integer.reg 11 + 32 at a0
  change t.integer.reg 11 = s.integer.reg 11 + 32 at a1
  change t.integer.reg 12 = s.integer.reg 12 + (-4#64) at a2
  refine ⟨by bv_omega, by bv_omega, by bv_omega, rep.2.1, ?_⟩
  intro x outside
  refine memOut rep root (fun p hp => ?_)
  rw [footprint, List.mem_append] at hp
  rcases hp with hp | hp
  · obtain ⟨n, hn, rfl⟩ := List.mem_map.mp hp
    have range : n + 8 ≤ 32 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
      omega
    change 8 ≤ (x - (s.integer.reg 11 + BitVec.ofNat 64 n)).toNat
    rw [← cursor]
    exact limitWord (index := n) range (by decide) outside
  · have eq := List.mem_singleton.mp hp
    subst p
    change 8 ≤ (x - s.integer.reg 10).toNat
    omega

private theorem end_of_steps {σ : Type} {step : σ → σ → Prop} {D : σ → Prop}
    {s t : σ} (steps : Core.Steps step D s t) (stop : ¬ D t) : Core.Run step D s t := by
  induction steps with
  | refl => exact .done stop
  | step active one _ ih => exact .step active one (ih stop)

private theorem replay_region {img : RV64Mixed.Image} {P : Perm} {D : RV64Mixed.State → Prop}
    {rows : List Row} {stop : Word} {s t : RV64Mixed.State}
    (checked : checked img.fetch stop rows = true)
    (entry : s.integer.pc = first rows stop) (outside : stop ∉ rows.map Row.pc)
    (covers : ∀ u, u.integer.pc ∈ rows.map Row.pc → D u)
    (run : Core.Run (RV64Mixed.Step img P) D s t) :
    ∃ u, u.integer.pc = stop ∧ RegionRun img P rows s u ∧ Core.Run (RV64Mixed.Step img P) D u t := by
  obtain ⟨_, counted⟩ := Core.Run.toN run
  obtain ⟨u, _, _, atPc, _, taken, _, suffix⟩ := lower_prefix checked entry covers counted
  have finish : ¬ u.integer.pc ∈ rows.map Row.pc := by rwa [atPc]
  exact ⟨u, atPc, end_of_steps taken finish, Core.Run.ofN suffix⟩

private theorem take_region_step {σ : Type} {step : σ → σ → Prop} {D : σ → Prop} {s t : σ}
    (run : Core.Run step D s t) (inside : D s) : ∃ u, step s u ∧ Core.Run step D u t := by
  cases run with
  | done outside => exact (outside inside).elim
  | step _ one rest => exact ⟨_, one, rest⟩

private theorem branch_step {img : RV64Mixed.Image} {P : Perm} {a b : RV64Mixed.State}
    {pc : Word} {raw : RV64Mixed.Width × BitVec 32} {op : BrOp} {r q : Reg} {off : BitVec 13}
    (image : img = Person.Orig.imgL ∨ img = Person.ConvHot.imgR)
    (here : a.integer.pc = pc)
    (word : fetchG Person.Orig.getL 0x8341c pc = some raw)
    (zone : ¬ Person.ConvHot.Dc.mem pc ∧ ¬ Person.ConvHot.Dq.mem pc)
    (decode : RV64Mixed.decodeFetched raw = some (.integer (.branch op r q off)))
    (step : RV64Mixed.Step img P a b) :
    b.integer = a.integer.setPc
      (if evalBr op (a.integer.reg r) (a.integer.reg q)
       then pc + off.signExtend 64 else pc + raw.1.bytes) := by
  have left : Person.Orig.imgL.fetch pc = some raw := by rw [Person.Orig.fetchL, word]
  have read : img.fetch a.integer.pc = some raw := by
    rw [here]
    rcases image with rfl | rfl
    · exact left
    · exact (Person.ConvHot.hfetch _ zone.1 zone.2).symm.trans left
  have result := execInteger_of_bound read decode step
  simp only [RV64Mixed.execInteger, here] at result
  split at result
  · rename_i trueCond
    split at result
    · rw [ite_eq_left trueCond]
      exact (Option.some.inj result).symm
    · cases result
  · rename_i falseCond
    rw [ite_eq_right falseCond]
    exact (Option.some.inj result).symm

def UnalignedBody (s : RV64Mixed.State) : Prop :=
  s.integer.pc ∈ unalignedBurst.map Row.pc ∨ s.integer.pc = 0xcab8a

/-- Run all full four-word bursts of the unaligned-source helper. The
pending last word is written by the separate epilogue at the next cut. -/
theorem unaligned_body_frame {img : RV64Mixed.Image} {P : Perm} {s t : RV64Mixed.State}
    {n : Nat} (image : img = Person.Orig.imgL ∨ img = Person.ConvHot.imgR)
    (entry : s.integer.pc = 0xcab26) (live : s.integer.exit = none)
    (cursor : s.integer.reg 10 = s.integer.reg 11)
    (remaining : s.integer.reg 12 = BitVec.ofNat 64 n)
    (positive : 0 < n) (multiple : 4 ∣ n) (within : 8 * n < 2 ^ 64)
    (run : Core.Run (RV64Mixed.Step img P) UnalignedBody s t) :
    t.integer.pc = 0xcab8c ∧ t.integer.reg 10 = s.integer.reg 10 + BitVec.ofNat 64 (8*n) ∧
    t.integer.reg 12 = 0 ∧
    ∀ x, 8*n ≤ (x - s.integer.reg 10).toNat → t.integer.mem x = s.integer.mem x := by
  induction n using Nat.strongRecOn generalizing s with
  | ind n ih =>
    have check : checked img.fetch 0xcab8a unalignedBurst = true :=
      checks_both image (by decide +kernel) (by decide +kernel)
    obtain ⟨u, uPc, block, tail⟩ := replay_region check entry (by decide +kernel)
      (fun _ h => .inl h) run
    obtain ⟨a0, a1, a2, insideLive, frame⟩ := unaligned_burst image entry live cursor block
    obtain ⟨v, branch, rest⟩ := take_region_step tail (Or.inr uPc)
    have link := branch_step (raw := (.compressed, 0x0000fe51)) (op := .bne) (r := 12) (q := 0)
      (off := -100) image uPc (by decide +kernel) (by decide) (by decide) branch
    have bound : 4 ≤ n := Nat.le_of_dvd positive multiple
    have rem : u.integer.reg 12 = BitVec.ofNat 64 (n - 4) := by
      rw [a2, remaining]
      change BitVec.ofNat 64 n - 4#64 = BitVec.ofNat 64 (n - 4)
      exact BitVec.ofNat_sub_ofNat_of_le (w := 64) n 4 (by decide) bound
    have v0 : v.integer.reg 10 = s.integer.reg 10 + 32 := by rw [link, State.setPc_reg, a0]
    have v1 : v.integer.reg 11 = s.integer.reg 10 + 32 := by rw [link, State.setPc_reg, a1]
    have vCount : v.integer.reg 12 = BitVec.ofNat 64 (n - 4) := by rw [link, State.setPc_reg, rem]
    have vLive : v.integer.exit = none := by
      rw [link, State.setPc_exit]
      exact insideLive
    have after : ∀ x, 32 ≤ (x - s.integer.reg 10).toNat → v.integer.mem x = s.integer.mem x := by
      intro x protectedByte
      rw [link, State.setPc_mem]
      exact frame x protectedByte
    by_cases complete : n = 4
    · have ended : v.integer.pc = 0xcab8c := by
        rw [link, rem, complete]
        rfl
      have last := (Core.Run.toN rest).choose_spec.final (show ¬ UnalignedBody v by
        unfold UnalignedBody
        rw [ended]
        decide +kernel)
      subst t
      rw [complete] at vCount ⊢
      exact ⟨ended, v0, vCount, after⟩
    · have remPositive : 0 < n - 4 := by omega
      have remeq : (BitVec.ofNat 64 (n - 4)).toNat = n - 4 := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      have nonzero : u.integer.reg 12 ≠ 0 := by
        rw [rem]
        intro eq
        rw [eq] at remeq
        change 0 = n - 4 at remeq
        omega
      have back : v.integer.pc = 0xcab26 := by
        rw [link]
        simp only [State.setPc, evalBr, State.reg_zero, bne_iff_ne.mpr nonzero, ite_true]
        rfl
      have multiple' : 4 ∣ n - 4 := Nat.dvd_sub multiple (Nat.dvd_refl _)
      obtain ⟨final, dst, zero, preserved⟩ := ih (n - 4) (by omega) back vLive
        (v0.trans v1.symm) vCount remPositive multiple' (by omega) rest
      have total : 8*n = 32 + 8*(n - 4) := by omega
      refine ⟨final, ?_, zero, ?_⟩
      · rw [dst, v0, total, BitVec.ofNat_add]
        bv_omega
      · intro x protectedByte
        have skip : 8*(n - 4) ≤ (x - v.integer.reg 10).toNat := by
          rw [v0]
          exact limitWord (index := 32) (by omega) (by omega) protectedByte
        exact (preserved x skip).trans (after x (by omega))

private def carryPost (σ : Side) : Bool :=
  Gen.get σ 10 == plus 15 16 && Gen.get σ 15 == .var 15 && Gen.get σ 12 == .var 12 &&
    base σ.mem == .mvar 0 && stores σ.mem == [(plus 15 8, 8), (.var 10, 8)]

theorem aligned_carry {img : RV64Mixed.Image} {P : Perm} {s t : RV64Mixed.State}
    (image : img = Person.Orig.imgL ∨ img = Person.ConvHot.imgR)
    (entry : s.integer.pc = 0xcaa4e) (live : s.integer.exit = none)
    (cursor : s.integer.reg 10 = s.integer.reg 15)
    (run : RegionRun img P alignedCarry s t) :
    t.integer.reg 10 = s.integer.reg 10 + 16 ∧ t.integer.reg 15 = s.integer.reg 10 ∧
    t.integer.reg 12 = s.integer.reg 12 ∧ t.integer.exit = none ∧
    ∀ x, 16 ≤ (x - s.integer.reg 10).toNat → t.integer.mem x = s.integer.mem x := by
  have check : checked img.fetch 0xcaa62 alignedCarry = true :=
    checks_both image (by decide +kernel) (by decide +kernel)
  obtain ⟨σ, post, rep⟩ := observe (post := carryPost) check entry live
    (by decide +kernel) (by decide +kernel) run
  simp only [carryPost, Bool.and_eq_true, beq_iff_eq] at post
  obtain ⟨⟨⟨⟨r10, r15⟩, count⟩, root⟩, footprint⟩ := post
  have a0 := regOut rep 10 r10
  change t.integer.reg 10 = s.integer.reg 15 + 16 at a0
  have a5 := regOut rep 15 r15
  change t.integer.reg 15 = s.integer.reg 15 at a5
  refine ⟨by rwa [← cursor] at a0, a5.trans cursor.symm, regOut rep 12 count, rep.2.1, ?_⟩
  intro x outside
  refine memOut rep root (fun p hp => ?_)
  rw [footprint] at hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · change 8 ≤ (x - (s.integer.reg 15 + 8)).toNat
    rw [← cursor]
    exact limitWord (index := 8) (by decide) (by decide) outside
  · change 8 ≤ (x - s.integer.reg 10).toNat
    omega

private theorem aligned_backedge {img : RV64Mixed.Image} {P : Perm} {a b : RV64Mixed.State}
    (image : img = Person.Orig.imgL ∨ img = Person.ConvHot.imgR)
    (here : a.integer.pc = 0xcaa62) (step : RV64Mixed.Step img P a b) :
    b.integer = a.integer.setPc 0xcaa08 := by
  have left : Person.Orig.imgL.fetch 0xcaa62 = some (.compressed, 0x0000b75d) := by
    rw [Person.Orig.fetchL]
    decide +kernel
  have fetched : img.fetch a.integer.pc = some (.compressed, 0x0000b75d) := by
    rw [here]
    rcases image with rfl | rfl
    · exact left
    · exact (Person.ConvHot.hfetch _ (by decide) (by decide)).symm.trans left
  have decoded : RV64Mixed.decodeFetched (.compressed, 0x0000b75d) = some (.integer (.jal 0 (-90))) := by
    decide
  have effect := execInteger_of_bound fetched decoded step
  simp only [RV64Mixed.execInteger, here, RV64.Lower.setReg_zero] at effect
  change some (a.integer.setPc 0xcaa08) = some b.integer at effect
  exact (Option.some.inj effect).symm

def AlignedBody (s : RV64Mixed.State) : Prop :=
  s.integer.pc ∈ alignedBurst.map Row.pc ∨ s.integer.pc = 0xcaa4c ∨
    s.integer.pc ∈ alignedCarry.map Row.pc ∨ s.integer.pc = 0xcaa62

/-- A complete run through the aligned full-burst loop. Two words' space
remains at the cutoff: the pending last word and the loop's sentry slot. -/
theorem aligned_body_frame {img : RV64Mixed.Image} {P : Perm} {s t : RV64Mixed.State}
    {n : Nat} (image : img = Person.Orig.imgL ∨ img = Person.ConvHot.imgR)
    (entry : s.integer.pc = 0xcaa08) (live : s.integer.exit = none)
    (cursor : s.integer.reg 10 = s.integer.reg 15 + 16)
    (remaining : s.integer.reg 12 = BitVec.ofNat 64 n)
    (positive : 0 < n) (multiple : 8 ∣ n) (within : 8 * n < 2 ^ 64)
    (run : Core.Run (RV64Mixed.Step img P) AlignedBody s t) :
    t.integer.pc = 0xcaa64 ∧ t.integer.reg 10 = s.integer.reg 10 + BitVec.ofNat 64 (8*n - 16) ∧
    t.integer.reg 12 = 0 ∧
    ∀ x, 8*n - 16 ≤ (x - s.integer.reg 10).toNat → t.integer.mem x = s.integer.mem x := by
  induction n using Nat.strongRecOn generalizing s with
  | ind n ih =>
    have check : checked img.fetch 0xcaa4c alignedBurst = true :=
      checks_both image (by decide +kernel) (by decide +kernel)
    obtain ⟨u, uPc, block, tail⟩ := replay_region check entry (by decide +kernel)
      (fun _ h => .inl h) run
    obtain ⟨a0, a5, a2, insideLive, frame⟩ := aligned_burst image entry live cursor block
    obtain ⟨v, next, rest⟩ := take_region_step tail (Or.inr (Or.inl uPc))
    have link := branch_step (raw := (.compressed, 0x0000ce01)) (op := .beq) (r := 12) (q := 0)
      (off := 24) image uPc (by decide +kernel) (by decide) (by decide) next
    have bound : 8 ≤ n := Nat.le_of_dvd positive multiple
    have rem : u.integer.reg 12 = BitVec.ofNat 64 (n - 8) := by
      rw [a2, remaining]
      change BitVec.ofNat 64 n - 8#64 = BitVec.ofNat 64 (n - 8)
      exact BitVec.ofNat_sub_ofNat_of_le (w := 64) n 8 (by decide) bound
    have v0 : v.integer.reg 10 = s.integer.reg 10 + 48 := by rw [link, State.setPc_reg, a0]
    have v5 : v.integer.reg 15 = s.integer.reg 10 + 48 := by rw [link, State.setPc_reg, a5]
    have vCount : v.integer.reg 12 = BitVec.ofNat 64 (n - 8) := by rw [link, State.setPc_reg, rem]
    have vLive : v.integer.exit = none := by rw [link, State.setPc_exit]; exact insideLive
    have after : ∀ x, 48 ≤ (x - s.integer.reg 10).toNat → v.integer.mem x = s.integer.mem x := by
      intro x protectedByte
      rw [link, State.setPc_mem]
      exact frame x protectedByte
    by_cases complete : n = 8
    · have ended : v.integer.pc = 0xcaa64 := by
        rw [link, rem, complete]
        rfl
      have last := (Core.Run.toN rest).choose_spec.final (show ¬ AlignedBody v by
        unfold AlignedBody
        rw [ended]
        decide +kernel)
      subst t
      rw [complete] at vCount ⊢
      exact ⟨ended, v0, vCount, after⟩
    · have remPositive : 0 < n - 8 := by omega
      have remeq : (BitVec.ofNat 64 (n - 8)).toNat = n - 8 := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      have nonzero : u.integer.reg 12 ≠ 0 := by
        rw [rem]
        intro eq
        rw [eq] at remeq
        change 0 = n - 8 at remeq
        omega
      have carryStart : v.integer.pc = 0xcaa4e := by
        rw [link]
        simp only [State.setPc, evalBr, State.reg_zero, beq_eq_false_iff_ne.mpr nonzero,
          Bool.false_eq_true, ite_false]
        rfl
      have carryCheck : checked img.fetch 0xcaa62 alignedCarry = true :=
        checks_both image (by decide +kernel) (by decide +kernel)
      obtain ⟨w, wPc, carryRun, carried⟩ := replay_region carryCheck carryStart (by decide +kernel)
        (fun _ h => .inr (.inr (.inl h))) rest
      obtain ⟨w0, w5, wCount, wLive, carriedFrame⟩ :=
        aligned_carry image carryStart vLive (v0.trans v5.symm) carryRun
      obtain ⟨y, backedge, loop⟩ := take_region_step carried (Or.inr (Or.inr (Or.inr wPc)))
      have back := aligned_backedge image wPc backedge
      have yPc : y.integer.pc = 0xcaa08 := by rw [back]; rfl
      have yLive : y.integer.exit = none := by rw [back, State.setPc_exit]; exact wLive
      have y0 : y.integer.reg 10 = s.integer.reg 10 + 64 := by
        rw [back, State.setPc_reg, w0, v0]
        bv_omega
      have yCursor : y.integer.reg 10 = y.integer.reg 15 + 16 := by
        simp only [back, State.setPc_reg, w0, w5]
      have yCount : y.integer.reg 12 = BitVec.ofNat 64 (n - 8) := by rw [back, State.setPc_reg, wCount, vCount]
      have multiple' : 8 ∣ n - 8 := Nat.dvd_sub multiple (Nat.dvd_refl _)
      obtain ⟨final, dst, zero, preserved⟩ := ih (n - 8) (by omega) yPc yLive
        yCursor yCount remPositive multiple' (by omega) loop
      have remainingBound : 8 ≤ n - 8 := Nat.le_of_dvd remPositive multiple'
      have total : 8*n - 16 = 64 + (8*(n - 8) - 16) := by omega
      refine ⟨final, ?_, zero, ?_⟩
      · rw [dst, y0, total, BitVec.ofNat_add]
        bv_omega
      · intro x protectedByte
        have skip : 8*(n - 8) - 16 ≤ (x - y.integer.reg 10).toNat := by
          rw [y0]
          exact limitWord (index := 64) (by omega) (by omega) protectedByte
        have carryOutside : 16 ≤ (x - v.integer.reg 10).toNat := by
          rw [v0]
          exact limitWord (index := 48) (by omega) (by omega) protectedByte
        rw [preserved x skip, back, State.setPc_mem, carriedFrame x carryOutside]
        exact after x (by omega)

/-- The first store of a residue path may use a cursor initialized by its
jump-table fragment. The remaining stores use constant offsets from the
burst base. These facts are all checked against the symbolic outcome. -/
structure BurstSpan where
  rows : List Row
  stop : Word
  baseReg : Reg
  firstReg : Reg
  start : Nat
  finish : Nat
  decrement : Word

private def spanStoreOk (shape : BurstSpan) (p : Tm × Nat) : Bool :=
  match p.1 with
  | .var r => (r == shape.firstReg.val) && decide (shape.start + p.2 ≤ shape.finish)
  | .rop .add (.var r) (.lit off) =>
    (r == shape.baseReg.val) && decide (shape.start ≤ off.toNat ∧ off.toNat + p.2 ≤ shape.finish)
  | _ => false

private def spanPost (shape : BurstSpan) (σ : Side) : Bool :=
  Gen.get σ 10 == plus shape.baseReg.val (BitVec.ofNat 64 shape.finish) &&
    Gen.get σ shape.baseReg.val == plus shape.baseReg.val (BitVec.ofNat 64 shape.finish) &&
    Gen.get σ 12 == plus 12 (-shape.decrement) &&
    base σ.mem == .mvar 0 && (stores σ.mem).all (spanStoreOk shape)

private theorem block_word (s : State) (r : Reg) (nonlink : r ≠ 1) :
    (blockEnv s).w r.val = s.reg r := by
  have ne : r.val ≠ 1 := by
    intro h
    exact nonlink (Fin.ext h)
  have small : r.val ≠ 63 := by have := r.isLt; omega
  simp only [blockEnv, ne, small, ite_false, regN, r.isLt, dite_true]

private theorem spanStoreFits {shape : BurstSpan} {s : State} {x : Word} {p : Tm × Nat}
    (baseOther : shape.baseReg ≠ 1) (firstOther : shape.firstReg ≠ 1)
    (_finite : shape.finish < 2 ^ 64)
    (cursor : s.reg shape.firstReg = s.reg shape.baseReg + BitVec.ofNat 64 shape.start)
    (outside : shape.finish - shape.start ≤ (x - s.reg shape.firstReg).toNat)
    (checked : spanStoreOk shape p = true) :
    p.2 ≤ (x - p.1.W (blockEnv s)).toNat := by
  obtain ⟨term, size⟩ := p
  unfold spanStoreOk at checked
  split at checked
  · rename_i r eq
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at checked
    obtain ⟨regEq, fit⟩ := checked
    change term = .var r at eq
    rw [eq, regEq]
    change size ≤ (x - (blockEnv s).w shape.firstReg.val).toNat
    rw [block_word s shape.firstReg firstOther]
    omega
  · rename_i r off eq
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at checked
    obtain ⟨regEq, start, finish⟩ := checked
    change term = .rop .add (.var r) (.lit off) at eq
    rw [eq, regEq]
    change size ≤ (x - ((blockEnv s).w shape.baseReg.val + off)).toNat
    rw [block_word s shape.baseReg baseOther]
    have offset : s.reg shape.baseReg + off =
        s.reg shape.firstReg + BitVec.ofNat 64 (off.toNat - shape.start) := by
      rw [← BitVec.ofNat_sub_ofNat_of_le off.toNat shape.start (by omega) start,
        BitVec.ofNat_toNat, BitVec.setWidth_eq, cursor]
      bv_omega
    rw [offset]
    exact limitWord (index := off.toNat - shape.start) (by omega) (by omega) outside
  · contradiction

theorem residue_span {shape : BurstSpan} {img : RV64Mixed.Image} {P : Perm} {s t : RV64Mixed.State}
    (check : checked img.fetch shape.stop shape.rows = true)
    (plan : confirms shape.rows 300 (first shape.rows shape.stop) (spanPost shape) = true)
    (separate : shape.stop ∉ shape.rows.map Row.pc)
    (baseOther : shape.baseReg ≠ 1) (firstOther : shape.firstReg ≠ 1)
    (finite : shape.finish < 2 ^ 64)
    (pc : s.integer.pc = first shape.rows shape.stop) (live : s.integer.exit = none)
    (cursor : s.integer.reg shape.firstReg = s.integer.reg shape.baseReg + BitVec.ofNat 64 shape.start)
    (run : RegionRun img P shape.rows s t) :
    t.integer.reg 10 = s.integer.reg shape.baseReg + BitVec.ofNat 64 shape.finish ∧
    t.integer.reg shape.baseReg = t.integer.reg 10 ∧
    t.integer.reg 12 = s.integer.reg 12 - shape.decrement ∧ t.integer.exit = none ∧
    ∀ x, shape.finish - shape.start ≤ (x - s.integer.reg shape.firstReg).toNat →
      t.integer.mem x = s.integer.mem x := by
  obtain ⟨σ, post, rep⟩ := observe check pc live separate plan run
  simp only [spanPost, Bool.and_eq_true, beq_iff_eq] at post
  obtain ⟨⟨⟨⟨out, baseOut⟩, count⟩, root⟩, footprint⟩ := post
  have value := regOut rep 10 out
  have nextCursor := regOut rep shape.baseReg baseOut
  have remaining := regOut rep 12 count
  change t.integer.reg 10 = (blockEnv s.integer).w shape.baseReg.val + BitVec.ofNat 64 shape.finish at value
  change t.integer.reg shape.baseReg = (blockEnv s.integer).w shape.baseReg.val +
    BitVec.ofNat 64 shape.finish at nextCursor
  change t.integer.reg 12 = s.integer.reg 12 + (-shape.decrement) at remaining
  refine ⟨by rwa [block_word _ _ baseOther] at value, nextCursor.trans value.symm,
    by bv_omega, rep.2.1, ?_⟩
  intro x outside
  exact memOut rep root fun p hp => spanStoreFits baseOther firstOther finite cursor outside
    (List.all_eq_true.mp footprint p hp)

def alignedResidues : List BurstSpan :=
  [(0xcaa08, 10, 16), (0xcaa12, 13, 24), (0xcaa1c, 10, 32), (0xcaa26, 13, 40),
   (0xcaa30, 10, 48), (0xcaa3a, 13, 56)].map fun (pc, firstReg, offset) =>
    ⟨alignedBurst.dropWhile (fun row => row.pc != pc), 0xcaa4c, 15, firstReg, offset, 64, 8⟩

def unalignedResidues : List BurstSpan :=
  [(0xcab26, 10, 0), (0xcab3c, 29, 8), (0xcab52, 10, 16), (0xcab6a, 29, 24)].map
    fun (pc, firstReg, offset) =>
      ⟨unalignedBurst.dropWhile (fun row => row.pc != pc), 0xcab8a, 11, firstReg, offset, 32, 4⟩

private noncomputable def residueChecks (shape : BurstSpan) : Bool :=
  checked (fetchG Person.Orig.getL 0x8341c) shape.stop shape.rows &&
  outsidePatches shape.rows &&
  confirms shape.rows 300 (first shape.rows shape.stop) (spanPost shape) &&
  decide (shape.stop ∉ shape.rows.map Row.pc ∧ shape.baseReg ≠ 1 ∧ shape.firstReg ≠ 1 ∧
    shape.finish < 2 ^ 64)

private theorem residuesChecked : (alignedResidues ++ unalignedResidues).all residueChecks = true := by
  decide +kernel

/-- Each entry point selected by the residue dispatch executes the
corresponding suffix of the same burst, with its exact smaller frame. -/
theorem residue_frame {shape : BurstSpan} {img : RV64Mixed.Image} {P : Perm} {s t : RV64Mixed.State}
    (site : shape ∈ alignedResidues ++ unalignedResidues)
    (image : img = Person.Orig.imgL ∨ img = Person.ConvHot.imgR)
    (pc : s.integer.pc = first shape.rows shape.stop) (live : s.integer.exit = none)
    (cursor : s.integer.reg shape.firstReg = s.integer.reg shape.baseReg + BitVec.ofNat 64 shape.start)
    (run : RegionRun img P shape.rows s t) :
    t.integer.reg 10 = s.integer.reg shape.baseReg + BitVec.ofNat 64 shape.finish ∧
    t.integer.reg shape.baseReg = t.integer.reg 10 ∧
    t.integer.reg 12 = s.integer.reg 12 - shape.decrement ∧ t.integer.exit = none ∧
    ∀ x, shape.finish - shape.start ≤ (x - s.integer.reg shape.firstReg).toNat →
      t.integer.mem x = s.integer.mem x := by
  have h := List.all_eq_true.mp residuesChecked shape site
  simp only [residueChecks, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨bound, unchanged⟩, plan⟩, ⟨separate, baseOther, firstOther, finite⟩⟩ := h
  exact residue_span (checks_both image bound unchanged) plan separate baseOther firstOther finite
    pc live cursor run

def alignedLast : List Row :=
  [⟨0xcaa64, (.compressed, 0x0000e118)⟩]

def unalignedLast : List Row :=
  [⟨0xcab8c, (.ordinary, 0x00675733)⟩,
   ⟨0xcab90, (.ordinary, 0x00f696b3)⟩,
   ⟨0xcab94, (.compressed, 0x00008f55)⟩,
   ⟨0xcab96, (.compressed, 0x0000e118)⟩]

def unalignedSingle : List Row :=
  [⟨0xcab06, (.ordinary, 0x00675733)⟩,
   ⟨0xcab0a, (.ordinary, 0x00f696b3)⟩,
   ⟨0xcab0e, (.compressed, 0x00008f55)⟩,
   ⟨0xcab10, (.compressed, 0x0000e118)⟩]

private def lastWordPost (σ : Side) : Bool :=
  Gen.get σ 10 == .var 10 && Gen.get σ 1 == .var 63 &&
    base σ.mem == .mvar 0 && stores σ.mem == [(.var 10, 8)]

private def lastWordSites : List (List Row × Word) :=
  [(alignedLast, 0xcaa66), (unalignedLast, 0xcab98), (unalignedSingle, 0xcab12)]

private theorem lastWordSitesChecked : lastWordSites.all (fun (rows, stop) =>
    checked (fetchG Person.Orig.getL 0x8341c) stop rows && outsidePatches rows &&
      confirms rows 300 (first rows stop) lastWordPost && decide (stop ∉ rows.map Row.pc)) = true := by
  decide +kernel

/-- All three paths that discharge the pending last word write exactly a
single destination slot and preserve the real (possibly compressed) link. -/
theorem last_word_frame {rows : List Row} {stop : Word} {img : RV64Mixed.Image} {P : Perm}
    {s t : RV64Mixed.State}
    (site : (rows, stop) ∈ lastWordSites)
    (image : img = Person.Orig.imgL ∨ img = Person.ConvHot.imgR)
    (pc : s.integer.pc = first rows stop) (live : s.integer.exit = none)
    (run : RegionRun img P rows s t) :
    t.integer.reg 10 = s.integer.reg 10 ∧ t.integer.reg 1 = s.integer.reg 1 ∧
    t.integer.exit = none ∧ ∀ x, 8 ≤ (x - s.integer.reg 10).toNat →
      t.integer.mem x = s.integer.mem x := by
  have h := List.all_eq_true.mp lastWordSitesChecked (rows, stop) site
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨bound, untouched⟩, plan⟩, stopOutside⟩ := h
  obtain ⟨σ, post, rep⟩ := observe (checks_both image bound untouched) pc live stopOutside plan run
  simp only [lastWordPost, Bool.and_eq_true, beq_iff_eq] at post
  obtain ⟨⟨⟨a0, link⟩, root⟩, footprint⟩ := post
  refine ⟨regOut rep 10 a0, regOut rep 1 link, rep.2.1, ?_⟩
  intro x outside
  refine memOut rep root (fun p hp => ?_)
  rw [footprint] at hp
  have eq := List.mem_singleton.mp hp
  subst p
  exact outside

open ConvEvalFrame (isMemcpyPC isMemcpyPC_sound MemcpyPC memcpy_process_run)

private theorem alignedSupported (s : RV64Mixed.State) (inside : AlignedBody s) : MemcpyPC s.integer.pc := by
  have a : (alignedBurst.map Row.pc).all isMemcpyPC = true := by decide +kernel
  have b : (alignedCarry.map Row.pc).all isMemcpyPC = true := by decide +kernel
  rcases inside with burst | branch | carry | jump
  · exact isMemcpyPC_sound (List.all_eq_true.mp a _ burst)
  · rw [branch]
    exact isMemcpyPC_sound (by decide +kernel)
  · exact isMemcpyPC_sound (List.all_eq_true.mp b _ carry)
  · rw [jump]
    exact isMemcpyPC_sound (by decide +kernel)

private theorem unalignedSupported (s : RV64Mixed.State) (inside : UnalignedBody s) :
    MemcpyPC s.integer.pc := by
  have a : (unalignedBurst.map Row.pc).all isMemcpyPC = true := by decide +kernel
  rcases inside with body | finish
  · exact isMemcpyPC_sound (List.all_eq_true.mp a _ body)
  · rw [finish]
    exact isMemcpyPC_sound (by decide +kernel)

theorem aligned_process_body_frame {OS : Type} {img : RV64Mixed.Image}
    {perm : OS → Perm} {exec : OS → Word → RV64Mixed.Width → Prop}
    {syscall : OS → State → LinuxProcess.Outcome OS → Prop}
    {s t : LinuxProcess.Config OS} {n : Nat}
    (image : img = Person.Orig.imgL ∨ img = Person.ConvHot.imgR)
    (entry : s.cpu.integer.pc = 0xcaa08) (live : s.cpu.integer.exit = none)
    (cursor : s.cpu.integer.reg 10 = s.cpu.integer.reg 15 + 16)
    (remaining : s.cpu.integer.reg 12 = BitVec.ofNat 64 n)
    (positive : 0 < n) (multiple : 8 ∣ n) (within : 8 * n < 2 ^ 64)
    (run : Core.Run (LinuxProcess.Next (LinuxProcess.Step img perm exec syscall))
      (fun c => AlignedBody c.cpu) s t) :
    t.cpu.integer.pc = 0xcaa64 ∧
    t.cpu.integer.reg 10 = s.cpu.integer.reg 10 + BitVec.ofNat 64 (8*n - 16) ∧
    t.cpu.integer.reg 12 = 0 ∧
    ∀ x, 8*n - 16 ≤ (x - s.cpu.integer.reg 10).toNat → t.cpu.integer.mem x = s.cpu.integer.mem x :=
  aligned_body_frame image entry live cursor remaining positive multiple within
    (memcpy_process_run image alignedSupported run)

theorem unaligned_process_body_frame {OS : Type} {img : RV64Mixed.Image}
    {perm : OS → Perm} {exec : OS → Word → RV64Mixed.Width → Prop}
    {syscall : OS → State → LinuxProcess.Outcome OS → Prop}
    {s t : LinuxProcess.Config OS} {n : Nat}
    (image : img = Person.Orig.imgL ∨ img = Person.ConvHot.imgR)
    (entry : s.cpu.integer.pc = 0xcab26) (live : s.cpu.integer.exit = none)
    (cursor : s.cpu.integer.reg 10 = s.cpu.integer.reg 11)
    (remaining : s.cpu.integer.reg 12 = BitVec.ofNat 64 n)
    (positive : 0 < n) (multiple : 4 ∣ n) (within : 8 * n < 2 ^ 64)
    (run : Core.Run (LinuxProcess.Next (LinuxProcess.Step img perm exec syscall))
      (fun c => UnalignedBody c.cpu) s t) :
    t.cpu.integer.pc = 0xcab8c ∧
    t.cpu.integer.reg 10 = s.cpu.integer.reg 10 + BitVec.ofNat 64 (8*n) ∧
    t.cpu.integer.reg 12 = 0 ∧
    ∀ x, 8*n ≤ (x - s.cpu.integer.reg 10).toNat → t.cpu.integer.mem x = s.cpu.integer.mem x :=
  unaligned_body_frame image entry live cursor remaining positive multiple within
    (memcpy_process_run image unalignedSupported run)

#print axioms last_word_frame
#print axioms aligned_process_body_frame
#print axioms unaligned_process_body_frame
#print axioms residue_frame

#print axioms aligned_body_frame

#print axioms unaligned_body_frame

#print axioms aligned_burst
#print axioms unaligned_burst
end PersonScan.MemcpyWordcopy
