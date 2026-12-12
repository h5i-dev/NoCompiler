import Person.Program.Tensor.EvalFrame
import NoCompiler.ISA.RV64.Rel.MixedBlock

/-! Frame contracts for the forward word-copy helpers in the linked libc.
The mixed block adapter uses the existing RV64 symbolic semantics to
recover all register and write effects from the bound instructions. -/
namespace Person.Program.Runtime.MemcpyWordcopy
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
  deriving DecidableEq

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

open Person.Program.Tensor.EvalFrame (isMemcpyPC isMemcpyPC_sound MemcpyPC memcpy_process_run)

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

private theorem ended_run {σ : Type} {step : σ → σ → Prop} {D : σ → Prop} {s t : σ}
    (run : Core.Run step D s t) (outside : ¬ D s) : t = s :=
  (Core.Run.toN run).choose_spec.final outside

/-- Resume the aligned loop after the residue burst or the last full burst.
With no full words left, control goes immediately to the pending store. -/
theorem aligned_after_branch {img : RV64Mixed.Image} {P : Perm} {s t : RV64Mixed.State}
    {n : Nat} (image : img = Person.Orig.imgL ∨ img = Person.ConvHot.imgR)
    (entry : s.integer.pc = 0xcaa4c) (live : s.integer.exit = none)
    (cursor : s.integer.reg 10 = s.integer.reg 15)
    (remaining : s.integer.reg 12 = BitVec.ofNat 64 n)
    (multiple : 8 ∣ n) (within : 8*n < 2 ^ 64)
    (run : Core.Run (RV64Mixed.Step img P) AlignedBody s t) :
    t.integer.pc = 0xcaa64 ∧ t.integer.reg 10 = s.integer.reg 10 + BitVec.ofNat 64 (8*n) ∧
    t.integer.reg 12 = 0 ∧
    ∀ x, 8*n ≤ (x - s.integer.reg 10).toNat → t.integer.mem x = s.integer.mem x := by
  obtain ⟨v, step, tail⟩ := take_region_step run (Or.inr (Or.inl entry))
  have branch := branch_step (raw := (.compressed, 0x0000ce01)) (op := .beq) (r := 12)
    (q := 0) (off := 24) image entry (by decide +kernel) (by decide) (by decide) step
  by_cases empty : n = 0
  · have vPc : v.integer.pc = 0xcaa64 := by rw [branch, remaining, empty]; rfl
    have atEnd := ended_run tail (show ¬ AlignedBody v by unfold AlignedBody; rw [vPc]; decide +kernel)
    subst t
    rw [empty] at remaining ⊢
    constructor
    · exact vPc
    · rw [branch]
      exact ⟨by change s.integer.reg 10 = s.integer.reg 10 + 0; bv_omega,
        by rw [State.setPc_reg]; exact remaining, fun _ _ => rfl⟩
  · have positive : 0 < n := by omega
    have wn : (BitVec.ofNat 64 n).toNat = n := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have nz : s.integer.reg 12 ≠ 0 := by
      rw [remaining]
      intro e
      rw [e] at wn
      change 0 = n at wn
      omega
    have vPc : v.integer.pc = 0xcaa4e := by
      rw [branch]
      simp only [State.setPc, evalBr, State.reg_zero, beq_eq_false_iff_ne.mpr nz,
        Bool.false_eq_true, ite_false]
      rfl
    have check : checked img.fetch 0xcaa62 alignedCarry = true :=
      checks_both image (by decide +kernel) (by decide +kernel)
    obtain ⟨w, wPc, block, carried⟩ := replay_region check vPc (by decide +kernel)
      (fun _ h => .inr (.inr (.inl h))) tail
    have v10 : v.integer.reg 10 = s.integer.reg 10 := by rw [branch, State.setPc_reg]
    obtain ⟨w10, w15, w12, wLive, frame⟩ := aligned_carry image vPc
      (by rw [branch, State.setPc_exit]; exact live)
      (by simp only [branch, State.setPc_reg, cursor]) block
    obtain ⟨y, backedge, loop⟩ := take_region_step carried (Or.inr (Or.inr (Or.inr wPc)))
    have jump := aligned_backedge image wPc backedge
    have yCursor : y.integer.reg 10 = y.integer.reg 15 + 16 := by
      simp only [jump, State.setPc_reg, w10, w15]
    have yCount : y.integer.reg 12 = BitVec.ofNat 64 n := by
      rw [jump, State.setPc_reg, w12, branch, State.setPc_reg, remaining]
    have y10 : y.integer.reg 10 = s.integer.reg 10 + 16 := by rw [jump, State.setPc_reg, w10, v10]
    obtain ⟨atFinal, next, count, frameLoop⟩ := aligned_body_frame image
      (by rw [jump]; rfl) (by rw [jump, State.setPc_exit]; exact wLive)
      yCursor yCount positive multiple within loop
    have lower : 8 ≤ n := Nat.le_of_dvd positive multiple
    refine ⟨atFinal, ?_, count, ?_⟩
    · have split : 8*n = 16 + (8*n - 16) := by omega
      rw [next, y10, split, BitVec.ofNat_add]
      bv_omega
    · intro x untouched
      have outside : 8*n - 16 ≤ (x - y.integer.reg 10).toNat := by
        rw [y10]
        exact limitWord (index := 16) (by omega) (by omega) untouched
      have firstOutside : 16 ≤ (x - v.integer.reg 10).toNat := by rw [v10]; omega
      rw [frameLoop x outside, jump, State.setPc_mem, frame x firstOutside, branch, State.setPc_mem]

theorem unaligned_after_branch {img : RV64Mixed.Image} {P : Perm} {s t : RV64Mixed.State}
    {n : Nat} (image : img = Person.Orig.imgL ∨ img = Person.ConvHot.imgR)
    (entry : s.integer.pc = 0xcab8a) (live : s.integer.exit = none)
    (cursor : s.integer.reg 10 = s.integer.reg 11)
    (remaining : s.integer.reg 12 = BitVec.ofNat 64 n)
    (multiple : 4 ∣ n) (within : 8*n < 2 ^ 64)
    (run : Core.Run (RV64Mixed.Step img P) UnalignedBody s t) :
    t.integer.pc = 0xcab8c ∧ t.integer.reg 10 = s.integer.reg 10 + BitVec.ofNat 64 (8*n) ∧
    t.integer.reg 12 = 0 ∧
    ∀ x, 8*n ≤ (x - s.integer.reg 10).toNat → t.integer.mem x = s.integer.mem x := by
  obtain ⟨v, step, tail⟩ := take_region_step run (Or.inr entry)
  have branch := branch_step (raw := (.compressed, 0x0000fe51)) (op := .bne) (r := 12)
    (q := 0) (off := -100) image entry (by decide +kernel) (by decide) (by decide) step
  by_cases empty : n = 0
  · have vPc : v.integer.pc = 0xcab8c := by rw [branch, remaining, empty]; rfl
    have atEnd := ended_run tail (show ¬ UnalignedBody v by unfold UnalignedBody; rw [vPc]; decide +kernel)
    subst t
    rw [empty] at remaining ⊢
    constructor
    · exact vPc
    · rw [branch]
      exact ⟨by change s.integer.reg 10 = s.integer.reg 10 + 0; bv_omega,
        by rw [State.setPc_reg]; exact remaining, fun _ _ => rfl⟩
  · have wn : (BitVec.ofNat 64 n).toNat = n := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have nz : s.integer.reg 12 ≠ 0 := by
      rw [remaining]
      intro e
      rw [e] at wn
      change 0 = n at wn
      omega
    have vPc : v.integer.pc = 0xcab26 := by
      rw [branch]
      simp only [State.setPc, evalBr, State.reg_zero, bne_iff_ne.mpr nz, ite_true]
      rfl
    have output := unaligned_body_frame image vPc
      (by rw [branch, State.setPc_exit]; exact live)
      (by simp only [branch, State.setPc_reg, cursor])
      (by rw [branch, State.setPc_reg, remaining]) (by omega) multiple within tail
    simpa only [branch, State.setPc_mem, State.setPc_reg] using output

private theorem split_run {σ : Type} {step : σ → σ → Prop} {D E : σ → Prop}
    {s t : σ} (subset : ∀ u, D u → E u) (run : Core.Run step E s t) :
    ∃ u, Core.Run step D s u ∧ Core.Run step E u t := by
  induction run with
  | @done u notE => exact ⟨u, .done (fun h => notE (subset u h)), .done notE⟩
  | @step u v _ active one rest ih =>
    by_cases localPc : D u
    · obtain ⟨w, segment, later⟩ := ih
      exact ⟨w, .step localPc one segment, later⟩
    · exact ⟨u, .done localPc, .step active one rest⟩

private theorem combineCopy {s u v t : State} {begin : Word} {a b : Nat}
    (uCursor : u.reg 10 = begin + BitVec.ofNat 64 a)
    (vCursor : v.reg 10 = u.reg 10 + BitVec.ofNat 64 b)
    (firstFrame : ∀ x, a ≤ (x - begin).toNat → u.mem x = s.mem x)
    (secondFrame : ∀ x, b ≤ (x - u.reg 10).toNat → v.mem x = u.mem x)
    (lastFrame : ∀ x, 8 ≤ (x - v.reg 10).toNat → t.mem x = v.mem x)
    (finite : a + b + 8 < 2 ^ 64) (x : Word) (away : a + b + 8 ≤ (x - begin).toNat) :
    t.mem x = s.mem x := by
  have cut1 : b ≤ (x - u.reg 10).toNat := by
    rw [uCursor]
    exact limitWord (index := a) (by omega) finite away
  have cut2 : 8 ≤ (x - v.reg 10).toNat := by
    rw [vCursor, uCursor, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact limitWord (index := a + b) (by omega) finite away
  exact (lastFrame x cut2).trans ((secondFrame x cut1).trans (firstFrame x (by omega)))

private theorem alignedShape {shape : BurstSpan} (h : shape ∈ alignedResidues) :
    shape.stop = 0xcaa4c ∧ shape.baseReg = 15 ∧ shape.finish = 64 ∧ shape.decrement = 8 ∧
      shape.start ≤ 56 ∧ shape.rows ⊆ alignedBurst := by
  obtain ⟨⟨pc, reg, offset⟩, listed, rfl⟩ := List.mem_map.mp h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
  refine ⟨rfl, rfl, rfl, rfl, ?_, List.dropWhile_subset _⟩
  rcases listed with h | h | h | h | h | h <;> cases h <;> decide

private theorem unalignedShape {shape : BurstSpan} (h : shape ∈ unalignedResidues) :
    shape.stop = 0xcab8a ∧ shape.baseReg = 11 ∧ shape.finish = 32 ∧ shape.decrement = 4 ∧
      shape.start ≤ 24 ∧ shape.rows ⊆ unalignedBurst := by
  obtain ⟨⟨pc, reg, offset⟩, listed, rfl⟩ := List.mem_map.mp h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
  refine ⟨rfl, rfl, rfl, rfl, ?_, List.dropWhile_subset _⟩
  rcases listed with h | h | h | h <;> cases h <;> decide

private theorem residueBind {shape : BurstSpan} {img : RV64Mixed.Image}
    (site : shape ∈ alignedResidues ++ unalignedResidues)
    (image : img = Person.Orig.imgL ∨ img = Person.ConvHot.imgR) :
    checked img.fetch shape.stop shape.rows = true ∧ shape.stop ∉ shape.rows.map Row.pc := by
  have h := List.all_eq_true.mp residuesChecked shape site
  simp only [residueChecks, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨checks_both image h.1.1.1 h.1.1.2, h.2.1⟩

private abbrev WithLast (body : RV64Mixed.State → Prop) (rows : List Row) (s : RV64Mixed.State) :=
  body s ∨ s.integer.pc ∈ rows.map Row.pc

private theorem live_at_start {img : RV64Mixed.Image} {P : Perm} {D : RV64Mixed.State → Prop}
    {s t : RV64Mixed.State} (run : Core.Run (RV64Mixed.Step img P) D s t) (inside : D s) :
    s.integer.exit = none := by
  obtain ⟨_, step, _⟩ := take_region_step run inside
  cases step with
  | exec _ _ live _ _ => exact live

/-- Any aligned residue burst, subsequent full bursts, and the pending
last store. The remaining count measures full words after the residual
burst, which is a multiple of eight. -/
theorem aligned_residue_complete {shape : BurstSpan} {img : RV64Mixed.Image} {P : Perm}
    {s t : RV64Mixed.State} {remaining : Nat}
    (image : img = Person.Orig.imgL ∨ img = Person.ConvHot.imgR)
    (site : shape ∈ alignedResidues) (pc : s.integer.pc = first shape.rows shape.stop)
    (live : s.integer.exit = none)
    (cursor : s.integer.reg shape.firstReg =
      s.integer.reg shape.baseReg + BitVec.ofNat 64 shape.start)
    (count : s.integer.reg 12 = BitVec.ofNat 64 (remaining + 8))
    (groups : 8 ∣ remaining) (finite : shape.finish - shape.start + 8*remaining + 8 < 2 ^ 64)
    (run : Core.Run (RV64Mixed.Step img P) (WithLast AlignedBody alignedLast) s t) :
    t.integer.pc = 0xcaa66 ∧ ∀ x,
      shape.finish - shape.start + 8*remaining + 8 ≤ (x - s.integer.reg shape.firstReg).toNat →
      t.integer.mem x = s.integer.mem x := by
  obtain ⟨hstop, baseReg, finish, decrement, start, subset⟩ := alignedShape site
  have member := List.mem_append_left unalignedResidues site
  obtain ⟨boundCheck, exit⟩ := residueBind member image
  have covers (u : RV64Mixed.State) (h : u.integer.pc ∈ shape.rows.map Row.pc) :
      WithLast AlignedBody alignedLast u := by
    obtain ⟨row, rowIn, eq⟩ := List.mem_map.mp h
    exact .inl (.inl (List.mem_map.mpr ⟨row, subset rowIn, eq⟩))
  obtain ⟨u, uPc, residueRun, next⟩ := replay_region boundCheck pc exit covers run
  obtain ⟨u10, uBase, uCount, uLive, firstFrame⟩ := residue_frame member image pc live cursor residueRun
  have u15 : u.integer.reg 10 = u.integer.reg 15 := by rw [← baseReg]; exact uBase.symm
  have remaining' : u.integer.reg 12 = BitVec.ofNat 64 remaining := by
    rw [uCount, count, decrement, BitVec.ofNat_add]
    bv_omega
  obtain ⟨v, burstRun, pending⟩ := split_run (D := AlignedBody) (fun _ => Or.inl) next
  obtain ⟨vPc, v0, _, loopFrame⟩ := aligned_after_branch image (uPc.trans hstop) uLive u15
    remaining' groups (by omega) burstRun
  have checkedLast : checked img.fetch 0xcaa66 alignedLast = true :=
    checks_both image (by decide +kernel) (by decide +kernel)
  obtain ⟨w, wPc, finalRun, endRun⟩ := replay_region checkedLast vPc (by decide +kernel)
    (fun _ => Or.inr) pending
  have last := ended_run endRun (show ¬ WithLast AlignedBody alignedLast w by
    unfold WithLast AlignedBody
    rw [wPc]
    decide +kernel)
  have liveV : v.integer.exit = none := live_at_start finalRun (by rw [vPc]; decide +kernel)
  obtain ⟨_, _, _, lastFrame⟩ := last_word_frame (rows := alignedLast) (stop := 0xcaa66)
    (by unfold lastWordSites; simp) image vPc liveV finalRun
  rw [last]
  refine ⟨wPc, ?_⟩
  intro x outside
  have nextDst : u.integer.reg 10 = s.integer.reg shape.firstReg +
      BitVec.ofNat 64 (shape.finish - shape.start) := by
    have full : shape.finish = shape.start + (shape.finish - shape.start) := by omega
    rw [u10, cursor, BitVec.add_assoc, ← BitVec.ofNat_add, ← full]
  exact combineCopy nextDst v0 firstFrame loopFrame lastFrame finite x outside

/-- The corresponding residue-through-last-store boundary for the
unaligned-source helper. Its full bursts contain four words. -/
theorem unaligned_residue_complete {shape : BurstSpan} {img : RV64Mixed.Image} {P : Perm}
    {s t : RV64Mixed.State} {remaining : Nat}
    (image : img = Person.Orig.imgL ∨ img = Person.ConvHot.imgR)
    (site : shape ∈ unalignedResidues) (pc : s.integer.pc = first shape.rows shape.stop)
    (live : s.integer.exit = none)
    (cursor : s.integer.reg shape.firstReg =
      s.integer.reg shape.baseReg + BitVec.ofNat 64 shape.start)
    (count : s.integer.reg 12 = BitVec.ofNat 64 (remaining + 4))
    (groups : 4 ∣ remaining) (finite : shape.finish - shape.start + 8*remaining + 8 < 2 ^ 64)
    (run : Core.Run (RV64Mixed.Step img P) (WithLast UnalignedBody unalignedLast) s t) :
    t.integer.pc = 0xcab98 ∧ ∀ x,
      shape.finish - shape.start + 8*remaining + 8 ≤ (x - s.integer.reg shape.firstReg).toNat →
      t.integer.mem x = s.integer.mem x := by
  obtain ⟨hstop, baseReg, finish, decrement, start, subset⟩ := unalignedShape site
  have member := List.mem_append_right alignedResidues site
  obtain ⟨boundCheck, exit⟩ := residueBind member image
  have covers (u : RV64Mixed.State) (h : u.integer.pc ∈ shape.rows.map Row.pc) :
      WithLast UnalignedBody unalignedLast u := by
    obtain ⟨row, rowIn, eq⟩ := List.mem_map.mp h
    exact .inl (.inl (List.mem_map.mpr ⟨row, subset rowIn, eq⟩))
  obtain ⟨u, uPc, residueRun, next⟩ := replay_region boundCheck pc exit covers run
  obtain ⟨u10, uBase, uCount, uLive, firstFrame⟩ := residue_frame member image pc live cursor residueRun
  have u11 : u.integer.reg 10 = u.integer.reg 11 := by rw [← baseReg]; exact uBase.symm
  have remaining' : u.integer.reg 12 = BitVec.ofNat 64 remaining := by
    rw [uCount, count, decrement, BitVec.ofNat_add]
    bv_omega
  obtain ⟨v, burstRun, pending⟩ := split_run (D := UnalignedBody) (fun _ => Or.inl) next
  obtain ⟨vPc, v0, _, loopFrame⟩ := unaligned_after_branch image (uPc.trans hstop) uLive u11
    remaining' groups (by omega) burstRun
  have checkedLast : checked img.fetch 0xcab98 unalignedLast = true :=
    checks_both image (by decide +kernel) (by decide +kernel)
  obtain ⟨w, wPc, finalRun, endRun⟩ := replay_region checkedLast vPc (by decide +kernel)
    (fun _ => Or.inr) pending
  have last := ended_run endRun (show ¬ WithLast UnalignedBody unalignedLast w by
    unfold WithLast UnalignedBody
    rw [wPc]
    decide +kernel)
  have liveV : v.integer.exit = none := live_at_start finalRun (by rw [vPc]; decide +kernel)
  obtain ⟨_, _, _, lastFrame⟩ := last_word_frame (rows := unalignedLast) (stop := 0xcab98)
    (by unfold lastWordSites; simp) image vPc liveV finalRun
  rw [last]
  refine ⟨wPc, ?_⟩
  intro x outside
  have nextDst : u.integer.reg 10 = s.integer.reg shape.firstReg +
      BitVec.ofNat 64 (shape.finish - shape.start) := by
    have full : shape.finish = shape.start + (shape.finish - shape.start) := by omega
    rw [u10, cursor, BitVec.add_assoc, ← BitVec.ofNat_add, ← full]
  exact combineCopy nextDst v0 firstFrame loopFrame lastFrame finite x outside

structure AlignedEntry where
  residue : Nat
  rows : List Row
  stop : Word
  target : Word
  jumpWord : Option (BitVec 32)
  burst : BurstSpan

instance : Inhabited BurstSpan :=
  ⟨⟨[], 0, 0, 0, 0, 0, 0⟩⟩

def alignedEntries : List AlignedEntry :=
  [
   ⟨2, [⟨0xcaa74, (.ordinary, 0x0005b803)⟩, ⟨0xcaa78, (.compressed, 0x000086aa)⟩, ⟨0xcaa7a, (.ordinary, 0xfd058593)⟩, ⟨0xcaa7e, (.ordinary, 0xfc850793)⟩, ⟨0xcaa82, (.compressed, 0x00000619)⟩], 0xcaa84, 0xcaa3a, some 0xbf5d, (alignedResidues[5]!)⟩,
   ⟨3, [⟨0xcaa86, (.compressed, 0x00006198)⟩, ⟨0xcaa88, (.ordinary, 0xfd050793)⟩, ⟨0xcaa8c, (.ordinary, 0xfd858593)⟩, ⟨0xcaa90, (.compressed, 0x00000615)⟩], 0xcaa92, 0xcaa30, some 0xbf79, (alignedResidues[4]!)⟩,
   ⟨4, [⟨0xcaa94, (.ordinary, 0x0005b803)⟩, ⟨0xcaa98, (.compressed, 0x000086aa)⟩, ⟨0xcaa9a, (.compressed, 0x00001581)⟩, ⟨0xcaa9c, (.ordinary, 0xfd850793)⟩, ⟨0xcaaa0, (.compressed, 0x00000611)⟩], 0xcaaa2, 0xcaa26, some 0xb751, (alignedResidues[3]!)⟩,
   ⟨5, [⟨0xcaaa4, (.compressed, 0x00006198)⟩, ⟨0xcaaa6, (.ordinary, 0xfe050793)⟩, ⟨0xcaaaa, (.compressed, 0x000015a1)⟩, ⟨0xcaaac, (.compressed, 0x0000060d)⟩], 0xcaaae, 0xcaa1c, some 0xb7bd, (alignedResidues[2]!)⟩,
   ⟨6, [⟨0xcaab0, (.ordinary, 0x0005b803)⟩, ⟨0xcaab4, (.compressed, 0x000086aa)⟩, ⟨0xcaab6, (.compressed, 0x000015c1)⟩, ⟨0xcaab8, (.ordinary, 0xfe850793)⟩, ⟨0xcaabc, (.compressed, 0x00000609)⟩], 0xcaabe, 0xcaa12, some 0xbf91, (alignedResidues[1]!)⟩,
   ⟨7, [⟨0xca9fe, (.compressed, 0x00006198)⟩, ⟨0xcaa00, (.ordinary, 0xff050793)⟩, ⟨0xcaa04, (.compressed, 0x000015e1)⟩, ⟨0xcaa06, (.compressed, 0x00000605)⟩], 0xcaa08, 0xcaa08, none, (alignedResidues[0]!)⟩
  ]

private def entryPost (route : AlignedEntry) (σ : Side) : Bool :=
  Gen.get σ route.burst.firstReg.val == .var 10 &&
    Gen.get σ 15 == plus 10 (-BitVec.ofNat 64 route.burst.start) &&
    Gen.get σ 12 == plus 12 (BitVec.ofNat 64 (8 - route.residue)) &&
    σ.mem == .mvar 0

private noncomputable def entryJumpCheck (route : AlignedEntry) : Bool :=
  match route.jumpWord with
  | none => route.stop == route.target
  | some word =>
    let displacement := (route.target - route.stop).setWidth 21
    (fetchG Person.Orig.getL 0x8341c route.stop == some (.compressed, word)) &&
    decide (¬ Person.ConvHot.Dc.mem route.stop ∧ ¬ Person.ConvHot.Dq.mem route.stop) &&
    RV64Mixed.decodeFetched (.compressed, word) == some (.integer (.jal 0 displacement)) &&
    (route.stop + displacement.signExtend 64 == route.target) &&
    decide (aligned route.target 2)

private def entryFacts (route : AlignedEntry) : Prop :=
  route.burst ∈ alignedResidues ∧
  route.target = first route.burst.rows route.burst.stop ∧
  route.burst.baseReg = 15 ∧
  route.burst.finish - route.burst.start = 8 * route.residue - 8 ∧
  2 ≤ route.residue ∧ route.residue ≤ 7 ∧
  0xcaa66 ∉ route.rows.map Row.pc ∧ route.stop ≠ 0xcaa66

private noncomputable def entryCheck (route : AlignedEntry) : Bool :=
  checked (fetchG Person.Orig.getL 0x8341c) route.stop route.rows &&
  outsidePatches route.rows && confirms route.rows 300 (first route.rows route.stop) (entryPost route) &&
  decide (route.stop ∉ route.rows.map Row.pc) && entryJumpCheck route &&
  @decide (entryFacts route) (by unfold entryFacts; infer_instance)

private theorem alignedEntriesChecked : alignedEntries.all entryCheck = true := by decide +kernel

private theorem aligned_entry_checked {route : AlignedEntry}
    (site : route ∈ alignedEntries) :
    checked (fetchG Person.Orig.getL 0x8341c) route.stop route.rows = true ∧
    outsidePatches route.rows = true ∧
    confirms route.rows 300 (first route.rows route.stop) (entryPost route) = true ∧
    route.stop ∉ route.rows.map Row.pc ∧ entryJumpCheck route = true ∧ entryFacts route := by
  have h := List.all_eq_true.mp alignedEntriesChecked route site
  simp only [entryCheck, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1.1.1.1, h.1.1.1.1.2, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

/-- The six nontrivial residue-entry fragments install their first write
cursor and convert the count to the normalized burst count. -/
theorem aligned_entry_prep {route : AlignedEntry} {img : RV64Mixed.Image} {P : Perm}
    {s t : RV64Mixed.State}
    (image : img = Person.Orig.imgL ∨ img = Person.ConvHot.imgR)
    (site : route ∈ alignedEntries)
    (pc : s.integer.pc = first route.rows route.stop) (live : s.integer.exit = none)
    (run : RegionRun img P route.rows s t) :
    t.integer.reg route.burst.firstReg = s.integer.reg 10 ∧
    t.integer.reg 15 = s.integer.reg 10 - BitVec.ofNat 64 route.burst.start ∧
    t.integer.reg 12 = s.integer.reg 12 + BitVec.ofNat 64 (8 - route.residue) ∧
    t.integer.exit = none ∧ t.integer.mem = s.integer.mem := by
  obtain ⟨bound, unmodified, plan, separate, _, _⟩ := aligned_entry_checked site
  obtain ⟨σ, post, rep⟩ := observe (checks_both image bound unmodified) pc live separate plan run
  simp only [entryPost, Bool.and_eq_true, beq_iff_eq] at post
  obtain ⟨⟨⟨first, baseReg⟩, count⟩, memory⟩ := post
  have baseValue := regOut rep 15 baseReg
  change t.integer.reg 15 = s.integer.reg 10 + (-BitVec.ofNat 64 route.burst.start) at baseValue
  have saved := rep.2.2.2.2.1
  rw [memory] at saved
  exact ⟨regOut rep _ first, by bv_omega, regOut rep 12 count, rep.2.1, saved⟩

private theorem aligned_entry_jump {route : AlignedEntry} {img : RV64Mixed.Image} {P : Perm}
    {s t : RV64Mixed.State} {word : BitVec 32}
    (image : img = Person.Orig.imgL ∨ img = Person.ConvHot.imgR) (site : route ∈ alignedEntries)
    (jump : route.jumpWord = some word)
    (pc : s.integer.pc = route.stop)
    (run : RV64Mixed.Step img P s t) : t.integer = s.integer.setPc route.target := by
  have h := (aligned_entry_checked site).2.2.2.2.1
  unfold entryJumpCheck at h
  rw [jump] at h
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨original, zones⟩, decoded⟩, target⟩, alignment⟩ := h
  have old : Person.Orig.imgL.fetch route.stop = some (.compressed, word) := by
    rw [Person.Orig.fetchL]
    exact original
  have fetched : img.fetch s.integer.pc = some (.compressed, word) := by
    rw [pc]
    rcases image with rfl | rfl
    · exact old
    · exact (Person.ConvHot.hfetch _ zones.1 zones.2).symm.trans old
  have stepped := execInteger_of_bound fetched decoded run
  simp only [RV64Mixed.execInteger, pc, RV64.Lower.setReg_zero, target, alignment, ite_true] at stepped
  exact (Option.some.inj stepped).symm

def AlignedSelected (route : AlignedEntry) (s : RV64Mixed.State) : Prop :=
  s.integer.pc ∈ route.rows.map Row.pc ∨
  (s.integer.pc = route.stop ∧ route.jumpWord.isSome = true) ∨ WithLast AlignedBody alignedLast s

/-- The actual six nontrivial aligned residue routes, from their dispatch
target through the last write. All complete groups are handled by
induction, regardless of the total copy length. -/
theorem aligned_selected_frame {route : AlignedEntry} {img : RV64Mixed.Image} {P : Perm}
    {s t : RV64Mixed.State} {words : Nat}
    (image : img = Person.Orig.imgL ∨ img = Person.ConvHot.imgR)
    (site : route ∈ alignedEntries)
    (entry : s.integer.pc = first route.rows route.stop) (live : s.integer.exit = none)
    (count : s.integer.reg 12 = BitVec.ofNat 64 words)
    (select : words % 8 = route.residue) (finite : 8*words < 2 ^ 64)
    (run : Core.Run (RV64Mixed.Step img P) (AlignedSelected route) s t) :
    t.integer.pc = 0xcaa66 ∧ ∀ x, 8*words ≤ (x - s.integer.reg 10).toNat →
      t.integer.mem x = s.integer.mem x := by
  obtain ⟨bound, untouched, _, separate, jumpCheck, facts⟩ := aligned_entry_checked site
  obtain ⟨burstSite, burstEntry, baseReg, width, lower, upper, outside, different⟩ := facts
  obtain ⟨u, uPc, block, tail⟩ := replay_region (checks_both image bound untouched) entry separate
    (fun _ h => Or.inl h) run
  obtain ⟨first, baseValue, preparedCount, uLive, mem⟩ := aligned_entry_prep image site entry live block
  obtain ⟨v, atBurst, vFirst, vBase, vCount, vLive, vMem, remainingRun⟩ :
    ∃ v : RV64Mixed.State, v.integer.pc = route.target ∧
      v.integer.reg route.burst.firstReg = u.integer.reg route.burst.firstReg ∧
      v.integer.reg 15 = u.integer.reg 15 ∧ v.integer.reg 12 = u.integer.reg 12 ∧
      v.integer.exit = none ∧ v.integer.mem = u.integer.mem ∧
      Core.Run (RV64Mixed.Step img P) (AlignedSelected route) v t := by
    cases hj : route.jumpWord with
    | none =>
      unfold entryJumpCheck at jumpCheck
      rw [hj] at jumpCheck
      exact ⟨u, uPc.trans (beq_iff_eq.mp jumpCheck), rfl, rfl, rfl, uLive, rfl, tail⟩
    | some word =>
      obtain ⟨v, jump, rest⟩ := take_region_step tail (Or.inr (Or.inl ⟨uPc, by rw [hj]; rfl⟩))
      have jumped := aligned_entry_jump image site hj uPc jump
      refine ⟨v, ?_, ?_, ?_, ?_, ?_, ?_, rest⟩ <;> rw [jumped] <;>
        first | rfl | exact uLive
  obtain ⟨last, copy, final⟩ := split_run (D := WithLast AlignedBody alignedLast)
    (fun _ h => Or.inr (Or.inr h)) remainingRun
  have residueLe : route.residue ≤ words := select ▸ Nat.mod_le words 8
  have groups : 8 ∣ words - route.residue := by
    refine ⟨words / 8, ?_⟩
    have div := Nat.mod_add_div words 8
    omega
  have vCursor : v.integer.reg route.burst.firstReg =
      v.integer.reg route.burst.baseReg + BitVec.ofNat 64 route.burst.start := by
    rw [vFirst, first, baseReg, vBase, baseValue]
    bv_omega
  have remaining : v.integer.reg 12 = BitVec.ofNat 64 (words - route.residue + 8) := by
    rw [vCount, preparedCount, count, ← BitVec.ofNat_add]
    have exactCount : words + (8 - route.residue) = words - route.residue + 8 := by omega
    rw [exactCount]
  have total : route.burst.finish - route.burst.start + 8 * (words - route.residue) + 8 = 8*words := by omega
  obtain ⟨lastPc, frame⟩ := aligned_residue_complete image burstSite (atBurst.trans burstEntry)
    vLive vCursor remaining groups (by rwa [total]) copy
  have stop := ended_run final (show ¬ AlignedSelected route last by
    intro enabled
    unfold AlignedSelected at enabled
    rw [lastPc] at enabled
    rcases enabled with h | h | h
    · exact outside h
    · exact different h.1.symm
    · have finished : ¬ ((0xcaa66 : Word) ∈ alignedBurst.map Row.pc ∨
          (0xcaa66 : Word) = 0xcaa4c ∨ (0xcaa66 : Word) ∈ alignedCarry.map Row.pc ∨
          (0xcaa66 : Word) = 0xcaa62) ∧ (0xcaa66 : Word) ∉ alignedLast.map Row.pc := by decide +kernel
      unfold WithLast AlignedBody at h
      rw [lastPc] at h
      exact h.elim finished.1 finished.2)
  rw [stop]
  refine ⟨lastPc, ?_⟩
  intro x protectedByte
  have boundAtEntry : route.burst.finish - route.burst.start +
      8*(words - route.residue) + 8 ≤ (x - v.integer.reg route.burst.firstReg).toNat := by
    rwa [vFirst, first, total]
  rw [frame x boundAtEntry, vMem, mem]

def alignedDispatch : List Row :=
  [⟨0xca9e8, (.ordinary, 0x00767793)⟩,
   ⟨0xca9ec, (.ordinary, 0xfffb3717)⟩,
   ⟨0xca9f0, (.ordinary, 0xa7470713)⟩,
   ⟨0xca9f4, (.compressed, 0x078a)⟩,
   ⟨0xca9f6, (.compressed, 0x97ba)⟩]

private def alignedDispatchPost (σ : Side) : Bool :=
  Gen.get σ 10 == .var 10 && Gen.get σ 12 == .var 12 &&
    Gen.get σ 14 == .lit 0x7d460 &&
    Gen.get σ 15 == .rop .add (.rop .mul (.lit 4) (.rop .and (.var 12) (.lit 7))) (.lit 0x7d460) &&
    σ.mem == .mvar 0

/-- The real aligned helper computes the jump-table index from the low
three bits of its word count. The actual table load and jump use the
separate immutable-table theorem. -/
theorem aligned_dispatch_setup {img : RV64Mixed.Image} {P : Perm} {s t : RV64Mixed.State}
    (image : img = Person.Orig.imgL ∨ img = Person.ConvHot.imgR)
    (pc : s.integer.pc = 0xca9e8) (live : s.integer.exit = none)
    (run : RegionRun img P alignedDispatch s t) :
    t.integer.reg 10 = s.integer.reg 10 ∧ t.integer.reg 12 = s.integer.reg 12 ∧
    t.integer.reg 14 = 0x7d460 ∧
    t.integer.reg 15 = 0x7d460 + BitVec.ofNat 64 (4 * ((s.integer.reg 12).toNat % 8)) ∧
    t.integer.mem = s.integer.mem := by
  have bound : checked img.fetch 0xca9f8 alignedDispatch = true :=
    checks_both image (by decide +kernel) (by decide +kernel)
  obtain ⟨σ, h, rep⟩ := observe (post := alignedDispatchPost) bound pc live
    (by decide +kernel) (by decide +kernel) run
  simp only [alignedDispatchPost, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨dst, count⟩, table⟩, row⟩, memory⟩ := h
  have actual := regOut rep 15 row
  change t.integer.reg 15 = 4 * (s.integer.reg 12 &&& 7) + 0x7d460 at actual
  have mask : (s.integer.reg 12 &&& (7 : Word)) =
      BitVec.ofNat 64 ((s.integer.reg 12).toNat % 8) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and]
    change (s.integer.reg 12).toNat &&& 7 =
      (BitVec.ofNat 64 ((s.integer.reg 12).toNat % 8)).toNat
    rw [show (7 : Nat) = 2 ^ 3 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega : (s.integer.reg 12).toNat % 8 < 2 ^ 64)]
  have saved := rep.2.2.2.2.1
  rw [memory] at saved
  refine ⟨regOut rep 10 dst, regOut rep 12 count, regOut rep 14 table, ?_, saved⟩
  rw [actual, mask, BitVec.ofNat_mul]
  bv_omega

private theorem alignedWithLastSupported (s : RV64Mixed.State)
    (inside : WithLast AlignedBody alignedLast s) : MemcpyPC s.integer.pc := by
  rcases inside with body | ending
  · exact alignedSupported s body
  · have h : (alignedLast.map Row.pc).all isMemcpyPC = true := by decide +kernel
    exact isMemcpyPC_sound (List.all_eq_true.mp h _ ending)

private theorem alignedSelectedSupported {route : AlignedEntry} (site : route ∈ alignedEntries)
    (s : RV64Mixed.State) (inside : AlignedSelected route s) : MemcpyPC s.integer.pc := by
  have table : alignedEntries.all (fun r =>
      (r.rows.map Row.pc).all isMemcpyPC && isMemcpyPC r.stop) = true := by decide +kernel
  have h := List.all_eq_true.mp table route site
  simp only [Bool.and_eq_true] at h
  rcases inside with prep | jump | body
  · exact isMemcpyPC_sound (List.all_eq_true.mp h.1 _ prep)
  · rw [jump.1]
    exact isMemcpyPC_sound h.2
  · exact alignedWithLastSupported s body

/-- The six aligned residue routes as permission-checked Linux runs,
including all full bursts and the actual final write. -/
theorem aligned_selected_process_frame {OS : Type} {img : RV64Mixed.Image}
    {perm : OS → Perm} {exec : OS → Word → RV64Mixed.Width → Prop}
    {syscall : OS → State → LinuxProcess.Outcome OS → Prop}
    {route : AlignedEntry} {s t : LinuxProcess.Config OS} {words : Nat}
    (image : img = Person.Orig.imgL ∨ img = Person.ConvHot.imgR)
    (site : route ∈ alignedEntries)
    (entry : s.cpu.integer.pc = first route.rows route.stop) (live : s.cpu.integer.exit = none)
    (count : s.cpu.integer.reg 12 = BitVec.ofNat 64 words)
    (select : words % 8 = route.residue) (finite : 8*words < 2 ^ 64)
    (run : Core.Run (LinuxProcess.Next (LinuxProcess.Step img perm exec syscall))
      (fun c => AlignedSelected route c.cpu) s t) :
    t.cpu.integer.pc = 0xcaa66 ∧ ∀ x, 8*words ≤ (x - s.cpu.integer.reg 10).toNat →
      t.cpu.integer.mem x = s.cpu.integer.mem x :=
  aligned_selected_frame image site entry live count select finite
    (memcpy_process_run image (alignedSelectedSupported site) run)

private theorem finish_aligned {img : RV64Mixed.Image} {P : Perm} {s t : RV64Mixed.State}
    (image : img = Person.Orig.imgL ∨ img = Person.ConvHot.imgR) (entry : s.integer.pc = 0xcaa64)
    (run : Core.Run (RV64Mixed.Step img P) (WithLast AlignedBody alignedLast) s t) :
    t.integer.pc = 0xcaa66 ∧ ∀ x, 8 ≤ (x - s.integer.reg 10).toNat → t.integer.mem x = s.integer.mem x := by
  have checkedLast : checked img.fetch 0xcaa66 alignedLast = true :=
    checks_both image (by decide +kernel) (by decide +kernel)
  obtain ⟨w, atPc, lastRun, endRun⟩ := replay_region checkedLast entry (by decide +kernel)
    (fun _ => Or.inr) run
  have last := ended_run endRun (show ¬ WithLast AlignedBody alignedLast w by
    unfold WithLast AlignedBody
    rw [atPc]
    decide +kernel)
  have live := live_at_start lastRun (by rw [entry]; decide +kernel)
  have frame := last_word_frame (rows := alignedLast) (stop := 0xcaa66)
    (by unfold lastWordSites; simp) image entry live lastRun
  rw [last]
  exact ⟨atPc, frame.2.2.2⟩

private theorem after_aligned_backedge {img : RV64Mixed.Image} {P : Perm}
    {s t : RV64Mixed.State} {n : Nat}
    (image : img = Person.Orig.imgL ∨ img = Person.ConvHot.imgR) (entry : s.integer.pc = 0xcaa62)
    (live : s.integer.exit = none) (cursor : s.integer.reg 10 = s.integer.reg 15 + 16)
    (count : s.integer.reg 12 = BitVec.ofNat 64 n)
    (positive : 0 < n) (multiple : 8 ∣ n) (finite : 8*n < 2 ^ 64)
    (run : Core.Run (RV64Mixed.Step img P) (WithLast AlignedBody alignedLast) s t) :
    t.integer.pc = 0xcaa66 ∧ ∀ x, 8*n - 8 ≤ (x - s.integer.reg 10).toNat →
      t.integer.mem x = s.integer.mem x := by
  obtain ⟨u, jump, tail⟩ := take_region_step run (.inl (.inr (.inr (.inr entry))))
  have jumped := aligned_backedge image entry jump
  obtain ⟨v, body, pending⟩ := split_run (D := AlignedBody) (fun _ => Or.inl) tail
  obtain ⟨endPc, next, _, bodyFrame⟩ := aligned_body_frame image
    (by rw [jumped]; rfl) (by rw [jumped, State.setPc_exit]; exact live)
    (by simp only [jumped, State.setPc_reg, cursor])
    (by rw [jumped, State.setPc_reg, count]) positive multiple finite body
  obtain ⟨atReturn, lastFrame⟩ := finish_aligned image endPc pending
  have minCount : 8 ≤ n := Nat.le_of_dvd positive multiple
  have atStart : u.integer.reg 10 = s.integer.reg 10 := by rw [jumped, State.setPc_reg]
  refine ⟨atReturn, ?_⟩
  intro x outside
  have lastOutside : 8 ≤ (x - v.integer.reg 10).toNat := by
    rw [next, atStart]
    exact limitWord (index := 8*n - 16) (bound := 8*n - 8) (by omega) (by omega) outside
  have bodyOutside : 8*n - 16 ≤ (x - u.integer.reg 10).toNat := by rw [atStart]; omega
  rw [lastFrame x lastOutside, bodyFrame x bodyOutside, jumped, State.setPc_mem]

private def alignedCarryOne : List Row := alignedCarry.drop 3

private theorem aligned_carry_one {img : RV64Mixed.Image} {P : Perm} {s t : RV64Mixed.State}
    (image : img = Person.Orig.imgL ∨ img = Person.ConvHot.imgR)
    (entry : s.integer.pc = 0xcaa58) (live : s.integer.exit = none)
    (run : RegionRun img P alignedCarryOne s t) :
    t.integer.reg 10 = s.integer.reg 15 + 16 ∧ t.integer.reg 15 = s.integer.reg 15 ∧
    t.integer.reg 12 = s.integer.reg 12 ∧ t.integer.exit = none ∧
    ∀ x, 8 ≤ (x - s.integer.reg 13).toNat → t.integer.mem x = s.integer.mem x := by
  have check : checked img.fetch 0xcaa62 alignedCarryOne = true :=
    checks_both image (by decide +kernel) (by decide +kernel)
  let post (σ : Side) :=
    Gen.get σ 10 == plus 15 16 && Gen.get σ 15 == .var 15 && Gen.get σ 12 == .var 12 &&
    base σ.mem == .mvar 0 && stores σ.mem == [(.var 13, 8)]
  obtain ⟨σ, h, rep⟩ := observe (post := post) check entry live
    (by decide +kernel) (by decide +kernel) run
  simp only [post, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨a0, a5⟩, count⟩, root⟩, footprint⟩ := h
  refine ⟨regOut rep 10 a0, regOut rep 15 a5, regOut rep 12 count, rep.2.1, ?_⟩
  intro x outside
  refine memOut rep root (fun p hp => ?_)
  rw [footprint] at hp
  have eq := List.mem_singleton.mp hp
  subst p
  exact outside

private theorem carry_subset (s : RV64Mixed.State) (h : s.integer.pc ∈ alignedCarryOne.map Row.pc) :
    WithLast AlignedBody alignedLast s := by
  obtain ⟨row, member, eq⟩ := List.mem_map.mp h
  exact .inl (.inr (.inr (.inl (List.mem_map.mpr ⟨row, List.mem_of_mem_drop member, eq⟩))))

theorem aligned_carry_route {img : RV64Mixed.Image} {P : Perm} {s t : RV64Mixed.State}
    {n : Nat} (image : img = Person.Orig.imgL ∨ img = Person.ConvHot.imgR)
    (entry : s.integer.pc = 0xcaa4e) (live : s.integer.exit = none)
    (cursor : s.integer.reg 10 = s.integer.reg 15)
    (count : s.integer.reg 12 = BitVec.ofNat 64 n)
    (positive : 0 < n) (groups : 8 ∣ n) (finite : 8*(n+1) < 2 ^ 64)
    (run : Core.Run (RV64Mixed.Step img P) (WithLast AlignedBody alignedLast) s t) :
    t.integer.pc = 0xcaa66 ∧ ∀ x, 8*(n+1) ≤ (x - s.integer.reg 10).toNat →
      t.integer.mem x = s.integer.mem x := by
  have check : checked img.fetch 0xcaa62 alignedCarry = true :=
    checks_both image (by decide +kernel) (by decide +kernel)
  obtain ⟨u, cut, block, rest⟩ := replay_region check entry (by decide +kernel)
    (fun _ h => .inl (.inr (.inr (.inl h)))) run
  obtain ⟨a0, a5, a2, uLive, firstFrame⟩ := aligned_carry image entry live cursor block
  have inv : u.integer.reg 10 = u.integer.reg 15 + 16 := by rw [a0, a5]
  obtain ⟨finish, frame⟩ := after_aligned_backedge image cut uLive inv (a2.trans count)
    positive groups (by omega) rest
  have minCount := Nat.le_of_dvd positive groups
  refine ⟨finish, ?_⟩
  intro x outside
  have restOutside : 8*n - 8 ≤ (x - u.integer.reg 10).toNat := by
    rw [a0]
    exact limitWord (index := 16) (by omega) finite outside
  rw [frame x restOutside, firstFrame x (by omega)]

theorem aligned_carry_one_route {img : RV64Mixed.Image} {P : Perm} {s t : RV64Mixed.State}
    {n : Nat} (image : img = Person.Orig.imgL ∨ img = Person.ConvHot.imgR)
    (entry : s.integer.pc = 0xcaa58) (live : s.integer.exit = none)
    (cursor : s.integer.reg 13 = s.integer.reg 15 + 8)
    (count : s.integer.reg 12 = BitVec.ofNat 64 n)
    (positive : 0 < n) (groups : 8 ∣ n) (finite : 8*n < 2 ^ 64)
    (run : Core.Run (RV64Mixed.Step img P) (WithLast AlignedBody alignedLast) s t) :
    t.integer.pc = 0xcaa66 ∧ ∀ x, 8*n ≤ (x - s.integer.reg 13).toNat →
      t.integer.mem x = s.integer.mem x := by
  have check : checked img.fetch 0xcaa62 alignedCarryOne = true :=
    checks_both image (by decide +kernel) (by decide +kernel)
  obtain ⟨u, cut, block, rest⟩ := replay_region check entry (by decide +kernel) carry_subset run
  obtain ⟨a0, a5, a2, uLive, firstFrame⟩ := aligned_carry_one image entry live block
  have inv : u.integer.reg 10 = u.integer.reg 15 + 16 := by rw [a0, a5]
  obtain ⟨finish, frame⟩ := after_aligned_backedge image cut uLive inv (a2.trans count)
    positive groups finite rest
  have minCount := Nat.le_of_dvd positive groups
  refine ⟨finish, ?_⟩
  intro x outside
  have start : u.integer.reg 10 = s.integer.reg 13 + 8 := by rw [a0, cursor]; bv_omega
  have restOutside : 8*n - 8 ≤ (x - u.integer.reg 10).toNat := by
    rw [start]
    exact limitWord (index := 8) (by omega) finite outside
  rw [frame x restOutside, firstFrame x (by omega)]

private def alignedZeroPrep : List Row :=
  [⟨0xcaac2, (.ordinary, 0x0005b803)⟩,
   ⟨0xcaac6, (.compressed, 0x86aa)⟩,
   ⟨0xcaac8, (.ordinary, 0xff850793)⟩]

private def alignedOneCount : List Row :=
  [⟨0xcaa68, (.compressed, 0x167d)⟩, ⟨0xcaa6a, (.compressed, 0x6198)⟩]

private def alignedOnePrep : List Row :=
  [⟨0xcaa6e, (.compressed, 0x05a1)⟩, ⟨0xcaa70, (.compressed, 0x87aa)⟩]

private def preservedRegs (values : List (Reg × Tm)) (σ : Side) : Bool :=
  (values.all fun (r, e) => Gen.get σ r.val == e) && σ.mem == .mvar 0

private theorem observe_reg_only {img : RV64Mixed.Image} {P : Perm} {s t : RV64Mixed.State}
    {rows : List Row} {stop : Word} {values : List (Reg × Tm)}
    (bound : checked img.fetch stop rows = true)
    (entry : s.integer.pc = first rows stop) (live : s.integer.exit = none)
    (separate : stop ∉ rows.map Row.pc)
    (plan : confirms rows 300 (first rows stop) (preservedRegs values) = true)
    (run : RegionRun img P rows s t) :
    (∀ r term, (r, term) ∈ values → t.integer.reg r = term.W (blockEnv s.integer)) ∧
    t.integer.exit = none ∧ t.integer.mem = s.integer.mem := by
  obtain ⟨σ, post, rep⟩ := observe bound entry live separate plan run
  simp only [preservedRegs, Bool.and_eq_true, beq_iff_eq] at post
  have mem := rep.2.2.2.2.1
  rw [post.2] at mem
  exact ⟨fun r tm inList => regOut rep r (beq_iff_eq.mp (List.all_eq_true.mp post.1 _ inList)), rep.2.1, mem⟩

private theorem direct_jump {img : RV64Mixed.Image} {P : Perm} {s t : RV64Mixed.State}
    {pc to : Word} {word : BitVec 32} {off : BitVec 21}
    (image : img = Person.Orig.imgL ∨ img = Person.ConvHot.imgR)
    (entry : s.integer.pc = pc)
    (fetch : fetchG Person.Orig.getL 0x8341c pc = some (.compressed, word))
    (zones : ¬ Person.ConvHot.Dc.mem pc ∧ ¬ Person.ConvHot.Dq.mem pc)
    (decode : RV64Mixed.decodeFetched (.compressed, word) = some (.integer (.jal 0 off)))
    (target : pc + off.signExtend 64 = to) (alignedPc : aligned to 2)
    (step : RV64Mixed.Step img P s t) : t.integer = s.integer.setPc to := by
  have left : Person.Orig.imgL.fetch pc = some (.compressed, word) := by rwa [Person.Orig.fetchL]
  have fetched : img.fetch s.integer.pc = some (.compressed, word) := by
    rw [entry]
    rcases image with rfl | rfl
    · exact left
    · exact (Person.ConvHot.hfetch _ zones.1 zones.2).symm.trans left
  have h := execInteger_of_bound fetched decode step
  simp only [RV64Mixed.execInteger, entry, RV64.Lower.setReg_zero, target, alignedPc, ite_true] at h
  exact (Option.some.inj h).symm

private def alignedSmallPCs : List Word :=
  [0xcaac0, 0xcaacc, 0xcaa6c, 0xcaa72] ++
    alignedZeroPrep.map Row.pc ++ alignedOneCount.map Row.pc ++ alignedOnePrep.map Row.pc

def AlignedSmall (s : RV64Mixed.State) : Prop :=
  s.integer.pc ∈ alignedSmallPCs ∨ WithLast AlignedBody alignedLast s

private theorem closeSmall {img : RV64Mixed.Image} {P : Perm} {s t : RV64Mixed.State}
    {dst : Word} {n : Nat}
    (continuation : ∀ u, Core.Run (RV64Mixed.Step img P) (WithLast AlignedBody alignedLast) s u →
      u.integer.pc = 0xcaa66 ∧ ∀ x, n ≤ (x - dst).toNat → u.integer.mem x = s.integer.mem x)
    (run : Core.Run (RV64Mixed.Step img P) AlignedSmall s t) :
    t.integer.pc = 0xcaa66 ∧ ∀ x, n ≤ (x - dst).toNat → t.integer.mem x = s.integer.mem x := by
  obtain ⟨u, first, rest⟩ := split_run (D := WithLast AlignedBody alignedLast) (fun _ => Or.inr) run
  have checked := continuation u first
  have final := ended_run rest (show ¬ AlignedSmall u by
    unfold AlignedSmall WithLast AlignedBody
    rw [checked.1]
    decide +kernel)
  rwa [final]

/-- The aligned residue-zero entry. A libc memcpy calls the helper with
positive count, so this case peels one word before the full-burst loop. -/
theorem aligned_zero_frame {img : RV64Mixed.Image} {P : Perm} {s t : RV64Mixed.State} {words : Nat}
    (image : img = Person.Orig.imgL ∨ img = Person.ConvHot.imgR)
    (entry : s.integer.pc = 0xcaac0) (count : s.integer.reg 12 = BitVec.ofNat 64 words)
    (positive : 0 < words) (groups : 8 ∣ words) (finite : 8*words < 2 ^ 64)
    (run : Core.Run (RV64Mixed.Step img P) AlignedSmall s t) :
    t.integer.pc = 0xcaa66 ∧ ∀ x, 8*words ≤ (x - s.integer.reg 10).toNat →
      t.integer.mem x = s.integer.mem x := by
  have enabled : AlignedSmall s := .inl (by rw [entry]; decide +kernel)
  obtain ⟨u, firstStep, tail⟩ := take_region_step run enabled
  have branch := branch_step (raw := (.compressed, 0x0000d25d)) (op := .beq) (r := 12) (q := 0)
    (off := -90) image entry (by decide +kernel) (by decide) (by decide) firstStep
  have w := BitVec.toNat_ofNat (w := 64) words
  rw [Nat.mod_eq_of_lt (by omega)] at w
  have nz : s.integer.reg 12 ≠ 0 := by
    rw [count]
    intro eq
    rw [eq] at w
    change 0 = words at w
    omega
  have prepPc : u.integer.pc = 0xcaac2 := by
    rw [branch]
    simp only [State.setPc, evalBr, State.reg_zero, beq_eq_false_iff_ne.mpr nz,
      Bool.false_eq_true, ite_false]
    rfl
  have bound : checked img.fetch 0xcaacc alignedZeroPrep = true :=
    checks_both image (by decide +kernel) (by decide +kernel)
  have cover (z : RV64Mixed.State) (h : z.integer.pc ∈ alignedZeroPrep.map Row.pc) : AlignedSmall z :=
    .inl (by
      simp only [alignedSmallPCs, List.mem_append]
      exact .inl (.inl (.inr h)))
  obtain ⟨v, vPc, block, rest⟩ := replay_region bound prepPc (by decide +kernel) cover tail
  have uLive := live_at_start block (by rw [prepPc]; decide +kernel)
  obtain ⟨regs, vLive, memory⟩ := observe_reg_only (values :=
      [(13, .var 10), (15, plus 10 (-8)), (12, .var 12)]) bound prepPc uLive
      (by decide +kernel) (by decide +kernel) block
  have dst := regs 13 (.var 10) (by simp)
  have a5 := regs 15 (plus 10 (-8)) (by simp)
  have remain := regs 12 (.var 12) (by simp)
  change v.integer.reg 13 = u.integer.reg 10 at dst
  change v.integer.reg 15 = u.integer.reg 10 + (-8#64) at a5
  change v.integer.reg 12 = u.integer.reg 12 at remain
  obtain ⟨q, jump, rest⟩ := take_region_step rest (.inl (by rw [vPc]; decide +kernel))
  have atLoop := direct_jump (word := 0x0000b771) (off := -116) (to := 0xcaa58)
    image vPc (by decide +kernel) (by decide) (by decide) (by decide) (by decide) jump
  have qCursor : q.integer.reg 13 = q.integer.reg 15 + 8 := by
    rw [atLoop, State.setPc_reg, State.setPc_reg, dst, a5]
    bv_omega
  have qCount : q.integer.reg 12 = BitVec.ofNat 64 words := by
    rw [atLoop, State.setPc_reg, remain, branch, State.setPc_reg, count]
  obtain ⟨ending, frame⟩ := closeSmall (n := 8*words)
    (fun _ path => aligned_carry_one_route image (by rw [atLoop]; rfl)
      (by rw [atLoop, State.setPc_exit]; exact vLive) qCursor qCount positive groups finite path) rest
  refine ⟨ending, ?_⟩
  intro x outside
  have enough : 8*words ≤ (x - q.integer.reg 13).toNat := by
    rwa [atLoop, State.setPc_reg, dst, branch, State.setPc_reg]
  rw [frame x enough, atLoop, State.setPc_mem, memory, branch, State.setPc_mem]

/-- The aligned residue-one entry either writes the single pending word
or enters the carrier followed by the complete eight-word loop. -/
theorem aligned_one_frame {img : RV64Mixed.Image} {P : Perm} {s t : RV64Mixed.State} {words : Nat}
    (image : img = Person.Orig.imgL ∨ img = Person.ConvHot.imgR)
    (entry : s.integer.pc = 0xcaa68) (count : s.integer.reg 12 = BitVec.ofNat 64 words)
    (select : words % 8 = 1) (finite : 8*words < 2 ^ 64)
    (run : Core.Run (RV64Mixed.Step img P) AlignedSmall s t) :
    t.integer.pc = 0xcaa66 ∧ ∀ x, 8*words ≤ (x - s.integer.reg 10).toNat →
      t.integer.mem x = s.integer.mem x := by
  have bound : checked img.fetch 0xcaa6c alignedOneCount = true :=
    checks_both image (by decide +kernel) (by decide +kernel)
  have cover (z : RV64Mixed.State) (h : z.integer.pc ∈ alignedOneCount.map Row.pc) : AlignedSmall z :=
    .inl (by
      simp only [alignedSmallPCs, List.mem_append]
      exact .inl (.inr h))
  obtain ⟨u, uPc, block, tail⟩ := replay_region bound entry (by decide +kernel) cover run
  have live := live_at_start block (by rw [entry]; decide +kernel)
  obtain ⟨regs, _, mem⟩ := observe_reg_only (values := [(10, .var 10), (12, plus 12 (-1))])
    bound entry live (by decide +kernel) (by decide +kernel) block
  have dst := regs 10 (.var 10) (by simp)
  change u.integer.reg 10 = s.integer.reg 10 at dst
  have rem := regs 12 (plus 12 (-1)) (by simp)
  change u.integer.reg 12 = s.integer.reg 12 + (-1#64) at rem
  have oneLe : 1 ≤ words := select ▸ Nat.mod_le words 8
  have remaining : u.integer.reg 12 = BitVec.ofNat 64 (words - 1) := by
    rw [rem, count]
    have sub : BitVec.ofNat 64 words + (-1#64) = BitVec.ofNat 64 words - 1#64 := by bv_omega
    rw [sub]
    exact BitVec.ofNat_sub_ofNat_of_le (w := 64) words 1 (by decide) oneLe
  obtain ⟨v, step, rest⟩ := take_region_step tail (.inl (by rw [uPc]; decide +kernel))
  have branch := branch_step (raw := (.compressed, 0x0000de65)) (op := .beq) (r := 12) (q := 0)
    (off := -8) image uPc (by decide +kernel) (by decide) (by decide) step
  by_cases only : words = 1
  · have ready : v.integer.pc = 0xcaa64 := by rw [branch, remaining, only]; rfl
    obtain ⟨ending, frame⟩ := closeSmall (n := 8) (fun _ path => finish_aligned image ready path) rest
    refine ⟨ending, ?_⟩
    intro x away
    have enough : 8 ≤ (x - v.integer.reg 10).toNat := by
      rw [branch, State.setPc_reg, dst]
      simpa only [only] using away
    rw [frame x enough, branch, State.setPc_mem, mem]
  · have positive : 0 < words - 1 := by omega
    have groups : 8 ∣ words - 1 := by
      refine ⟨words / 8, ?_⟩
      have div := Nat.mod_add_div words 8
      omega
    have i := BitVec.toNat_ofNat (w := 64) (words - 1)
    rw [Nat.mod_eq_of_lt (by omega)] at i
    have nonzero : u.integer.reg 12 ≠ 0 := by
      rw [remaining]
      intro e
      rw [e] at i
      change 0 = words - 1 at i
      omega
    have prepPc : v.integer.pc = 0xcaa6e := by
      rw [branch]
      simp only [State.setPc, evalBr, State.reg_zero, beq_eq_false_iff_ne.mpr nonzero,
        Bool.false_eq_true, ite_false]
      rfl
    have nextBound : checked img.fetch 0xcaa72 alignedOnePrep = true :=
      checks_both image (by decide +kernel) (by decide +kernel)
    have cover (z : RV64Mixed.State) (h : z.integer.pc ∈ alignedOnePrep.map Row.pc) : AlignedSmall z :=
      .inl (by
        simp only [alignedSmallPCs, List.mem_append]
        exact .inr h)
    obtain ⟨w, wPc, prep, after⟩ := replay_region nextBound prepPc (by decide +kernel) cover rest
    have vLive := live_at_start prep (by rw [prepPc]; decide +kernel)
    obtain ⟨out, wLive, wMem⟩ := observe_reg_only (values :=
        [(10, .var 10), (15, .var 10), (12, .var 12)]) nextBound prepPc vLive
        (by decide +kernel) (by decide +kernel) prep
    have w0 : w.integer.reg 10 = v.integer.reg 10 := out 10 (.var 10) (by simp)
    have w5 : w.integer.reg 15 = v.integer.reg 10 := out 15 (.var 10) (by simp)
    have w2 : w.integer.reg 12 = v.integer.reg 12 := out 12 (.var 12) (by simp)
    obtain ⟨q, jump, body⟩ := take_region_step after (.inl (by rw [wPc]; decide +kernel))
    have jumped := direct_jump (word := 0x0000bff1) (off := -36) (to := 0xcaa4e)
      image wPc (by decide +kernel) (by decide) (by decide) (by decide) (by decide) jump
    have q0 : q.integer.reg 10 = s.integer.reg 10 := by rw [jumped, State.setPc_reg, w0, branch, State.setPc_reg, dst]
    have q5 : q.integer.reg 10 = q.integer.reg 15 := by rw [jumped, State.setPc_reg, State.setPc_reg, w0, w5]
    have q2 : q.integer.reg 12 = BitVec.ofNat 64 (words - 1) := by
      rw [jumped, State.setPc_reg, w2, branch, State.setPc_reg, remaining]
    have total : words - 1 + 1 = words := by omega
    obtain ⟨ending, frame⟩ := closeSmall (n := 8*(words - 1 + 1))
      (fun _ path => aligned_carry_route image (by rw [jumped]; rfl)
        (by rw [jumped, State.setPc_exit]; exact wLive) q5 q2 positive groups (by rwa [total]) path) body
    refine ⟨ending, ?_⟩
    intro x away
    have enough : 8*(words - 1 + 1) ≤ (x - q.integer.reg 10).toNat := by rwa [q0, total]
    rw [frame x enough, jumped, State.setPc_mem, wMem, branch, State.setPc_mem, mem]

def AlignedDispatched (s : RV64Mixed.State) : Prop :=
  AlignedSmall s ∨ ∃ route ∈ alignedEntries, AlignedSelected route s

private theorem alignedDispatchedEnd (s : RV64Mixed.State) (pc : s.integer.pc = 0xcaa66) :
    ¬ AlignedDispatched s := by
  have bodyEnd : ¬ WithLast AlignedBody alignedLast s := by
    unfold WithLast AlignedBody
    rw [pc]
    decide +kernel
  intro active
  rcases active with (small | body) | ⟨route, site, selected⟩
  · rw [pc] at small
    exact (by decide +kernel : (0xcaa66 : Word) ∉ alignedSmallPCs) small
  · exact bodyEnd body
  · obtain ⟨_, _, _, _, _, _, outside, different⟩ := (aligned_entry_checked site).2.2.2.2.2
    rcases selected with prep | jump | body
    · rw [pc] at prep
      exact outside prep
    · exact different (jump.1.symm.trans pc)
    · exact bodyEnd body

private theorem aligned_selected_at {r : Nat} (lo : 2 ≤ r) (hi : r < 8) :
    ∃ route ∈ alignedEntries, route.residue = r ∧
      Person.Program.Tensor.EvalFrame.wordcopyTargets[r]? = some (first route.rows route.stop) := by
  have cases : r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 := by omega
  rcases cases with h | h | h | h | h | h <;> subst r
  · exact ⟨alignedEntries[0], List.getElem_mem (by decide), rfl, rfl⟩
  · exact ⟨alignedEntries[1], List.getElem_mem (by decide), rfl, rfl⟩
  · exact ⟨alignedEntries[2], List.getElem_mem (by decide), rfl, rfl⟩
  · exact ⟨alignedEntries[3], List.getElem_mem (by decide), rfl, rfl⟩
  · exact ⟨alignedEntries[4], List.getElem_mem (by decide), rfl, rfl⟩
  · exact ⟨alignedEntries[5], List.getElem_mem (by decide), rfl, rfl⟩

/-- Frame from any actual aligned-helper dispatch target, for all positive
word counts whose byte length fits in a machine word. -/
theorem aligned_dispatched_frame {img : RV64Mixed.Image} {P : Perm}
    {s t : RV64Mixed.State} {words : Nat}
    (image : img = Person.Orig.imgL ∨ img = Person.ConvHot.imgR)
    (selected : Person.Program.Tensor.EvalFrame.wordcopyTargets[words % 8]? = some s.integer.pc)
    (live : s.integer.exit = none) (count : s.integer.reg 12 = BitVec.ofNat 64 words)
    (positive : 0 < words) (finite : 8*words < 2 ^ 64)
    (run : Core.Run (RV64Mixed.Step img P) AlignedDispatched s t) :
    t.integer.pc = 0xcaa66 ∧ ∀ x, 8*words ≤ (x - s.integer.reg 10).toNat →
      t.integer.mem x = s.integer.mem x := by
  by_cases r0 : words % 8 = 0
  · rw [r0] at selected
    have pc : s.integer.pc = 0xcaac0 := (Option.some.inj selected).symm
    obtain ⟨u, body, rest⟩ := split_run (D := AlignedSmall) (fun _ => Or.inl) run
    have result := aligned_zero_frame image pc count positive (Nat.dvd_of_mod_eq_zero r0) finite body
    rwa [ended_run rest (alignedDispatchedEnd u result.1)]
  by_cases r1 : words % 8 = 1
  · rw [r1] at selected
    have pc : s.integer.pc = 0xcaa68 := (Option.some.inj selected).symm
    obtain ⟨u, body, rest⟩ := split_run (D := AlignedSmall) (fun _ => Or.inl) run
    have result := aligned_one_frame image pc count r1 finite body
    rwa [ended_run rest (alignedDispatchedEnd u result.1)]
  obtain ⟨route, site, residue, table⟩ := aligned_selected_at (r := words % 8)
    (by omega) (Nat.mod_lt words (by decide))
  have pc := Option.some.inj (selected.symm.trans table)
  obtain ⟨u, body, rest⟩ := split_run (D := AlignedSelected route)
    (fun _ h => Or.inr ⟨route, site, h⟩) run
  have result := aligned_selected_frame image site pc live count residue.symm finite body
  rwa [ended_run rest (alignedDispatchedEnd u result.1)]

private def alignedLookup : List Row :=
  [⟨0xca9f8, (.compressed, 0x439c)⟩, ⟨0xca9fa, (.compressed, 0x97ba)⟩]

private theorem read_aligned_target {img : RV64Mixed.Image} {P : Perm} {s t : RV64Mixed.State}
    {i : Nat}
    (image : img = Person.Orig.imgL ∨ img = Person.ConvHot.imgR)
    (entry : s.integer.pc = 0xca9f8) (live : s.integer.exit = none)
    (row : s.integer.reg 15 = 0x7d460 + BitVec.ofNat 64 (4*i)) (base : s.integer.reg 14 = 0x7d460)
    (run : RegionRun img P alignedLookup s t) :
    t.integer.reg 15 = Person.Program.Tensor.EvalFrame.wordcopyTarget s.integer.mem i ∧
    t.integer.reg 10 = s.integer.reg 10 ∧ t.integer.reg 12 = s.integer.reg 12 ∧
    t.integer.mem = s.integer.mem := by
  have check : checked img.fetch 0xca9fc alignedLookup = true :=
    checks_both image (by decide +kernel) (by decide +kernel)
  let expr : Tm := .rop .add (.var 14) (.ld .lw (.mvar 0) (.var 15))
  obtain ⟨out, _, saved⟩ := observe_reg_only (values := [(15, expr), (10, .var 10), (12, .var 12)])
    check entry live (by decide +kernel) (by decide +kernel) run
  have target := out 15 expr (by simp)
  change t.integer.reg 15 = s.integer.reg 14 + loadVal .lw s.integer.mem (s.integer.reg 15) at target
  refine ⟨?_, out 10 (.var 10) (by simp), out 12 (.var 12) (by simp), saved⟩
  rw [target, row, base, Person.Program.Tensor.EvalFrame.wordcopyTarget]

private theorem aligned_dispatch_jump {img : RV64Mixed.Image} {P : Perm} {s t : RV64Mixed.State}
    {target : Word} (image : img = Person.Orig.imgL ∨ img = Person.ConvHot.imgR)
    (entry : s.integer.pc = 0xca9fc) (planned : s.integer.reg 15 = target)
    (valid : target ∈ Person.Program.Tensor.EvalFrame.wordcopyTargets)
    (step : RV64Mixed.Step img P s t) :
    t.integer = s.integer.setPc target := by
  have old : Person.Orig.imgL.fetch 0xca9fc = some (.compressed, 0x8782) := by
    rw [Person.Orig.fetchL]
    decide +kernel
  have fetch : img.fetch s.integer.pc = some (.compressed, 0x8782) := by
    rw [entry]
    rcases image with rfl | rfl
    · exact old
    · exact (Person.ConvHot.hfetch _ (by decide) (by decide)).symm.trans old
  have decode : RV64Mixed.decodeFetched (.compressed, 0x8782) = some (.integer (.jalr 0 15 0)) := by decide
  have h := execInteger_of_bound fetch decode step
  have maskOk : Person.Program.Tensor.EvalFrame.wordcopyTargets.all (fun p => ((p + (0 : Word)) &&& ~~~1) == p) = true := by
    decide +kernel
  have mask := beq_iff_eq.mp (List.all_eq_true.mp maskOk _ valid)
  have alignOk : Person.Program.Tensor.EvalFrame.wordcopyTargets.all (fun p => decide (aligned p 2)) = true := by decide +kernel
  have good := of_decide_eq_true (List.all_eq_true.mp alignOk _ valid)
  simp only [RV64Mixed.execInteger, planned, RV64.Lower.setReg_zero] at h
  change (if aligned ((target + (0 : Word)) &&& ~~~1) 2
    then some (s.integer.setPc ((target + (0 : Word)) &&& ~~~1)) else none) =
    some t.integer at h
  rw [mask, ite_eq_left good] at h
  exact (Option.some.inj h).symm

def AlignedWordcopyPC (s : RV64Mixed.State) : Prop :=
  s.integer.pc ∈ (alignedDispatch ++ alignedLookup).map Row.pc ∨
    s.integer.pc = 0xca9fc ∨ AlignedDispatched s

/-- Complete aligned helper from its ELF entry through the last store and
up to the return instruction. The actual jump-table bytes select the
residue route, and every positive word length is covered. -/
theorem aligned_wordcopy_frame {img : RV64Mixed.Image} {P : Perm}
    {s t : RV64Mixed.State} {words : Nat}
    (image : img = Person.Orig.imgL ∨ img = Person.ConvHot.imgR)
    (entry : s.integer.pc = 0xca9e8) (live : s.integer.exit = none)
    (count : s.integer.reg 12 = BitVec.ofNat 64 words)
    (positive : 0 < words) (finite : 8*words < 2 ^ 64)
    (bytes : ∀ j < 32, s.integer.mem (0x7d460 + BitVec.ofNat 64 j) =
      (Person.Orig.elfL.byte (0x7d460 + BitVec.ofNat 64 j)).getD 0)
    (run : Core.Run (RV64Mixed.Step img P) AlignedWordcopyPC s t) :
    t.integer.pc = 0xcaa66 ∧ ∀ x, 8*words ≤ (x - s.integer.reg 10).toNat →
      t.integer.mem x = s.integer.mem x := by
  have pre : checked img.fetch 0xca9f8 alignedDispatch = true :=
    checks_both image (by decide +kernel) (by decide +kernel)
  have coversPre (a : RV64Mixed.State) (h : a.integer.pc ∈ alignedDispatch.map Row.pc) :
      AlignedWordcopyPC a := by
    refine Or.inl ?_
    rw [List.map_append]
    exact List.mem_append_left _ h
  obtain ⟨u, cut, prep, rest⟩ := replay_region pre entry (by decide +kernel) coversPre run
  obtain ⟨u0, u2, uBase, uRow, uMem⟩ := aligned_dispatch_setup image entry live prep
  have look : checked img.fetch 0xca9fc alignedLookup = true :=
    checks_both image (by decide +kernel) (by decide +kernel)
  have coversLookup (a : RV64Mixed.State) (h : a.integer.pc ∈ alignedLookup.map Row.pc) :
      AlignedWordcopyPC a := by
    refine Or.inl ?_
    rw [List.map_append]
    exact List.mem_append_right _ h
  obtain ⟨v, vPc, lookup, after⟩ := replay_region look cut (by decide +kernel) coversLookup rest
  have uLive := live_at_start lookup (by rw [cut]; decide +kernel)
  have uIndex : u.integer.reg 15 = 0x7d460 + BitVec.ofNat 64 (4*(words % 8)) := by
    rw [uRow, count, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : words < 2 ^ 64)]
  obtain ⟨vPtr, v0, v2, vMem⟩ := read_aligned_target image cut uLive uIndex uBase lookup
  obtain ⟨z, jump, copied⟩ := take_region_step after (.inr (.inl vPc))
  have table := Person.Program.Tensor.EvalFrame.wordcopy_target_at (m := u.integer.mem) (i := words % 8) (Nat.mod_lt _ (by decide))
    (by rw [uMem]; exact bytes)
  have targetMem : Person.Program.Tensor.EvalFrame.wordcopyTarget u.integer.mem (words % 8) ∈ Person.Program.Tensor.EvalFrame.wordcopyTargets :=
    List.mem_of_getElem? table
  have jumped := aligned_dispatch_jump image vPc vPtr targetMem jump
  have zLive : z.integer.exit = none := by
    rw [jumped, State.setPc_exit]
    cases jump with
    | exec _ _ yes _ _ => exact yes
  obtain ⟨completed, body, last⟩ := split_run (D := AlignedDispatched) (fun _ => Or.inr ∘ Or.inr) copied
  have z0 : z.integer.reg 10 = s.integer.reg 10 := by rw [jumped, State.setPc_reg, v0, u0]
  have z2 : z.integer.reg 12 = BitVec.ofNat 64 words := by rw [jumped, State.setPc_reg, v2, u2, count]
  obtain ⟨done, frame⟩ := aligned_dispatched_frame image (by rw [jumped]; exact table)
    zLive z2 positive finite body
  have ends := ended_run last (show ¬ AlignedWordcopyPC completed by
    intro inside
    rcases inside with prep | dispatch | bodyAgain
    · rw [done] at prep
      exact (by decide +kernel : (0xcaa66 : Word) ∉ (alignedDispatch ++ alignedLookup).map Row.pc) prep
    · rw [done] at dispatch
      contradiction
    · exact alignedDispatchedEnd completed done bodyAgain)
  rw [ends]
  refine ⟨done, ?_⟩
  intro x away
  have outside : 8*words ≤ (x - z.integer.reg 10).toNat := by rwa [z0]
  rw [frame x outside, jumped, State.setPc_mem, vMem, uMem]

def unalignedSetup : List Row :=
  [⟨0xcaace, (.ordinary, 0x0075f793)⟩,
   ⟨0xcaad2, (.ordinary, 0x0037981b)⟩,
   ⟨0xcaad6, (.ordinary, 0x00379313)⟩,
   ⟨0xcaada, (.ordinary, 0x00367713)⟩,
   ⟨0xcaade, (.ordinary, 0x04000793)⟩,
   ⟨0xcaae2, (.compressed, 0x4689)⟩,
   ⟨0xcaae4, (.ordinary, 0x410787bb)⟩,
   ⟨0xcaae8, (.compressed, 0x99e1)⟩]

def unalignedR3Test : List Row :=
  [⟨0xcaaee, (.compressed, 0x468d)⟩]

def unalignedR1Test : List Row :=
  [⟨0xcaaf4, (.compressed, 0x4685)⟩]

def unalignedR1Load : List Row :=
  [⟨0xcaafe, (.compressed, 0x167d)⟩,
   ⟨0xcab00, (.compressed, 0x6198)⟩,
   ⟨0xcab02, (.compressed, 0x6594)⟩]

def unalignedR3Prep : List Row :=
  [⟨0xcab14, (.ordinary, 0x0005be03)⟩,
   ⟨0xcab18, (.ordinary, 0x0085b803)⟩,
   ⟨0xcab1c, (.compressed, 0x88ae)⟩,
   ⟨0xcab1e, (.compressed, 0x0605)⟩,
   ⟨0xcab20, (.ordinary, 0xff050593)⟩]

def unalignedR2Prep : List Row :=
  [⟨0xcab9a, (.ordinary, 0x0005b803)⟩,
   ⟨0xcab9e, (.compressed, 0x6598)⟩,
   ⟨0xcaba0, (.ordinary, 0xff858893)⟩,
   ⟨0xcaba4, (.compressed, 0x8eaa)⟩,
   ⟨0xcaba6, (.ordinary, 0xfe850593)⟩,
   ⟨0xcabaa, (.compressed, 0x0609)⟩]

def unalignedR1Prep : List Row :=
  [⟨0xcabae, (.ordinary, 0x01058893)⟩,
   ⟨0xcabb2, (.compressed, 0x85aa)⟩]

def unalignedR0Prep : List Row :=
  [⟨0xcabb6, (.compressed, 0x6194)⟩,
   ⟨0xcabb8, (.ordinary, 0x0085be03)⟩,
   ⟨0xcabbc, (.ordinary, 0x00858893)⟩,
   ⟨0xcabc0, (.compressed, 0x8eaa)⟩,
   ⟨0xcabc2, (.ordinary, 0xff850593)⟩]

private def unalignedEntryPCs : List Word :=
  (unalignedSetup ++ unalignedR3Test ++ unalignedR1Test ++ unalignedR1Load ++
    unalignedR3Prep ++ unalignedR2Prep ++ unalignedR1Prep ++ unalignedR0Prep).map Row.pc ++
      [0xcaaea, 0xcaaf0, 0xcaaf6, 0xcaafa, 0xcab04, 0xcab24, 0xcabac, 0xcabb4, 0xcabc6] ++
      unalignedSingle.map Row.pc ++ [0xcab98]

def UnalignedWordcopyPC (s : RV64Mixed.State) : Prop :=
  s.integer.pc ∈ unalignedEntryPCs ∨ WithLast UnalignedBody unalignedLast s

private theorem unalignedSetupCovers (s : RV64Mixed.State)
    (h : s.integer.pc ∈ unalignedSetup.map Row.pc) : UnalignedWordcopyPC s := by
  exact .inl (by unfold unalignedEntryPCs; simp only [List.map_append, List.mem_append, h, true_or, or_true])

private theorem unalignedR3TestCovers (s : RV64Mixed.State)
    (h : s.integer.pc ∈ unalignedR3Test.map Row.pc) : UnalignedWordcopyPC s := by
  exact .inl (by unfold unalignedEntryPCs; simp only [List.map_append, List.mem_append, h, true_or, or_true])

private theorem unalignedR1TestCovers (s : RV64Mixed.State)
    (h : s.integer.pc ∈ unalignedR1Test.map Row.pc) : UnalignedWordcopyPC s := by
  exact .inl (by unfold unalignedEntryPCs; simp only [List.map_append, List.mem_append, h, true_or, or_true])

private theorem unaligned_entry_route {img : RV64Mixed.Image} {P : Perm} {s t : RV64Mixed.State}
    {words : Nat}
    (image : img = Person.Orig.imgL ∨ img = Person.ConvHot.imgR)
    (entry : s.integer.pc = 0xcaace) (live : s.integer.exit = none)
    (count : s.integer.reg 12 = BitVec.ofNat 64 words) (positive : 0 < words) (finite : words < 2^64)
    (run : Core.Run (RV64Mixed.Step img P) UnalignedWordcopyPC s t) :
    ∃ u, u.integer.pc = ([0xcabb6, 0xcaafe, 0xcab9a, 0xcab14] : List Word)[words % 4]! ∧
      u.integer.exit = none ∧ u.integer.reg 10 = s.integer.reg 10 ∧
      u.integer.reg 12 = s.integer.reg 12 ∧ u.integer.mem = s.integer.mem ∧
      Core.Run (RV64Mixed.Step img P) UnalignedWordcopyPC u t := by
  have check : checked img.fetch 0xcaaea unalignedSetup = true :=
    checks_both image (by decide +kernel) (by decide +kernel)
  obtain ⟨a, aPc, prep, tail⟩ := replay_region check entry (by decide +kernel) unalignedSetupCovers run
  let expr : Tm := .rop .and (.var 12) (.lit 3)
  obtain ⟨out, aLive, aMem⟩ := observe_reg_only
    (values := [(10, .var 10), (12, .var 12), (13, .lit 2), (14, expr)])
    check entry live (by decide +kernel) (by decide +kernel) prep
  have a0 := out 10 (.var 10) (by simp)
  have a2 := out 12 (.var 12) (by simp)
  have a3 : a.integer.reg 13 = 2 := out 13 (.lit 2) (by simp)
  have a4 := out 14 expr (by simp)
  change a.integer.reg 14 = s.integer.reg 12 &&& 3 at a4
  have low : s.integer.reg 12 &&& 3 = BitVec.ofNat 64 (words % 4) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, count, BitVec.toNat_ofNat, Nat.mod_eq_of_lt finite]
    change words &&& 3 = (words % 4) % 2^64
    rw [show (3 : Nat) = 2^2 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
    exact (Nat.mod_eq_of_lt (by omega)).symm
  rw [low] at a4
  obtain ⟨b, step, rest⟩ := take_region_step tail (.inl (by rw [aPc]; decide +kernel))
  have bEq := branch_step (raw := (.ordinary, 0x0ad70863)) (op := .beq) (r := 14) (q := 13)
    (off := 176) image aPc (by decide +kernel) (by decide) (by decide) step
  by_cases r2 : words % 4 = 2
  · refine ⟨b, ?_, ?_, ?_, ?_, ?_, rest⟩
    · rw [bEq, State.setPc, a4, a3, r2]
      rfl
    · rw [bEq, State.setPc_exit]; exact aLive
    · rw [bEq, State.setPc_reg]; exact a0
    · rw [bEq, State.setPc_reg]; exact a2
    · rw [bEq, State.setPc_mem]; exact aMem
  have remLt := Nat.mod_lt words (by decide : 0 < 4)
  have bPc : b.integer.pc = 0xcaaee := by
    rw [bEq, State.setPc, a4, a3]
    have ne : BitVec.ofNat 64 (words % 4) ≠ (2 : Word) := by
      intro same
      have e := congrArg BitVec.toNat same
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at e
      exact r2 e
    simp only [evalBr, beq_iff_eq]
    rw [if_neg ne]
    rfl
  have bLive : b.integer.exit = none := by rw [bEq, State.setPc_exit]; exact aLive
  have check3 : checked img.fetch 0xcaaf0 unalignedR3Test = true :=
    checks_both image (by decide +kernel) (by decide +kernel)
  obtain ⟨c, cPc, ready3, rest3⟩ := replay_region check3 bPc (by decide +kernel) unalignedR3TestCovers rest
  obtain ⟨out3, cLive, cMem⟩ := observe_reg_only
    (values := [(10, .var 10), (12, .var 12), (13, .lit 3), (14, .var 14)]) check3 bPc bLive
    (by decide +kernel) (by decide +kernel) ready3
  have c0 : c.integer.reg 10 = s.integer.reg 10 := by
    rw [out3 10 (.var 10) (by simp)]
    change b.integer.reg 10 = _
    rw [bEq, State.setPc_reg]
    exact a0
  have c2 : c.integer.reg 12 = s.integer.reg 12 := by
    rw [out3 12 (.var 12) (by simp)]
    change b.integer.reg 12 = _
    rw [bEq, State.setPc_reg]
    exact a2
  have c3 : c.integer.reg 13 = 3 := out3 13 (.lit 3) (by simp)
  have c4 : c.integer.reg 14 = BitVec.ofNat 64 (words % 4) := by
    rw [out3 14 (.var 14) (by simp)]
    change b.integer.reg 14 = _
    rw [bEq, State.setPc_reg]
    exact a4
  have cM : c.integer.mem = s.integer.mem := by rw [cMem, bEq, State.setPc_mem]; exact aMem
  obtain ⟨d, step3, restD⟩ := take_region_step rest3 (.inl (by rw [cPc]; decide +kernel))
  have dEq := branch_step (raw := (.ordinary, 0x02d70263)) (op := .beq) (r := 14) (q := 13)
    (off := 36) image cPc (by decide +kernel) (by decide) (by decide) step3
  by_cases r3 : words % 4 = 3
  · refine ⟨d, ?_, ?_, ?_, ?_, ?_, restD⟩
    · rw [dEq, State.setPc, c4, c3, r3]
      rfl
    · rw [dEq, State.setPc_exit]; exact cLive
    · rw [dEq, State.setPc_reg]; exact c0
    · rw [dEq, State.setPc_reg]; exact c2
    · rw [dEq, State.setPc_mem]; exact cM
  have dPc : d.integer.pc = 0xcaaf4 := by
    rw [dEq, State.setPc, c4, c3]
    have ne : BitVec.ofNat 64 (words % 4) ≠ (3 : Word) := by
      intro same
      have e := congrArg BitVec.toNat same
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at e
      exact r3 e
    simp only [evalBr, beq_iff_eq]
    rw [if_neg ne]
    rfl
  have dLive : d.integer.exit = none := by rw [dEq, State.setPc_exit]; exact cLive
  have check1 : checked img.fetch 0xcaaf6 unalignedR1Test = true :=
    checks_both image (by decide +kernel) (by decide +kernel)
  obtain ⟨e, ePc, ready1, rest1⟩ := replay_region check1 dPc (by decide +kernel) unalignedR1TestCovers restD
  obtain ⟨out1, eLive, eMem⟩ := observe_reg_only
    (values := [(10, .var 10), (12, .var 12), (13, .lit 1), (14, .var 14)]) check1 dPc dLive
    (by decide +kernel) (by decide +kernel) ready1
  have e0 : e.integer.reg 10 = s.integer.reg 10 := by
    rw [out1 10 (.var 10) (by simp)]
    change d.integer.reg 10 = _
    rw [dEq, State.setPc_reg]
    exact c0
  have e2 : e.integer.reg 12 = s.integer.reg 12 := by
    rw [out1 12 (.var 12) (by simp)]
    change d.integer.reg 12 = _
    rw [dEq, State.setPc_reg]
    exact c2
  have e3 : e.integer.reg 13 = 1 := out1 13 (.lit 1) (by simp)
  have e4 : e.integer.reg 14 = BitVec.ofNat 64 (words % 4) := by
    rw [out1 14 (.var 14) (by simp)]
    change d.integer.reg 14 = _
    rw [dEq, State.setPc_reg]
    exact c4
  have eM : e.integer.mem = s.integer.mem := by rw [eMem, dEq, State.setPc_mem]; exact cM
  obtain ⟨f, step1, restF⟩ := take_region_step rest1 (.inl (by rw [ePc]; decide +kernel))
  have fEq := branch_step (raw := (.ordinary, 0x00d70463)) (op := .beq) (r := 14) (q := 13)
    (off := 8) image ePc (by decide +kernel) (by decide) (by decide) step1
  by_cases r1 : words % 4 = 1
  · refine ⟨f, ?_, ?_, ?_, ?_, ?_, restF⟩
    · rw [fEq, State.setPc, e4, e3, r1]
      rfl
    · rw [fEq, State.setPc_exit]; exact eLive
    · rw [fEq, State.setPc_reg]; exact e0
    · rw [fEq, State.setPc_reg]; exact e2
    · rw [fEq, State.setPc_mem]; exact eM
  have r0 : words % 4 = 0 := by omega
  have fPc : f.integer.pc = 0xcaafa := by
    rw [fEq, State.setPc, e4, e3, r0]
    rfl
  obtain ⟨g, step0, restG⟩ := take_region_step restF (.inl (by rw [fPc]; decide +kernel))
  have gEq := branch_step (raw := (.compressed, 0xee55)) (op := .bne) (r := 12) (q := 0)
    (off := 188) image fPc (by decide +kernel) (by decide) (by decide) step0
  have nonzero : BitVec.ofNat 64 words ≠ (0 : Word) := by
    intro same
    have e := congrArg BitVec.toNat same
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt finite] at e
    change words = 0 at e
    omega
  refine ⟨g, ?_, ?_, ?_, ?_, ?_, restG⟩
  · rw [gEq, State.setPc, fEq, State.setPc_reg, e2, count, r0]
    simp only [evalBr, State.reg_zero, bne_iff_ne.mpr nonzero, ite_true]
    rfl
  · rw [gEq, State.setPc_exit, fEq, State.setPc_exit]; exact eLive
  · rw [gEq, State.setPc_reg, fEq, State.setPc_reg]; exact e0
  · rw [gEq, State.setPc_reg, fEq, State.setPc_reg]; exact e2
  · rw [gEq, State.setPc_mem, fEq, State.setPc_mem]; exact eM

private theorem unaligned_exit {img : RV64Mixed.Image} {P : Perm} {s t : RV64Mixed.State}
    (image : img = Person.Orig.imgL ∨ img = Person.ConvHot.imgR)
    (entry : s.integer.pc = 0xcab98)
    (run : Core.Run (RV64Mixed.Step img P) UnalignedWordcopyPC s t) :
    t.integer.pc = 0xcab12 ∧ t.integer.mem = s.integer.mem := by
  obtain ⟨next, step, rest⟩ := take_region_step run (.inl (by rw [entry]; decide +kernel))
  have taken := direct_jump (word := 0xbfad) (off := -134) (to := 0xcab12)
    image entry (by decide +kernel) (by decide) (by decide) (by decide) (by decide) step
  have pc : next.integer.pc = 0xcab12 := by rw [taken]; rfl
  have done := ended_run rest (show ¬ UnalignedWordcopyPC next by
    unfold UnalignedWordcopyPC WithLast UnalignedBody
    rw [pc]
    decide +kernel)
  rw [done]
  exact ⟨pc, by rw [taken, State.setPc_mem]⟩

private theorem unaligned_prepared {shape : BurstSpan} {img : RV64Mixed.Image} {P : Perm}
    {s t : RV64Mixed.State} {dst : Word} {words block : Nat}
    (image : img = Person.Orig.imgL ∨ img = Person.ConvHot.imgR)
    (site : shape ∈ unalignedResidues) (pc : s.integer.pc = first shape.rows shape.stop)
    (live : s.integer.exit = none)
    (cursor : s.integer.reg shape.firstReg = s.integer.reg shape.baseReg + BitVec.ofNat 64 shape.start)
    (dstPin : s.integer.reg shape.firstReg = dst) (size : shape.finish - shape.start + 8 = 8*block)
    (count : s.integer.reg 12 = BitVec.ofNat 64 (words - block + 4))
    (groups : 4 ∣ words - block) (fits : block ≤ words) (finite : 8*words < 2^64)
    (run : Core.Run (RV64Mixed.Step img P) UnalignedWordcopyPC s t) :
    t.integer.pc = 0xcab12 ∧ ∀ x, 8*words ≤ (x - dst).toNat → t.integer.mem x = s.integer.mem x := by
  obtain ⟨u, body, rest⟩ := split_run (D := WithLast UnalignedBody unalignedLast)
    (fun _ => Or.inr) run
  have total : shape.finish - shape.start + 8*(words-block) + 8 = 8*words := by omega
  obtain ⟨atExit, frame⟩ := unaligned_residue_complete image site pc live cursor count groups
    (by rwa [total]) body
  obtain ⟨atReturn, exitFrame⟩ := unaligned_exit image atExit rest
  refine ⟨atReturn, ?_⟩
  intro x away
  rw [exitFrame]
  apply frame
  rwa [total, dstPin]

private theorem unaligned_one_small {img : RV64Mixed.Image} {P : Perm} {s t : RV64Mixed.State}
    (image : img = Person.Orig.imgL ∨ img = Person.ConvHot.imgR)
    (entry : s.integer.pc = 0xcab06) (live : s.integer.exit = none)
    (run : Core.Run (RV64Mixed.Step img P) UnalignedWordcopyPC s t) :
    t.integer.pc = 0xcab12 ∧ ∀ x, 8 ≤ (x - s.integer.reg 10).toNat → t.integer.mem x = s.integer.mem x := by
  have check : checked img.fetch 0xcab12 unalignedSingle = true :=
    checks_both image (by decide +kernel) (by decide +kernel)
  obtain ⟨u, atExit, copy, rest⟩ := replay_region check entry (by decide +kernel)
    (fun y h => .inl (by unfold unalignedEntryPCs; simp only [List.mem_append, h, true_or, or_true]))
    run
  have done := ended_run rest (show ¬ UnalignedWordcopyPC u by
    unfold UnalignedWordcopyPC WithLast UnalignedBody
    rw [atExit]
    decide +kernel)
  obtain ⟨_, _, _, frame⟩ := last_word_frame (rows := unalignedSingle) (stop := 0xcab12)
    (by unfold lastWordSites; simp) image entry live copy
  rw [done]
  exact ⟨atExit, frame⟩

/-- All four residue branches of the actual unaligned-source word-copy
helper end at its return and write only to the requested destination. -/
theorem unaligned_wordcopy_frame {img : RV64Mixed.Image} {P : Perm}
    {s t : RV64Mixed.State} {words : Nat}
    (image : img = Person.Orig.imgL ∨ img = Person.ConvHot.imgR)
    (entry : s.integer.pc = 0xcaace) (live : s.integer.exit = none)
    (count : s.integer.reg 12 = BitVec.ofNat 64 words)
    (positive : 0 < words) (finite : 8*words < 2 ^ 64)
    (run : Core.Run (RV64Mixed.Step img P) UnalignedWordcopyPC s t) :
    t.integer.pc = 0xcab12 ∧ ∀ x, 8*words ≤ (x - s.integer.reg 10).toNat →
      t.integer.mem x = s.integer.mem x := by
  obtain ⟨u, route, uLive, u0, u2, uMem, rest⟩ :=
    unaligned_entry_route image entry live count positive (by omega) run
  have rem := Nat.mod_lt words (by decide : 0 < 4)
  have cases : words % 4 = 0 ∨ words % 4 = 1 ∨ words % 4 = 2 ∨ words % 4 = 3 := by omega
  rcases cases with r0 | r1 | r2 | r3
  · have uPc : u.integer.pc = 0xcabb6 := by simpa [r0] using route
    have check : checked img.fetch 0xcabc6 unalignedR0Prep = true :=
      checks_both image (by decide +kernel) (by decide +kernel)
    obtain ⟨v, vPc, prep, tail⟩ := replay_region check uPc (by decide +kernel)
      (fun _ h => .inl (by unfold unalignedEntryPCs; simp only [List.map_append, List.mem_append, h, true_or, or_true])) rest
    let base : Tm := .rop .add (.var 10) (.lit (-8))
    let adjusted : Tm := .var 12
    obtain ⟨out, vLive, vMem⟩ := observe_reg_only
      (values := [(10, .var 10), (11, base), (12, adjusted), (29, .var 10)])
      check uPc uLive (by decide +kernel) (by decide +kernel) prep
    have v0 : v.integer.reg 10 = s.integer.reg 10 := (out 10 (.var 10) (by simp)).trans u0
    have v11 := out 11 base (by simp)
    change v.integer.reg 11 = u.integer.reg 10 + (-8 : Word) at v11
    rw [u0] at v11
    have v2 := out 12 adjusted (by simp)
    change v.integer.reg 12 = u.integer.reg 12 at v2
    rw [u2, count] at v2
    have advance : v.integer.reg 12 = BitVec.ofNat 64 (words - 4 + 4) := by
      have n : words - 4 + 4 = words := by omega
      rwa [n]
    have v29 : v.integer.reg 29 = s.integer.reg 10 := (out 29 (.var 10) (by simp)).trans u0
    obtain ⟨y, jump, body⟩ := take_region_step tail (.inl (by rw [vPc]; decide +kernel))
    have jumped := direct_jump (word := 0xbf9d) (off := -138) (to := 0xcab3c)
      image vPc (by decide +kernel) (by decide) (by decide) (by decide) (by decide) jump
    let shape := unalignedResidues[1]
    have shapeIn : shape ∈ unalignedResidues := List.getElem_mem (by decide)
    have cursor : y.integer.reg shape.firstReg = y.integer.reg shape.baseReg + BitVec.ofNat 64 shape.start := by
      change y.integer.reg 29 = y.integer.reg 11 + 8
      rw [jumped, State.setPc_reg, State.setPc_reg, v29, v11]
      bv_omega
    have dstPin : y.integer.reg shape.firstReg = s.integer.reg 10 := by
      change y.integer.reg 29 = s.integer.reg 10
      rw [jumped, State.setPc_reg, v29]
    have groups : 4 ∣ words - 4 := Nat.dvd_of_mod_eq_zero (by omega)
    obtain ⟨endPc, frame⟩ := unaligned_prepared (block := 4) image shapeIn
      (by rw [jumped]; rfl) (by rw [jumped, State.setPc_exit]; exact vLive) cursor dstPin
      (by decide +kernel) (by rw [jumped, State.setPc_reg]; exact advance) groups (by omega) finite body
    refine ⟨endPc, ?_⟩
    intro x outside
    rw [frame x outside, jumped, State.setPc_mem, vMem, uMem]
  · have uPc : u.integer.pc = 0xcaafe := by simpa [r1] using route
    have load : checked img.fetch 0xcab04 unalignedR1Load = true :=
      checks_both image (by decide +kernel) (by decide +kernel)
    obtain ⟨a, aPc, loads, tail⟩ := replay_region load uPc (by decide +kernel)
      (fun _ h => .inl (by unfold unalignedEntryPCs; simp only [List.map_append, List.mem_append, h, true_or, or_true])) rest
    let dec : Tm := .rop .add (.var 12) (.lit (-1))
    obtain ⟨out, aLive, aMem⟩ := observe_reg_only (values := [(10, .var 10), (12, dec)])
      load uPc uLive (by decide +kernel) (by decide +kernel) loads
    have a0 : a.integer.reg 10 = s.integer.reg 10 := (out 10 (.var 10) (by simp)).trans u0
    have a2 := out 12 dec (by simp)
    change a.integer.reg 12 = u.integer.reg 12 + (-1 : Word) at a2
    rw [← BitVec.sub_eq_add_neg] at a2
    rw [u2, count] at a2
    have remCount : a.integer.reg 12 = BitVec.ofNat 64 (words - 1) :=
      a2.trans (BitVec.ofNat_sub_ofNat_of_le (w := 64) words 1 (by decide) (by omega))
    obtain ⟨next, step, path⟩ := take_region_step tail (.inl (by rw [aPc]; decide +kernel))
    have branched := branch_step (raw := (.compressed, 0xe64d)) (op := .bne) (r := 12) (q := 0)
      (off := 170) image aPc (by decide +kernel) (by decide) (by decide) step
    have nextLive : next.integer.exit = none := by rw [branched, State.setPc_exit]; exact aLive
    have nextDst : next.integer.reg 10 = s.integer.reg 10 := by rw [branched, State.setPc_reg]; exact a0
    have nextMem : next.integer.mem = s.integer.mem := by rw [branched, State.setPc_mem, aMem, uMem]
    by_cases small : words = 1
    · have nextPc : next.integer.pc = 0xcab06 := by rw [branched, State.setPc, remCount, small]; rfl
      obtain ⟨endPc, frame⟩ := unaligned_one_small image nextPc nextLive path
      refine ⟨endPc, ?_⟩
      intro x outside
      rw [frame x (by rw [nextDst]; simpa [small] using outside), nextMem]
    have nonzero : BitVec.ofNat 64 (words - 1) ≠ (0 : Word) := by
      intro zero
      have eq := congrArg BitVec.toNat zero
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at eq
      change words - 1 = 0 at eq
      omega
    have nextPc : next.integer.pc = 0xcabae := by
      rw [branched, State.setPc, remCount]
      simp only [evalBr, State.reg_zero, bne_iff_ne.mpr nonzero, ite_true]
      rfl
    have nextCount : next.integer.reg 12 = BitVec.ofNat 64 (words - 1) := by
      rw [branched, State.setPc_reg]; exact remCount

    have check : checked img.fetch 0xcabb4 unalignedR1Prep = true :=
      checks_both image (by decide +kernel) (by decide +kernel)
    obtain ⟨v, vPc, prep, tail⟩ := replay_region check nextPc (by decide +kernel)
      (fun _ h => .inl (by unfold unalignedEntryPCs; simp only [List.map_append, List.mem_append, h, true_or, or_true])) path
    let base : Tm := .var 10
    let adjusted : Tm := .var 12
    obtain ⟨out, vLive, vMem⟩ := observe_reg_only
      (values := [(10, .var 10), (11, base), (12, adjusted)])
      check nextPc nextLive (by decide +kernel) (by decide +kernel) prep
    have v0 : v.integer.reg 10 = s.integer.reg 10 := (out 10 (.var 10) (by simp)).trans nextDst
    have v11 := out 11 base (by simp)
    change v.integer.reg 11 = next.integer.reg 10 at v11
    rw [nextDst] at v11
    have v2 := out 12 adjusted (by simp)
    change v.integer.reg 12 = next.integer.reg 12 at v2
    rw [nextCount] at v2
    have advance : v.integer.reg 12 = BitVec.ofNat 64 (words - 5 + 4) := by
      have n : words - 5 + 4 = words - 1 := by omega
      rwa [n]
    obtain ⟨y, jump, body⟩ := take_region_step tail (.inl (by rw [vPc]; decide +kernel))
    have jumped := direct_jump (word := 0xbf8d) (off := -142) (to := 0xcab26)
      image vPc (by decide +kernel) (by decide) (by decide) (by decide) (by decide) jump
    let shape := unalignedResidues[0]
    have shapeIn : shape ∈ unalignedResidues := List.getElem_mem (by decide)
    have cursor : y.integer.reg shape.firstReg = y.integer.reg shape.baseReg + BitVec.ofNat 64 shape.start := by
      change y.integer.reg 10 = y.integer.reg 11 + 0
      rw [jumped, State.setPc_reg, State.setPc_reg, v0, v11]
      bv_omega
    have dstPin : y.integer.reg shape.firstReg = s.integer.reg 10 := by
      change y.integer.reg 10 = s.integer.reg 10
      rw [jumped, State.setPc_reg, v0]
    have groups : 4 ∣ words - 5 := Nat.dvd_of_mod_eq_zero (by omega)
    obtain ⟨endPc, frame⟩ := unaligned_prepared (block := 5) image shapeIn
      (by rw [jumped]; rfl) (by rw [jumped, State.setPc_exit]; exact vLive) cursor dstPin
      (by decide +kernel) (by rw [jumped, State.setPc_reg]; exact advance) groups (by omega) finite body
    refine ⟨endPc, ?_⟩
    intro x outside
    rw [frame x outside, jumped, State.setPc_mem, vMem, nextMem]
  · have uPc : u.integer.pc = 0xcab9a := by simpa [r2] using route
    have check : checked img.fetch 0xcabac unalignedR2Prep = true :=
      checks_both image (by decide +kernel) (by decide +kernel)
    obtain ⟨v, vPc, prep, tail⟩ := replay_region check uPc (by decide +kernel)
      (fun _ h => .inl (by unfold unalignedEntryPCs; simp only [List.map_append, List.mem_append, h, true_or, or_true])) rest
    let base : Tm := .rop .add (.var 10) (.lit (-24))
    let adjusted : Tm := .rop .add (.var 12) (.lit 2)
    obtain ⟨out, vLive, vMem⟩ := observe_reg_only
      (values := [(10, .var 10), (11, base), (12, adjusted), (29, .var 10)])
      check uPc uLive (by decide +kernel) (by decide +kernel) prep
    have v0 : v.integer.reg 10 = s.integer.reg 10 := (out 10 (.var 10) (by simp)).trans u0
    have v11 := out 11 base (by simp)
    change v.integer.reg 11 = u.integer.reg 10 + (-24 : Word) at v11
    rw [u0] at v11
    have v2 := out 12 adjusted (by simp)
    change v.integer.reg 12 = u.integer.reg 12 + 2 at v2
    rw [u2, count] at v2
    have advance : v.integer.reg 12 = BitVec.ofNat 64 (words - 2 + 4) := by
      have n : words - 2 + 4 = words + 2 := by omega
      rw [n, BitVec.ofNat_add]
      exact v2
    have v29 : v.integer.reg 29 = s.integer.reg 10 := (out 29 (.var 10) (by simp)).trans u0
    obtain ⟨y, jump, body⟩ := take_region_step tail (.inl (by rw [vPc]; decide +kernel))
    have jumped := direct_jump (word := 0xbf7d) (off := -66) (to := 0xcab6a)
      image vPc (by decide +kernel) (by decide) (by decide) (by decide) (by decide) jump
    let shape := unalignedResidues[3]
    have shapeIn : shape ∈ unalignedResidues := List.getElem_mem (by decide)
    have cursor : y.integer.reg shape.firstReg = y.integer.reg shape.baseReg + BitVec.ofNat 64 shape.start := by
      change y.integer.reg 29 = y.integer.reg 11 + 24
      rw [jumped, State.setPc_reg, State.setPc_reg, v29, v11]
      bv_omega
    have dstPin : y.integer.reg shape.firstReg = s.integer.reg 10 := by
      change y.integer.reg 29 = s.integer.reg 10
      rw [jumped, State.setPc_reg, v29]
    have groups : 4 ∣ words - 2 := Nat.dvd_of_mod_eq_zero (by omega)
    obtain ⟨endPc, frame⟩ := unaligned_prepared (block := 2) image shapeIn
      (by rw [jumped]; rfl) (by rw [jumped, State.setPc_exit]; exact vLive) cursor dstPin
      (by decide +kernel) (by rw [jumped, State.setPc_reg]; exact advance) groups (by omega) finite body
    refine ⟨endPc, ?_⟩
    intro x outside
    rw [frame x outside, jumped, State.setPc_mem, vMem, uMem]
  · have uPc : u.integer.pc = 0xcab14 := by simpa [r3] using route
    have check : checked img.fetch 0xcab24 unalignedR3Prep = true :=
      checks_both image (by decide +kernel) (by decide +kernel)
    obtain ⟨v, vPc, prep, tail⟩ := replay_region check uPc (by decide +kernel)
      (fun _ h => .inl (by unfold unalignedEntryPCs; simp only [List.map_append, List.mem_append, h, true_or, or_true])) rest
    let base : Tm := .rop .add (.var 10) (.lit (-16))
    let adjusted : Tm := .rop .add (.var 12) (.lit 1)
    obtain ⟨out, vLive, vMem⟩ := observe_reg_only
      (values := [(10, .var 10), (11, base), (12, adjusted)])
      check uPc uLive (by decide +kernel) (by decide +kernel) prep
    have v0 : v.integer.reg 10 = s.integer.reg 10 := (out 10 (.var 10) (by simp)).trans u0
    have v11 := out 11 base (by simp)
    change v.integer.reg 11 = u.integer.reg 10 + (-16 : Word) at v11
    rw [u0] at v11
    have v2 := out 12 adjusted (by simp)
    change v.integer.reg 12 = u.integer.reg 12 + 1 at v2
    rw [u2, count] at v2
    have advance : v.integer.reg 12 = BitVec.ofNat 64 (words - 3 + 4) := by
      have n : words - 3 + 4 = words + 1 := by omega
      rw [n, BitVec.ofNat_add]
      exact v2
    obtain ⟨y, jump, body⟩ := take_region_step tail (.inl (by rw [vPc]; decide +kernel))
    have jumped := direct_jump (word := 0xa03d) (off := 46) (to := 0xcab52)
      image vPc (by decide +kernel) (by decide) (by decide) (by decide) (by decide) jump
    let shape := unalignedResidues[2]
    have shapeIn : shape ∈ unalignedResidues := List.getElem_mem (by decide)
    have cursor : y.integer.reg shape.firstReg = y.integer.reg shape.baseReg + BitVec.ofNat 64 shape.start := by
      change y.integer.reg 10 = y.integer.reg 11 + 16
      rw [jumped, State.setPc_reg, State.setPc_reg, v0, v11]
      bv_omega
    have dstPin : y.integer.reg shape.firstReg = s.integer.reg 10 := by
      change y.integer.reg 10 = s.integer.reg 10
      rw [jumped, State.setPc_reg, v0]
    have groups : 4 ∣ words - 3 := Nat.dvd_of_mod_eq_zero (by omega)
    obtain ⟨endPc, frame⟩ := unaligned_prepared (block := 3) image shapeIn
      (by rw [jumped]; rfl) (by rw [jumped, State.setPc_exit]; exact vLive) cursor dstPin
      (by decide +kernel) (by rw [jumped, State.setPc_reg]; exact advance) groups (by omega) finite body
    refine ⟨endPc, ?_⟩
    intro x outside
    rw [frame x outside, jumped, State.setPc_mem, vMem, uMem]

private theorem alignedWordcopySupported (s : RV64Mixed.State)
    (inside : AlignedWordcopyPC s) : MemcpyPC s.integer.pc := by
  rcases inside with setup | dispatch | (small | body) | ⟨route, site, selected⟩
  · have h : ((alignedDispatch ++ alignedLookup).map Row.pc).all isMemcpyPC = true := by decide +kernel
    exact isMemcpyPC_sound (List.all_eq_true.mp h _ setup)
  · rw [dispatch]
    exact isMemcpyPC_sound (by decide +kernel)
  · have h : alignedSmallPCs.all isMemcpyPC = true := by decide +kernel
    exact isMemcpyPC_sound (List.all_eq_true.mp h _ small)
  · exact alignedWithLastSupported s body
  · exact alignedSelectedSupported site s selected

private theorem unalignedWordcopySupported (s : RV64Mixed.State)
    (inside : UnalignedWordcopyPC s) : MemcpyPC s.integer.pc := by
  rcases inside with entry | body | final
  · have h : unalignedEntryPCs.all isMemcpyPC = true := by decide +kernel
    exact isMemcpyPC_sound (List.all_eq_true.mp h _ entry)
  · exact unalignedSupported s body
  · have h : (unalignedLast.map Row.pc).all isMemcpyPC = true := by decide +kernel
    exact isMemcpyPC_sound (List.all_eq_true.mp h _ final)

/-- Complete forward word-copy bodies in the Linux semantics. The terminal
PC is the machine's real return instruction for the selected helper. -/
theorem wordcopy_process_frame {OS : Type} {img : RV64Mixed.Image}
    {perm : OS → Perm} {exec : OS → Word → RV64Mixed.Width → Prop}
    {syscall : OS → State → LinuxProcess.Outcome OS → Prop}
    {s t : LinuxProcess.Config OS} {words : Nat}
    (image : img = Person.Orig.imgL ∨ img = Person.ConvHot.imgR)
    (live : s.cpu.integer.exit = none)
    (count : s.cpu.integer.reg 12 = BitVec.ofNat 64 words)
    (positive : 0 < words) (within : 8 * words < 2 ^ 64)
    (run : (s.cpu.integer.pc = 0xca9e8 ∧
      (∀ j < 32, s.cpu.integer.mem (0x7d460 + BitVec.ofNat 64 j) =
        (Person.Orig.elfL.byte (0x7d460 + BitVec.ofNat 64 j)).getD 0) ∧
      Core.Run (LinuxProcess.Next (LinuxProcess.Step img perm exec syscall))
        (fun c => AlignedWordcopyPC c.cpu) s t) ∨
      (s.cpu.integer.pc = 0xcaace ∧
        Core.Run (LinuxProcess.Next (LinuxProcess.Step img perm exec syscall))
          (fun c => UnalignedWordcopyPC c.cpu) s t)) :
    (t.cpu.integer.pc = 0xcaa66 ∨ t.cpu.integer.pc = 0xcab12) ∧
    ∀ x, 8 * words ≤ (x - s.cpu.integer.reg 10).toNat →
      t.cpu.integer.mem x = s.cpu.integer.mem x := by
  rcases run with ⟨entry, table, run⟩ | ⟨entry, run⟩
  · obtain ⟨pc, frame⟩ := aligned_wordcopy_frame image entry live count positive within table
      (memcpy_process_run image alignedWordcopySupported run)
    exact ⟨Or.inl pc, frame⟩
  · obtain ⟨pc, frame⟩ := unaligned_wordcopy_frame image entry live count positive within
      (memcpy_process_run image unalignedWordcopySupported run)
    exact ⟨Or.inr pc, frame⟩

private def helperPCs : List Word :=
  (alignedDispatch ++ alignedLookup ++ alignedBurst ++ alignedCarry ++ alignedLast).map Row.pc ++
  alignedSmallPCs ++ [0xca9fc, 0xcaa4c, 0xcaa62] ++
  alignedEntries.flatMap (fun r => r.stop :: r.rows.map Row.pc) ++
  unalignedEntryPCs ++ (unalignedBurst ++ unalignedLast).map Row.pc ++ [0xcab8a]

private theorem alignedInsideHelper {s : RV64Mixed.State}
    (inside : AlignedWordcopyPC s) : s.integer.pc ∈ helperPCs := by
  have body (h : WithLast AlignedBody alignedLast s) : s.integer.pc ∈ helperPCs := by
    rcases h with (burst | loop | carry | jump) | last
    · simp only [helperPCs, List.map_append, List.mem_append, burst, true_or, or_true]
    · rw [loop]; decide +kernel
    · simp only [helperPCs, List.map_append, List.mem_append, carry, true_or, or_true]
    · rw [jump]; decide +kernel
    · simp only [helperPCs, List.map_append, List.mem_append, last, true_or, or_true]
  rcases inside with starts | dispatch | (small | inBody) | ⟨route, site, prep | jump | inBody⟩
  · simp only [List.map_append, List.mem_append] at starts
    rcases starts with a | b
    · simp only [helperPCs, List.map_append, List.mem_append, a, true_or, or_true]
    · simp only [helperPCs, List.map_append, List.mem_append, b, true_or, or_true]
  · rw [dispatch]; decide +kernel
  · simp only [helperPCs, List.mem_append, small, or_true, true_or]
  · exact body inBody
  · have h := List.mem_flatMap.mpr (show ∃ r ∈ alignedEntries,
        s.integer.pc ∈ r.stop :: r.rows.map Row.pc from ⟨route, site, .tail _ prep⟩)
    simp only [helperPCs, List.mem_append, h, or_true, true_or]
  · have h := List.mem_flatMap.mpr (show ∃ r ∈ alignedEntries,
        s.integer.pc ∈ r.stop :: r.rows.map Row.pc from ⟨route, site, jump.1 ▸ List.mem_cons_self⟩)
    simp only [helperPCs, List.mem_append, h, or_true, true_or]
  · exact body inBody

private theorem unalignedInsideHelper {s : RV64Mixed.State}
    (inside : UnalignedWordcopyPC s) : s.integer.pc ∈ helperPCs := by
  rcases inside with entry | (burst | loop) | last
  · simp only [helperPCs, List.mem_append, entry, true_or, or_true]
  · simp only [helperPCs, List.map_append, List.mem_append, burst, true_or, or_true]
  · rw [loop]; decide +kernel
  · simp only [helperPCs, List.map_append, List.mem_append, last, true_or, or_true]

def retainedRegs : List Reg := [1, 2, 8, 9, 18, 19]

private noncomputable def checkRetained (pc : Word) : Bool :=
  match fetchG Person.Orig.getL 0x8341c pc with
  | some raw =>
    match RV64Mixed.decodeFetched raw with
    | some (.integer i) => retainedRegs.all (fun r => instrDst i != some r)
    | _ => false
  | none => false

private theorem retainedChecked : helperPCs.all checkRetained = true := by decide +kernel

private theorem helperRetains {img : RV64Mixed.Image} {P : Perm} {s t : RV64Mixed.State} {r : Reg}
    (image : img = Person.Orig.imgL ∨ img = Person.ConvHot.imgR)
    (reg : r ∈ retainedRegs)
    (inside : s.integer.pc ∈ helperPCs) (step : RV64Mixed.Step img P s t) :
    t.integer.reg r = s.integer.reg r := by
  have covered : helperPCs.all isMemcpyPC = true := by decide +kernel
  obtain ⟨raw, i, left, right, decode, _, _, _⟩ := Person.Program.Tensor.EvalFrame.memcpyStoreOperands
    (isMemcpyPC_sound (List.all_eq_true.mp covered _ inside))
  have localRead : fetchG Person.Orig.getL 0x8341c s.integer.pc = some raw := by
    simpa only [Person.Orig.fetchL] using left
  have check := List.all_eq_true.mp retainedChecked _ inside
  simp only [checkRetained, localRead, decode] at check
  have untouched := bne_iff_ne.mp (List.all_eq_true.mp check _ reg)
  have fetched := image.elim (fun eq => eq.symm ▸ left) (fun eq => eq.symm ▸ right)
  exact execInteger_reg_other (execInteger_of_bound fetched decode step) untouched

theorem wordcopy_keeps_regs {img : RV64Mixed.Image} {P : Perm} {s t : RV64Mixed.State} {r : Reg}
    (image : img = Person.Orig.imgL ∨ img = Person.ConvHot.imgR)
    (reg : r ∈ retainedRegs)
    (run : Core.Run (RV64Mixed.Step img P) AlignedWordcopyPC s t ∨
      Core.Run (RV64Mixed.Step img P) UnalignedWordcopyPC s t) :
    t.integer.reg r = s.integer.reg r := by
  rcases run with aligned | unaligned
  · induction aligned with
    | done => rfl
    | step active first _ ih => exact ih.trans (helperRetains image reg (alignedInsideHelper active) first)
  · induction unaligned with
    | done => rfl
    | step active first _ ih => exact ih.trans (helperRetains image reg (unalignedInsideHelper active) first)

def memcpyPush : List Row :=
  [⟨0xc9a28, (.compressed, 0x7179)⟩,
   ⟨0xc9a2a, (.compressed, 0xf022)⟩,
   ⟨0xc9a2c, (.compressed, 0xe84a)⟩,
   ⟨0xc9a2e, (.compressed, 0xf406)⟩,
   ⟨0xc9a30, (.compressed, 0xec26)⟩,
   ⟨0xc9a32, (.compressed, 0xe44e)⟩,
   ⟨0xc9a34, (.compressed, 0x47bd)⟩,
   ⟨0xc9a36, (.compressed, 0x892a)⟩,
   ⟨0xc9a38, (.compressed, 0x872a)⟩,
   ⟨0xc9a3a, (.compressed, 0x842e)⟩]

def memcpyLeadCount : List Row :=
  [⟨0xc9a40, (.ordinary, 0x40a00533)⟩,
   ⟨0xc9a44, (.compressed, 0x891d)⟩,
   ⟨0xc9a46, (.ordinary, 0x40a604b3)⟩]

def memcpyLeadInit : List Row :=
  [⟨0xc9a4c, (.ordinary, 0x012509b3)⟩,
   ⟨0xc9a50, (.compressed, 0x87ae)⟩]

def memcpyLeadDone : List Row :=
  [⟨0xc9a62, (.ordinary, 0x00a58433)⟩]

def memcpyWordSetup : List Row :=
  [⟨0xc9a66, (.ordinary, 0x00747793)⟩,
   ⟨0xc9a6a, (.ordinary, 0x0034d613)⟩,
   ⟨0xc9a6e, (.compressed, 0x85a2)⟩,
   ⟨0xc9a70, (.compressed, 0x854e)⟩]

def memcpyNoLead : List Row :=
  [⟨0xc9ab8, (.compressed, 0x89ca)⟩]

def memcpyRestSetup : List Row :=
  [⟨0xc9a78, (.ordinary, 0xff84f713)⟩,
   ⟨0xc9a7c, (.compressed, 0x943a)⟩,
   ⟨0xc9a7e, (.ordinary, 0x0074f613)⟩,
   ⟨0xc9a82, (.compressed, 0x974e)⟩]

def memcpyTailPrep : List Row :=
  [⟨0xc9a84, (.compressed, 0x177d)⟩,
   ⟨0xc9a86, (.compressed, 0x87a2)⟩,
   ⟨0xc9a88, (.ordinary, 0x008605b3)⟩,
   ⟨0xc9a8c, (.compressed, 0x8f01)⟩]

def memcpyPop : List Row :=
  [⟨0xc9aa2, (.compressed, 0x70a2)⟩,
   ⟨0xc9aa4, (.compressed, 0x7402)⟩,
   ⟨0xc9aa6, (.compressed, 0x64e2)⟩,
   ⟨0xc9aa8, (.compressed, 0x69a2)⟩,
   ⟨0xc9aaa, (.compressed, 0x854a)⟩,
   ⟨0xc9aac, (.compressed, 0x6942)⟩,
   ⟨0xc9aae, (.compressed, 0x6145)⟩]

set_option maxHeartbeats 250000

private def pushedMem : Tm :=
  .st 8 (.st 8 (.st 8 (.st 8 (.st 8 (.mvar 0) (plus 2 (-16)) (.var 8))
    (plus 2 (-32)) (.var 18)) (plus 2 (-8)) (.var 63))
    (plus 2 (-24)) (.var 9)) (plus 2 (-40)) (.var 19)

private theorem pushed_link (s : State) :
    loadVal .ld (pushedMem.M (blockEnv s)) (s.reg 2 - 8) = s.reg 1 := by
  unfold loadVal read64
  let base := s.reg 2
  let m₁ := writeLE s.mem (base + (-16 : Word)) (s.reg 8).toNat 8
  let m₂ := writeLE m₁ (base + (-32 : Word)) (s.reg 18).toNat 8
  let m₃ := writeLE m₂ (base + (-8 : Word)) (s.reg 1).toNat 8
  let m₄ := writeLE m₃ (base + (-24 : Word)) (s.reg 9).toNat 8
  let m₅ := writeLE m₄ (base + (-40 : Word)) (s.reg 19).toNat 8
  change BitVec.ofNat 64 (readLE m₅ (base - 8) 8) = s.reg 1
  have zone40 : ∀ i < 8, 8 ≤ (base - 8 + BitVec.ofNat 64 i - (base + (-40 : Word))).toNat := by
    intro i hi
    have sum : base - 8 + BitVec.ofNat 64 i - (base + (-40 : Word)) =
        BitVec.ofNat 64 (32 + i) := by rw [BitVec.ofNat_add]; bv_omega
    rw [sum, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega
  have zone24 : ∀ i < 8, 8 ≤ (base - 8 + BitVec.ofNat 64 i - (base + (-24 : Word))).toNat := by
    intro i hi
    have sum : base - 8 + BitVec.ofNat 64 i - (base + (-24 : Word)) =
        BitVec.ofNat 64 (16 + i) := by rw [BitVec.ofNat_add]; bv_omega
    rw [sum, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega
  have atSlot : base - 8 = (base + (-8 : Word)) + BitVec.ofNat 64 0 := by
    rw [BitVec.sub_eq_add_neg, BitVec.add_zero]
  unfold m₅ m₄ m₃
  rw [readLE_writeLE_out _ _ _ _ zone40, readLE_writeLE_out _ _ _ _ zone24, atSlot,
    readLE_writeLE_in _ _ _ (by decide : 0 + 8 ≤ 8) (by decide)]
  simp only [Nat.pow_zero, Nat.div_one]
  rw [show (256 : Nat)^8 = 2^64 by decide]
  rw [Nat.mod_eq_of_lt (s.reg 1).isLt, BitVec.ofNat_toNat, BitVec.setWidth_eq]

private def memcpyPushPost (σ : Side) : Bool :=
  ([(2, plus 2 (-48)), (8, .var 11), (10, .var 10), (11, .var 11), (12, .var 12), (14, .var 10), (15, .lit 15), (18, .var 10)] :
      List (Reg × Tm)).all (fun (r, e) => Gen.get σ r.val == e) &&
  base σ.mem == .mvar 0 &&
  stores σ.mem == ([-40, -24, -8, -32, -16] : List Word).map (fun o => (plus 2 o, 8)) &&
  σ.mem == pushedMem

private theorem memcpy_push {img : RV64Mixed.Image} {P : Perm} {s t : RV64Mixed.State}
    (image : img = Person.Orig.imgL ∨ img = Person.ConvHot.imgR)
    (pc : s.integer.pc = 0xc9a28) (live : s.integer.exit = none)
    (run : RegionRun img P memcpyPush s t) :
    t.integer.reg 2 = s.integer.reg 2 - 48 ∧
    t.integer.reg 8 = s.integer.reg 11 ∧ t.integer.reg 10 = s.integer.reg 10 ∧
    t.integer.reg 11 = s.integer.reg 11 ∧ t.integer.reg 12 = s.integer.reg 12 ∧
    t.integer.reg 14 = s.integer.reg 10 ∧ t.integer.reg 15 = 15 ∧
    t.integer.reg 18 = s.integer.reg 10 ∧ t.integer.exit = none ∧
    (loadVal .ld t.integer.mem (s.integer.reg 2 - 8) = s.integer.reg 1) ∧
    ∀ x, 48 ≤ (x - (s.integer.reg 2 - 48)).toNat → t.integer.mem x = s.integer.mem x := by
  have check : checked img.fetch 0xc9a3c memcpyPush = true :=
    checks_both image (by decide +kernel) (by decide +kernel)
  obtain ⟨σ, valid, rep⟩ := observe (post := memcpyPushPost) check pc live
    (by decide +kernel) (by decide +kernel) run
  simp only [memcpyPushPost, Bool.and_eq_true, beq_iff_eq] at valid
  obtain ⟨⟨⟨regs, root⟩, frame⟩, memory⟩ := valid
  have get (r : Reg) (term : Tm) (listed :
      (r, term) ∈ [(2, plus 2 (-48)), (8, .var 11), (10, .var 10), (11, .var 11), (12, .var 12), (14, .var 10),
        (15, .lit 15), (18, .var 10)]) : t.integer.reg r = term.W (blockEnv s.integer) :=
    regOut rep r (beq_iff_eq.mp (List.all_eq_true.mp regs _ listed))
  have stack := get 2 (plus 2 (-48)) (by decide)
  change t.integer.reg 2 = s.integer.reg 2 + (-48 : Word) at stack
  have sp : t.integer.reg 2 = s.integer.reg 2 - 48 := stack.trans (BitVec.sub_eq_add_neg _ _).symm
  refine ⟨sp, get 8 (.var 11) (by decide), get 10 (.var 10) (by decide),
    get 11 (.var 11) (by decide), get 12 (.var 12) (by decide),
    get 14 (.var 10) (by decide), get 15 (.lit 15) (by decide), get 18 (.var 10) (by decide), rep.2.1, ?_, ?_⟩
  · have bytes : t.integer.mem = σ.mem.M (blockEnv s.integer) := rep.2.2.2.2.1
    rw [bytes, memory]
    exact pushed_link s.integer
  intro x outside
  apply memOut rep root
  intro q active
  rw [frame] at active
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at active
  have slot (offset : Nat) (fit : offset + 8 ≤ 48) :
      8 ≤ (x - (s.integer.reg 2 - 48 + BitVec.ofNat 64 offset)).toNat :=
    limitWord fit (by decide) outside
  rcases active with rfl | rfl | rfl | rfl | rfl
  · change 8 ≤ (x - (s.integer.reg 2 + (-40 : Word))).toNat
    rw [show s.integer.reg 2 + (-40 : Word) = s.integer.reg 2 - 48 + BitVec.ofNat 64 8 by
      rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl]
    exact slot 8 (by decide)
  · change 8 ≤ (x - (s.integer.reg 2 + (-24 : Word))).toNat
    rw [show s.integer.reg 2 + (-24 : Word) = s.integer.reg 2 - 48 + BitVec.ofNat 64 24 by
      rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl]
    exact slot 24 (by decide)
  · change 8 ≤ (x - (s.integer.reg 2 + (-8 : Word))).toNat
    rw [show s.integer.reg 2 + (-8 : Word) = s.integer.reg 2 - 48 + BitVec.ofNat 64 40 by
      rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl]
    exact slot 40 (by decide)
  · change 8 ≤ (x - (s.integer.reg 2 + (-32 : Word))).toNat
    rw [show s.integer.reg 2 + (-32 : Word) = s.integer.reg 2 - 48 + BitVec.ofNat 64 16 by
      rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl]
    exact slot 16 (by decide)
  · change 8 ≤ (x - (s.integer.reg 2 + (-16 : Word))).toNat
    rw [show s.integer.reg 2 + (-16 : Word) = s.integer.reg 2 - 48 + BitVec.ofNat 64 32 by
      rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl]
    exact slot 32 (by decide)

/-- All instructions in the real libc copy up to, but excluding, its
outer return. Both nested forward helpers are inside this region. -/
def MemcpyBodyPC (s : RV64Mixed.State) : Prop :=
  MemcpyPC s.integer.pc ∧ s.integer.pc ≠ 0xc9ab0

private theorem supportsBody (s : RV64Mixed.State) (h : MemcpyBodyPC s) : MemcpyPC s.integer.pc := h.1

private theorem bodyCoversRows {rows : List Row}
    (check : (rows.map Row.pc).all (fun p => isMemcpyPC p && p != 0xc9ab0) = true)
    (s : RV64Mixed.State) (inside : s.integer.pc ∈ rows.map Row.pc) : MemcpyBodyPC s := by
  have h := List.all_eq_true.mp check _ inside
  simp only [Bool.and_eq_true, bne_iff_ne] at h
  exact ⟨isMemcpyPC_sound h.1, h.2⟩

private theorem bodyAt {s : RV64Mixed.State} {pc : Word}
    (here : s.integer.pc = pc) (supported : isMemcpyPC pc = true) (notReturn : pc ≠ 0xc9ab0) :
    MemcpyBodyPC s := by
  unfold MemcpyBodyPC
  rw [here]
  exact ⟨isMemcpyPC_sound supported, notReturn⟩

private theorem memcpy_pop {img : RV64Mixed.Image} {P : Perm} {s t : RV64Mixed.State}
    (image : img = Person.Orig.imgL ∨ img = Person.ConvHot.imgR)
    (pc : s.integer.pc = 0xc9aa2)
    (run : Core.Run (RV64Mixed.Step img P) MemcpyBodyPC s t) :
    t.integer.pc = 0xc9ab0 ∧ t.integer.reg 2 = s.integer.reg 2 + 48 ∧
      t.integer.reg 1 = loadVal .ld s.integer.mem (s.integer.reg 2 + 40) ∧
      t.integer.mem = s.integer.mem := by
  have check : checked img.fetch 0xc9ab0 memcpyPop = true :=
    checks_both image (by decide +kernel) (by decide +kernel)
  obtain ⟨u, done, pop, rest⟩ := replay_region check pc (by decide +kernel)
    (bodyCoversRows (by decide +kernel)) run
  have active : s.integer.pc ∈ memcpyPop.map Row.pc := by rw [pc]; decide +kernel
  have live := live_at_start pop active
  let retValue : Tm := .ld .ld (.mvar 0) (plus 2 40)
  obtain ⟨out, _, mem⟩ := observe_reg_only (values := [(2, plus 2 48), (1, retValue)])
    check pc live (by decide +kernel) (by decide +kernel) pop
  have endEq := ended_run rest (show ¬ MemcpyBodyPC u by intro h; exact h.2 done)
  rw [endEq]
  exact ⟨done, out 2 (plus 2 48) (by decide), out 1 retValue (by decide), mem⟩

#print axioms memcpy_push
#print axioms memcpy_pop

private theorem inHelperBody {s : RV64Mixed.State} (h : s.integer.pc ∈ helperPCs) : MemcpyBodyPC s :=
  ⟨isMemcpyPC_sound (List.all_eq_true.mp (by decide +kernel : helperPCs.all isMemcpyPC = true) _ h),
    of_decide_eq_true (List.all_eq_true.mp
      (by decide +kernel : helperPCs.all (fun p => decide (p ≠ 0xc9ab0)) = true) _ h)⟩

private theorem helper_return {img : RV64Mixed.Image} {P : Perm} {s t : RV64Mixed.State}
    {link : Word}
    (image : img = Person.Orig.imgL ∨ img = Person.ConvHot.imgR)
    (here : s.integer.pc = 0xcaa66 ∨ s.integer.pc = 0xcab12 ∨ s.integer.pc = 0xc9ab0)
    (ra : s.integer.reg 1 = link)
    (linkOk : aligned link 2) (even : link &&& ~~~1 = link)
    (step : RV64Mixed.Step img P s t) :
    t.integer = s.integer.setPc link := by
  have old : Person.Orig.imgL.fetch s.integer.pc = some (.compressed, 0x8082) := by
    rw [Person.Orig.fetchL]
    rcases here with eq | eq | eq <;> rw [eq] <;> decide +kernel
  have zones : ¬ Person.ConvHot.Dc.mem s.integer.pc ∧ ¬ Person.ConvHot.Dq.mem s.integer.pc := by
    rcases here with eq | eq | eq <;> rw [eq] <;> decide
  have bound : img.fetch s.integer.pc = some (.compressed, 0x8082) := by
    rcases image with rfl | rfl
    · exact old
    · exact (Person.ConvHot.hfetch _ zones.1 zones.2).symm.trans old
  have decoded : RV64Mixed.decodeFetched (.compressed, 0x8082) = some (.integer (.jalr 0 1 0)) := by decide
  have effect := execInteger_of_bound bound decoded step
  simp only [RV64Mixed.execInteger, ra, RV64.Lower.setReg_zero] at effect
  change (if aligned ((link + (0 : Word)) &&& ~~~1) 2
    then some (s.integer.setPc ((link + (0 : Word)) &&& ~~~1)) else none) = some t.integer at effect
  have zero : link + (0 : Word) = link := BitVec.add_zero _
  rw [zero, even, ite_eq_left linkOk] at effect
  exact (Option.some.inj effect).symm

private theorem copy_words_and_return {img : RV64Mixed.Image} {P : Perm} {s t : RV64Mixed.State}
    {words : Nat} {link : Word}
    (image : img = Person.Orig.imgL ∨ img = Person.ConvHot.imgR)
    (entry : (s.integer.pc = 0xca9e8 ∧
      ∀ j < 32, s.integer.mem (0x7d460 + BitVec.ofNat 64 j) =
        (Person.Orig.elfL.byte (0x7d460 + BitVec.ofNat 64 j)).getD 0) ∨
      s.integer.pc = 0xcaace)
    (ra : s.integer.reg 1 = link) (linkOk : aligned link 2) (even : link &&& ~~~1 = link)
    (live : s.integer.exit = none) (count : s.integer.reg 12 = BitVec.ofNat 64 words)
    (positive : 0 < words) (within : 8*words < 2^64)
    (run : Core.Run (RV64Mixed.Step img P) MemcpyBodyPC s t) :
    ∃ u, u.integer.pc = link ∧ u.integer.exit = none ∧
      (∀ r ∈ retainedRegs, u.integer.reg r = s.integer.reg r) ∧
      (∀ x, 8*words ≤ (x - s.integer.reg 10).toNat → u.integer.mem x = s.integer.mem x) ∧
      Core.Run (RV64Mixed.Step img P) MemcpyBodyPC u t := by
  have copy : ∃ v,
      (v.integer.pc = 0xcaa66 ∨ v.integer.pc = 0xcab12) ∧
      (Core.Run (RV64Mixed.Step img P) AlignedWordcopyPC s v ∨
        Core.Run (RV64Mixed.Step img P) UnalignedWordcopyPC s v) ∧
      (∀ x, 8*words ≤ (x - s.integer.reg 10).toNat → v.integer.mem x = s.integer.mem x) ∧
      Core.Run (RV64Mixed.Step img P) MemcpyBodyPC v t := by
    rcases entry with ⟨pc, table⟩ | pc
    · obtain ⟨v, body, rest⟩ := split_run (D := AlignedWordcopyPC)
        (fun _ active => inHelperBody (alignedInsideHelper active)) run
      obtain ⟨atRet, frame⟩ := aligned_wordcopy_frame image pc live count positive within table body
      exact ⟨v, Or.inl atRet, Or.inl body, frame, rest⟩
    · obtain ⟨v, body, rest⟩ := split_run (D := UnalignedWordcopyPC)
        (fun _ active => inHelperBody (unalignedInsideHelper active)) run
      obtain ⟨atRet, frame⟩ := unaligned_wordcopy_frame image pc live count positive within body
      exact ⟨v, Or.inr atRet, Or.inr body, frame, rest⟩
  obtain ⟨v, atRet, body, frame, rest⟩ := copy
  have inside : MemcpyBodyPC v := by
    rcases atRet with pc | pc
    · exact bodyAt pc (by decide +kernel) (by decide)
    · exact bodyAt pc (by decide +kernel) (by decide)
  obtain ⟨u, returned, suffix⟩ := take_region_step rest inside
  have same := wordcopy_keeps_regs image (by decide : (1 : Reg) ∈ retainedRegs) body
  have ret := helper_return image (atRet.imp id Or.inl) (same.trans ra) linkOk even returned
  refine ⟨u, ?_, ?_, ?_, ?_, suffix⟩
  · rw [ret]; rfl
  · rw [ret, State.setPc_exit]
    cases returned with
    | exec _ _ alive _ _ => exact alive
  · intro r hr
    rw [ret, State.setPc_reg]
    exact wordcopy_keeps_regs image hr body
  · intro x outside
    rw [ret, State.setPc_mem]
    exact frame x outside

#print axioms copy_words_and_return

private theorem memcpy_sp_in_run {img : RV64Mixed.Image} {P : Perm} {s t : RV64Mixed.State}
    {inside : RV64Mixed.State → Prop}
    (image : img = Person.Orig.imgL ∨ img = Person.ConvHot.imgR)
    (covered : ∀ a, inside a → MemcpyPC a.integer.pc ∧
      a.integer.pc ≠ 0xc9a28 ∧ a.integer.pc ≠ 0xc9aae)
    (run : Core.Run (RV64Mixed.Step img P) inside s t) : t.integer.reg 2 = s.integer.reg 2 := by
  induction run with
  | done => rfl
  | step active first _ ih =>
    obtain ⟨here, before, after⟩ := covered _ active
    have stack := Person.Program.Tensor.EvalFrame.memcpy_step_sp image here first
    simp only [Person.Program.Tensor.EvalFrame.memcpySpDelta, before, after, ite_false, BitVec.add_zero] at stack
    exact ih.trans (stack.trans (BitVec.add_zero _))

private theorem memcpy_tail_finish {img : RV64Mixed.Image} {P : Perm} {s t : RV64Mixed.State}
    {dst src : Word} {n : Nat}
    (image : img = Person.Orig.imgL ∨ img = Person.ConvHot.imgR)
    (pc : s.integer.pc = 0xc9a84) (live : s.integer.exit = none)
    (dstReg : s.integer.reg 14 = dst) (srcReg : s.integer.reg 8 = src)
    (count : s.integer.reg 12 = BitVec.ofNat 64 n) (finite : n < 2^64)
    (run : Core.Run (RV64Mixed.Step img P) MemcpyBodyPC s t) :
    t.integer.pc = 0xc9ab0 ∧ t.integer.reg 2 = s.integer.reg 2 + 48 ∧
      t.integer.reg 1 = loadVal .ld t.integer.mem (s.integer.reg 2 + 40) ∧
      (∀ x, n ≤ (x - dst).toNat → t.integer.mem x = s.integer.mem x) := by
  have pre : checked img.fetch 0xc9a8e memcpyTailPrep = true :=
    checks_both image (by decide +kernel) (by decide +kernel)
  obtain ⟨a, aPc, setup, rest⟩ := replay_region pre pc (by decide +kernel)
    (bodyCoversRows (by decide +kernel)) run
  let bound : Tm := .rop .add (.var 8) (.var 12)
  let bias : Tm := .rop .add
    (.rop .add (.rop .mul (.lit (-1)) (.var 8)) (.var 14)) (.lit (-1))
  obtain ⟨out, _, mem⟩ := observe_reg_only
    (values := [(2, .var 2), (11, bound), (12, .var 12), (14, bias), (15, .var 8)])
    pre pc live (by decide +kernel) (by decide +kernel) setup
  have a2 : a.integer.reg 2 = s.integer.reg 2 := out 2 (.var 2) (by simp)
  have a11 : a.integer.reg 11 = src + BitVec.ofNat 64 n := by
    have eq := out 11 bound (by simp)
    change a.integer.reg 11 = s.integer.reg 8 + s.integer.reg 12 at eq
    rwa [srcReg, count] at eq
  have a12 : a.integer.reg 12 = BitVec.ofNat 64 n := (out 12 (.var 12) (by simp)).trans count
  have a14 : a.integer.reg 14 = dst - src - 1 := by
    have eq := out 14 bias (by simp)
    change a.integer.reg 14 = (-1 : Word) * s.integer.reg 8 + s.integer.reg 14 + (-1) at eq
    rw [eq, dstReg, srcReg]
    have unit : (1 : Word) * src = src := BitVec.one_mul _
    rw [BitVec.neg_mul, unit, BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_comm (-src) dst]
  have a15 : a.integer.reg 15 = src := (out 15 (.var 8) (by simp)).trans srcReg
  obtain ⟨b, choose, tail⟩ := take_region_step rest (bodyAt aPc (by decide +kernel) (by decide))
  have branched := branch_step (raw := (.compressed, 0xca11)) (op := .beq) (r := 12) (q := 0)
    (off := 20) image aPc (by decide +kernel) (by decide) (by decide) choose
  have b2 : b.integer.reg 2 = s.integer.reg 2 := by rw [branched, State.setPc_reg, a2]
  have bMem : b.integer.mem = s.integer.mem := by rw [branched, State.setPc_mem, mem]
  by_cases empty : n = 0
  · have bPc : b.integer.pc = 0xc9aa2 := by rw [branched, State.setPc, a12, empty]; rfl
    obtain ⟨done, sp, link, frame⟩ := memcpy_pop image bPc tail
    exact ⟨done, by rw [sp, b2], by rw [link, frame, b2], fun x _ => congrFun (frame.trans bMem) x⟩
  · have np : 0 < n := Nat.pos_of_ne_zero empty
    have nonzero : a.integer.reg 12 ≠ 0 := by
      rw [a12]
      intro zero
      have eq := congrArg BitVec.toNat zero
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt finite] at eq
      exact empty eq
    have bPc : b.integer.pc = 0xc9a90 := by
      rw [branched]
      simp only [State.setPc, evalBr, State.reg_zero, beq_eq_false_iff_ne.mpr nonzero,
        Bool.false_eq_true, ite_false]
      rfl
    have localTail (q : RV64Mixed.State) (h : Person.Program.Tensor.EvalFrame.MemcpyTailPC q) :
        MemcpyPC q.integer.pc ∧ q.integer.pc ≠ 0xc9a28 ∧ q.integer.pc ≠ 0xc9aae ∧
          q.integer.pc ≠ 0xc9ab0 := by
      have inside : q.integer.pc ∈ [0xc9a90, 0xc9a94, 0xc9a96, 0xc9a9a, 0xc9a9e] := h
      have checked : ([0xc9a90, 0xc9a94, 0xc9a96, 0xc9a9a, 0xc9a9e] : List Word).all
          (fun p => isMemcpyPC p && p != 0xc9a28 && p != 0xc9aae && p != 0xc9ab0) = true := by
        decide +kernel
      have h := List.all_eq_true.mp checked _ inside
      simp only [Bool.and_eq_true, bne_iff_ne] at h
      exact ⟨isMemcpyPC_sound h.1.1.1, h.1.1.2, h.1.2, h.2⟩
    obtain ⟨c, copy, epilogue⟩ := split_run (D := Person.Program.Tensor.EvalFrame.MemcpyTailPC)
      (fun q h => ⟨(localTail q h).1, (localTail q h).2.2.2⟩) tail
    have start : Person.Program.Tensor.EvalFrame.MemcpyTailAt dst src n 0 b.integer :=
      ⟨bPc, by rw [branched, State.setPc_reg, a15]; simp, by rw [branched, State.setPc_reg, a11],
        by rw [branched, State.setPc_reg, a14], np⟩
    obtain ⟨cPc, trace⟩ := Person.Program.Tensor.EvalFrame.memcpy_tail_run image finite start copy
    have frame := Person.Program.Tensor.EvalFrame.memcpy_hardware_frame image trace
    have c2 := memcpy_sp_in_run image
      (fun q h => ⟨(localTail q h).1, (localTail q h).2.1, (localTail q h).2.2.1⟩) copy
    obtain ⟨done, sp, link, epilogueMem⟩ := memcpy_pop image cPc epilogue
    refine ⟨done, by rw [sp, c2, b2], by rw [link, epilogueMem, c2, b2], ?_⟩
    intro x outside
    rw [epilogueMem, frame x (by omega), bMem]

#print axioms memcpy_tail_finish

private theorem memcpy_link_step {img : RV64Mixed.Image} {P : Perm} {s t : RV64Mixed.State}
    {pc to back : Word} {raw : BitVec 32} {off : BitVec 21}
    (image : img = Person.Orig.imgL ∨ img = Person.ConvHot.imgR)
    (entry : s.integer.pc = pc)
    (bound : fetchG Person.Orig.getL 0x8341c pc = some (.ordinary, raw))
    (zones : ¬ Person.ConvHot.Dc.mem pc ∧ ¬ Person.ConvHot.Dq.mem pc)
    (decode : RV64Mixed.decodeFetched (.ordinary, raw) = some (.integer (.jal 1 off)))
    (target : pc + off.signExtend 64 = to) (alignedPc : aligned to 2)
    (link : pc + 4 = back)
    (step : RV64Mixed.Step img P s t) :
    t.integer = (s.integer.setReg 1 back).setPc to := by
  have left : Person.Orig.imgL.fetch s.integer.pc = some (.ordinary, raw) := by
    rw [entry, Person.Orig.fetchL, bound]
  have fetched : img.fetch s.integer.pc = some (.ordinary, raw) := by
    rcases image with rfl | rfl
    · exact left
    · have agree := Person.ConvHot.hfetch pc zones.1 zones.2
      rw [entry] at left ⊢
      exact agree.symm.trans left
  have result := execInteger_of_bound fetched decode step
  simp only [RV64Mixed.execInteger, entry, target, alignedPc, ite_true] at result
  change some ((s.integer.setReg 1 (pc + 4)).setPc to) = some t.integer at result
  rw [link] at result
  exact (Option.some.inj result).symm

private theorem memcpy_word_dispatch {img : RV64Mixed.Image} {P : Perm} {s t : RV64Mixed.State}
    {words : Nat} {dst src : Word}
    (image : img = Person.Orig.imgL ∨ img = Person.ConvHot.imgR)
    (pc : s.integer.pc = 0xc9a66) (live : s.integer.exit = none)
    (dstReg : s.integer.reg 19 = dst) (srcReg : s.integer.reg 8 = src)
    (count : (s.integer.reg 9).toNat / 8 = words)
    (positive : 0 < words) (within : 8*words < 2 ^ 64)
    (table : ∀ j < 32, s.integer.mem (0x7d460 + BitVec.ofNat 64 j) =
      (Person.Orig.elfL.byte (0x7d460 + BitVec.ofNat 64 j)).getD 0)
    (run : Core.Run (RV64Mixed.Step img P) MemcpyBodyPC s t) :
    ∃ u, u.integer.pc = 0xc9a78 ∧ u.integer.exit = none ∧
      u.integer.reg 2 = s.integer.reg 2 ∧ u.integer.reg 8 = src ∧
      u.integer.reg 9 = s.integer.reg 9 ∧ u.integer.reg 19 = dst ∧
      (∀ x, 8*words ≤ (x - dst).toNat → u.integer.mem x = s.integer.mem x) ∧
      Core.Run (RV64Mixed.Step img P) MemcpyBodyPC u t := by
  have plan : checked img.fetch 0xc9a72 memcpyWordSetup = true :=
    checks_both image (by decide +kernel) (by decide +kernel)
  obtain ⟨a, aPc, regs, rest⟩ := replay_region plan pc (by decide +kernel)
    (bodyCoversRows (by decide +kernel)) run
  let wordCount : Tm := .sh .srli (.var 9) 3
  let sourceBits : Tm := .rop .and (.var 8) (.lit 7)
  obtain ⟨out, _, aMem⟩ := observe_reg_only
    (values := [(2, .var 2), (8, .var 8), (9, .var 9), (10, .var 19),
      (12, wordCount), (15, sourceBits), (19, .var 19)])
    plan pc live (by decide +kernel) (by decide +kernel) regs
  have a2 : a.integer.reg 2 = s.integer.reg 2 := out 2 (.var 2) (by simp)
  have a8 : a.integer.reg 8 = src := (out 8 (.var 8) (by simp)).trans srcReg
  have a9 : a.integer.reg 9 = s.integer.reg 9 := out 9 (.var 9) (by simp)
  have a10 : a.integer.reg 10 = dst := (out 10 (.var 19) (by simp)).trans dstReg
  have a12 : a.integer.reg 12 = BitVec.ofNat 64 words := by
    have shifted := out 12 wordCount (by simp)
    change a.integer.reg 12 = s.integer.reg 9 >>> 3 at shifted
    apply BitVec.eq_of_toNat_eq
    rw [shifted, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : words < 2^64)]
    exact count
  have a15 := out 15 sourceBits (by simp)
  have a19 : a.integer.reg 19 = dst := (out 19 (.var 19) (by simp)).trans dstReg
  obtain ⟨b, choose, branchRun⟩ := take_region_step rest (bodyAt aPc (by decide +kernel) (by decide))
  have chosen := branch_step (raw := (.compressed, 0xe3a1)) (op := .bne) (r := 15) (q := 0)
    (off := 64) image aPc (by decide +kernel) (by decide) (by decide) choose
  by_cases alignedSource : a.integer.reg 15 = 0
  · have bPc : b.integer.pc = 0xc9a74 := by rw [chosen, State.setPc, alignedSource]; rfl
    obtain ⟨c, jump, helper⟩ := take_region_step branchRun (bodyAt bPc (by decide +kernel) (by decide))
    have mapped := memcpy_link_step (raw := 0x775000ef) (off := 3956) (to := 0xca9e8) (back := 0xc9a78)
      image bPc (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide) jump
    have cLive : c.integer.exit = none := by
      rw [mapped, State.setPc_exit, State.setReg_exit]
      cases jump with | exec _ _ alive _ _ => exact alive
    obtain ⟨u, endPc, endLive, same, frame, suffix⟩ := copy_words_and_return image
      (Or.inl ⟨by rw [mapped]; rfl, by
        rw [mapped, State.setPc_mem, State.setReg_mem, chosen, State.setPc_mem, aMem]
        exact table⟩)
      (by rw [mapped, State.setPc_reg, State.reg_setReg_same _ _ _ (by decide)])
      (by decide) (by decide) cLive
      (by rw [mapped, State.setPc_reg, State.reg_setReg_other _ 1 _ 12 (by decide),
        chosen, State.setPc_reg, a12]) positive within helper
    have carried (r : Reg) (hr : r ∈ retainedRegs) (ne : r ≠ 1) :
        u.integer.reg r = a.integer.reg r := by
      rw [same r hr, mapped, State.setPc_reg, State.reg_setReg_other _ 1 _ r ne,
        chosen, State.setPc_reg]
    refine ⟨u, endPc, endLive, ?_, ?_, ?_, ?_, ?_, suffix⟩
    · rw [carried 2 (by decide) (by decide), a2]
    · rw [carried 8 (by decide) (by decide), a8]
    · rw [carried 9 (by decide) (by decide), a9]
    · rw [carried 19 (by decide) (by decide), a19]
    · intro x outside
      have cDst : c.integer.reg 10 = dst := by
        rw [mapped, State.setPc_reg, State.reg_setReg_other _ 1 _ 10 (by decide), chosen,
          State.setPc_reg, a10]
      rw [frame x (by rwa [cDst]), mapped, State.setPc_mem, State.setReg_mem, chosen, State.setPc_mem, aMem]
  · have bPc : b.integer.pc = 0xc9ab2 := by
      rw [chosen]
      simp only [State.setPc, evalBr, State.reg_zero, bne_iff_ne.mpr alignedSource, ite_true]
      rfl
    obtain ⟨c, jump, helper⟩ := take_region_step branchRun (bodyAt bPc (by decide +kernel) (by decide))
    have mapped := memcpy_link_step (raw := 0x01c010ef) (off := 4124) (to := 0xcaace) (back := 0xc9ab6)
      image bPc (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide) jump
    have cLive : c.integer.exit = none := by
      rw [mapped, State.setPc_exit, State.setReg_exit]
      cases jump with | exec _ _ alive _ _ => exact alive
    obtain ⟨u, endPc, _, same, frame, suffix⟩ := copy_words_and_return image
      (Or.inr (by rw [mapped]; rfl))
      (by rw [mapped, State.setPc_reg, State.reg_setReg_same _ _ _ (by decide)])
      (by decide) (by decide) cLive
      (by rw [mapped, State.setPc_reg, State.reg_setReg_other _ 1 _ 12 (by decide),
        chosen, State.setPc_reg, a12]) positive within helper
    obtain ⟨v, back, continued⟩ := take_region_step suffix (bodyAt endPc (by decide +kernel) (by decide))
    have transfer := direct_jump (word := 0xb7c9) (off := -62) (to := 0xc9a78)
      image endPc (by decide +kernel) (by decide) (by decide) (by decide) (by decide) back
    have carried (r : Reg) (hr : r ∈ retainedRegs) (ne : r ≠ 1) :
        v.integer.reg r = a.integer.reg r := by
      rw [transfer, State.setPc_reg, same r hr, mapped, State.setPc_reg,
        State.reg_setReg_other _ 1 _ r ne, chosen, State.setPc_reg]
    refine ⟨v, by rw [transfer]; rfl, ?_, ?_, ?_, ?_, ?_, ?_, continued⟩
    · rw [transfer, State.setPc_exit]
      cases back with | exec _ _ alive _ _ => exact alive
    · rw [carried 2 (by decide) (by decide), a2]
    · rw [carried 8 (by decide) (by decide), a8]
    · rw [carried 9 (by decide) (by decide), a9]
    · rw [carried 19 (by decide) (by decide), a19]
    · intro x outside
      have cDst : c.integer.reg 10 = dst := by
        rw [mapped, State.setPc_reg, State.reg_setReg_other _ 1 _ 10 (by decide), chosen,
          State.setPc_reg, a10]
      rw [transfer, State.setPc_mem, frame x (by rwa [cDst]), mapped, State.setPc_mem,
        State.setReg_mem, chosen, State.setPc_mem, aMem]

#print axioms memcpy_word_dispatch

private theorem bytes_word_mask (w : Word) :
    w &&& (-8 : Word) = BitVec.ofNat 64 (8 * (w.toNat / 8)) := by
  have shift : w &&& (-8 : Word) = (w >>> 3) <<< 3 := by
    rw [show (-8 : Word) = BitVec.allOnes 64 <<< 3 by decide]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight,
      BitVec.getLsbD_allOnes]
    by_cases h : 3 ≤ i
    · simp [hi, h, show ¬ i < 3 by omega, show i - 3 < 64 by omega]
    · simp [hi, show i < 3 by omega]
  apply BitVec.eq_of_toNat_eq
  rw [shift, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
    Nat.shiftLeft_eq, BitVec.toNat_ofNat]
  congr 1
  omega

private theorem bytes_tail_mask (w : Word) :
    w &&& 7 = BitVec.ofNat 64 (w.toNat % 8) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, BitVec.toNat_ofNat]
  change w.toNat &&& 7 = (w.toNat % 8) % 2^64
  rw [show (7 : Nat) = 2^3 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
  exact (Nat.mod_eq_of_lt (by omega)).symm

private theorem memcpy_words_to_tail {img : RV64Mixed.Image} {P : Perm} {s t : RV64Mixed.State}
    {dst src : Word} {n : Nat}
    (image : img = Person.Orig.imgL ∨ img = Person.ConvHot.imgR)
    (entry : s.integer.pc = 0xc9a66) (live : s.integer.exit = none)
    (dstReg : s.integer.reg 19 = dst) (srcReg : s.integer.reg 8 = src)
    (count : (s.integer.reg 9).toNat = n)
    (positive : 8 ≤ n) (finite : n < 2 ^ 64)
    (table : ∀ j < 32, s.integer.mem (0x7d460 + BitVec.ofNat 64 j) =
      (Person.Orig.elfL.byte (0x7d460 + BitVec.ofNat 64 j)).getD 0)
    (run : Core.Run (RV64Mixed.Step img P) MemcpyBodyPC s t) :
    t.integer.pc = 0xc9ab0 ∧ t.integer.reg 2 = s.integer.reg 2 + 48 ∧
      t.integer.reg 1 = loadVal .ld t.integer.mem (s.integer.reg 2 + 40) ∧
      ∀ x, n ≤ (x - dst).toNat → t.integer.mem x = s.integer.mem x := by
  obtain ⟨u, uPc, uLive, usp, uSrc, u9, uDst, copied, after⟩ :=
    memcpy_word_dispatch image entry live dstReg srcReg (by rw [count] : (s.integer.reg 9).toNat / 8 = n / 8)
      (by omega) (by omega) table run
  have checkedSetup : checked img.fetch 0xc9a84 memcpyRestSetup = true :=
    checks_both image (by decide +kernel) (by decide +kernel)
  obtain ⟨v, vPc, setup, rest⟩ := replay_region checkedSetup uPc (by decide +kernel)
    (bodyCoversRows (by decide +kernel)) after
  let full : Tm := .rop .and (.var 9) (.lit (-8))
  let tail : Tm := .rop .and (.var 9) (.lit 7)
  obtain ⟨out, vLive, vMem⟩ := observe_reg_only
    (values := [(2, .var 2), (8, .rop .add (.var 8) full), (12, tail), (14, .rop .add (.var 19) full)])
    checkedSetup uPc uLive (by decide +kernel) (by decide +kernel) setup
  have bits : (u.integer.reg 9).toNat = n := by rw [u9, count]
  have v2 : v.integer.reg 2 = s.integer.reg 2 := (out 2 (.var 2) (by simp)).trans usp
  have v8 := out 8 (.rop .add (.var 8) full) (by simp)
  change v.integer.reg 8 = u.integer.reg 8 + (u.integer.reg 9 &&& (-8 : Word)) at v8
  rw [uSrc, bytes_word_mask, bits] at v8
  have v12 := out 12 tail (by simp)
  change v.integer.reg 12 = u.integer.reg 9 &&& 7 at v12
  rw [bytes_tail_mask, bits] at v12
  have v14 := out 14 (.rop .add (.var 19) full) (by simp)
  change v.integer.reg 14 = u.integer.reg 19 + (u.integer.reg 9 &&& (-8 : Word)) at v14
  rw [uDst, bytes_word_mask, bits] at v14
  obtain ⟨done, sp, link, frame⟩ := memcpy_tail_finish image vPc vLive v14 v8 v12 (by omega) rest
  refine ⟨done, by rw [sp, v2], by rw [link, v2], ?_⟩
  intro x outside
  have tailOutside : n % 8 ≤ (x - (dst + BitVec.ofNat 64 (8*(n/8)))).toNat :=
    limitWord (bound := n) (by omega) finite outside
  rw [frame x tailOutside, vMem, copied x (by omega)]

#print axioms memcpy_words_to_tail

private def peelRetained : List Reg := [2, 9, 10, 11, 19]

private def peelPCs : List Word := [0xc9a52, 0xc9a56, 0xc9a58, 0xc9a5a, 0xc9a5e]

private noncomputable def checkPeelRetained (pc : Word) : Bool :=
  match fetchG Person.Orig.getL 0x8341c pc with
  | some raw =>
    match RV64Mixed.decodeFetched raw with
    | some (.integer i) => peelRetained.all (fun r => instrDst i != some r)
    | _ => false
  | none => false

private theorem memcpy_peel_keeps {img : RV64Mixed.Image} {P : Perm} {s t : RV64Mixed.State}
    (image : img = Person.Orig.imgL ∨ img = Person.ConvHot.imgR)
    (run : Core.Run (RV64Mixed.Step img P) Person.Program.Tensor.EvalFrame.MemcpyPeelPC s t) :
    ∀ r ∈ peelRetained, t.integer.reg r = s.integer.reg r := by
  have checked : peelPCs.all checkPeelRetained = true := by decide +kernel
  have included : peelPCs.all isMemcpyPC = true := by decide +kernel
  intro r member
  induction run with
  | done => rfl
  | @step u v _ active first _ ih =>
    have localPc : u.integer.pc ∈ peelPCs := active
    obtain ⟨raw, i, left, right, decode, _, _, _⟩ := Person.Program.Tensor.EvalFrame.memcpyStoreOperands
      (isMemcpyPC_sound (List.all_eq_true.mp included _ localPc))
    have localRead : fetchG Person.Orig.getL 0x8341c u.integer.pc = some raw := by
      simpa only [Person.Orig.fetchL] using left
    have holds := List.all_eq_true.mp checked _ localPc
    simp only [checkPeelRetained, localRead, decode] at holds
    have keep := bne_iff_ne.mp (List.all_eq_true.mp holds _ member)
    have fetched := image.elim (fun eq => eq.symm ▸ left) (fun eq => eq.symm ▸ right)
    exact ih.trans (execInteger_reg_other (execInteger_of_bound fetched decode first) keep)

private theorem memcpy_lead {img : RV64Mixed.Image} {P : Perm} {s t : RV64Mixed.State}
    {dst src : Word} {n : Nat}
    (image : img = Person.Orig.imgL ∨ img = Person.ConvHot.imgR)
    (pc : s.integer.pc = 0xc9a40) (live : s.integer.exit = none)
    (dstReg : s.integer.reg 10 = dst) (srcReg : s.integer.reg 11 = src)
    (dstKeep : s.integer.reg 18 = dst) (dstCursor : s.integer.reg 14 = dst)
    (srcKeep : s.integer.reg 8 = src) (count : s.integer.reg 12 = BitVec.ofNat 64 n)
    (large : 15 < n) (finite : n < 2^64)
    (run : Core.Run (RV64Mixed.Step img P) MemcpyBodyPC s t) :
    ∃ u lead, lead < 8 ∧ u.integer.pc = 0xc9a66 ∧ u.integer.exit = none ∧
      u.integer.reg 2 = s.integer.reg 2 ∧
      u.integer.reg 8 = src + BitVec.ofNat 64 lead ∧
      (u.integer.reg 9).toNat = n - lead ∧
      u.integer.reg 19 = dst + BitVec.ofNat 64 lead ∧
      (∀ x, lead ≤ (x - dst).toNat → u.integer.mem x = s.integer.mem x) ∧
      Core.Run (RV64Mixed.Step img P) MemcpyBodyPC u t := by
  have countCheck : checked img.fetch 0xc9a4a memcpyLeadCount = true :=
    checks_both image (by decide +kernel) (by decide +kernel)
  obtain ⟨a, aPc, calcLead, rest⟩ := replay_region countCheck pc (by decide +kernel)
    (bodyCoversRows (by decide +kernel)) run
  let pad : Tm := .rop .and (.lit 7) (.rop .mul (.lit (-1)) (.var 10))
  let left : Tm := .rop .add (.var 12) (.rop .mul (.lit (-1)) pad)
  obtain ⟨out, aLive, aMem⟩ := observe_reg_only
    (values := [(2, .var 2), (8, .var 8), (9, left), (10, pad), (11, .var 11),
      (14, .var 14), (18, .var 18)])
    countCheck pc live (by decide +kernel) (by decide +kernel) calcLead
  let lead := ((7 : Word) &&& ((-1 : Word) * dst)).toNat
  have reasonable : lead < 8 := by
    unfold lead
    rw [BitVec.toNat_and]
    have h := (Nat.and_le_left : (7 : Word).toNat &&& (((-1 : Word) * dst).toNat) ≤ (7 : Word).toNat)
    exact Nat.lt_of_le_of_lt h (by decide)
  have padWord : ((7 : Word) &&& ((-1 : Word) * dst)) = BitVec.ofNat 64 lead := by
    unfold lead
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have a0 := out 10 pad (by simp)
  change a.integer.reg 10 = (7 : Word) &&& ((-1 : Word) * s.integer.reg 10) at a0
  rw [dstReg, padWord] at a0
  have a9 := out 9 left (by simp)
  change a.integer.reg 9 = s.integer.reg 12 +
    (-1 : Word) * ((7 : Word) &&& ((-1 : Word) * s.integer.reg 10)) at a9
  have unit : (1 : Word) * BitVec.ofNat 64 lead = BitVec.ofNat 64 lead := BitVec.one_mul _
  rw [dstReg, padWord, count, BitVec.neg_mul, unit, ← BitVec.sub_eq_add_neg] at a9
  have val : a.integer.reg 9 = BitVec.ofNat 64 (n-lead) :=
    a9.trans (BitVec.ofNat_sub_ofNat_of_le (w := 64) n lead (by omega) (by omega))
  have aLeft : (a.integer.reg 9).toNat = n - lead := by
    rw [val, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have a2 : a.integer.reg 2 = s.integer.reg 2 := out 2 (.var 2) (by simp)
  have a8 : a.integer.reg 8 = src := (out 8 (.var 8) (by simp)).trans srcKeep
  have a11 : a.integer.reg 11 = src := (out 11 (.var 11) (by simp)).trans srcReg
  have a14 : a.integer.reg 14 = dst := (out 14 (.var 14) (by simp)).trans dstCursor
  have a18 : a.integer.reg 18 = dst := (out 18 (.var 18) (by simp)).trans dstKeep
  obtain ⟨b, choose, suffix⟩ := take_region_step rest (bodyAt aPc (by decide +kernel) (by decide))
  have taken := branch_step (raw := (.compressed, 0xc53d)) (op := .beq) (r := 10) (q := 0)
    (off := 110) image aPc (by decide +kernel) (by decide) (by decide) choose
  by_cases zeroLead : lead = 0
  · have bPc : b.integer.pc = 0xc9ab8 := by rw [taken, State.setPc, a0, zeroLead]; rfl
    have bLive : b.integer.exit = none := by rw [taken, State.setPc_exit]; exact aLive
    have check : checked img.fetch 0xc9aba memcpyNoLead = true :=
      checks_both image (by decide +kernel) (by decide +kernel)
    obtain ⟨c, cPc, move, path⟩ := replay_region check bPc (by decide +kernel)
      (bodyCoversRows (by decide +kernel)) suffix
    obtain ⟨cOut, cLive, cMem⟩ := observe_reg_only
      (values := [(2, .var 2), (8, .var 8), (9, .var 9), (19, .var 18)]) check bPc bLive
      (by decide +kernel) (by decide +kernel) move
    obtain ⟨u, jump, next⟩ := take_region_step path (bodyAt cPc (by decide +kernel) (by decide))
    have landed := direct_jump (word := 0xb775) (off := -84) (to := 0xc9a66)
      image cPc (by decide +kernel) (by decide) (by decide) (by decide) (by decide) jump
    refine ⟨u, lead, reasonable, by rw [landed]; rfl, ?_, ?_, ?_, ?_, ?_, ?_, next⟩
    · rw [landed, State.setPc_exit]; exact cLive
    · have saved : c.integer.reg 2 = b.integer.reg 2 := cOut 2 (.var 2) (by simp)
      rw [landed, State.setPc_reg, saved, taken, State.setPc_reg, a2]
    · have saved : c.integer.reg 8 = b.integer.reg 8 := cOut 8 (.var 8) (by simp)
      rw [landed, State.setPc_reg, saved, taken, State.setPc_reg, a8, zeroLead]
      exact (BitVec.add_zero _).symm
    · have saved : c.integer.reg 9 = b.integer.reg 9 := cOut 9 (.var 9) (by simp)
      rw [landed, State.setPc_reg, saved, taken, State.setPc_reg, aLeft]
    · have saved : c.integer.reg 19 = b.integer.reg 18 := cOut 19 (.var 18) (by simp)
      rw [landed, State.setPc_reg, saved, taken, State.setPc_reg, a18, zeroLead]
      exact (BitVec.add_zero _).symm
    · intro x _
      rw [landed, State.setPc_mem, cMem, taken, State.setPc_mem, aMem]
  · have nz : a.integer.reg 10 ≠ 0 := by
      rw [a0]
      intro z
      have eq := congrArg BitVec.toNat z
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at eq
      exact zeroLead eq
    have bPc : b.integer.pc = 0xc9a4c := by
      rw [taken]
      simp only [State.setPc, evalBr, State.reg_zero, beq_eq_false_iff_ne.mpr nz,
        Bool.false_eq_true, ite_false]
      rfl
    have bLive : b.integer.exit = none := by rw [taken, State.setPc_exit]; exact aLive
    have check : checked img.fetch 0xc9a52 memcpyLeadInit = true :=
      checks_both image (by decide +kernel) (by decide +kernel)
    obtain ⟨c, cPc, setup, tail⟩ := replay_region check bPc (by decide +kernel)
      (bodyCoversRows (by decide +kernel)) suffix
    let limit : Tm := .rop .add (.var 10) (.var 18)
    obtain ⟨cOut, _, cMem⟩ := observe_reg_only
      (values := [(2, .var 2), (9, .var 9), (10, .var 10), (11, .var 11), (14, .var 14), (19, limit)])
      check bPc bLive (by decide +kernel) (by decide +kernel) setup
    have c14 := cOut 14 (.var 14) (by simp)
    change c.integer.reg 14 = b.integer.reg 14 at c14
    rw [taken, State.setPc_reg, a14] at c14
    have c19 := cOut 19 limit (by simp)
    change c.integer.reg 19 = b.integer.reg 10 + b.integer.reg 18 at c19
    rw [taken, State.setPc_reg, State.setPc_reg, a0, a18, BitVec.add_comm] at c19
    have start : Person.Program.Tensor.EvalFrame.MemcpyPeelAt dst lead 0 c.integer :=
      ⟨cPc, by simpa using c14, c19, Nat.pos_of_ne_zero zeroLead⟩
    have coverPeel (k : RV64Mixed.State) (h : Person.Program.Tensor.EvalFrame.MemcpyPeelPC k) : MemcpyBodyPC k :=
      bodyCoversRows (rows := [
        ⟨0xc9a52, (.ordinary, 0)⟩, ⟨0xc9a56, (.compressed, 0)⟩, ⟨0xc9a58, (.compressed, 0)⟩,
        ⟨0xc9a5a, (.ordinary, 0)⟩, ⟨0xc9a5e, (.ordinary, 0)⟩])
        (by decide +kernel) k h
    obtain ⟨d, copy, after⟩ := split_run coverPeel tail
    obtain ⟨dPc, writes⟩ := Person.Program.Tensor.EvalFrame.memcpy_peel_run image (by omega) start copy
    have frame := Person.Program.Tensor.EvalFrame.memcpy_hardware_frame image writes
    have keeps := memcpy_peel_keeps image copy
    have dLive : d.integer.exit = none := by
      obtain ⟨_, step, _⟩ := take_region_step after (bodyAt dPc (by decide +kernel) (by decide))
      cases step with | exec _ _ alive _ _ => exact alive
    have checkEnd : checked img.fetch 0xc9a66 memcpyLeadDone = true :=
      checks_both image (by decide +kernel) (by decide +kernel)
    obtain ⟨u, done, finish, next⟩ := replay_region checkEnd dPc (by decide +kernel)
      (bodyCoversRows (by decide +kernel)) after
    let source : Tm := .rop .add (.var 10) (.var 11)
    obtain ⟨uOut, uLive, uMem⟩ := observe_reg_only
      (values := [(2, .var 2), (8, source), (9, .var 9), (19, .var 19)])
      checkEnd dPc dLive (by decide +kernel) (by decide +kernel) finish
    have u2 := uOut 2 (.var 2) (by simp)
    have u8 := uOut 8 source (by simp)
    have u9 := uOut 9 (.var 9) (by simp)
    have u19 := uOut 19 (.var 19) (by simp)
    change u.integer.reg 2 = d.integer.reg 2 at u2
    change u.integer.reg 8 = d.integer.reg 10 + d.integer.reg 11 at u8
    change u.integer.reg 9 = d.integer.reg 9 at u9
    change u.integer.reg 19 = d.integer.reg 19 at u19
    have c2 : c.integer.reg 2 = b.integer.reg 2 := cOut 2 (.var 2) (by simp)
    have c9 : c.integer.reg 9 = b.integer.reg 9 := cOut 9 (.var 9) (by simp)
    have c0 : c.integer.reg 10 = b.integer.reg 10 := cOut 10 (.var 10) (by simp)
    have c11 : c.integer.reg 11 = b.integer.reg 11 := cOut 11 (.var 11) (by simp)
    refine ⟨u, lead, reasonable, done, uLive, ?_, ?_, ?_, ?_, ?_, next⟩
    · rw [u2, keeps 2 (by decide), c2, taken, State.setPc_reg, a2]
    · rw [u8, keeps 10 (by decide), keeps 11 (by decide), c0, c11, taken,
        State.setPc_reg, State.setPc_reg, a0, a11, BitVec.add_comm]
    · rw [u9, keeps 9 (by decide), c9, taken, State.setPc_reg, aLeft]
    · rw [u19, keeps 19 (by decide), c19]
    · intro x outside
      rw [uMem, frame x (by omega), cMem, taken, State.setPc_mem, aMem]

#print axioms memcpy_lead

/-- The linked libc copy preserves the bytes outside its exact requested
destination and 48-byte scratch frame. The protected table hypothesis
binds the aligned helper's runtime dispatch to immutable ELF bytes. -/
theorem libc_memcpy_contract {img : RV64Mixed.Image} {P : Perm} {s t : RV64Mixed.State}
    (image : img = Person.Orig.imgL ∨ img = Person.ConvHot.imgR)
    (pc : s.integer.pc = 0xc9a28) (live : s.integer.exit = none)
    (table : ∀ j < 32,
      let x := (0x7d460 : Word) + BitVec.ofNat 64 j
      s.integer.mem x = (Person.Orig.elfL.byte x).getD 0 ∧
      48 ≤ (x - (s.integer.reg 2 - 48)).toNat ∧
      (s.integer.reg 12).toNat ≤ (x - s.integer.reg 10).toNat)
    (run : Core.Run (RV64Mixed.Step img P) MemcpyBodyPC s t) :
    t.integer.pc = 0xc9ab0 ∧ t.integer.reg 2 = s.integer.reg 2 ∧
      (∀ x, ¬ Person.Program.Tensor.EvalFrame.memcpyWriteFootprint s.integer x → t.integer.mem x = s.integer.mem x) ∧
      ((∀ i < 8, (s.integer.reg 12).toNat ≤
          (s.integer.reg 2 - 8 + BitVec.ofNat 64 i - s.integer.reg 10).toNat) →
        t.integer.reg 1 = s.integer.reg 1) := by
  let n := (s.integer.reg 12).toNat
  have finite : n < 2^64 := (s.integer.reg 12).isLt
  have view : s.integer.reg 12 = BitVec.ofNat 64 n := by
    unfold n
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have check : checked img.fetch 0xc9a3c memcpyPush = true :=
    checks_both image (by decide +kernel) (by decide +kernel)
  obtain ⟨a, aPc, push, rest⟩ := replay_region check pc (by decide +kernel)
    (bodyCoversRows (by decide +kernel)) run
  obtain ⟨a2, a8, a10, a11, a12, a14, a15, a18, aLive, aLink, aMem⟩ := memcpy_push image pc live push
  obtain ⟨b, choose, tail⟩ := take_region_step rest (bodyAt aPc (by decide +kernel) (by decide))
  have branch := branch_step (raw := (.ordinary, 0x04c7f463)) (op := .bgeu) (r := 15) (q := 12)
    (off := 72) image aPc (by decide +kernel) (by decide) (by decide) choose
  have bLive : b.integer.exit = none := by rw [branch, State.setPc_exit]; exact aLive
  have b2 : b.integer.reg 2 = s.integer.reg 2 - 48 := by rw [branch, State.setPc_reg, a2]
  have b8 : b.integer.reg 8 = s.integer.reg 11 := by rw [branch, State.setPc_reg, a8]
  have b10 : b.integer.reg 10 = s.integer.reg 10 := by rw [branch, State.setPc_reg, a10]
  have b11 : b.integer.reg 11 = s.integer.reg 11 := by rw [branch, State.setPc_reg, a11]
  have b12 : b.integer.reg 12 = BitVec.ofNat 64 n := by rw [branch, State.setPc_reg, a12, view]
  have b14 : b.integer.reg 14 = s.integer.reg 10 := by rw [branch, State.setPc_reg, a14]
  have b18 : b.integer.reg 18 = s.integer.reg 10 := by rw [branch, State.setPc_reg, a18]
  have bMem : ∀ x, 48 ≤ (x - (s.integer.reg 2 - 48)).toNat →
      b.integer.mem x = s.integer.mem x := by
    intro x h
    rw [branch, State.setPc_mem, aMem x h]
  have outsideFrame (x : Word) (outside : ¬ Person.Program.Tensor.EvalFrame.memcpyWriteFootprint s.integer x) :
      48 ≤ (x - (s.integer.reg 2 - 48)).toNat ∧ n ≤ (x - s.integer.reg 10).toNat :=
    ⟨Nat.le_of_not_gt (outside ∘ Or.inl), Nat.le_of_not_gt (outside ∘ Or.inr)⟩
  have saved : loadVal .ld b.integer.mem (s.integer.reg 2 - 8) = s.integer.reg 1 := by
    rw [branch, State.setPc_mem]
    exact aLink
  have saveAddress : b.integer.reg 2 + 40 = s.integer.reg 2 - 8 := by
    rw [b2, BitVec.sub_eq_add_neg, BitVec.add_assoc,
      show -(48 : Word) + 40 = -(8 : Word) by decide]
    exact (BitVec.sub_eq_add_neg _ _).symm
  have restoreLink (read : t.integer.reg 1 = loadVal .ld t.integer.mem (s.integer.reg 2 - 8))
      (preserved : ∀ x, n ≤ (x - s.integer.reg 10).toNat → t.integer.mem x = b.integer.mem x)
      (separate : ∀ i < 8, n ≤ (s.integer.reg 2 - 8 + BitVec.ofNat 64 i - s.integer.reg 10).toNat) :
      t.integer.reg 1 = s.integer.reg 1 := by
    rw [read, ← saved]
    exact loadVal_congr .ld (readLE_congr fun i hi => preserved _ (separate i hi))
  have needs : (15 : Word).ult (s.integer.reg 12) = decide (15 < n) := rfl
  by_cases small : n ≤ 15
  · have bPc : b.integer.pc = 0xc9a84 := by
      rw [branch, State.setPc, a15, a12]
      simp only [evalBr, needs, decide_eq_false (Nat.not_lt_of_ge small), Bool.not_false, ite_true]
      rfl
    obtain ⟨done, sp, link, frame⟩ := memcpy_tail_finish image bPc bLive b14 b8 b12 finite tail
    refine ⟨done, by rw [sp, b2, BitVec.sub_add_cancel], ?_, restoreLink (by rwa [saveAddress] at link) frame⟩
    intro x outside
    obtain ⟨stack, dest⟩ := outsideFrame x outside
    rw [frame x dest, bMem x stack]
  · have large : 15 < n := by omega
    have bPc : b.integer.pc = 0xc9a40 := by
      rw [branch, State.setPc, a15, a12]
      simp only [evalBr, needs, decide_eq_true large, Bool.not_true, Bool.false_eq_true, ite_false]
      rfl
    obtain ⟨u, lead, leadLt, uPc, uLive, u2, u8, u9, u19, front, after⟩ :=
      memcpy_lead image bPc bLive b10 b11 b18 b14 b8 b12 large finite tail
    have tableAtCall : ∀ j < 32, u.integer.mem (0x7d460 + BitVec.ofNat 64 j) =
        (Person.Orig.elfL.byte (0x7d460 + BitVec.ofNat 64 j)).getD 0 := by
      intro j bound
      obtain ⟨initial, offStack, offDst⟩ := table j bound
      rw [front _ (by omega), bMem _ offStack, initial]
    obtain ⟨done, sp, link, back⟩ := memcpy_words_to_tail image uPc uLive u19 u8 u9
      (by omega) (by omega) tableAtCall after
    have preserve (x : Word) (dest : n ≤ (x - s.integer.reg 10).toNat) :
        t.integer.mem x = b.integer.mem x := by
      have tailOutside : n-lead ≤ (x - (s.integer.reg 10 + BitVec.ofNat 64 lead)).toNat :=
        limitWord (bound := n) (by omega) finite dest
      rw [back x tailOutside, front x (by omega)]
    rw [u2, saveAddress] at link
    refine ⟨done, by rw [sp, u2, b2, BitVec.sub_add_cancel], ?_, restoreLink link preserve⟩
    intro x outside
    obtain ⟨stack, dest⟩ := outsideFrame x outside
    rw [preserve x dest, bMem x stack]

theorem libc_memcpy_frame {img : RV64Mixed.Image} {P : Perm} {s t : RV64Mixed.State}
    (image : img = Person.Orig.imgL ∨ img = Person.ConvHot.imgR)
    (pc : s.integer.pc = 0xc9a28) (live : s.integer.exit = none)
    (table : ∀ j < 32,
      let x := (0x7d460 : Word) + BitVec.ofNat 64 j
      s.integer.mem x = (Person.Orig.elfL.byte x).getD 0 ∧
      48 ≤ (x - (s.integer.reg 2 - 48)).toNat ∧
      (s.integer.reg 12).toNat ≤ (x - s.integer.reg 10).toNat)
    (run : Core.Run (RV64Mixed.Step img P) MemcpyBodyPC s t) :
    t.integer.pc = 0xc9ab0 ∧ t.integer.reg 2 = s.integer.reg 2 ∧
      ∀ x, ¬ Person.Program.Tensor.EvalFrame.memcpyWriteFootprint s.integer x → t.integer.mem x = s.integer.mem x := by
  obtain ⟨done, sp, frame, _⟩ := libc_memcpy_contract image pc live table run
  exact ⟨done, sp, frame⟩

theorem libc_memcpy_process_frame {OS : Type} {img : RV64Mixed.Image}
    {perm : OS → Perm} {exec : OS → Word → RV64Mixed.Width → Prop}
    {syscall : OS → State → LinuxProcess.Outcome OS → Prop} {s t : LinuxProcess.Config OS}
    (image : img = Person.Orig.imgL ∨ img = Person.ConvHot.imgR)
    (pc : s.cpu.integer.pc = 0xc9a28) (live : s.cpu.integer.exit = none)
    (table : ∀ j < 32,
      let x := (0x7d460 : Word) + BitVec.ofNat 64 j
      s.cpu.integer.mem x = (Person.Orig.elfL.byte x).getD 0 ∧
      48 ≤ (x - (s.cpu.integer.reg 2 - 48)).toNat ∧
      (s.cpu.integer.reg 12).toNat ≤ (x - s.cpu.integer.reg 10).toNat)
    (run : Core.Run (LinuxProcess.Next (LinuxProcess.Step img perm exec syscall))
      (fun c => MemcpyBodyPC c.cpu) s t) :
    t.cpu.integer.pc = 0xc9ab0 ∧ t.cpu.integer.reg 2 = s.cpu.integer.reg 2 ∧
      ∀ x, ¬ Person.Program.Tensor.EvalFrame.memcpyWriteFootprint s.cpu.integer x →
        t.cpu.integer.mem x = s.cpu.integer.mem x :=
  libc_memcpy_frame image pc live table (memcpy_process_run image supportsBody run)


#print axioms libc_memcpy_process_frame
set_option maxHeartbeats 75000

/-- A permission-checked GetTensorShape copy reaches libc's real return
with the stack restored and the ConvEval save window intact. -/
theorem shape_memcpy_window_of_run {OS : Type} {img : RV64Mixed.Image}
    {perm : OS → Perm} {exec : OS → Word → RV64Mixed.Width → Prop}
    {syscall : OS → State → LinuxProcess.Outcome OS → Prop}
    {s : State} {entry done : LinuxProcess.Config OS} {offset : Nat}
    (image : img = Person.Orig.imgL ∨ img = Person.ConvHot.imgR)
    (prepared : Person.Program.Caller.Provenance.ShapeMemcpyEntry s entry.cpu.integer)
    (output : s.reg 10 = s.reg 2 + BitVec.ofNat 64 offset)
    (length : offset + 4 + (entry.cpu.integer.reg 12).toNat ≤ 304)
    (table : ∀ j < 32,
      let x := (0x7d460 : Word) + BitVec.ofNat 64 j
      entry.cpu.integer.mem x = (Person.Orig.elfL.byte x).getD 0 ∧
      48 ≤ (x - (entry.cpu.integer.reg 2 - 48)).toNat ∧
      (entry.cpu.integer.reg 12).toNat ≤ (x - entry.cpu.integer.reg 10).toNat)
    (run : Core.Run (LinuxProcess.Next (LinuxProcess.Step img perm exec syscall))
      (fun c => MemcpyBodyPC c.cpu) entry done) :
    done.cpu.integer.pc = 0xc9ab0 ∧ done.cpu.integer.reg 2 = s.reg 2 - 16 ∧
      ∀ i < 16, done.cpu.integer.mem (s.reg 2 + 304 + BitVec.ofNat 64 i) =
        s.mem (s.reg 2 + 304 + BitVec.ofNat 64 i) := by
  obtain ⟨pc, sp, frame⟩ := libc_memcpy_process_frame image prepared.pc prepared.live table run
  refine ⟨pc, sp.trans prepared.sp, ?_⟩
  intro i hi
  let x := s.reg 2 + 304 + BitVec.ofNat 64 i
  have index : (BitVec.ofNat 64 i).toNat = i := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2 ^ 64)]
  have off : (BitVec.ofNat 64 offset).toNat = offset := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : offset < 2 ^ 64)]
  have untouched : ¬ Person.Program.Tensor.EvalFrame.memcpyWriteFootprint entry.cpu.integer x := by
    unfold Person.Program.Tensor.EvalFrame.memcpyWriteFootprint
    rw [prepared.sp, prepared.dst, output]
    unfold x
    intro footprint
    rcases footprint with stack | record
    · bv_omega
    · bv_omega
  refine (frame x untouched).trans (prepared.mem x ?_ ?_)
  · unfold x
    bv_omega
  · rw [output]
    unfold x
    bv_omega

#print axioms shape_memcpy_window_of_run


/-- The actual shape copy returns to GetTensorShape's linked continuation,
after restoring its stack and preserving ConvEval's saved caller registers. -/
theorem shape_memcpy_return_of_run {OS : Type} {img : RV64Mixed.Image}
    {perm : OS → Perm} {exec : OS → Word → RV64Mixed.Width → Prop}
    {syscall : OS → State → LinuxProcess.Outcome OS → Prop}
    {s : State} {entry done resumed : LinuxProcess.Config OS} {offset : Nat}
    (image : img = Person.Orig.imgL ∨ img = Person.ConvHot.imgR)
    (prepared : Person.Program.Caller.Provenance.ShapeMemcpyEntry s entry.cpu.integer)
    (output : s.reg 10 = s.reg 2 + BitVec.ofNat 64 offset)
    (length : offset + 4 + (entry.cpu.integer.reg 12).toNat ≤ 304)
    (table : ∀ j < 32,
      let x := (0x7d460 : Word) + BitVec.ofNat 64 j
      entry.cpu.integer.mem x = (Person.Orig.elfL.byte x).getD 0 ∧
      48 ≤ (x - (entry.cpu.integer.reg 2 - 48)).toNat ∧
      (entry.cpu.integer.reg 12).toNat ≤ (x - entry.cpu.integer.reg 10).toNat)
    (run : Core.Run (LinuxProcess.Next (LinuxProcess.Step img perm exec syscall))
      (fun c => MemcpyBodyPC c.cpu) entry done)
    (returnStep : LinuxProcess.Next (LinuxProcess.Step img perm exec syscall) done resumed) :
    resumed.cpu.integer.pc = 0x909f8 ∧ resumed.cpu.integer.exit = none ∧
      resumed.cpu.integer.reg 2 = s.reg 2 - 16 ∧
      loadVal .ld resumed.cpu.integer.mem (s.reg 2 - 8) = s.reg 1 ∧
      (∀ i < 16, resumed.cpu.integer.mem (s.reg 2 + 304 + BitVec.ofNat 64 i) =
        s.mem (s.reg 2 + 304 + BitVec.ofNat 64 i)) ∧
      (∀ x, 64 ≤ (x - (s.reg 2 - 64)).toNat →
        4 + (entry.cpu.integer.reg 12).toNat ≤ (x - s.reg 10).toNat →
        resumed.cpu.integer.mem x = s.mem x) := by
  obtain ⟨pc, _, footprint, saved⟩ := libc_memcpy_contract image prepared.pc prepared.live table
    (memcpy_process_run image supportsBody run)
  have separate : ∀ i < 8, (entry.cpu.integer.reg 12).toNat ≤
      (entry.cpu.integer.reg 2 - 8 + BitVec.ofNat 64 i - entry.cpu.integer.reg 10).toNat := by
    intro i hi
    have index : (BitVec.ofNat 64 i).toNat = i := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2^64)]
    have off : (BitVec.ofNat 64 offset).toNat = offset := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : offset < 2^64)]
    rw [prepared.sp, prepared.dst, output]
    bv_omega
  have link := (saved separate).trans prepared.link
  have retPC : Person.Program.Tensor.EvalFrame.MemcpyPC (0xc9ab0 : Word) :=
    Person.Program.Tensor.EvalFrame.isMemcpyPC_sound (by decide +kernel)
  have atReturn : Person.Program.Tensor.EvalFrame.MemcpyPC done.cpu.integer.pc := pc.symm ▸ retPC
  have step := Person.Program.Tensor.EvalFrame.memcpy_hardware image atReturn returnStep
  have next : resumed.cpu.integer = done.cpu.integer.setPc 0x909f8 :=
    helper_return image (Or.inr (Or.inr pc)) link
    (by decide) (by decide) step
  have sameMem : resumed.cpu.integer.mem = done.cpu.integer.mem := by
    simpa only [State.setPc_mem] using (congrArg State.mem next)
  have sameSp : resumed.cpu.integer.reg 2 = done.cpu.integer.reg 2 := by
    simpa only [State.setPc_reg] using (congrArg (fun x : State => x.reg 2) next)
  obtain ⟨_, sp, savedWindow⟩ := shape_memcpy_window_of_run image prepared output length table run
  refine ⟨congrArg State.pc next, ?_, sameSp.trans sp, ?_, ?_, ?_⟩
  · have inherited : resumed.cpu.integer.exit = done.cpu.integer.exit := by
      simpa only [State.setPc_exit] using (congrArg State.exit next)
    rw [inherited]
    cases step with | exec _ _ alive _ _ => exact alive
  · have full (i : Nat) (hi : i < 8) :
        4 ≤ (s.reg 2 - 8 + BitVec.ofNat 64 i - s.reg 10).toNat ∧
        ¬ Person.Program.Tensor.EvalFrame.memcpyWriteFootprint entry.cpu.integer (s.reg 2 - 8 + BitVec.ofNat 64 i) := by
      have index : (BitVec.ofNat 64 i).toNat = i := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2^64)]
      have off : (BitVec.ofNat 64 offset).toNat = offset := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : offset < 2^64)]
      unfold Person.Program.Tensor.EvalFrame.memcpyWriteFootprint
      rw [prepared.sp, prepared.dst, output]
      exact ⟨by bv_omega, by intro h; rcases h with h | h <;> bv_omega⟩
    have eqRead : loadVal .ld done.cpu.integer.mem (s.reg 2 - 8) =
        loadVal .ld entry.cpu.integer.mem (s.reg 2 - 8) :=
      loadVal_congr .ld (readLE_congr fun i hi => footprint _ (full i hi).2)
    exact (congrArg (fun m => loadVal .ld m (s.reg 2 - 8)) sameMem).trans
      (eqRead.trans (prepared.savedLink (fun i hi => (full i hi).1)))
  · intro i hi
    exact (congrFun sameMem (s.reg 2 + 304 + BitVec.ofNat 64 i)).trans (savedWindow i hi)
  · intro x offStack offOutput
    have callerScratch : 16 ≤ (x - (s.reg 2 - 16)).toNat := by
      have base : s.reg 2 - 16 = (s.reg 2 - 64) + BitVec.ofNat 64 48 := by bv_omega
      rw [base]
      exact limitWord (index := 48) (size := 16) (bound := 64) (by decide) (by decide) offStack
    have nestedScratch : entry.cpu.integer.reg 2 - 48 = s.reg 2 - 64 :=
      (congrArg (· - (48 : Word)) prepared.sp).trans (BitVec.sub_sub _ _ _)
    have callerRecord : (entry.cpu.integer.reg 12).toNat ≤ (x - entry.cpu.integer.reg 10).toNat := by
      rw [prepared.dst]
      exact limitWord (index := 4) (size := (entry.cpu.integer.reg 12).toNat)
        (bound := 4 + (entry.cpu.integer.reg 12).toNat) (by omega) (by omega) offOutput
    have outside : ¬ Person.Program.Tensor.EvalFrame.memcpyWriteFootprint entry.cpu.integer x := by
      unfold Person.Program.Tensor.EvalFrame.memcpyWriteFootprint
      rw [nestedScratch]
      intro h
      rcases h with h | h <;> omega
    exact (congrFun sameMem x).trans
      ((footprint x outside).trans (prepared.mem x callerScratch (by omega)))

#print axioms shape_memcpy_return_of_run

/-- Typed call capabilities discharge separation from the immutable dispatch
table when the stack and copy destination are writable and that table is
read-only in the current process mapping. -/
theorem wordcopy_table_of_permissions {P : Perm} {s : State}
    (initial : ∀ j < 32,
      let x := (0x7d460 : Word) + BitVec.ofNat 64 j
      s.mem x = (Person.Orig.elfL.byte x).getD 0)
    (readOnly : ∀ j < 32, ¬ P.writable ((0x7d460 : Word) + BitVec.ofNat 64 j))
    (scratch : P.canWrite (s.reg 2 - 48) 48)
    (destination : P.canWrite (s.reg 10) (s.reg 12).toNat) :
    ∀ j < 32,
      let x := (0x7d460 : Word) + BitVec.ofNat 64 j
      s.mem x = (Person.Orig.elfL.byte x).getD 0 ∧
      48 ≤ (x - (s.reg 2 - 48)).toNat ∧ (s.reg 12).toNat ≤ (x - s.reg 10).toNat := by
  intro j hj
  let x := (0x7d460 : Word) + BitVec.ofNat 64 j
  have outside (a : Word) (len : Nat) (writes : P.canWrite a len) :
      len ≤ (x - a).toNat := by
    apply Nat.le_of_not_gt
    intro smaller
    have byte : P.writable (a + BitVec.ofNat 64 (x-a).toNat) := writes _ smaller
    have atByte : a + BitVec.ofNat 64 (x - a).toNat = x := by
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
      bv_omega
    rw [atByte] at byte
    exact readOnly j hj byte
  exact ⟨initial j hj, outside _ _ scratch, outside _ _ destination⟩

#print axioms wordcopy_table_of_permissions

private def shapeResume : List Row :=
  [⟨0x909f8, (.ordinary, 0x00813083)⟩, ⟨0x909fc, (.ordinary, 0x01010113)⟩]

def ShapeResumePC (s : RV64Mixed.State) : Prop := s.integer.pc ∈ shapeResume.map Row.pc

private theorem shape_no_syscall {img : RV64Mixed.Image} {s : RV64Mixed.State}
    (image : img = Person.Orig.imgL ∨ img = Person.ConvHot.imgR)
    (inside : s.integer.pc ∈ shapeResume.map Row.pc) :
    img.fetch s.integer.pc ≠ some (.ordinary, 0x00000073) := by
  have plan : checked img.fetch 0x90a00 shapeResume = true :=
    checks_both image (by decide +kernel) (by decide +kernel)
  have pc : s.integer.pc = 0x909f8 ∨ s.integer.pc = 0x909fc := by
    simpa [shapeResume] using inside
  simp only [shapeResume, checked, Bool.and_eq_true, beq_iff_eq] at plan
  rcases pc with pc | pc
  · rw [pc, plan.1.1]
    decide
  · rw [pc, plan.2.1.1]
    decide

private theorem shape_prefix_hw {OS : Type} {img : RV64Mixed.Image}
    {perm : OS → Perm} {exec : OS → Word → RV64Mixed.Width → Prop}
    {syscall : OS → State → LinuxProcess.Outcome OS → Prop} {s t : LinuxProcess.Config OS}
    (image : img = Person.Orig.imgL ∨ img = Person.ConvHot.imgR)
    (run : Core.Run (LinuxProcess.Next (LinuxProcess.Step img perm exec syscall))
      (fun c => ShapeResumePC c.cpu) s t) :
    RegionRun img Perm.top shapeResume s.cpu t.cpu := by
  induction run with
  | done outside => exact .done outside
  | step inside edge _ ih =>
    exact .step inside (LinuxProcess.hardware_projection (shape_no_syscall image inside) edge).1 ih

private theorem shape_return_step {img : RV64Mixed.Image} {P : Perm} {s t : RV64Mixed.State}
    {link : Word}
    (image : img = Person.Orig.imgL ∨ img = Person.ConvHot.imgR)
    (here : s.integer.pc = 0x90a00 ∨ s.integer.pc = 0x90a10)
    (ra : s.integer.reg 1 = link)
    (linkOk : aligned link 2) (even : link &&& ~~~1 = link)
    (step : RV64Mixed.Step img P s t) :
    t.integer = s.integer.setPc link := by
  have old : Person.Orig.imgL.fetch s.integer.pc = some (.ordinary, 0x00008067) := by
    rw [Person.Orig.fetchL]
    rcases here with eq | eq <;> rw [eq] <;> decide +kernel
  have zones : ¬ Person.ConvHot.Dc.mem s.integer.pc ∧ ¬ Person.ConvHot.Dq.mem s.integer.pc := by
    rcases here with eq | eq <;> rw [eq] <;> decide
  have bound : img.fetch s.integer.pc = some (.ordinary, 0x00008067) := by
    rcases image with rfl | rfl
    · exact old
    · exact (Person.ConvHot.hfetch _ zones.1 zones.2).symm.trans old
  have decoded : RV64Mixed.decodeFetched (.ordinary, 0x00008067) = some (.integer (.jalr 0 1 0)) := by decide
  have effect := execInteger_of_bound bound decoded step
  simp only [RV64Mixed.execInteger, ra, RV64.Lower.setReg_zero] at effect
  change (if aligned ((link + (0 : Word)) &&& ~~~1) 2
    then some (s.integer.setPc ((link + (0 : Word)) &&& ~~~1)) else none) = some t.integer at effect
  have zero : link + (0 : Word) = link := BitVec.add_zero _
  rw [zero, even, ite_eq_left linkOk] at effect
  exact (Option.some.inj effect).symm

private theorem shape_epilogue_endpoint {OS : Type} {img : RV64Mixed.Image}
    {perm : OS → Perm} {exec : OS → Word → RV64Mixed.Width → Prop}
    {syscall : OS → State → LinuxProcess.Outcome OS → Prop}
    {s done : LinuxProcess.Config OS} {link : Word}
    (image : img = Person.Orig.imgL ∨ img = Person.ConvHot.imgR)
    (pc : s.cpu.integer.pc = 0x909f8)
    (saved : loadVal .ld s.cpu.integer.mem (s.cpu.integer.reg 2 + 8) = link)
    (run : Core.Run (LinuxProcess.Next (LinuxProcess.Step img perm exec syscall))
      (fun c => ShapeResumePC c.cpu) s done) :
    done.cpu.integer.pc = 0x90a00 ∧ done.cpu.integer.reg 1 = link ∧
      done.cpu.integer.reg 2 = s.cpu.integer.reg 2 + 16 ∧ done.cpu.integer.mem = s.cpu.integer.mem := by
  have entry : ShapeResumePC s.cpu := by
    unfold ShapeResumePC
    rw [pc]
    decide +kernel
  have initial := shape_prefix_hw image run
  obtain ⟨a, load, rest⟩ := take_region_step initial entry
  have aEq : a.integer = (s.cpu.integer.setReg 1 link).setPc 0x909fc := by
    have left : Person.Orig.imgL.fetch s.cpu.integer.pc = some (.ordinary, 0x00813083) := by
      rw [pc, Person.Orig.fetchL]
      decide +kernel
    have fetched : img.fetch s.cpu.integer.pc = some (.ordinary, 0x00813083) := by
      rcases image with rfl | rfl
      · exact left
      · rw [pc] at left ⊢
        exact (Person.ConvHot.hfetch _ (by decide) (by decide)).symm.trans left
    have effect := execInteger_of_bound fetched
      (show RV64Mixed.decodeFetched (.ordinary, 0x00813083) =
        some (.integer (.load .ld 1 2 8)) by decide) load
    simp only [RV64Mixed.execInteger, NoCompiler.exec] at effect
    split at effect
    · rename_i align
      have loaded : loadVal .ld s.cpu.integer.mem (ea s.cpu.integer 2 8) = link := saved
      simp only [Option.map_some, loaded, pc] at effect
      exact (Option.some.inj effect).symm
    · cases effect
  have aPc : a.integer.pc = 0x909fc := by rw [aEq]; rfl
  have inside : ShapeResumePC a := by unfold ShapeResumePC; rw [aPc]; decide +kernel
  obtain ⟨b, pop, tail⟩ := take_region_step rest inside
  have bEq : b.integer = (a.integer.setReg 2 (a.integer.reg 2 + 16)).setPc 0x90a00 := by
    have left : Person.Orig.imgL.fetch a.integer.pc = some (.ordinary, 0x01010113) := by
      rw [aPc, Person.Orig.fetchL]
      decide +kernel
    have fetched : img.fetch a.integer.pc = some (.ordinary, 0x01010113) := by
      rcases image with rfl | rfl
      · exact left
      · rw [aPc] at left ⊢
        exact (Person.ConvHot.hfetch _ (by decide) (by decide)).symm.trans left
    have effect := execInteger_of_bound fetched
      (show RV64Mixed.decodeFetched (.ordinary, 0x01010113) =
        some (.integer (.iop .addi 2 2 16)) by decide) pop
    simp only [RV64Mixed.execInteger, NoCompiler.exec, Option.map_some, aPc] at effect
    exact (Option.some.inj effect).symm
  have bPc : b.integer.pc = 0x90a00 := by rw [bEq]; rfl
  have final : done.cpu = b := ended_run tail (by rw [bPc]; decide +kernel)
  have stop : done.cpu.integer.pc = 0x90a00 := by rw [final, bPc]
  have ra : done.cpu.integer.reg 1 = link := by
    rw [final, bEq, State.setPc_reg, State.reg_setReg_other _ 2 _ 1 (by decide),
      aEq, State.setPc_reg, State.reg_setReg_same _ _ _ (by decide)]
  have sp : done.cpu.integer.reg 2 = s.cpu.integer.reg 2 + 16 := by
    rw [final, bEq, State.setPc_reg, State.reg_setReg_same _ _ _ (by decide),
      aEq, State.setPc_reg, State.reg_setReg_other _ 1 _ 2 (by decide)]
  have mem : done.cpu.integer.mem = s.cpu.integer.mem := by
    rw [final, bEq, State.setPc_mem, State.setReg_mem, aEq, State.setPc_mem, State.setReg_mem]
  exact ⟨stop, ra, sp, mem⟩

/-- Validate GetTensorShape's own epilogue, including restoration of its
caller's exact saved link and its caller's stack pointer. -/
theorem shape_epilogue_of_run {OS : Type} {img : RV64Mixed.Image}
    {perm : OS → Perm} {exec : OS → Word → RV64Mixed.Width → Prop}
    {syscall : OS → State → LinuxProcess.Outcome OS → Prop}
    {s done returned : LinuxProcess.Config OS} {link : Word}
    (image : img = Person.Orig.imgL ∨ img = Person.ConvHot.imgR)
    (pc : s.cpu.integer.pc = 0x909f8) (_live : s.cpu.integer.exit = none)
    (saved : loadVal .ld s.cpu.integer.mem (s.cpu.integer.reg 2 + 8) = link)
    (linkOk : aligned link 2) (even : link &&& ~~~1 = link)
    (run : Core.Run (LinuxProcess.Next (LinuxProcess.Step img perm exec syscall))
      (fun c => ShapeResumePC c.cpu) s done)
    (returnStep : LinuxProcess.Next (LinuxProcess.Step img perm exec syscall) done returned) :
    returned.cpu.integer.pc = link ∧ returned.cpu.integer.exit = none ∧
      returned.cpu.integer.reg 2 = s.cpu.integer.reg 2 + 16 ∧ returned.cpu.integer.mem = s.cpu.integer.mem := by
  obtain ⟨stop, ra, sp, mem⟩ := shape_epilogue_endpoint image pc saved run
  have notSys : img.fetch done.cpu.integer.pc ≠ some (.ordinary, 0x00000073) := by
    have original : Person.Orig.imgL.fetch 0x90a00 = some (.ordinary, 0x00008067) := by
      rw [Person.Orig.fetchL]
      decide +kernel
    rw [stop]
    rcases image with rfl | rfl
    · rw [original]
      decide
    · rw [← Person.ConvHot.hfetch _ (by decide) (by decide), original]
      decide
  have step := (LinuxProcess.hardware_projection notSys returnStep).1
  have next := shape_return_step image (Or.inl stop) ra linkOk even step
  refine ⟨by rw [next]; rfl, ?_, by rw [next, State.setPc_reg, sp], by rw [next, State.setPc_mem, mem]⟩
  rw [next, State.setPc_exit]
  cases step with | exec _ _ alive _ _ => exact alive

#print axioms shape_epilogue_of_run

/-- The linked non-null GetTensorShape path returns to its own caller.
Both nested return edges are actual Linux transitions. -/
theorem shape_copy_and_return {OS : Type} {img : RV64Mixed.Image}
    {perm : OS → Perm} {exec : OS → Word → RV64Mixed.Width → Prop}
    {syscall : OS → State → LinuxProcess.Outcome OS → Prop}
    {s : State} {entry done resumed beforeRet returned : LinuxProcess.Config OS} {offset : Nat}
    (image : img = Person.Orig.imgL ∨ img = Person.ConvHot.imgR)
    (prepared : Person.Program.Caller.Provenance.ShapeMemcpyEntry s entry.cpu.integer)
    (output : s.reg 10 = s.reg 2 + BitVec.ofNat 64 offset)
    (length : offset + 4 + (entry.cpu.integer.reg 12).toNat ≤ 304)
    (table : ∀ j < 32,
      let x := (0x7d460 : Word) + BitVec.ofNat 64 j
      entry.cpu.integer.mem x = (Person.Orig.elfL.byte x).getD 0 ∧
      48 ≤ (x - (entry.cpu.integer.reg 2 - 48)).toNat ∧
      (entry.cpu.integer.reg 12).toNat ≤ (x - entry.cpu.integer.reg 10).toNat)
    (copy : Core.Run (LinuxProcess.Next (LinuxProcess.Step img perm exec syscall))
      (fun c => MemcpyBodyPC c.cpu) entry done)
    (returnCopy : LinuxProcess.Next (LinuxProcess.Step img perm exec syscall) done resumed)
    (restore : Core.Run (LinuxProcess.Next (LinuxProcess.Step img perm exec syscall))
      (fun c => ShapeResumePC c.cpu) resumed beforeRet)
    (returnShape : LinuxProcess.Next (LinuxProcess.Step img perm exec syscall) beforeRet returned)
    (link : aligned (s.reg 1) 2) (unmasked : s.reg 1 &&& ~~~1 = s.reg 1) :
    returned.cpu.integer.pc = s.reg 1 ∧ returned.cpu.integer.exit = none ∧
      Person.Program.Tensor.EvalFrame.KeepsWindow s returned.cpu.integer ∧
      (∀ x, 64 ≤ (x - (s.reg 2 - 64)).toNat →
        4 + (entry.cpu.integer.reg 12).toNat ≤ (x - s.reg 10).toNat →
        returned.cpu.integer.mem x = s.mem x) := by
  obtain ⟨pc, live, stack, sent, window, footprint⟩ :=
    shape_memcpy_return_of_run image prepared output length table copy returnCopy
  have atLink : loadVal .ld resumed.cpu.integer.mem (resumed.cpu.integer.reg 2 + 8) = s.reg 1 := by
    have eq : resumed.cpu.integer.reg 2 + 8 = s.reg 2 - 8 := by
      rw [stack, BitVec.sub_eq_add_neg, BitVec.add_assoc,
        show -(16 : Word) + 8 = -(8 : Word) by decide]
      exact (BitVec.sub_eq_add_neg _ _).symm
    exact (congrArg (loadVal .ld resumed.cpu.integer.mem) eq).trans sent
  obtain ⟨finish, active, sp, mem⟩ := shape_epilogue_of_run image pc live atLink link unmasked restore returnShape
  refine ⟨finish, active, ⟨?_, ?_⟩, ?_⟩
  · rw [sp, stack, BitVec.sub_add_cancel]
  · intro i hi
    rw [mem, window i hi]
  · intro x stack dest
    rw [mem, footprint x stack dest]

theorem shape_length_fits {s t : State} {offset : Nat} {dims count : Word}
    (prepared : Person.Program.Caller.Provenance.ShapeMemcpyEntry s t)
    (pointer : loadVal .ld s.mem (s.reg 11 + 8) = dims)
    (length : loadVal .lw s.mem dims = count)
    (pointerOutside : ∀ i < 8, 8 ≤ (s.reg 11 + 8 + BitVec.ofNat 64 i - (s.reg 2 - 8)).toNat)
    (lengthOutside : ∀ i < 4, 8 ≤ (dims + BitVec.ofNat 64 i - (s.reg 2 - 8)).toNat)
    (rank : count.toNat ≤ 27) (outputOffset : offset ≤ 192) :
    offset + 4 + (t.reg 12).toNat ≤ 304 := by
  rw [prepared.length_of_dims pointer length pointerOutside lengthOutside, BitVec.toNat_mul]
  change offset + 4 + (4 * count.toNat) % 2^64 ≤ 304
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

#print axioms shape_copy_and_return
#print axioms shape_length_fits

/-- The null-tensor or null-dimensions branch has already performed its
zero-size header store and restored the stack at the checked prefix cut. -/
theorem shape_empty_return_effect {OS : Type} {img : RV64Mixed.Image}
    {perm : OS → Perm} {exec : OS → Word → RV64Mixed.Width → Prop}
    {syscall : OS → State → LinuxProcess.Outcome OS → Prop}
    {s : State} {beforeRet returned : LinuxProcess.Config OS} {offset : Nat}
    (image : img = Person.Orig.imgL ∨ img = Person.ConvHot.imgR)
    (prepared : Person.Program.Caller.Provenance.ShapePrep s beforeRet.cpu.integer)
    (pc : beforeRet.cpu.integer.pc = 0x90a10)
    (output : s.reg 10 = s.reg 2 + BitVec.ofNat 64 offset) (size : offset ≤ 192)
    (ret : LinuxProcess.Next (LinuxProcess.Step img perm exec syscall) beforeRet returned)
    (link : aligned (s.reg 1) 2) (unmasked : s.reg 1 &&& ~~~1 = s.reg 1) :
    returned.cpu.integer.pc = s.reg 1 ∧ returned.cpu.integer.exit = none ∧
      Person.Program.Tensor.EvalFrame.KeepsWindow s returned.cpu.integer ∧
      (∀ x, 16 ≤ (x - (s.reg 2 - 16)).toNat →
        4 ≤ (x - s.reg 10).toNat → returned.cpu.integer.mem x = s.mem x) := by
  have header : ∀ i < 8, 4 ≤ (s.reg 2 - 8 + BitVec.ofNat 64 i - s.reg 10).toNat := by
    intro i hi
    have index : (BitVec.ofNat 64 i).toNat = i := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2^64)]
    have off : (BitVec.ofNat 64 offset).toNat = offset := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : offset < 2^64)]
    rw [output]
    bv_omega
  have pins : beforeRet.cpu.integer.reg 1 = s.reg 1 ∧ beforeRet.cpu.integer.reg 2 = s.reg 2 := by
    rcases prepared.next with ⟨_, _, stack, saved⟩ | copying
    · exact ⟨saved header, stack⟩
    · exact False.elim ((by decide : (0x90a10 : Word) ≠ 0x909f4) (pc.symm.trans copying.pc))
  have source : Person.Orig.imgL.fetch 0x90a10 = some (.ordinary, 0x00008067) := by
    rw [Person.Orig.fetchL]
    decide +kernel
  have notSys : img.fetch beforeRet.cpu.integer.pc ≠ some (.ordinary, 0x00000073) := by
    rw [pc]
    rcases image with rfl | rfl
    · rw [source]
      decide
    · rw [← Person.ConvHot.hfetch _ (by decide) (by decide), source]
      decide
  have step := (LinuxProcess.hardware_projection notSys ret).1
  have next := shape_return_step image (Or.inr pc) pins.1 link unmasked step
  refine ⟨by rw [next]; rfl, ?_, ⟨by rw [next, State.setPc_reg, pins.2], ?_⟩, ?_⟩
  · rw [next, State.setPc_exit]
    cases step with | exec _ _ alive _ _ => exact alive
  · intro i hi
    rw [next, State.setPc_mem]
    have index : (BitVec.ofNat 64 i).toNat = i := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2^64)]
    have off : (BitVec.ofNat 64 offset).toNat = offset := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : offset < 2^64)]
    apply prepared.frame
    · bv_omega
    · rw [output]
      bv_omega

  · intro x farStack farOutput
    rw [next, State.setPc_mem]
    exact prepared.frame x farStack farOutput

theorem shape_empty_return_of_run {OS : Type} {img : RV64Mixed.Image}
    {perm : OS → Perm} {exec : OS → Word → RV64Mixed.Width → Prop}
    {syscall : OS → State → LinuxProcess.Outcome OS → Prop}
    {s : State} {beforeRet returned : LinuxProcess.Config OS} {offset : Nat}
    (image : img = Person.Orig.imgL ∨ img = Person.ConvHot.imgR)
    (prepared : Person.Program.Caller.Provenance.ShapePrep s beforeRet.cpu.integer)
    (pc : beforeRet.cpu.integer.pc = 0x90a10)
    (output : s.reg 10 = s.reg 2 + BitVec.ofNat 64 offset) (size : offset ≤ 192)
    (ret : LinuxProcess.Next (LinuxProcess.Step img perm exec syscall) beforeRet returned)
    (link : aligned (s.reg 1) 2) (unmasked : s.reg 1 &&& ~~~1 = s.reg 1) :
    returned.cpu.integer.pc = s.reg 1 ∧ returned.cpu.integer.exit = none ∧
      Person.Program.Tensor.EvalFrame.KeepsWindow s returned.cpu.integer := by
  obtain ⟨done, alive, before, _⟩ :=
    shape_empty_return_effect image prepared pc output size ret link unmasked
  exact ⟨done, alive, before⟩

#print axioms shape_empty_return_of_run

/-- All internal states of GetTensorShape and its single verified libc call.
Returning to a caller outside this domain ends the run immediately. -/
def ShapeCallPC (s : RV64Mixed.State) : Prop :=
  inDom Person.Program.Caller.Plans.ShapeEnter.domain s.integer ∨ s.integer.pc = 0x909f4 ∨
    MemcpyBodyPC s ∨ s.integer.pc = 0xc9ab0 ∨ ShapeResumePC s ∨
    s.integer.pc = 0x90a00 ∨ s.integer.pc = 0x90a10

set_option maxHeartbeats 350000 in
/-- A complete actual GetTensorShape run returns to the linked ConvEval
continuation, preserving its save slots. The runtime heap facts needed for
this are the footprint bound on the shape payload and the readonly libc table. -/
theorem shape_call_effect {OS : Type} {img : RV64Mixed.Image}
    {perm : OS → Perm} {exec : OS → Word → RV64Mixed.Width → Prop}
    {syscall : OS → State → LinuxProcess.Outcome OS → Prop}
    {s t : LinuxProcess.Config OS} {offset : Nat}
    (image : img = Person.Orig.imgL ∨ img = Person.ConvHot.imgR)
    (pc : s.cpu.integer.pc = 0x909c8) (live : s.cpu.integer.exit = none)
    (link : aligned (s.cpu.integer.reg 1) 4)
    (outside : ∀ u : RV64Mixed.State, u.integer.pc = s.cpu.integer.reg 1 → ¬ ShapeCallPC u)
    (output : s.cpu.integer.reg 10 = s.cpu.integer.reg 2 + BitVec.ofNat 64 offset)
    (size : offset ≤ 192)
    (metadata : ∀ u, Person.Program.Caller.Provenance.ShapeMemcpyEntry s.cpu.integer u →
      offset + 4 + (u.reg 12).toNat ≤ 304)
    (table : ∀ u, Person.Program.Caller.Provenance.ShapeMemcpyEntry s.cpu.integer u →
      ∀ j < 32, let x := (0x7d460 : Word) + BitVec.ofNat 64 j
      u.mem x = (Person.Orig.elfL.byte x).getD 0 ∧
      48 ≤ (x - (u.reg 2 - 48)).toNat ∧ (u.reg 12).toNat ≤ (x - u.reg 10).toNat)
    (run : Core.Run (LinuxProcess.Next (LinuxProcess.Step img perm exec syscall))
      (fun c => ShapeCallPC c.cpu) s t) :
    t.cpu.integer.pc = s.cpu.integer.reg 1 ∧ t.cpu.integer.exit = none ∧
      Person.Program.Tensor.EvalFrame.KeepsWindow s.cpu.integer t.cpu.integer ∧
      (∀ x, 368 ≤ (x - (s.cpu.integer.reg 2 - 64)).toNat → t.cpu.integer.mem x = s.cpu.integer.mem x) := by
  have wideOutput (x : Word) (outside : 368 ≤ (x - (s.cpu.integer.reg 2 - 64)).toNat) :
      304 - offset ≤ (x - s.cpu.integer.reg 10).toNat := by
    have small : (BitVec.ofNat 64 offset).toNat = offset := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : offset < 2^64)]
    rw [output]
    have address : x - (s.cpu.integer.reg 2 + BitVec.ofNat 64 offset) =
        x - (s.cpu.integer.reg 2 - 64) - 64 - BitVec.ofNat 64 offset := by bv_omega
    rw [address]
    bv_omega
  have half : aligned (s.cpu.integer.reg 1) 2 := by
    unfold aligned at *
    omega
  have unmasked : s.cpu.integer.reg 1 &&& ~~~1 = s.cpu.integer.reg 1 :=
    NoCompiler.Rel.and_not_one_of_aligned link
  obtain ⟨a, setup, rest⟩ := split_run (D := fun c : LinuxProcess.Config OS =>
    inDom Person.Program.Caller.Plans.ShapeEnter.domain c.cpu.integer) (fun _ q => Or.inl q) run
  have ready := Person.Program.Caller.Provenance.shape_prepare_process image pc live link setup
  rcases ready.next with empty | copying
  · obtain ⟨returned, ending, tail⟩ := take_region_step rest
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr empty.1))))))
    obtain ⟨whereTo, alive, window, frame⟩ := shape_empty_return_effect image ready empty.1 output size ending half unmasked
    have final := ended_run tail (outside _ whereTo)
    refine final.symm ▸ ⟨whereTo, alive, window, ?_⟩
    intro x far
    apply frame
    · have addr : x - (s.cpu.integer.reg 2 - 16) = x - (s.cpu.integer.reg 2 - 64) - 48 := by bv_omega
      rw [addr]
      bv_omega
    · have right := wideOutput x far
      omega
  · obtain ⟨entry, call, beforeCopy⟩ := take_region_step rest (Or.inr (Or.inl copying.pc))
    have noSys : img.fetch a.cpu.integer.pc ≠ some (.ordinary, 0x00000073) := by
      have orig : Person.Orig.imgL.fetch 0x909f4 = some (.ordinary, 0x038080e7) := by
        rw [Person.Orig.fetchL]
        decide +kernel
      rw [copying.pc]
      rcases image with rfl | rfl
      · rw [orig]
        decide
      · rw [← Person.ConvHot.hfetch _ (by decide) (by decide), orig]
        decide
    have prepared := Person.Program.Caller.Provenance.shape_enter_memcpy image copying ready.frame
      (LinuxProcess.hardware_projection noSys call).1
    obtain ⟨done, copy, beforeReturn⟩ := split_run (D := fun c : LinuxProcess.Config OS => MemcpyBodyPC c.cpu)
      (fun _ q => Or.inr (Or.inr (Or.inl q))) beforeCopy
    obtain ⟨donePC, _, _⟩ :=
      libc_memcpy_process_frame image prepared.pc prepared.live (table _ prepared) copy
    obtain ⟨resumed, returnCopy, beforeRestore⟩ := take_region_step beforeReturn
      (Or.inr (Or.inr (Or.inr (Or.inl donePC))))
    obtain ⟨beforeRet, restore, beforeShapeRet⟩ := split_run
      (D := fun c : LinuxProcess.Config OS => ShapeResumePC c.cpu)
      (fun _ q => Or.inr (Or.inr (Or.inr (Or.inr (Or.inl q))))) beforeRestore
    obtain ⟨restorePC, _, restoreSp, saved, _, _⟩ :=
      shape_memcpy_return_of_run image prepared output (metadata _ prepared) (table _ prepared)
        copy returnCopy
    have atLink : loadVal .ld resumed.cpu.integer.mem (resumed.cpu.integer.reg 2 + 8) =
        s.cpu.integer.reg 1 := by
      have address : resumed.cpu.integer.reg 2 + 8 = s.cpu.integer.reg 2 - 8 := by
        rw [restoreSp, BitVec.sub_eq_add_neg, BitVec.add_assoc,
          show -(16 : Word) + 8 = -(8 : Word) by decide]
        exact (BitVec.sub_eq_add_neg _ _).symm
      exact (congrArg (loadVal .ld resumed.cpu.integer.mem) address).trans saved
    obtain ⟨returnPC, _, _, _⟩ := shape_epilogue_endpoint image restorePC atLink restore
    obtain ⟨returned, returnShape, tail⟩ := take_region_step beforeShapeRet
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl returnPC))))))
    obtain ⟨whereTo, alive, window, frame⟩ := shape_copy_and_return image prepared output
      (metadata _ prepared) (table _ prepared) copy returnCopy restore returnShape half unmasked
    have final := ended_run tail (outside _ whereTo)
    refine final.symm ▸ ⟨whereTo, alive, window, ?_⟩
    intro x far
    apply frame x (Nat.le_trans (by decide) far)
    have bounded := metadata _ prepared
    have right := wideOutput x far
    omega

theorem shape_call_of_run {OS : Type} {img : RV64Mixed.Image}
    {perm : OS → Perm} {exec : OS → Word → RV64Mixed.Width → Prop}
    {syscall : OS → State → LinuxProcess.Outcome OS → Prop}
    {s t : LinuxProcess.Config OS} {offset : Nat}
    (image : img = Person.Orig.imgL ∨ img = Person.ConvHot.imgR)
    (pc : s.cpu.integer.pc = 0x909c8) (live : s.cpu.integer.exit = none)
    (link : aligned (s.cpu.integer.reg 1) 4)
    (outside : ∀ u : RV64Mixed.State, u.integer.pc = s.cpu.integer.reg 1 → ¬ ShapeCallPC u)
    (output : s.cpu.integer.reg 10 = s.cpu.integer.reg 2 + BitVec.ofNat 64 offset)
    (size : offset ≤ 192)
    (metadata : ∀ u, Person.Program.Caller.Provenance.ShapeMemcpyEntry s.cpu.integer u →
      offset + 4 + (u.reg 12).toNat ≤ 304)
    (table : ∀ u, Person.Program.Caller.Provenance.ShapeMemcpyEntry s.cpu.integer u →
      ∀ j < 32, let x := (0x7d460 : Word) + BitVec.ofNat 64 j
      u.mem x = (Person.Orig.elfL.byte x).getD 0 ∧
      48 ≤ (x - (u.reg 2 - 48)).toNat ∧ (u.reg 12).toNat ≤ (x - u.reg 10).toNat)
    (run : Core.Run (LinuxProcess.Next (LinuxProcess.Step img perm exec syscall))
      (fun c => ShapeCallPC c.cpu) s t) :
    t.cpu.integer.pc = s.cpu.integer.reg 1 ∧ t.cpu.integer.exit = none ∧
      Person.Program.Tensor.EvalFrame.KeepsWindow s.cpu.integer t.cpu.integer := by
  obtain ⟨done, alive, window, _⟩ := shape_call_effect image pc live link outside output size metadata table run
  exact ⟨done, alive, window⟩

#print axioms shape_call_effect

#print axioms shape_call_of_run

open Person.Program.Caller.Provenance Person.Program.Caller.Plans in
private def shapeCallSiteCheck (call : HelperCall) : Bool :=
  let pc := call.code.base + BitVec.ofNat 64 (4 * call.code.words.size)
  decide (call.outputOffset ≤ 192 ∧ aligned pc 4 ∧
    ¬ ShapeEnter.domain.mem pc ∧ pc ≠ 0x909f4 ∧ isMemcpyPC pc = false ∧
    pc ≠ 0xc9ab0 ∧ pc ∉ shapeResume.map Row.pc ∧ pc ≠ 0x90a00 ∧ pc ≠ 0x90a10)

open Person.Program.Caller.Provenance Person.Program.Caller.Plans in
private theorem shapeCallSitesChecked : helperCalls.all shapeCallSiteCheck = true := by decide +kernel

open Person.Program.Caller.Provenance Person.Program.Caller.Plans in
/-- Use the checked direct call's record and return link to discharge all
address constraints on the complete Linux GetTensorShape contract. -/
theorem shape_call_at_site_effect {OS : Type} {img : RV64Mixed.Image}
    {perm : OS → Perm} {exec : OS → Word → RV64Mixed.Width → Prop}
    {syscall : OS → State → LinuxProcess.Outcome OS → Prop}
    {caller : State} {entry returned : LinuxProcess.Config OS} {call : HelperCall}
    (image : img = Person.Orig.imgL ∨ img = Person.ConvHot.imgR)
    (site : call ∈ helperCalls) (target : call.target = 0x909c8)
    (link : HelperEntry call caller entry.cpu.integer)
    (metadata : ∀ u, ShapeMemcpyEntry entry.cpu.integer u →
      call.outputOffset + 4 + (u.reg 12).toNat ≤ 304)
    (table : ∀ u, ShapeMemcpyEntry entry.cpu.integer u →
      ∀ j < 32, let x := (0x7d460 : Word) + BitVec.ofNat 64 j
      u.mem x = (Person.Orig.elfL.byte x).getD 0 ∧
      48 ≤ (x - (u.reg 2 - 48)).toNat ∧ (u.reg 12).toNat ≤ (x - u.reg 10).toNat)
    (run : Core.Run (LinuxProcess.Next (LinuxProcess.Step img perm exec syscall))
      (fun c => ShapeCallPC c.cpu) entry returned) :
    returned.cpu.integer.pc = entry.cpu.integer.reg 1 ∧ returned.cpu.integer.exit = none ∧
      Person.Program.Tensor.EvalFrame.KeepsWindow caller returned.cpu.integer ∧
      (∀ x, 368 ≤ (x - (caller.reg 2 - 64)).toNat → returned.cpu.integer.mem x = caller.mem x) := by
  have facts := List.all_eq_true.mp shapeCallSitesChecked _ site
  simp only [shapeCallSiteCheck, decide_eq_true_eq] at facts
  obtain ⟨size, alignedLink, notPrep, notEntry, notMemcpy, notMemcpyEnd, notRestore, notRet, notNull⟩ := facts
  have outside (u : RV64Mixed.State) (pc : u.integer.pc = entry.cpu.integer.reg 1) :
      ¬ ShapeCallPC u := by
    have actual := pc.trans link.link
    intro active
    rcases active with prep | start | copy | copyEnd | resume | ret | empty
    · exact notPrep (actual ▸ prep.1)
    · exact notEntry (actual.symm.trans start)
    · have member : isMemcpyPC u.integer.pc = true := List.contains_iff_mem.mpr copy.1
      rw [actual, notMemcpy] at member
      contradiction
    · exact notMemcpyEnd (actual.symm.trans copyEnd)
    · unfold ShapeResumePC at resume
      exact notRestore (actual ▸ resume)
    · exact notRet (actual.symm.trans ret)
    · exact notNull (actual.symm.trans empty)
  have arg := link.args
  rw [← link.sp] at arg
  obtain ⟨ret, live, kept, frame⟩ := shape_call_effect image (link.pc.trans target) link.live
    (link.link.symm ▸ alignedLink) outside arg size metadata table run
  refine ⟨ret, live, ?_, ?_⟩
  · apply Person.Program.Tensor.EvalFrame.KeepsWindow.trans _ kept
    refine ⟨link.sp, ?_⟩
    intro i hi
    rw [link.mem]
  · intro x far
    exact (frame x (by rwa [link.sp])).trans (congrFun link.mem x)

open Person.Program.Caller.Provenance Person.Program.Caller.Plans in
theorem shape_call_at_site {OS : Type} {img : RV64Mixed.Image}
    {perm : OS → Perm} {exec : OS → Word → RV64Mixed.Width → Prop}
    {syscall : OS → State → LinuxProcess.Outcome OS → Prop}
    {caller : State} {entry returned : LinuxProcess.Config OS} {call : HelperCall}
    (image : img = Person.Orig.imgL ∨ img = Person.ConvHot.imgR)
    (site : call ∈ helperCalls) (target : call.target = 0x909c8)
    (link : HelperEntry call caller entry.cpu.integer)
    (metadata : ∀ u, ShapeMemcpyEntry entry.cpu.integer u →
      call.outputOffset + 4 + (u.reg 12).toNat ≤ 304)
    (table : ∀ u, ShapeMemcpyEntry entry.cpu.integer u →
      ∀ j < 32, let x := (0x7d460 : Word) + BitVec.ofNat 64 j
      u.mem x = (Person.Orig.elfL.byte x).getD 0 ∧
      48 ≤ (x - (u.reg 2 - 48)).toNat ∧ (u.reg 12).toNat ≤ (x - u.reg 10).toNat)
    (run : Core.Run (LinuxProcess.Next (LinuxProcess.Step img perm exec syscall))
      (fun c => ShapeCallPC c.cpu) entry returned) :
    returned.cpu.integer.pc = entry.cpu.integer.reg 1 ∧ returned.cpu.integer.exit = none ∧
      Person.Program.Tensor.EvalFrame.KeepsWindow caller returned.cpu.integer := by
  obtain ⟨done, alive, window, _⟩ := shape_call_at_site_effect image site target link metadata table run
  exact ⟨done, alive, window⟩

#print axioms shape_call_at_site_effect

#print axioms shape_call_at_site

#print axioms wordcopy_keeps_regs

#print axioms wordcopy_process_frame

#print axioms unaligned_wordcopy_frame

#print axioms unaligned_entry_route

#print axioms aligned_wordcopy_frame
#print axioms aligned_dispatched_frame
#print axioms aligned_one_frame
#print axioms aligned_zero_frame
#print axioms aligned_carry_route
#print axioms aligned_carry_one_route
#print axioms aligned_selected_process_frame
#print axioms after_aligned_backedge
#print axioms aligned_dispatch_setup
#print axioms aligned_selected_frame
#print axioms aligned_entry_prep
#print axioms aligned_entry_jump
#print axioms aligned_residue_complete
#print axioms unaligned_residue_complete
#print axioms aligned_after_branch
#print axioms unaligned_after_branch
#print axioms last_word_frame
#print axioms aligned_process_body_frame
#print axioms unaligned_process_body_frame
#print axioms residue_frame

#print axioms aligned_body_frame

#print axioms unaligned_body_frame

#print axioms aligned_burst
#print axioms unaligned_burst
end Person.Program.Runtime.MemcpyWordcopy
