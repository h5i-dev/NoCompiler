import Person.ConvSides
import Person.ConvCmp
import Person.ConvSummary
import Person.ConvBlock

/-!
# Plugging the side summaries and the comparison into `conv_e2e`

* `sum_of_side`: V's `sumSide` (a side's check, visit check, `0 < N` and the closed form of each out
  address over the start memory) gives `SideSum` on `BCI.R`, with the closed form indexed by the out
  byte (`F w0 m i = FA w0 m (out + i)`).
* `cmp_of`: V's `ConvCmp.cmp` (the two closed forms agree on one memory) gives `conv_e2e`'s `cmp` (on
  memories equal outside the zone), given that R's closed form reads only outside the zone.
-/
namespace Person.ConvPlug
open NoCompiler NoCompiler.Rel NoCompiler.Rel.Reorder Person.ConvReorder Person.LevelDec
open NoCompiler.Rel.ReplaceCtxRV64 (stepOf)

theorem out_eq : BCI.R.out = RC.out := by decide
theorem len_eq : BCI.R.len = RC.len := by decide

/-- An index below `len` is its address's offset from `out`. -/
theorem off_eq (o : Word) {i : Nat} (L : Word) (hi : i < L.toNat) :
    (o + BitVec.ofNat 64 i - o).toNat = i := by
  have e : o + BitVec.ofNat 64 i - o = BitVec.ofNat 64 i := by
    rw [BitVec.add_comm, BitVec.add_sub_cancel]
  rw [e, BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (Nat.lt_trans hi L.isLt)

/-- **A side's summary** from V's `sumSide` (the side `S` with RC's hints for its checks). -/
theorem sum_of_side (S : Spec) (c : Code) (D : Dom)
    {dc : Path → Tm → Option Bool} (hdc : DecSound dc)
    (hck : ({ S with hints := RC.hints } : Spec).check I dc c D = true)
    (hcc : Gen.CallsOk Lowered.mach Lowered.isa.ra (({ S with hints := RC.hints } : Spec).cfg I c D))
    {dv : Path → Tm → Option Bool} (hdv : DecSound dv)
    (hv : ({ S with hints := RC.hints } : Spec).visitOk I dv RC.out RC.len RC.lim = true)
    (FA : (Nat → Word) → (Word → NoCompiler.Byte) → Word → NoCompiler.Byte)
    (hval : ∀ w0 N u0 k u u', S.Inv (M := Lowered.mach) Lowered.isa w0 N 0 u0 →
      S.Inv (M := Lowered.mach) Lowered.isa w0 N k u →
      (({ S with hints := RC.hints } : Spec).toSide Lowered.mach I dc c D w0 N).Seg k u u' →
      (∀ y, ¬ (y - RC.out.W (env0 w0)).toNat < (RC.len.W (env0 w0)).toNat →
        ¬ S.WZ Lowered.isa w0 y → u.mem y = u0.mem y) →
      ∀ x ∈ S.addrs Lowered.mach u, u'.mem x = FA w0 u0.mem x) :
    Person.ConvSummary.SideSum BCI.R S c D
      (fun w0 m i => FA w0 m (BCI.R.out.W (env0 w0) + BitVec.ofNat 64 i)) := by
  intro w0 N u0 sf hN0 h0 hrun
  obtain ⟨n, hn⟩ := hrun.toN
  obtain ⟨uE, hE, hst', ⟨m, _, hm⟩, hfr, hout⟩ :=
    spec_level2 (hI := Lowered.sym) hdc hdv hck hcc hv w0 hN0 h0 (FA w0 u0.mem)
      (fun k u u' hk hs hag => hval w0 N u0 k u u' h0 hk hs hag) hn
  have hst := hst'
  have hr := Core.Run.ofN hm
  refine ⟨uE, hst, hr, hE, fun x hx hw => hfr x (by rw [← out_eq, ← len_eq]; exact hx) hw, ?_⟩
  intro i hi
  apply hout
  rw [← out_eq, ← len_eq, off_eq _ _ hi]; exact hi

/-- **cmp** from `ConvCmp.cmp`: the closed forms at the block's parameters (IN = a4, FL = a6,
    D = t6 = 8·D8, OD = t5), with the shared finish `fin`; R's closed form reads only outside the
    zone. -/
theorem cmp_of (fin : (Nat → Word) → (Word → NoCompiler.Byte) → Nat → BitVec 32 → BitVec 8)
    (D8 : (Nat → Word) → Nat)
    (hD : ∀ w0 N u0, BCI.R.left.Inv (M := Lowered.mach) Lowered.isa w0 N 0 u0 → 8 * D8 w0 ≤ 256)
    (hread : ∀ w0 N u0 (v0 : State), BCI.R.left.Inv (M := Lowered.mach) Lowered.isa w0 N 0 u0 →
      (∀ x, ¬ BCI.R.left.Z Lowered.isa w0 x → u0.mem x = v0.mem x) →
      ∀ i, i < (BCI.R.len.W (env0 w0)).toNat →
        Person.ConvCmp.FR (fin w0 u0.mem) u0.mem (w0 14) (w0 16) (D8 w0) (w0 30).toNat i =
          Person.ConvCmp.FR (fin w0 v0.mem) v0.mem (w0 14) (w0 16) (D8 w0) (w0 30).toNat i) :
    ∀ w0 N u0 (v0 : State), BCI.R.left.Inv (M := Lowered.mach) Lowered.isa w0 N 0 u0 →
      (∀ x, ¬ BCI.R.left.Z Lowered.isa w0 x → u0.mem x = v0.mem x) →
      ∀ i, i < (BCI.R.len.W (env0 w0)).toNat →
        Person.ConvCmp.FL (fin w0 u0.mem) u0.mem (w0 14) (w0 16) (D8 w0) (w0 30).toNat i =
          Person.ConvCmp.FR (fin w0 v0.mem) v0.mem (w0 14) (w0 16) (D8 w0) (w0 30).toNat i := by
  intro w0 N u0 v0 h0 hm i hi
  rw [Person.ConvCmp.cmp _ _ _ _ _ _ _ (hD w0 N u0 h0)]
  exact hread w0 N u0 v0 h0 hm i hi

/-- Out byte at address `x`, as the index `x - out`. -/
def FAL (fin : (Nat → Word) → (Word → NoCompiler.Byte) → Nat → BitVec 32 → BitVec 8)
    (D8 : (Nat → Word) → Nat) (w0 : Nat → Word) (m : Word → NoCompiler.Byte) (x : Word) : NoCompiler.Byte :=
  Person.ConvCmp.FL (fin w0 m) m (w0 14) (w0 16) (D8 w0) (w0 30).toNat (x - BCI.R.out.W (env0 w0)).toNat

def FAR (fin : (Nat → Word) → (Word → NoCompiler.Byte) → Nat → BitVec 32 → BitVec 8)
    (D8 : (Nat → Word) → Nat) (w0 : Nat → Word) (m : Word → NoCompiler.Byte) (x : Word) : NoCompiler.Byte :=
  Person.ConvCmp.FR (fin w0 m) m (w0 14) (w0 16) (D8 w0) (w0 30).toNat (x - BCI.R.out.W (env0 w0)).toNat

/-- The comparison in `conv_e2e`'s form, for the index forms of `FAL`/`FAR`. -/
theorem cmp_plug (fin : (Nat → Word) → (Word → NoCompiler.Byte) → Nat → BitVec 32 → BitVec 8)
    (D8 : (Nat → Word) → Nat)
    (hD : ∀ w0 N u0, BCI.R.left.Inv (M := Lowered.mach) Lowered.isa w0 N 0 u0 → 8 * D8 w0 ≤ 256)
    (hread : ∀ w0 N u0 (v0 : State), BCI.R.left.Inv (M := Lowered.mach) Lowered.isa w0 N 0 u0 →
      (∀ x, ¬ BCI.R.left.Z Lowered.isa w0 x → u0.mem x = v0.mem x) →
      ∀ i, i < (BCI.R.len.W (env0 w0)).toNat →
        Person.ConvCmp.FR (fin w0 u0.mem) u0.mem (w0 14) (w0 16) (D8 w0) (w0 30).toNat i =
          Person.ConvCmp.FR (fin w0 v0.mem) v0.mem (w0 14) (w0 16) (D8 w0) (w0 30).toNat i) :
    ∀ w0 N u0 (v0 : State), BCI.R.left.Inv (M := Lowered.mach) Lowered.isa w0 N 0 u0 →
      (∀ x, ¬ BCI.R.left.Z Lowered.isa w0 x → u0.mem x = v0.mem x) →
      ∀ i, i < (BCI.R.len.W (env0 w0)).toNat →
        FAL fin D8 w0 u0.mem (BCI.R.out.W (env0 w0) + BitVec.ofNat 64 i) =
          FAR fin D8 w0 v0.mem (BCI.R.out.W (env0 w0) + BitVec.ofNat 64 i) := by
  intro w0 N u0 v0 h0 hm i hi
  unfold FAL FAR
  rw [off_eq _ _ hi]
  exact cmp_of fin D8 hD hread w0 N u0 v0 h0 hm i hi

end Person.ConvPlug
