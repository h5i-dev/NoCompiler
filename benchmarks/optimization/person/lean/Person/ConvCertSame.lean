import Person.ConvCert
import Person.ConvReorder
import Person.Nest.HreadL
import Person.ConvPlug
import NoCompiler.ISA.RV64.Rel.LoweredU

/-! # The replayed certificate's left cut is the block's (`BCI`)

`replayCert.R.left` has `BCI.R.left`'s cut, rank, count, buffers and zone (by `rfl`), so the head
invariants and zones are the same, and the closed-form comparison proved for `BCI` (`ConvCmp.cmp`,
`hreadL_closed`, `hD8L`) holds for the replayed certificate. -/

namespace Person.ConvCertSame
open NoCompiler NoCompiler.Rel NoCompiler.Rel.Reorder

abbrev R : ReorderCert := Person.ConvCert.replayCert.R
abbrev B : ReorderCert := Person.ConvReorder.BCI.R

theorem same_C : R.left.C = B.left.C := by rfl
theorem same_bufs : R.left.bufs = B.left.bufs := by rfl
theorem same_len : R.len = B.len := by rfl
theorem same_out : R.out = B.out := by rfl
theorem same_rank : R.left.rank = B.left.rank := by rfl
theorem same_N : R.left.N = B.left.N := by rfl
theorem same_zone : R.left.zone = B.left.zone := by rfl
theorem same_zoneHi : R.left.zoneHi = B.left.zoneHi := by rfl

variable (uq : Nat → Word → Word → Word → Word)

theorem inv_iff {w0 : Nat → Word} {N k : Nat} {u : NoCompiler.State} :
    R.left.Inv (M := Lowered.machU uq) Lowered.isa w0 N k u ↔
      B.left.Inv (M := Lowered.machU uq) Lowered.isa w0 N k u := by
  unfold Spec.Inv; rw [same_C, same_rank, same_N, same_bufs]

theorem Z_iff {w0 : Nat → Word} {x : Word} :
    R.left.Z Lowered.isa w0 x ↔ B.left.Z Lowered.isa w0 x := by
  unfold Spec.Z; rw [same_zone, same_zoneHi]

/-- **cmp** for the replayed certificate over the requant contract machine. -/
theorem cmp : ∀ w0 N u0 (v0 : NoCompiler.State),
    R.left.Inv (M := Lowered.machU uq) Lowered.isa w0 N 0 u0 →
    (∀ x, ¬ R.left.Z Lowered.isa w0 x → u0.mem x = v0.mem x) →
    ∀ i, i < (R.len.W (env0 w0)).toNat →
      Person.ConvCmp.FL (Person.ConvNest.finL w0 u0.mem) u0.mem (w0 14) (w0 16)
          (Person.ConvNest.D8L w0) (w0 30).toNat i =
        Person.ConvCmp.FR (Person.ConvNest.finL w0 v0.mem) v0.mem (w0 14) (w0 16)
          (Person.ConvNest.D8L w0) (w0 30).toNat i := by
  intro w0 N u0 v0 h0 hm i hi
  have h0' := (inv_iff uq).1 h0
  have hm' : ∀ x, ¬ B.left.Z Lowered.isa w0 x → u0.mem x = v0.mem x :=
    fun x hx => hm x (fun h => hx ((Z_iff).1 h))
  rw [same_len] at hi
  rw [Person.ConvCmp.cmp _ _ _ _ _ _ _ (Person.ConvNest.hD8L uq w0 N u0 h0')]
  exact Person.ConvNest.hreadL_closed uq w0 N u0 v0 h0' hm' i hi

/-- **cmp** for any finish that reads memory only through its channel's words (`FinCongr`). -/
theorem cmpF (fin : (Nat → Word) → (Word → NoCompiler.Byte) → Nat → BitVec 32 → BitVec 8)
    (hfin : Person.ConvNest.FinCongr fin) : ∀ w0 N u0 (v0 : NoCompiler.State),
    R.left.Inv (M := Lowered.machU uq) Lowered.isa w0 N 0 u0 →
    (∀ x, ¬ R.left.Z Lowered.isa w0 x → u0.mem x = v0.mem x) →
    ∀ i, i < (R.len.W (env0 w0)).toNat →
      Person.ConvCmp.FL (fin w0 u0.mem) u0.mem (w0 14) (w0 16)
          (Person.ConvNest.D8L w0) (w0 30).toNat i =
        Person.ConvCmp.FR (fin w0 v0.mem) v0.mem (w0 14) (w0 16)
          (Person.ConvNest.D8L w0) (w0 30).toNat i := by
  intro w0 N u0 v0 h0 hm i hi
  have h0' := (inv_iff uq).1 h0
  have hm' : ∀ x, ¬ B.left.Z Lowered.isa w0 x → u0.mem x = v0.mem x :=
    fun x hx => hm x (fun h => hx ((Z_iff).1 h))
  rw [same_len] at hi
  rw [Person.ConvCmp.cmp _ _ _ _ _ _ _ (Person.ConvNest.hD8L uq w0 N u0 h0')]
  exact Person.ConvNest.hreadL uq fin hfin (Person.ConvNest.hevL uq) Person.ConvNest.hlenBL
    Person.ConvNest.hzoneL w0 N u0 v0 h0' hm' i hi

end Person.ConvCertSame
