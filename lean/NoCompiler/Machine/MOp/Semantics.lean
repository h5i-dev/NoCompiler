import NoCompiler.Machine.MOp.Syntax

/-! The exact run of micro-operations (`MOp.step`, `MOp.run`) and its algebra. -/
namespace NoCompiler.Machine
variable {w : Nat} {R X A : Type} [DecidableEq R]

namespace MState
variable (s : MState w R A)

def setReg (d : R) (v : BitVec w) : MState w R A :=
  { s with reg := fun r => if r = d then v else s.reg r }

end MState

def MState.setRegs : MState w R A → List R → List (BitVec w) → MState w R A
  | s, d :: ds, v :: vs => MState.setRegs (s.setReg d v) ds vs
  | s, _, _ => s

def VExp.eval (s : MState w R A) : VExp w R → BitVec w
  | .lit v => v
  | .reg r => s.reg r
  | .pc => s.pc
  | .bin op a b => op.eval (a.eval s) (b.eval s)
  | .not a => ~~~(a.eval s)
  | .zext bits a => ((a.eval s).setWidth bits).setWidth w
  | .sext bits a => ((a.eval s).setWidth bits).signExtend w
  | .flag f => if s.flags.get f then 1 else 0

def CExp.eval (s : MState w R A) : CExp w R → Bool
  | .tt => true
  | .eq a b => a.eval s == b.eval s
  | .ult a b => (a.eval s).ult (b.eval s)
  | .slt a b => (a.eval s).slt (b.eval s)
  | .flag f => s.flags.get f
  | .not c => !c.eval s
  | .and c d => c.eval s && d.eval s
  | .or c d => c.eval s || d.eval s

/-- `AddWithCarry` at width `w`, as `NoCompiler.ISA.Arm.awc` (`Shared/Flags`) computes it: the result, N,
    Z, C, V. Restated here so this file depends only on `Shared/Mem`; `Machine.Flags.awc_eq`
    relates the two. -/
def awcFlags (x y : BitVec w) (cin : Bool) : Flags → Flags := fun f =>
  let c : Nat := if cin then 1 else 0
  let res : BitVec w := BitVec.ofNat w (x.toNat + y.toNat + c)
  { f with n := res.msb, z := res == 0#w, c := decide (2 ^ w ≤ x.toNat + y.toNat + c),
           v := decide (res.toInt ≠ x.toInt + y.toInt + (c : Int)) }

def FlagExp.eval (s : MState w R A) : FlagExp w R → Flags
  | .awc a b cin => awcFlags (a.eval s) (b.eval s) (cin.eval s) s.flags
  | .awcN bits a b cin =>
    awcFlags ((a.eval s).setWidth bits) ((b.eval s).setWidth bits) (cin.eval s) s.flags
  | .nzc v c => { s.flags with n := (v.eval s).msb, z := v.eval s == 0#w, c := c.eval s }
  | .set n z c v => { s.flags with n := n.eval s, z := z.eval s, c := c.eval s, v := v.eval s }

/-- A `k`-byte load at `a`, extended to `w` bits. -/
def loadVal (m : BitVec w → Byte) (acc : Access) (a : BitVec w) : BitVec w :=
  let v := readLE m a acc.bytes
  if acc.signed then (BitVec.ofNat (8 * acc.bytes) v).signExtend w else BitVec.ofNat w v

/-- One micro-operation: the outcome and the accesses it attempted. -/
def MOp.step (I : OpSem w R X A) (s : MState w R A) : MOp w R X → Out w R A × List (Ev w)
  | .setReg d e => (.ok (s.setReg d (e.eval s)), [])
  | .load d acc a =>
    let addr := a.eval s
    if I.accessOk s.aux false addr acc.bytes && decide (addr.toNat % acc.align = 0) then
      (.ok (s.setReg d (loadVal s.mem acc addr)), [.rd addr acc.bytes])
    else (.fault, [.rd addr acc.bytes])
  | .store acc a v =>
    let addr := a.eval s
    if I.accessOk s.aux true addr acc.bytes && decide (addr.toNat % acc.align = 0) then
      (.ok { s with mem := writeLE s.mem addr (v.eval s).toNat acc.bytes
                    aux := I.storeAux s.aux addr acc.bytes }, [.wr addr acc.bytes])
    else (.fault, [.wr addr acc.bytes])
  | .setFlags f => (.ok { s with flags := f.eval s }, [])
  | .setPc t => (.ok { s with pc := t.eval s }, [])
  | .branch c t => (.ok (if c.eval s then { s with pc := t.eval s } else s), [])
  | .guard c => (if c.eval s then .ok s else .fault, [])
  | .opaque x ds srcs =>
    let r := I.opSem x (srcs.map s.reg) s.flags s.aux
    (.ok { s.setRegs ds r.1 with flags := r.2.1, aux := r.2.2 }, [])
  | .sys => (.trap s, [])
  | .ite .. => (.ok s, [])  -- run by `MOp.run`

/-- Run `k` after `r` if `r` succeeded; the accesses in order. -/
def seqR (r : Out w R A × List (Ev w)) (k : MState w R A → Out w R A × List (Ev w)) :
    Out w R A × List (Ev w) :=
  match r with
  | (.ok s', es) => ((k s').1, es ++ (k s').2)
  | (o, es) => (o, es)

mutual
/-- One micro-operation, `ite` included. -/
def MOp.exec1 (I : OpSem w R X A) (s : MState w R A) : MOp w R X → Out w R A × List (Ev w)
  | .ite c t e => if c.eval s then MOp.run I t s else MOp.run I e s
  | op => MOp.step I s op

/-- The run: in order, stopping at the first fault or `sys`; the accesses in order. -/
def MOp.run (I : OpSem w R X A) : List (MOp w R X) → MState w R A → Out w R A × List (Ev w)
  | [], s => (.ok s, [])
  | op :: ops, s => seqR (MOp.exec1 I s op) (MOp.run I ops)
end

@[simp] theorem MOp.run_nil (I : OpSem w R X A) (s : MState w R A) :
    MOp.run I [] s = (.ok s, []) := by simp [MOp.run]

theorem MOp.run_cons (I : OpSem w R X A) (op : MOp w R X) (ops : List (MOp w R X))
    (s : MState w R A) : MOp.run I (op :: ops) s = seqR (MOp.exec1 I s op) (MOp.run I ops) := by
  simp [MOp.run]

omit [DecidableEq R] in
theorem seqR_assoc (r : Out w R A × List (Ev w)) (k₁ k₂ : MState w R A → Out w R A × List (Ev w)) :
    seqR (seqR r k₁) k₂ = seqR r (fun s => seqR (k₁ s) k₂) := by
  rcases r with ⟨o, es⟩
  cases o with
  | ok s =>
    simp only [seqR]
    rcases k₁ s with ⟨o', es'⟩
    cases o' <;> simp
  | fault => rfl
  | trap s => rfl

theorem MOp.run_append (I : OpSem w R X A) :
    ∀ (ops₁ ops₂ : List (MOp w R X)) (s : MState w R A),
      MOp.run I (ops₁ ++ ops₂) s = seqR (MOp.run I ops₁ s) (MOp.run I ops₂)
  | [], ops₂, s => by
    simp only [List.nil_append, MOp.run_nil, seqR, List.nil_append]
  | op :: ops₁, ops₂, s => by
    rw [List.cons_append, MOp.run_cons, MOp.run_cons, seqR_assoc]
    congr 1; funext s'; exact MOp.run_append I ops₁ ops₂ s'

end NoCompiler.Machine
