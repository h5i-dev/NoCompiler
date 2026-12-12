import NoCompiler.Rel.Symbolic.Arithmetic.Decide
import NoCompiler.Rel.Reorder.Rule
import NoCompiler.Rel.Reorder.Unit
import NoCompiler.Rel.Summary.Buffer
import NoCompiler.Rel.Symbolic.LemmaSound
import NoCompiler.Rel.Symbolic.Arithmetic.Bits
import NoCompiler.Rel.Symbolic.Decision.Table.Normalized

/-!
One side of the reorder rule from a checker run (any ISA of the generic checker).

The unit head `h` carries a cut `C` (both of its sides the same: one machine state). The rank,
`N` and the cells are small expressions over the head state's registers (`AExp`), so a visit's
cells are a function of the state. One exploration from the head (cuts at `h` and at the nest's
exit `e`, one visit each) must end, on every path:

* with `writesOk` (stores in the zone or at the visit's cells; after a map jump, over its fresh
  memory when the buffer is in the zone);
* back at `h` with the cut re-established, `rank' = rank + 1 < N`, `N' = N`; or
* at `e` with `rank + 1 = N`.

Then `seg_step` and `writes` of `Side.Ok` hold (`spec_seg`).
-/
namespace NoCompiler.Rel.Reorder
open NoCompiler NoCompiler.Rel NoCompiler.Rel.Gen

/-- Expressions for ranks, bounds and cell addresses: over the head state's registers and its
    8-byte memory words at a register plus an offset (`slot`), and, for ranks and bounds only, the
    head cut's variables (`cvar`). -/
inductive AExp where
  | lit (w : Word)
  | reg (r : Nat)
  | slot (r : Nat) (k : Word)
  | cvar (v : Nat)
  | add (a b : AExp)
  | mul (a b : AExp)
  /-- A 32-bit operation, sign-extended (`addw`, `mulw`, …: a compiler's `int` arithmetic). -/
  | rw (op : RWOp) (a b : AExp)
  deriving DecidableEq, Repr

namespace AExp
/-- The value at a state with registers `g` and memory `m`; `cv` the cut variables. -/
def eval (g : Nat → Word) (m : Word → Byte) (cv : Nat → Word) : AExp → Word
  | lit w => w
  | reg r => g r
  | slot r k => loadVal .ld m (g r + k)
  | cvar v => cv v
  | add a b => a.eval g m cv + b.eval g m cv
  | mul a b => a.eval g m cv * b.eval g m cv
  | rw op a b => evalRW op (a.eval g m cv) (b.eval g m cv)

/-- As a term of a symbolic side; `cvT` the cut variables' terms. -/
def toTm (σ : Rel.Side) (cvT : Nat → Tm) : AExp → Tm
  | lit w => .lit w
  | reg r => Gen.get σ r
  | slot r k => .ld .ld σ.mem (.rop .add (Gen.get σ r) (.lit k))
  | cvar v => cvT v
  | add a b => .rop .add (a.toTm σ cvT) (b.toTm σ cvT)
  | mul a b => .rop .mul (a.toTm σ cvT) (b.toTm σ cvT)
  | rw op a b => .rwop op (a.toTm σ cvT) (b.toTm σ cvT)

/-- Registers below 32; cut variables only if `cv`. -/
def regsOk (cv : Bool) : AExp → Bool
  | lit _ => true
  | reg r | slot r _ => decide (r < 32)
  | cvar _ => cv
  | add a b | mul a b | rw _ a b => a.regsOk cv && b.regsOk cv

theorem toTm_W (ρ : Env) (σ : Rel.Side) (cvT : Nat → Tm) : ∀ e : AExp,
    (e.toTm σ cvT).W ρ = e.eval (fun r => (Gen.get σ r).W ρ) (σ.mem.M ρ) (fun v => (cvT v).W ρ)
  | lit _ => rfl
  | reg _ => rfl
  | slot _ _ => rfl
  | cvar _ => rfl
  | add a b => by
    show evalR .add ((a.toTm σ cvT).W ρ) ((b.toTm σ cvT).W ρ) = _
    rw [toTm_W ρ σ cvT a, toTm_W ρ σ cvT b]; simp [evalR, eval]
  | mul a b => by
    show evalR .mul ((a.toTm σ cvT).W ρ) ((b.toTm σ cvT).W ρ) = _
    rw [toTm_W ρ σ cvT a, toTm_W ρ σ cvT b]; simp [evalR, eval]
  | rw op a b => by
    show evalRW op ((a.toTm σ cvT).W ρ) ((b.toTm σ cvT).W ρ) = _
    rw [toTm_W ρ σ cvT a, toTm_W ρ σ cvT b]; rfl

theorem eval_congr {g g' : Nat → Word} {m : Word → Byte} {cv cv' : Nat → Word} {b : Bool} :
    ∀ e : AExp, e.regsOk b = true → (∀ r, r < 32 → g r = g' r) → (b = true → cv = cv') →
    e.eval g m cv = e.eval g' m cv'
  | lit _, _, _, _ => rfl
  | reg r, h, hg, _ => by simp [regsOk] at h; exact hg r h
  | slot r k, h, hg, _ => by simp [regsOk] at h; simp only [eval, hg r h]
  | cvar v, h, _, hc => by simp only [regsOk] at h; simp only [eval, hc h]
  | add a b, h, hg, hc => by
    simp only [regsOk, Bool.and_eq_true] at h
    simp only [eval, eval_congr a h.1 hg hc, eval_congr b h.2 hg hc]
  | mul a b, h, hg, hc => by
    simp only [regsOk, Bool.and_eq_true] at h
    simp only [eval, eval_congr a h.1 hg hc, eval_congr b h.2 hg hc]
  | rw _ a b, h, hg, hc => by
    simp only [regsOk, Bool.and_eq_true] at h
    simp only [eval, eval_congr a h.1 hg hc, eval_congr b h.2 hg hc]

/-- Cut variables only below `k`. -/
def cvBelow (k : Nat) : AExp → Bool
  | cvar v => decide (v < k)
  | add a b | mul a b | rw _ a b => a.cvBelow k && b.cvBelow k
  | _ => true

theorem eval_cvBelow {g : Nat → Word} {m : Word → Byte} {cv cv' : Nat → Word} {k : Nat}
    (h : ∀ v, v < k → cv v = cv' v) : ∀ e : AExp, e.cvBelow k = true → e.eval g m cv = e.eval g m cv'
  | lit _, _ | reg _, _ | slot _ _, _ => rfl
  | cvar v, he => by simp only [cvBelow, decide_eq_true_eq] at he; exact h v he
  | add a b, he | mul a b, he | rw _ a b, he => by
    simp only [cvBelow, Bool.and_eq_true] at he
    simp only [eval, eval_cvBelow h a he.1, eval_cvBelow h b he.2]
end AExp

/-- What the certificate gives for one side. -/
structure Spec where
  C : Cut
  exit : Word
  rank : AExp
  N : AExp
  cells : List AExp
  zone : Nat
  /-- The zone's part from `sp` up (frame slots the units write; `zoneR`). -/
  zoneHi : Nat := 0
  fuel : Nat
  /-- Inner counter loops the unit's exploration passes by their summaries
      (Rel/Reorder/Jump.lean), at most `jdepth` of them along a path. -/
  jumps : List SumSpec := []
  jdepth : Nat := 0
  /-- Callee entries whose calls are one step (Gen `summ`). -/
  calls : List Word := []
  /-- Proved callees: their calls are applied as contracts (Gen `CallC`), not re-executed. -/
  ccs : List CallC := []
  /-- Inner map loops passed the same way (Rel/Reorder/MapJump.lean). -/
  maps : List MapSpec := []
  /-- Buffer invariants at the head (Rel/Reorder/Buf.lean). -/
  bufs : List BufInv := []
  /-- What holds at the exit, over the entry registers (`var i`, `i < 32`) and the cut's own
      variables: the registers and frame slots the code after the nest reads. -/
  exitC : Option Cut := none
  /-- Buffer invariants at the exit cut, from the map jumps on the way alone (a prelude's: the
      buffer the nest's head reads, filled before the first head visit). -/
  exitBufs : List BufInv := []
  /-- Where the side writes (below and above `sp`), within the zone; none: the zone. The memory
      outside it and the out region is the side's own at the start (`ReorderCert.sound`). -/
  wzone : Option (Nat × Nat) := none
  /-- Nonlinear lemma instances (`decLem`) for the exploration's forks and load resolution. -/
  hints : List Hint := []
  /-- Refutation certificates found beforehand (untrusted, each checked where it is used,
      `refutesT`): the exploration's linear queries take them instead of searching. -/
  refs : RefTable := []
  /-- Decisions made outside (the Rust exploration, by SMT), each proved (`tabOk`): taken before
      any arithmetic, by the normalised terms (`decTabN`). -/
  tab : TabN := []
  tabOk : TabNOk tab := by intro e he; simp at he
  /-- Facts obtained from earlier layers before looking up a query. -/
  layers : List TabN := []
  layersOk : ∀ layer ∈ layers, TabNOk layer := by intro layer member; simp at member
  /-- Whether the arithmetic may search (false: only the table and the certificates). -/
  search : Bool := true

/-- The write zone's part below `sp`. -/
def Spec.wz (S : Spec) : Nat := (S.wzone.getD (S.zone, S.zoneHi)).1
/-- The write zone's part from `sp` up. -/
def Spec.wzh (S : Spec) : Nat := (S.wzone.getD (S.zone, S.zoneHi)).2

/-- All the lists, if each is there. -/
def optJoin {α : Type} : List (Option (List α)) → Option (List α)
  | [] => some []
  | none :: _ => none
  | some a :: r => (optJoin r).map (a ++ ·)

theorem optJoin_sub {α : Type} : ∀ {l : List (Option (List α))} {outs : List α}, optJoin l = some outs →
    ∀ x ∈ l, ∃ a, x = some a ∧ ∀ e ∈ a, e ∈ outs
  | [], _, _, x, hx => by cases hx
  | none :: _, _, h, _, _ => by simp [optJoin] at h
  | some a :: r, outs, h, x, hx => by
    simp only [optJoin, Option.map_eq_some_iff] at h
    obtain ⟨rest, hr, rfl⟩ := h
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨a, rfl, fun e he => List.mem_append_left _ he⟩
    · obtain ⟨b, hb, hsub⟩ := optJoin_sub hr x hx
      exact ⟨b, hb, fun e he => List.mem_append_right _ (hsub e he)⟩

section
variable {Img DomT : Type} (I : Isa Img DomT) (dec : Path → Tm → Option Bool) (S : Spec)

def Spec.h : Word := S.C.pcL

def Spec.start : Rel.Side := cutSide false (some S.h) S.C.regsL S.C.slotsL S.C.mem

/-- A start-side term: at the head visit, simplified under the cut's facts (a slot the cut
    declares resolves to its value). -/
def Spec.sT (e : AExp) : Tm := simpP dec (factsPath S.C.facts) (e.toTm S.start .var)

/-- The cut variables' terms at an explored end (their values at the next visit). -/
def Spec.cvE (o : Rel.Side) (v : Nat) : Tm := (pin S.C [] o o v).getD (.var v)

/-- An end-side term. -/
def Spec.eT (o : Rel.Side) (e : AExp) : Tm := e.toTm o (S.cvE o)

/-- The exploration's linear decider: `decFast`, with the certificates of `refs` first. -/
def Spec.decX (S : Spec) : Path → Tm → Option Bool :=
  if !S.search && S.refs.isEmpty then
    decLookupLayers S.layers S.tab
  else
    decAugLayers S.layers (decTabN S.tab (decArith1Using S.search (refutesT S.refs S.search)))

theorem Spec.decX_sound (S : Spec) : DecSound S.decX := by
  unfold Spec.decX
  split
  · exact decLookupLayers_sound S.layersOk S.tabOk
  · exact decAugLayers_sound S.layersOk (decTabN_sound S.tabOk
      (decArith1Using_sound S.search (refutesT_sound S.refs S.search)))

def Spec.cfg (c : Img) (D : DomT) : Cfg Img DomT :=
  ⟨c, D, I.inDom, [(S.h, 1), (S.exit, 1)] ++ S.jumps.map (fun J => (J.h, 1)) ++
    S.maps.map (fun J => (J.hd, 1)), decBits (decLem S.hints S.decX), resolveP (decLem S.hints S.decX), S.calls, [], S.ccs⟩

/-- The jump whose loop head is `p`. -/
def Spec.findJ (p : Word) : Option Jmp :=
  match S.jumps.find? (fun J => J.h == p) with
  | some J => some (.sum J)
  | none => (S.maps.find? (fun J => J.hd == p)).map .map

/-- Load dependency facts available at the current segment's variable scope. -/
def Spec.seedPath (S : Spec) (d : Nat) (P : Path) : Path :=
  if !S.search && S.refs.isEmpty then
    extendLayers (S.layers.map (fun layer => layer.filter (fun row => row.2.1.under (fb d)))) P
  else P

theorem Spec.seedPath_holds (S : Spec) {d : Nat} {P : Path} {ρ : Env} (hP : P.Holds ρ) :
    (S.seedPath d P).Holds ρ := by
  unfold Spec.seedPath
  split
  · refine extendLayers_holds ?_ hP
    intro t ht e he
    obtain ⟨layer, member, rfl⟩ := List.mem_map.mp ht
    exact S.layersOk layer member e (List.mem_filter.mp he).1
  · exact hP

/-- The unit's exploration from `σ` under `P`, at jump depth `d` with jumps `rs` behind: the
    path ends at the unit's head or exit, each with the jumps on its way; at a loop head, the
    jump (`jumpOk`) and on from its exit. The `before` check supplies premises for the loop
    invariant, and `after` can add facts justified by the invariant and the continuation path. -/
def Spec.goWith (c : Img) (D : DomT) (before : List JRec → JRec → Path → Bool)
    (after : JRec → Path → Path) : Nat → Nat → List JRec → Rel.Side → Path →
    Option (List (Rel.Side × Path × List JRec))
  | 0, _, _, _, _ => none
  | n + 1, d, rs, σ, P =>
    match explore I (S.cfg I c D) S.fuel [] σ (S.seedPath d P) with
    | none => none
    | some outs => optJoin (outs.map fun o =>
        match o.1.pc.bind S.findJ with
        | some J =>
          if J.jumpOk I dec c D d o.1 o.2 && before rs (J, d, o.1) o.2 then
            let r : JRec := (J, d, o.1)
            let P' := J.contPath d o.1 o.2
            let extra := after r P'
            Spec.goWith c D before after n (d + 1) (rs ++ [r]) (J.cont d o.1)
              (if extra.isEmpty then P' else P' ++ extra)
          else none
        | none => some [(o.1, o.2, rs)])

def Spec.go (c : Img) (D : DomT) :=
  S.goWith I dec c D (fun _ _ _ => true) (fun _ _ => [])

/-- What keeps the head's terms apart from the jumps' fresh variables (below `fb 0`). -/
def Spec.static : Bool :=
  S.C.vars.all (· < fb 0) && S.C.regsL.all (fun q => q.2.under (fb 0)) &&
    S.C.regsR.all (fun q => q.2.under (fb 0)) && S.C.memL.under (fb 0) &&
    S.C.memR.under (fb 0) && S.C.facts.all (·.under (fb 0)) &&
    S.rank.cvBelow (fb 0) && S.N.cvBelow (fb 0) &&
    S.jumps.all (fun J => J.h != S.h && J.h != S.exit) &&
    S.maps.all (fun J => J.hd != S.h && J.hd != S.exit)

/-- The explored ends with their jumps. -/
def Spec.runs (c : Img) (D : DomT) : Option (List (Rel.Side × Path × List JRec)) :=
  if S.static then S.go I dec c D (S.jdepth + 1) 0 [] S.start (factsPath S.C.facts) else none

/-- A map jump's buffer lies in the zone: `sp` plus a constant, its `8·(N - k0)` bytes within the
    zone's part from `sp` up. -/
def Spec.bufZone (J : MapSpec) (oA : Rel.Side) (P : Path) : Bool :=
  match ((lin (J.subT oA J.base)).sub (lin (.var I.sp))).const? with
  | some k => decide (k.toNat ≤ S.wzh ∧ S.wz + S.wzh < 2 ^ 64) &&
      dec P (.bnot (.br .bltu (.lit (BitVec.ofNat 64 (S.wzh - k.toNat)))
        (.rop .mul (.lit 8) (J.subT oA (.rop .sub J.N J.k0))))) == some true
  | none => false

/-- The writes at a path end: its stores `storeOk`, over the start memory or over a map jump's
    fresh memory whose buffer is in the zone (that jump's head memory: stores `storeOk` over the
    start memory). -/
def Spec.writesOk (o : Rel.Side × Path × List JRec) : Bool :=
  let cells := S.cells.map (S.sT dec)
  let Mv := Rel.base S.start.mem
  (stores o.1.mem).all (fun p => storeOk I dec S.wz S.wzh cells o.2.1 p.1 p.2) &&
    (Rel.base o.1.mem == Mv || o.2.2.any fun r => match r with
      | (.map J, d, oA) => Rel.base o.1.mem == .mvar (fb d) && Rel.base oA.mem == Mv &&
          (stores oA.mem).all (fun p => storeOk I dec S.wz S.wzh cells o.2.1 p.1 p.2) &&
          S.bufZone I dec J oA o.2.1
      | _ => false)

/-- The buffer invariants read the cut's variables (below the jumps'), a fresh index and the cut's
    memory. -/
def Spec.bufsOk : Bool :=
  S.bufs.all fun B => decide (fb 0 ≤ B.cv) && !S.C.vars.contains B.cv &&
    Tm.within S.C.vars S.C.mem B.base && Tm.within S.C.vars S.C.mem B.N &&
    Tm.within (B.cv :: S.C.vars) S.C.mem B.h && S.C.vars.all (· < fb 0) && decide (S.C.mem < fb 0)

/-- One path end of the unit's exploration. -/
def Spec.endOkWith (bufCheck : BufInv → Rel.Side × Path × List JRec → Bool)
    (o : Rel.Side × Path × List JRec) : Bool :=
  S.writesOk I dec o && S.bufsOk &&
    match o.1.pc with
    | some p =>
      if p == S.h then
        checkCut I dec S.C [] o.1 o.1 o.2.1 &&
          dec o.2.1 (eqT (S.eT o.1 S.rank) (.rop .add (S.sT dec S.rank) (.lit 1))) == some true &&
          dec o.2.1 (.br .bltu (S.eT o.1 S.rank) (S.sT dec S.N)) == some true &&
          dec o.2.1 (eqT (S.eT o.1 S.N) (S.sT dec S.N)) == some true &&
          S.bufs.all (fun B => bufCheck B o)
      else if p == S.exit then
        dec o.2.1 (eqT (.rop .add (S.sT dec S.rank) (.lit 1)) (S.sT dec S.N)) == some true &&
          match S.exitC with
          | some C => C.wf && checkCut I dec C [] o.1 o.1 o.2.1 && C.pcLo == some S.exit &&
              C.pcR == S.exit && C.memRight == none &&
              S.exitBufs.all (fun B => decide (32 ≤ B.cv) && !C.vars.contains B.cv &&
                Tm.within C.vars C.mem B.base && Tm.within C.vars C.mem B.N && B.preOk dec C 3 o)
          | none => true
      else false
    | none => false

def Spec.endOk (o : Rel.Side × Path × List JRec) : Bool :=
  S.endOkWith I dec (fun B e => B.endOk dec S.C 3 e) o

/-- The explored ends of one unit with their jumps (empty if the exploration fails; `check`
    rejects that). -/
def Spec.endsJ (c : Img) (D : DomT) : List (Rel.Side × Path × List JRec) :=
  (S.runs I dec c D).getD []

/-- The explored ends of one unit. -/
def Spec.ends (c : Img) (D : DomT) : List (Rel.Side × Path) :=
  (S.endsJ I dec c D).map fun e => (e.1, e.2.1)

/-- The checks on a side's input cut, independent of its explored paths. -/
def Spec.pre : Bool :=
  S.C.wf && !S.C.retL && S.C.pcR == S.C.pcL && S.C.regsR == S.C.regsL &&
    S.C.slotsR == S.C.slotsL && S.C.memRight == none && !S.C.baseC && !S.C.baseR &&
    S.rank.regsOk true && S.N.regsOk true && S.cells.all (AExp.regsOk false) && S.exit != S.h &&
    (stores S.start.mem).all (fun p => inZoneH I S.wz S.wzh p.1 p.2)

/-- The side's check. -/
def Spec.check (c : Img) (D : DomT) : Bool :=
  S.pre I && match S.runs I dec c D with
    | some outs => outs.all fun e => S.endOk I dec e
    | none => false

end

section
variable {Img DomT : Type} (M : Mach Img DomT)

/-- The head invariant: the cut holds (one state on both of its sides) with rank `k` and bound
    `N`; the entry registers `w0`. -/
def Spec.Inv (I : Isa Img DomT) (S : Spec) (w0 : Nat → Word) (N : Nat) (k : Nat)
    (u : M.S) : Prop :=
  ∃ ρ : Env, CutHolds (M := M) I.ra S.C ρ (ρ.w I.ra) u u ∧ M.retOk (ρ.w I.ra) ∧ ρ.u = M.uf ∧
    (∀ i, i < 32 → ρ.w i = w0 i) ∧ (S.rank.eval (M.reg u) (M.mem u) ρ.w).toNat = k ∧
    (S.N.eval (M.reg u) (M.mem u) ρ.w).toNat = N ∧ ∀ B ∈ S.bufs, B.Holds S.C.mem ρ

/-- At the exit: the pc, live, and the exit cut (if any) with the entry registers `w0`. -/
def Spec.Exit (I : Isa Img DomT) (S : Spec) (w0 : Nat → Word) (u : M.S) : Prop :=
  M.pc u = S.exit ∧ M.live u ∧ ∀ C, S.exitC = some C → ∃ ρ : Env,
    CutHolds (M := M) I.ra C ρ (ρ.w I.ra) u u ∧ ρ.u = M.uf ∧ (∀ i, i < 32 → ρ.w i = w0 i) ∧
      ∀ B ∈ S.exitBufs, B.Holds C.mem ρ

def Spec.addrs (S : Spec) (u : M.S) : List Word := S.cells.map (·.eval (M.reg u) (M.mem u) fun _ => 0)

def Spec.Z (I : Isa Img DomT) (S : Spec) (w0 : Nat → Word) (x : Word) : Prop :=
  (zoneR (w0 I.sp) S.zone S.zoneHi).mem x

/-- The write zone. -/
def Spec.WZ (I : Isa Img DomT) (S : Spec) (w0 : Nat → Word) (x : Word) : Prop :=
  (zoneR (w0 I.sp) S.wz S.wzh).mem x

/-- What a segment from `u` to `u'` is, symbolically: a valuation that represents the head's
    cut at `u`, under which an explored end's path holds, the end represents `u'`, and its jumps'
    results are their folds. -/
def Spec.SegEndAt (I : Isa Img DomT) (S : Spec) (ends : List (Rel.Side × Path × List JRec))
    (fact : JRec → Env → Prop)
    (w0 : Nat → Word) (u u' : M.S) : Prop :=
  ∃ ρ : Env, (∀ i, i < 32 → ρ.w i = w0 i) ∧ ρ.u = M.uf ∧ Rep M I.ra ρ S.start u ∧
    (factsPath S.C.facts).Holds ρ ∧
    ∃ e ∈ ends, e.2.1.Holds ρ ∧ Rep M I.ra ρ e.1 u' ∧
      (∀ r ∈ e.2.2, fact r ρ) ∧ ∀ B ∈ S.bufs, B.Holds S.C.mem ρ

abbrev Spec.SegEnd (I : Isa Img DomT) (dec : Path → Tm → Option Bool) (S : Spec) (c : Img) (D : DomT)
    (w0 : Nat → Word) (u u' : M.S) : Prop :=
  S.SegEndAt M I (S.endsJ I dec c D) (fun r => r.1.Fact r.2.1 r.2.2) w0 u u'

end

section
variable {Img DomT : Type} {M : Mach Img DomT} {I : Isa Img DomT} {dec : Path → Tm → Option Bool}
  {S : Spec}

theorem regs_of_rep {ρ : Env} {σ : Rel.Side} {u : M.S} (h : Rep M I.ra ρ σ u) (cvT : Nat → Tm)
    (e : AExp) {b : Bool} (he : e.regsOk b = true) :
    (e.toTm σ cvT).W ρ = e.eval (M.reg u) (M.mem u) (fun v => (cvT v).W ρ) := by
  rw [AExp.toTm_W, ← h.2.2.2.2.1]
  exact AExp.eval_congr e he (fun r hr => h.get hr) fun _ => rfl

/-- A cell's value does not depend on the cut variables. -/
theorem cell_cv {g : Nat → Word} {m : Word → Byte} {cv cv' : Nat → Word} (e : AExp)
    (he : e.regsOk false = true) : e.eval g m cv = e.eval g m cv' :=
  AExp.eval_congr e he (fun _ _ => rfl) (fun h => by cases h)

theorem sT_W (hdec : DecSound dec) {ρ : Env} (hP : (factsPath S.C.facts).Holds ρ) (e : AExp) :
    (S.sT dec e).W ρ = (e.toTm S.start .var).W ρ :=
  simpP_W hdec hP _

/-- The cut variables after re-establishing the cut at an end are the end-side terms' values. -/
theorem cutUsing_w (ρ : Env) (o : Rel.Side) (μ : Nat → Option Tm) (v : Nat) :
    (ρ.cutUsing (pin S.C [] o o) μ).w v = (S.cvE o v).W ρ := by
  simp only [Env.cutUsing, Spec.cvE]
  split <;> rename_i h <;> simp [h] <;> rfl

theorem cutHolds_agree {ra : Nat} {C : Cut} {ρ ρ' : Env} {raw : Word} {uL uR : M.S} {k : Nat}
    (h : CutHolds (M := M) ra C ρ raw uL uR) (hag : Agree k ρ ρ')
    (hrL : C.regsL.all (fun q => q.2.under k) = true)
    (hrR : C.regsR.all (fun q => q.2.under k) = true)
    (hmL : C.memL.under k = true) (hmR : C.memR.under k = true)
    (hf : C.facts.all (·.under k) = true) : CutHolds (M := M) ra C ρ' raw uL uR := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := h
  refine ⟨h1, h2, h3, h4, h5, h6, fun q hq => ?_, fun q hq => ?_, ?_, ?_, fun f hf' => ?_⟩
  · rw [hag.W _ (List.all_eq_true.1 hrL q hq)]; exact h7 q hq
  · rw [hag.W _ (List.all_eq_true.1 hrR q hq)]; exact h8 q hq
  · rw [hag.M _ hmL]; exact h9
  · rw [hag.M _ hmR]; exact h10
  · rw [hag.B _ (List.all_eq_true.1 hf f hf')]; exact h11 f hf'

theorem findJ_h {p : Word} {J : Jmp} (h : S.findJ p = some J) : J.h = p := by
  unfold Spec.findJ at h
  split at h
  · rename_i J' hJ'
    cases h
    have := List.find?_some hJ'
    simp only [beq_iff_eq] at this
    exact this
  · obtain ⟨J', hJ', rfl⟩ := Option.map_eq_some_iff.1 h
    have := List.find?_some hJ'
    simp only [beq_iff_eq] at this
    exact this

/-- Stores that are `storeOk`, at a byte outside the zone and the cells: the memory below them. -/
theorem storeOk_M (hdec : DecSound dec) {z zh : Nat} {cells : List Tm} {P : Path} {ρ : Env}
    {t : Tm} (hs : (stores t).all (fun p => storeOk I dec z zh cells P p.1 p.2) = true)
    (hP : P.Holds ρ) {x : Word} (hz : ¬ (zoneR (ρ.w I.sp) z zh).mem x)
    (hc : ∀ c ∈ cells, c.W ρ ≠ x) : t.M ρ x = (Rel.base t).M ρ x := by
  rw [M_of_not_stores ρ x _ ?_]
  intro p hp
  have hok := List.all_eq_true.1 hs p hp
  refine Nat.le_of_not_lt fun hlt => ?_
  unfold storeOk at hok
  rcases Bool.or_eq_true_iff.1 hok with hzn | hall
  · exact hz (inZoneH_sound I ρ hzn hlt)
  · have hi := List.all_eq_true.1 hall _ (List.mem_range.2 hlt)
    obtain ⟨c, hcm, hd⟩ := List.any_eq_true.1 hi
    have hb := hdec ρ P _ true (by simpa using hd) hP
    rw [eqT_B] at hb
    have hcx : c.W ρ = x := by
      have e := (beq_iff_eq.1 hb).symm
      rw [e]
      show evalR .add (p.1.W ρ) (BitVec.ofNat 64 (x - p.1.W ρ).toNat) = x
      simp only [evalR, BitVec.ofNat_toNat, BitVec.setWidth_eq]
      bv_omega
    exact hc c hcm hcx

/-- **Writes, sound.** At an end whose path holds and whose jumps' facts hold, a byte outside the
    zone and the cells holds what the start memory below its stores holds. -/
theorem Spec.writesOk_sound (hdec : DecSound dec) {o : Rel.Side × Path × List JRec}
    (hw : S.writesOk I dec o = true) {ρ : Env} (hP : o.2.1.Holds ρ)
    (hF : ∀ J d head, (.map J, d, head) ∈ o.2.2 → J.stable d head = true ∧ J.Fact d head ρ)
    {x : Word}
    (hz : ¬ (zoneR (ρ.w I.sp) S.wz S.wzh).mem x)
    (hc : ∀ c ∈ S.cells.map (S.sT dec), c.W ρ ≠ x) :
    o.1.mem.M ρ x = (Rel.base S.start.mem).M ρ x := by
  unfold Spec.writesOk at hw
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, List.any_eq_true] at hw
  obtain ⟨hs, hb⟩ := hw
  rw [storeOk_M hdec hs hP hz hc]
  rcases hb with hb | ⟨⟨J, d, oA⟩, hr, hm⟩
  · rw [hb]
  cases J with
  | sum _ => simp at hm
  | map J =>
  simp only [Bool.and_eq_true, beq_iff_eq] at hm
  obtain ⟨⟨⟨hbm, hbA⟩, hsA⟩, hbz⟩ := hm
  obtain ⟨hst, ⟨hM1, -⟩, hBd⟩ := hF J d oA hr
  have hst' := hst
  unfold MapSpec.stable at hst'
  simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, List.all_eq_true] at hst'
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hpins, -⟩, hbM⟩, hkeep⟩, hmr⟩, hbC⟩, hbR⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := hst'
  have hθ : ∀ i t, pin J.C [] oA oA i = some t → isWT t = true := fun i t h => by
    by_cases hi : i ∈ J.C.vars
    · have := hpins i hi; rw [h] at this; simp only [Bool.and_eq_true] at this; exact this.2
    · rw [pin_none hi] at h; cases h
  have hμ := cutMemories_isM (C := J.C) (σL := oA) (σR := oA) hbM (by simp [hmr])
  let ρb := J.bEnv oA ρ
  have hsub : ∀ t, (J.subT oA t).W ρ = t.W ρb := fun t => by
    show ((substUsing _ _ t).eval ρ).W = _
    rw [substUsing_eval' ρ hθ hμ]; rfl
  have hCm : ρb.m J.C.mem = oA.mem.M ρ := by
    simp only [ρb, MapSpec.bEnv, Env.cutUsing, Cut.memories, hmr, hkeep, Cut.base, hbC, hbR]
    simp
  -- the buffer is in the zone, so `x` is outside it
  have hout : 8 * (J.NN ρb).toNat ≤ (x - J.base.W ρb).toNat := by
    refine Nat.le_of_not_lt fun hlt => hz ?_
    unfold Spec.bufZone at hbz
    split at hbz
    · rename_i k hk
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hbz
      obtain ⟨⟨hkz, hzz⟩, hd⟩ := hbz
      have hk' := LinW.const?_eval ρ hk
      simp only [LinW.eval_sub, lin_eval, Tm.W_var] at hk'
      rw [hsub] at hk'
      have h8 := hdec ρ o.2.1 _ true hd hP
      have hm8 : (Tm.rop .mul (.lit 8) (J.subT oA (.rop .sub J.N J.k0))).W ρ = 8 * J.NN ρb := by
        show evalR .mul 8 ((J.subT oA (.rop .sub J.N J.k0)).W ρ) = _
        rw [hsub]; rfl
      have hBd' : (J.base.W ρb).toNat + 8 * (J.NN ρb).toNat < 2 ^ 64 := hBd
      have h8N : (8 * J.NN ρb).toNat = 8 * (J.NN ρb).toNat := by
        rw [BitVec.toNat_mul]; simp; omega
      have hl : (Tm.lit (BitVec.ofNat 64 (S.wzh - k.toNat))).W ρ =
          BitVec.ofNat 64 (S.wzh - k.toNat) := rfl
      rw [Tm.B_bnot, show ∀ A B : Tm, Tm.br .bltu A B = NLemma.ltT A B from fun _ _ => rfl,
        NLemma.ltT_B, hm8, hl] at h8
      simp only [Bool.not_eq_true', decide_eq_false_iff_not, Nat.not_lt] at h8
      have h8' := h8
      rw [h8N, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h8'
      unfold zoneR Shared.Region.mem
      simp only
      have hz64 : (BitVec.ofNat 64 S.wz).toNat = S.wz := by simp; omega
      generalize J.base.W ρb = b at hk' hlt
      generalize (J.NN ρb).toNat = nn at hlt h8'
      bv_omega
    · cases hbz
  rw [hbm]
  show ρ.m (fb d) x = _
  rw [hM1 x hout, hCm, storeOk_M hdec hsA hP hz hc, hbA]

/-- Replay the checker with a semantic fact supplied at each checked jump. -/
theorem go_sound_with (hI : Sym M I) (hdec : DecSound dec) {c : Img} {D : DomT} (w0 : Nat → Word)
    (hcc : CallsOk M I.ra (S.cfg I c D)) {sf : M.S}
    (fact : JRec → Env → Prop)
    (scope : Env → Prop) (before : List JRec → JRec → Path → Bool)
    (after : JRec → Path → Path)
    (keepScope : ∀ d {ρ ρ'}, Agree (fb d) ρ ρ' → scope ρ → scope ρ')
    (after_sound : ∀ (r : JRec) {P ρ}, scope ρ → fact r ρ →
      P.Holds ρ → (after r P).Holds ρ)
    (transport : ∀ (r : JRec) {ρ ρ'}, r.1.stable r.2.1 r.2.2 = true →
      Agree (fb r.2.1 + 1) ρ ρ' → fact r ρ → fact r ρ')
    (jump : ∀ {J : Jmp} {d o P ρ u m} {rs : List JRec},
      S.findJ J.h = some J → J.jumpOk I dec c D d o P = true →
      before rs (J, d, o) P = true → o.pc = some J.h →
      (∀ i, i < 32 → ρ.w i = w0 i) → ρ.u = M.uf → M.retOk (ρ.w I.ra) →
      Rep M I.ra ρ o u → P.Holds ρ → (∀ r ∈ rs, fact r ρ) →
      Core.Run.N (M.step c) (M.inD D) m u sf →
      ∃ uE n, n < m ∧ Core.Run.N (M.step c) (M.inD D) n uE sf ∧
        Core.Steps (M.step c) (M.inD D) u uE ∧ ∃ ρ' : Env, Agree (fb d) ρ ρ' ∧
        Rep M I.ra ρ' (J.cont d o) uE ∧ (J.contPath d o P).Holds ρ' ∧ fact (J, d, o) ρ') :
    ∀ n d rs σ P outs, S.goWith I dec c D before after n d rs σ P = some outs →
    ∀ (ρ : Env) (s : M.S) (m0 : Nat), (∀ i, i < 32 → ρ.w i = w0 i) → ρ.u = M.uf →
      M.retOk (ρ.w I.ra) → Rep M I.ra ρ σ s → P.Holds ρ → σ.pc.isSome → scope ρ →
      (∀ r ∈ rs, r.2.1 < d ∧ r.1.stable r.2.1 r.2.2 = true ∧ fact r ρ) →
      Core.Run.N (M.step c) (M.inD D) m0 s sf →
      ∃ e ∈ outs, ∃ u2 m ρ', m < m0 ∧ Core.Run.N (M.step c) (M.inD D) m u2 sf ∧
        Core.Steps (M.step c) (M.inD D) s u2 ∧ Agree (fb d) ρ ρ' ∧ e.2.1.Holds ρ' ∧
        Rep M I.ra ρ' e.1 u2 ∧ ∀ r ∈ e.2.2, fact r ρ' := by
  intro n
  induction n with
  | zero => intro d rs σ P outs h; simp [Spec.goWith] at h
  | succ n ih =>
    intro d rs σ P outs h ρ s m0 hw hu hret hrep hP hsome hscope hrs hrun
    unfold Spec.goWith at h
    split at h
    · cases h
    rename_i outs0 hexp
    obtain ⟨o, ho, hpo, u, m, hr, hru, hm, hst⟩ :=
      explore_sound hI (S.cfg I c D) rfl (decBits_sound (decLem_sound S.decX_sound))
        (resolveP_ld (decLem_sound S.decX_sound)) hcc hret hu S.fuel [] σ (S.seedPath d P) outs0
        hexp s m0 hrep (S.seedPath_holds hP) hsome hrun
    obtain ⟨a, ha, hsub⟩ := optJoin_sub h _ (List.mem_map_of_mem ho)
    split at ha
    · rename_i J hJ
      split at ha
      · rename_i hjok
        obtain ⟨checkedJump, checkedModel⟩ := Bool.and_eq_true_iff.mp hjok
        have hpc : o.1.pc = some J.h := by
          obtain ⟨p, hp, hf⟩ := Option.bind_eq_some_iff.1 hJ
          rw [hp, findJ_h hf]
        have declared : S.findJ J.h = some J := by
          simpa only [hpc, Option.bind_some] using hJ
        obtain ⟨uE, m', hm', hrunE, hstE, ρ1, hag1, hrep1, hpath1, hfact1⟩ :=
          jump declared checkedJump checkedModel hpc hw hu hret hr hpo
            (fun r hmem => (hrs r hmem).2.2) hru
        have h32 : ∀ i, i < 32 → i < fb d := fun i hi => by unfold fb; omega
        have hw1 : ∀ i, i < 32 → ρ1.w i = w0 i := fun i hi => by rw [hag1.w i (h32 i hi)]; exact hw i hi
        have hret1 : M.retOk (ρ1.w I.ra) := by rw [hag1.w _ (h32 _ hI.ra_lt)]; exact hret
        have hrs1 : ∀ r ∈ rs ++ [(J, d, o.1)], r.2.1 < d + 1 ∧ r.1.stable r.2.1 r.2.2 = true ∧
            fact r ρ1 := by
          intro r hr'
          rcases List.mem_append.1 hr' with hr' | hr'
          · obtain ⟨hd, hs, hf⟩ := hrs r hr'
            exact ⟨by omega, hs, transport r hs (hag1.mono (Nat.le_of_lt (fb_mono hd))) hf⟩
          · simp only [List.mem_singleton] at hr'; subst hr'
            exact ⟨by simp, Jmp.jumpOk_stable checkedJump, hfact1⟩
        have scope1 := keepScope d hag1 hscope
        let extra := after (J, d, o.1) (J.contPath d o.1 o.2)
        have path1 : (if extra.isEmpty then J.contPath d o.1 o.2
            else J.contPath d o.1 o.2 ++ extra).Holds ρ1 := by
          split
          · exact hpath1
          · intro q member
            rcases List.mem_append.mp member with old | added
            · exact hpath1 q old
            · exact after_sound (J, d, o.1) scope1 hfact1 hpath1 q added
        obtain ⟨e, he, u2, m2, ρ2, hm2, hrun2, hst2, hag2, hP2, hrep2, hF2⟩ :=
          ih (d + 1) _ _ _ a ha ρ1 uE m' hw1 (hag1.u.trans hu) hret1 hrep1 path1
            (Jmp.cont_pc J d o.1) scope1 hrs1 hrunE
        have hdd : fb d ≤ fb (d + 1) := Nat.le_of_lt (Nat.lt_of_succ_lt (fb_mono (Nat.lt_succ_self d)))
        exact ⟨e, hsub e he, u2, m2, ρ2, by omega, hrun2, hst.trans (hstE.trans hst2),
          hag1.trans hag2 hdd, hP2, hrep2, hF2⟩
      · cases ha
    · simp only [Option.some.injEq] at ha
      subst ha
      exact ⟨(o.1, o.2, rs), hsub _ (List.mem_singleton_self _), u, m, ρ, hm, hru, hst,
        Agree.refl _ _, hpo, hr, fun r hr' => (hrs r hr').2.2⟩

/-- **The exploration with jumps, sound.** From a state the start represents, under a valuation
    where the path holds and the jumps behind have their folds, the run reaches a state an end
    represents, under a valuation that agrees below `fb d` and gives the jumps on the way. -/
theorem go_sound (hI : Sym M I) (hdec : DecSound dec) {c : Img} {D : DomT} (w0 : Nat → Word)
    (hcc : CallsOk M I.ra (S.cfg I c D)) {sf : M.S} : ∀ n d rs σ P outs, S.go I dec c D n d rs σ P = some outs →
    ∀ (ρ : Env) (s : M.S) (m0 : Nat), (∀ i, i < 32 → ρ.w i = w0 i) → ρ.u = M.uf →
      M.retOk (ρ.w I.ra) → Rep M I.ra ρ σ s → P.Holds ρ → σ.pc.isSome →
      (∀ r ∈ rs, r.2.1 < d ∧ r.1.stable r.2.1 r.2.2 = true ∧ r.1.Fact r.2.1 r.2.2 ρ) →
      Core.Run.N (M.step c) (M.inD D) m0 s sf →
      ∃ e ∈ outs, ∃ u2 m ρ', m < m0 ∧ Core.Run.N (M.step c) (M.inD D) m u2 sf ∧
        Core.Steps (M.step c) (M.inD D) s u2 ∧ Agree (fb d) ρ ρ' ∧ e.2.1.Holds ρ' ∧
        Rep M I.ra ρ' e.1 u2 ∧ ∀ r ∈ e.2.2, r.1.Fact r.2.1 r.2.2 ρ' := by
  intro n d rs σ P outs accept ρ s m0 hw hu hret hrep hP hsome hrs hrun
  exact go_sound_with hI hdec w0 hcc (fun r => r.1.Fact r.2.1 r.2.2) (fun _ => True)
    (fun _ _ _ => true) (fun _ _ => [])
    (fun _ {_ _} _ _ => trivial) (fun _ {_ _} _ _ _ _ h => nomatch h)
    (fun r {_ _} hs hag hf => r.1.fact_congr hs hag hf)
    (fun _ hj _ hpc hw hu hret hrep hP _ hrun =>
      Jmp.jump_sound hI hdec hj hpc w0 hw hu hret hrep hP hrun)
    n d rs σ P outs accept ρ s m0 hw hu hret hrep hP hsome trivial hrs hrun

/-- Form a checked segment from the explored ends and the locally checked loop invariants. -/
theorem spec_seg_at_with (hI : Sym M I) (hdec : DecSound dec) {c : Img} {D : DomT}
    (w0 : Nat → Word) (N : Nat) {outs : List (Rel.Side × Path × List JRec)}
    {fact : JRec → Env → Prop}
    (mapFact : ∀ J d head ρ, fact (.map J, d, head) ρ → J.stable d head = true ∧ J.Fact d head ρ)
    (hpre : S.pre I = true) (hstat : S.static = true)
    {bufCheck : BufInv → Rel.Side × Path × List JRec → Bool}
    (hex : outs.all (S.endOkWith I dec bufCheck) = true)
    (bufSound : ∀ e ∈ outs, ∀ B ∈ S.bufs, bufCheck B e = true →
      S.C.memRight = none → 32 ≤ B.cv → B.cv ∉ S.C.vars →
      Tm.within S.C.vars S.C.mem B.base = true → Tm.within S.C.vars S.C.mem B.N = true →
      ∀ ρ : Env, e.2.1.Holds ρ → B.Holds S.C.mem ρ →
      (∀ r ∈ mapRecs e.2.2, r.1.stable r.2.1 r.2.2 = true ∧ r.1.Fact r.2.1 r.2.2 ρ) →
      B.Holds S.C.mem (ρ.cutUsing (pin S.C [] e.1 e.1) (S.C.memories e.1 e.1)))
    (walk : ∀ k u n sf (ρ : Env), S.Inv M I w0 N k u →
      (∀ i, i < 32 → ρ.w i = w0 i) → ρ.u = M.uf → M.retOk (ρ.w I.ra) →
      Rep M I.ra ρ S.start u → (factsPath S.C.facts).Holds ρ →
      Core.Run.N (M.step c) (M.inD D) n u sf →
      ∃ e ∈ outs, ∃ u2 m ρ', m < n ∧ Core.Run.N (M.step c) (M.inD D) m u2 sf ∧
        Core.Steps (M.step c) (M.inD D) u u2 ∧ Agree (fb 0) ρ ρ' ∧ e.2.1.Holds ρ' ∧
        Rep M I.ra ρ' e.1 u2 ∧ ∀ r ∈ e.2.2, fact r ρ') :
    ∀ k u n sf, S.Inv M I w0 N k u → k < N → Core.Run.N (M.step c) (M.inD D) n u sf →
      ∃ u' m, m < n ∧ Core.Run.N (M.step c) (M.inD D) m u' sf ∧
        Core.Steps (M.step c) (M.inD D) u u' ∧
        (∀ x, x ∉ S.addrs M u → ¬ S.WZ I w0 x → M.mem u' x = M.mem u x) ∧
        S.SegEndAt M I outs fact w0 u u' ∧
        (k + 1 < N → S.Inv M I w0 N (k + 1) u') ∧ (k + 1 = N → S.Exit M I w0 u') := by
  intro k u n sf hinv hkN hrun
  unfold Spec.pre at hpre
  simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, bne_iff_ne, ne_eq,
    List.all_eq_true] at hpre
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hwf, hretL⟩, hpcR⟩, _⟩, _⟩, hmemR⟩, _⟩, _⟩, hrk⟩, hNk⟩,
    hcells⟩, _⟩, hzst⟩ := hpre
  simp only [Spec.static, Bool.and_eq_true] at hstat
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨_, hrLB⟩, hrRB⟩, hmLB⟩, hmRB⟩, hfB⟩, hrkB⟩, hNB⟩, _⟩, _⟩ := hstat
  have savedInv := hinv
  obtain ⟨ρ, hc, hret, huf, hw, hk, hN, hB⟩ := hinv
  have hpcLo : S.C.pcLo = some S.h := by simp [Cut.pcLo, hretL, Spec.h]
  have hrep : Rep M I.ra (startEnv (M := M) ρ u u) S.start u := by
    have := (cutSide_rep (M := M) hwf hc rfl).1
    rw [hpcLo] at this; exact this
  let ρs := startEnv (M := M) ρ u u
  have hfactsOf : ∀ ρ0 : Env, CutHolds (M := M) I.ra S.C ρ0 (ρ0.w I.ra) u u →
      (factsPath S.C.facts).Holds (startEnv (M := M) ρ0 u u) := fun ρ0 hc0 => by
    refine factsPath_holds fun f hf => ?_
    have hn : noHv f = true := by
      simp only [Cut.wf, Bool.and_eq_true, List.all_eq_true] at hwf
      exact hwf.1.1.1.1.2 f hf
    have := hc0.2.2.2.2.2.2.2.2.2.2 f hf
    show (f.eval (startEnv (M := M) ρ0 u u)).B = true
    rw [show startEnv (M := M) ρ0 u u =
      { ρ0 with h := fun side r => if side then Gen.regN (M := M) u r else Gen.regN (M := M) u r }
      from rfl, noHv_eval _ f hn]
    exact this
  have hfacts : (factsPath S.C.facts).Holds ρs := hfactsOf ρ hc
  have h32 : ∀ i, i < 32 → i < fb 0 := fun i hi => by unfold fb; omega
  obtain ⟨e, he, u2, m, ⟨xw, xh, xm, xu⟩, hm, hrun2, hsteps, hag, hpo, hr2, hModel⟩ :=
    walk k u n sf ρs savedInv hw huf hret hrep hfacts hrun
  let ρx : Env := ⟨xw, xh, xm, xu⟩
  have hF : ∀ J d head, (.map J, d, head) ∈ e.2.2 → J.stable d head = true ∧ J.Fact d head ρx :=
    fun J d head hr => mapFact J d head ρx (hModel _ hr)
  -- the end valuation also represents the head's cut at `u`
  let ρ'' : Env := ⟨xw, ρ.h, xm, xu⟩
  have hag'' : Agree (fb 0) ρ ρ'' := ⟨fun i hi => hag.w i hi, rfl, hag.m, hag.u⟩
  have hra'' : ρ''.w I.ra = ρ.w I.ra := hag''.w _ (h32 _ hI.ra_lt)
  have hc'' : CutHolds (M := M) I.ra S.C ρ'' (ρ''.w I.ra) u u := by
    rw [hra'']; exact cutHolds_agree hc hag'' hrLB hrRB hmLB hmRB hfB
  have hstart : startEnv (M := M) ρ'' u u = ρx := by
    have hh : xh = ρs.h := hag.h
    show startEnv (M := M) ρ'' u u = ⟨xw, xh, xm, xu⟩
    rw [hh]; rfl
  have hrepx : Rep M I.ra ρx S.start u := by
    have := (cutSide_rep (M := M) hwf hc'' rfl).1
    rw [hpcLo, hstart] at this; exact this
  have hfactsx : (factsPath S.C.facts).Holds ρx := by rw [← hstart]; exact hfactsOf ρ'' hc''
  have hwx : ∀ i, i < 32 → ρx.w i = w0 i := fun i hi => by
    rw [show ρx.w i = ρs.w i from hag.w i (h32 i hi)]; exact hw i hi
  have hux : ρx.u = M.uf := hag.u.trans huf
  have hrax : ρx.w I.ra = ρ.w I.ra := hag.w _ (h32 _ hI.ra_lt)
  have hend := List.all_eq_true.1 hex e he
  unfold Spec.endOkWith at hend
  simp only [Bool.and_eq_true] at hend
  obtain ⟨⟨hwr, hbs⟩, hcase⟩ := hend
  have hbs' : ∀ B ∈ S.bufs, (fb 0 ≤ B.cv ∧ B.cv ∉ S.C.vars) ∧
      Tm.within S.C.vars S.C.mem B.base = true ∧ Tm.within S.C.vars S.C.mem B.N = true ∧
      Tm.within (B.cv :: S.C.vars) S.C.mem B.h = true ∧ (∀ v ∈ S.C.vars, v < fb 0) ∧
      S.C.mem < fb 0 := fun B hBm => by
    have := List.all_eq_true.1 hbs B hBm
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', List.all_eq_true] at this
    obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := this
    exact ⟨⟨h1, fun hm' => absurd ((List.contains_iff_mem.2 hm').symm.trans h2) (by decide)⟩,
      h3, h4, h5, h6, h7⟩
  have hBx : ∀ B ∈ S.bufs, B.Holds S.C.mem ρx := fun B hBm => by
    obtain ⟨-, hb, hNb, hh, hvs, hmv⟩ := hbs' B hBm
    exact BufInv.holds_agree hb hNb hh (fun i hi => hag''.w i (by
        rcases hi with hi | hi
        · exact h32 i hi
        · exact hvs i hi)) (hag''.m _ hmv) hag''.u (hB B hBm)
  refine ⟨u2, m, hm, hrun2, hsteps, ?_, ⟨ρx, hwx, hux, hrepx, hfactsx, e, he, hpo, hr2, hModel,
    hBx⟩, ?_⟩
  · -- writes
    intro x hx hz
    have hsp : ρx.w I.sp = w0 I.sp := hwx I.sp hI.sp_lt
    rw [hr2.2.2.2.2.1, hrepx.2.2.2.2.1]
    rw [S.writesOk_sound hdec hwr hpo hF (by rw [hsp]; exact hz) (fun ct hct e' => ?_)]
    · refine (M_of_not_stores ρx x _ fun p hp => Nat.le_of_not_lt fun hlt => hz ?_).symm
      show (zoneR (w0 I.sp) S.wz S.wzh).mem x
      rw [← hsp]; exact inZoneH_sound I ρx (hzst p hp) hlt
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hct
      apply hx
      rw [sT_W hdec hfactsx, regs_of_rep hrepx _ a (hcells a ha), cell_cv a (hcells a ha)] at e'
      exact List.mem_map.2 ⟨a, ha, e'⟩
  -- the rank, N and the cut at the end
  have dB : ∀ t, dec e.2.1 t = some true → t.B ρx = true := fun t h => hdec ρx e.2.1 t true h hpo
  have evS : ∀ a : AExp, a.regsOk true = true → a.cvBelow (fb 0) = true →
      (S.sT dec a).W ρx = a.eval (M.reg u) (M.mem u) ρ.w := fun a ha hb => by
    rw [sT_W hdec hfactsx, regs_of_rep hrepx _ a ha]
    exact AExp.eval_cvBelow (fun v hv => hag.w v hv) a hb
  have evE : ∀ a : AExp, a.regsOk true = true →
      (S.eT e.1 a).W ρx = a.eval (M.reg u2) (M.mem u2) (fun v => (S.cvE e.1 v).W ρx) :=
    fun a ha => regs_of_rep hr2 _ a ha
  have hN64 : N < 2 ^ 64 := hN ▸ (S.N.eval (M.reg u) (M.mem u) ρ.w).isLt
  have succNat : ∀ a : Word, a.toNat = k → (a + 1).toNat = k + 1 := fun a ha => by
    rw [BitVec.toNat_add, ha]; simp; omega
  have plusOne : dec e.2.1 (eqT (.rop .add (S.sT dec S.rank) (.lit 1)) (S.sT dec S.N)) = some true →
      k + 1 = N := fun h => by
    have := dB _ h
    rw [eqT_B, beq_iff_eq] at this
    change evalR .add ((S.sT dec S.rank).W ρx) 1 = _ at this
    rw [evS _ hrk hrkB, evS _ hNk hNB] at this
    simp only [evalR] at this
    rw [← hN, ← this, succNat _ hk]
  split at hcase
  · rename_i p hp
    split at hcase
    · rename_i hph
      simp only [beq_iff_eq] at hph
      subst hph
      simp only [Bool.and_eq_true, beq_iff_eq] at hcase
      obtain ⟨⟨⟨⟨hcut, hr1⟩, hlt1⟩, hNe⟩, hbE⟩ := hcase
      -- rank' = k + 1 < N, N' = N
      let ρ' := ρx.cutUsing (pin S.C [] e.1 e.1) (S.C.memories e.1 e.1)
      have hw' : ρ'.w = fun v => (S.cvE e.1 v).W ρx := funext fun v => cutUsing_w ρx e.1 _ v
      have hrank : (S.rank.eval (M.reg u2) (M.mem u2) ρ'.w).toNat = k + 1 := by
        have := dB _ hr1
        rw [eqT_B, beq_iff_eq, evE _ hrk] at this
        change _ = evalR .add ((S.sT dec S.rank).W ρx) 1 at this
        rw [evS _ hrk hrkB] at this; simp only [evalR] at this
        rw [hw', this, succNat _ hk]
      have hlt : k + 1 < N := by
        have := dB _ hlt1
        rw [show Tm.br .bltu (S.eT e.1 S.rank) (S.sT dec S.N) =
          NLemma.ltT (S.eT e.1 S.rank) (S.sT dec S.N) from rfl, NLemma.ltT_B, evE _ hrk,
          evS _ hNk hNB, ← hw', hrank, hN] at this
        simpa using this
      have hNn : (S.N.eval (M.reg u2) (M.mem u2) ρ'.w).toNat = N := by
        have := dB _ hNe
        rw [eqT_B, beq_iff_eq, evE _ hNk, evS _ hNk hNB] at this
        rw [hw', this, hN]
      refine ⟨fun _ => ?_, fun h => absurd h (by omega)⟩
      have hvars : ∀ i, i < 32 → i ∉ S.C.vars := fun i hi hm => by
        simp only [Cut.wf, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hwf
        have := hwf.1.1.1.1.1.1.1 i hm; omega
      have hpL : e.1.pc = S.C.pcLo := by rw [hp, hpcLo]
      have hpR : e.1.pc = some S.C.pcR := by rw [hp, hpcR]; rfl
      have hch := checkCut_sound hI hdec hcut hr2 hr2 hpL hpR hpo
      have ew : ∀ i, i < 32 → ρ'.w i = ρ.w i := fun i hi => by
        simp only [ρ', Env.cutUsing, pin_none (hvars i hi)]
        exact hag.w i (h32 i hi)
      have era := ew I.ra hI.ra_lt
      refine ⟨ρ', ?_, ?_, ?_, ?_, hrank, hNn, fun B hBm => ?_⟩
      rotate_left 4
      · obtain ⟨⟨h0, hnv⟩, hb, hNb, -, -, -⟩ := hbs' B hBm
        refine bufSound e he B hBm (List.all_eq_true.1 hbE B hBm) hmemR
          (Nat.le_trans (by unfold fb; omega) h0) hnv hb hNb ρx hpo (hBx B hBm) fun r hr => ?_
        exact hF _ _ _ (mem_mapRecs hr)
      · rw [era, ← hrax]; exact hch
      · rw [era]; exact hret
      · show ρx.u = _; exact hux
      · intro i hi; rw [ew i hi]; exact hw i hi
    · split at hcase
      · rename_i hpe
        simp only [beq_iff_eq] at hpe
        subst hpe
        simp only [Bool.and_eq_true, beq_iff_eq] at hcase
        obtain ⟨hcase, hxc⟩ := hcase
        have hkN' := plusOne hcase
        refine ⟨fun h => absurd hkN' (by omega), fun _ => ⟨?_, hr2.2.1, ?_⟩⟩
        · have := hr2.1; rw [hp] at this; exact this
        · intro C hC
          simp only [hC, Bool.and_eq_true, beq_iff_eq] at hxc
          obtain ⟨⟨⟨⟨⟨hwfC, hcutC⟩, hpLo⟩, hpRC⟩, hmrC⟩, hbufsC⟩ := hxc
          have hvarsC : ∀ i, i < 32 → i ∉ C.vars := fun i hi hm => by
            simp only [Cut.wf, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hwfC
            have := hwfC.1.1.1.1.1.1.1 i hm; omega
          have hch := checkCut_sound hI hdec hcutC hr2 hr2 (by rw [hp, hpLo]) (by rw [hp, hpRC]) hpo
          have ew : ∀ i, i < 32 → (ρx.cutUsing (pin C [] e.1 e.1) (C.memories e.1 e.1)).w i =
              ρx.w i := fun i hi => by
            simp only [Env.cutUsing, pin_none (hvarsC i hi)]
          refine ⟨ρx.cutUsing (pin C [] e.1 e.1) (C.memories e.1 e.1), ?_, hux,
            fun i hi => (ew i hi).trans (hwx i hi), fun B hBm => ?_⟩
          · rw [ew _ hI.ra_lt]; exact hch
          · have hB1 := List.all_eq_true.1 hbufsC B hBm
            simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hB1
            obtain ⟨⟨⟨⟨hcv, hnv⟩, hb⟩, hN⟩, hpre⟩ := hB1
            exact BufInv.preOk_sound hdec hpre hmrC hcv
              (fun hm => by simp at hnv; exact hnv hm) hb hN hpo
              fun r hr => hF _ _ _ (mem_mapRecs hr)
      · cases hcase
  · cases hcase

/-- Use the default symbolic buffer end check to form a segment. -/
theorem spec_seg_at (hI : Sym M I) (hdec : DecSound dec) {c : Img} {D : DomT}
    (w0 : Nat → Word) (N : Nat) {outs : List (Rel.Side × Path × List JRec)}
    {fact : JRec → Env → Prop}
    (mapFact : ∀ J d head ρ, fact (.map J, d, head) ρ → J.stable d head = true ∧ J.Fact d head ρ)
    (hpre : S.pre I = true) (hstat : S.static = true)
    (hex : outs.all (S.endOk I dec) = true)
    (walk : ∀ k u n sf (ρ : Env), S.Inv M I w0 N k u →
      (∀ i, i < 32 → ρ.w i = w0 i) → ρ.u = M.uf → M.retOk (ρ.w I.ra) →
      Rep M I.ra ρ S.start u → (factsPath S.C.facts).Holds ρ →
      Core.Run.N (M.step c) (M.inD D) n u sf →
      ∃ e ∈ outs, ∃ u2 m ρ', m < n ∧ Core.Run.N (M.step c) (M.inD D) m u2 sf ∧
        Core.Steps (M.step c) (M.inD D) u u2 ∧ Agree (fb 0) ρ ρ' ∧ e.2.1.Holds ρ' ∧
        Rep M I.ra ρ' e.1 u2 ∧ ∀ r ∈ e.2.2, fact r ρ') :
    ∀ k u n sf, S.Inv M I w0 N k u → k < N → Core.Run.N (M.step c) (M.inD D) n u sf →
      ∃ u' m, m < n ∧ Core.Run.N (M.step c) (M.inD D) m u' sf ∧
        Core.Steps (M.step c) (M.inD D) u u' ∧
        (∀ x, x ∉ S.addrs M u → ¬ S.WZ I w0 x → M.mem u' x = M.mem u x) ∧
        S.SegEndAt M I outs fact w0 u u' ∧
        (k + 1 < N → S.Inv M I w0 N (k + 1) u') ∧ (k + 1 = N → S.Exit M I w0 u') := by
  refine spec_seg_at_with hI hdec w0 N mapFact hpre hstat hex ?_ walk
  intro e _ B _ checked hmr hcv hnv hb hN ρ path holds maps
  exact BufInv.endOk_sound hdec checked hmr hcv hnv hb hN path holds maps

/-- **One side from its check**: the segment steps and the writes of `Side.Ok`. -/
theorem spec_seg (hI : Sym M I) (hdec : DecSound dec) {c : Img} {D : DomT}
    (hck : S.check I dec c D = true) (hcc : CallsOk M I.ra (S.cfg I c D))
    (w0 : Nat → Word) (N : Nat) :
    ∀ k u n sf, S.Inv M I w0 N k u → k < N → Core.Run.N (M.step c) (M.inD D) n u sf →
      ∃ u' m, m < n ∧ Core.Run.N (M.step c) (M.inD D) m u' sf ∧
        Core.Steps (M.step c) (M.inD D) u u' ∧
        (∀ x, x ∉ S.addrs M u → ¬ S.WZ I w0 x → M.mem u' x = M.mem u x) ∧
        S.SegEnd M I dec c D w0 u u' ∧
        (k + 1 < N → S.Inv M I w0 N (k + 1) u') ∧ (k + 1 = N → S.Exit M I w0 u') := by
  obtain ⟨hpre, he⟩ := Bool.and_eq_true_iff.mp hck
  cases hr : S.runs I dec c D with
  | none => simp only [hr] at he; cases he
  | some outs =>
    simp only [hr] at he
    have accepted := hr
    unfold Spec.runs at accepted
    split at accepted
    case isFalse => cases accepted
    rename_i hstat
    have ends : S.endsJ I dec c D = outs := by simp [Spec.endsJ, hr]
    intro k u n sf inv lt run
    obtain ⟨u', m, hm, hrun, hsteps, hframe, hseg, hnext⟩ :=
      spec_seg_at hI hdec w0 N (fact := fun r => r.1.Fact r.2.1 r.2.2)
        (fun _ _ _ _ h => h) hpre hstat he
        (fun _ u n sf ρ _ hw hu hr hrep hp hrun =>
          go_sound hI hdec w0 hcc _ _ _ _ _ outs accepted ρ u n hw hu hr hrep hp
            (by simp [Spec.start, cutSide]) (by simp) hrun)
        k u n sf inv lt run
    exact ⟨u', m, hm, hrun, hsteps, hframe, by simpa only [Spec.SegEnd, ends] using hseg, hnext⟩

end

end NoCompiler.Rel.Reorder
