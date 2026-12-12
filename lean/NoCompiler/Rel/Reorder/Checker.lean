import NoCompiler.Rel.Symbolic.Arithmetic.Decide
import NoCompiler.Rel.Reorder.Rule
import NoCompiler.Rel.Reorder.Unit
import NoCompiler.Rel.Summary.Buffer
import NoCompiler.Rel.Symbolic.LemmaSound
import NoCompiler.Rel.Symbolic.Arithmetic.Bits
import NoCompiler.Rel.Symbolic.Decision.Table.Normalized
import NoCompiler.Rel.Reorder.AExp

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

Then `seg_step` and `writes` of `Side.Ok` hold (`spec_seg`, in `Rel/Reorder/CheckerSound.lean`).
-/
namespace NoCompiler.Rel.Reorder
open NoCompiler NoCompiler.Rel NoCompiler.ISA.RV64.Rel.Gen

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
end NoCompiler.Rel.Reorder
