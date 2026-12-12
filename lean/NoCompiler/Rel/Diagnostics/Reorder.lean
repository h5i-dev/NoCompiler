import NoCompiler.Rel.Reorder.Checker

/-! Failure reports for a side's check (`Spec.goWith`, `Spec.runs`, `Spec.check`): the checker's
own functions, evaluated part by part. A rejection names the address, the rule that failed and the
open obligations (the queries the decider left undecided), with the path literals that share
atoms with them. Not part of the trusted check: `Spec.check` stays the definition, and a report
that finds nothing means the check passes up to the reported parts. -/
namespace NoCompiler.Rel.Reorder
open NoCompiler NoCompiler.Rel NoCompiler.ISA.RV64.Rel.Gen

/-- A rejection: where, which rule, the obligations left open and the relevant path literals. -/
structure Why where
  pc : Option Word
  rule : String
  open_ : List Tm := []
  path : List (Tm × Bool) := []
  deriving Repr

/-- The literals of `P` sharing an atom with one of `ts`. -/
def relevantLits (P : Path) (ts : List Tm) : List (Tm × Bool) :=
  let atoms := ts.flatMap leaves
  P.filter fun q => (leaves q.1).any atoms.contains

def Why.at (pc : Option Word) (rule : String) (P : Path) (ts : List Tm := []) : Why :=
  { pc, rule, open_ := ts, path := relevantLits P ts }

/-- A query the decider must answer `true`. -/
def need (dec : Path → Tm → Option Bool) (P : Path) (t : Tm) : List Tm :=
  if dec P t == some true then [] else [t]

/-- The first failing part: its name and open obligations. A part is a test and the obligations
    to report when it fails. -/
def firstFail (pc : Option Word) (P : Path) :
    List (String × (Unit → Bool) × (Unit → List Tm)) → Option Why
  | [] => none
  | (name, ok, ts) :: rest =>
    if ok () then firstFail pc P rest else some (Why.at pc name P (ts ()))

/-- A memory as its base and the number of stores over it. -/
def memShort : Tm → Nat → String
  | .st _ m _ _, n => memShort m (n + 1)
  | .mvar j, n => s!"M{j}" ++ (if n == 0 then "" else s!"+{n}st")
  | _, n => s!"M?+{n}st"

/-- A term, compactly: registers `x`, cut variables `v`, memories as base and store count. -/
def _root_.NoCompiler.Rel.Tm.short : Tm → String
  | .var i => if i < 32 then s!"x{i}" else s!"v{i}"
  | .hv b r => s!"h{if b then "R" else "L"}{r}"
  | .lit w => s!"{w.toHex}"
  | .rop op a b => s!"({a.short} {reprStr op} {b.short})"
  | .rwop op a b => s!"({a.short} {reprStr op} {b.short})"
  | .uop op a => s!"{reprStr op}({a.short})"
  | .sh op a n => s!"({a.short} {reprStr op} {n})"
  | .shw op a n => s!"({a.short} {reprStr op} {n})"
  | .ld op m a => s!"{reprStr op}[{memShort m 0}]({a.short})"
  | .uf k a b c => s!"f{k}({a.short}, {b.short}, {c.short})"
  | .b2w c => s!"b2w({c.short})"
  | .blit b => s!"{b}"
  | .br op a b => s!"({a.short} {reprStr op} {b.short})"
  | .bnot c => s!"¬{c.short}"
  | .ite c a b => s!"ite({c.short}, {a.short}, {b.short})"
  | .mvar j => s!"M{j}"
  | .st w m a v => s!"st{w}[{memShort m 0}]({a.short} := {v.short})"

/-- The loads left over a store (`resolveP` could not pass it): the load's address and width,
    the store's address and width. Each is a disjointness obligation (`disjT`) the decider left
    open, or a store the load reads. -/
def stuckLds : Tm → List (Tm × Nat × Tm × Nat)
  | .ld op (.st w m b v) a =>
    (a, op.width, b, w) :: (stuckLds a ++ stuckLds (.st w m b v))
  | .ld _ m a => stuckLds m ++ stuckLds a
  | .rop _ a b | .rwop _ a b | .br _ a b => stuckLds a ++ stuckLds b
  | .uop _ a | .sh _ a _ | .shw _ a _ | .b2w a | .bnot a => stuckLds a
  | .uf _ a b c | .ite a b c => stuckLds a ++ stuckLds b ++ stuckLds c
  | .st _ m a v => stuckLds m ++ stuckLds a ++ stuckLds v
  | _ => []

/-- The disjointness obligations under the loads left in `ts`, as `disjT` queries. -/
def stuckObligations (ts : List Tm) : List Tm :=
  (ts.flatMap stuckLds).eraseDups.map fun (a, ow, b, w) => disjT a b ow w

def Why.show (w : Why) : String :=
  let pc := match w.pc with | some p => p.toHex | none => "ret"
  let opens := (w.open_.take 4).map Tm.short
  let lds := (w.open_.flatMap stuckLds).eraseDups.take 4 |>.map fun (a, ow, b, sw) =>
    s!"  need disjoint: load {a.short} w{ow} vs store {b.short} w{sw}"
  let path := (w.path.take 12).map fun (t, b) => s!"  path: {if b then "" else "¬"}{t.short}"
  String.intercalate "\n" ([s!"{pc}: {w.rule}"] ++ opens.map ("  open: " ++ ·) ++ lds ++ path)

section
variable {Img DomT : Type} (I : Isa Img DomT)

/-- `arrive` over reports. -/
def arriveW (K : Cfg Img DomT)
    (k : List (Word × Nat) → Rel.Side → Path → Except Why (List (Rel.Side × Path)))
    (cnt : List (Word × Nat)) (σ : Rel.Side) (P : Path) : Except Why (List (Rel.Side × Path)) :=
  match σ.pc with
  | none => .ok [(σ, P)]
  | some p =>
    if K.exits.contains p then .ok [(σ, P)] else
    match K.cuts.lookup p with
    | some n =>
      let m := (cnt.lookup p).getD 0 + 1
      if n ≤ m then .ok [(σ, P)] else k (bump cnt p m) σ P
    | none => k cnt σ P

/-- Why a step at `pc` is stuck: a contracted call whose precondition or return address fails,
    a summarised call, or the instruction itself. -/
def stuckWhy (K : Cfg Img DomT) (pc : Word) (σ : Rel.Side) (P : Path) : Why :=
  match K.ccs.find? (fun C => C.e == pc) with
  | some C =>
    match get σ I.ra with
    | .lit r =>
      if C.retB r then
        let (a, b, c) := C.argT σ
        Why.at (some pc) "call contract: precondition" P [C.pre a b c]
      else Why.at (some pc) "call contract: return address not accepted" P
    | t => Why.at (some pc) "call contract: return address not a literal" P [t]
  | none =>
    if K.calls.contains pc then Why.at (some pc) "call summary failed" P
    else Why.at (some pc) "instruction stuck (unsupported or unresolved)" P

/-- `explore` over reports: the same exploration, naming the first rejection. -/
def exploreW (K : Cfg Img DomT) : Nat → List (Word × Nat) → Rel.Side → Path →
    Except Why (List (Rel.Side × Path))
  | 0, _, σ, P => .error (Why.at σ.pc "explore: out of fuel" P)
  | fuel + 1, cnt, σ, P =>
    match σ.pc with
    | none => .ok [(σ, P)]
    | some pc =>
      if K.inDom K.D pc then
        match callAt I K fuel pc σ P with
        | some σ' => arriveW K (exploreW K fuel) cnt σ' P
        | none =>
        match I.sym K.c (K.ldf P) pc σ with
        | .stuck => .error (stuckWhy I K pc σ P)
        | .dead => .ok []
        | .next σ' => arriveW K (exploreW K fuel) cnt σ' P
        | .fork cnd t f =>
          match K.dec P cnd with
          | some true => arriveW K (exploreW K fuel) cnt t P
          | some false => arriveW K (exploreW K fuel) cnt f P
          | none =>
            let l := litOf cnd
            match arriveW K (exploreW K fuel) cnt t ((l.1, l.2) :: P),
                  arriveW K (exploreW K fuel) cnt f ((l.1, !l.2) :: P) with
            | .ok a, .ok b =>
              if (a ++ b).length ≤ pathCap then .ok (a ++ b)
              else .error (Why.at (some pc) "explore: more paths than pathCap (branch undecided)" P [cnd])
            | .error e, _ => .error e
            | _, .error e => .error e
      else .error (Why.at (some pc) "explore: leaves the domain" P)

variable (dec : Path → Tm → Option Bool)

/-- The open equalities of a cut check: each register, each memory, each fact. -/
def cutWhy (C : Cut) (σ : Rel.Side) (P : Path) : Option Why :=
  let θ := pin C [] σ σ
  let μ := C.memories σ σ
  firstFail σ.pc P [
    ("cut: shape (cutOk)", fun _ => I.cutOk σ σ, fun _ => []),
    ("cut: variable not pinned to a word", fun _ =>
        C.vars.all (fun v => match θ v with | some t => isWT t | none => false),
      fun _ => C.vars.filterMap fun v => match θ v with
        | some t => if isWT t then none else some t | none => some (.var v)),
    ("cut: base memory", fun _ => (C.base σ σ).isM && (C.memRight.isNone ||
        (C.memRight != some C.mem && σ.mem.isM)), fun _ => []),
    ("cut: register equality", fun _ =>
        C.regsL.all (fun q => eqUnder dec 4 P (substUsing θ μ q.2) (get σ q.1)),
      fun _ => (C.regsL.filter (fun q => !eqUnder dec 4 P (substUsing θ μ q.2) (get σ q.1))).map
        fun q => .br .beq (substUsing θ μ q.2) (get σ q.1)),
    ("cut: register equality (right)", fun _ =>
        C.regsR.all (fun q => eqUnder dec 4 P (substUsing θ μ q.2) (get σ q.1)),
      fun _ => (C.regsR.filter (fun q => !eqUnder dec 4 P (substUsing θ μ q.2) (get σ q.1))).map
        fun q => .br .beq (substUsing θ μ q.2) (get σ q.1)),
    ("cut: memory equality", fun _ => Gen.memEq I (eqUnder dec 4 P) none (substUsing θ μ C.memL) σ.mem &&
        Gen.memEq I (eqUnder dec 4 P) none (substUsing θ μ C.memR) σ.mem,
      fun _ => [substUsing θ μ C.memL, σ.mem]),
    ("cut: fact", fun _ => C.facts.all (fun f => dec P (norm (simpP dec P (substUsing θ μ f))) == some true),
      fun _ => C.facts.flatMap fun f => need dec P (norm (simpP dec P (substUsing θ μ f))))]

/-- Why a sum jump is rejected at the explored state `oA`. -/
def SumSpec.jumpWhy (J : SumSpec) (c : Img) (D : DomT) (d : Nat) (oA : Rel.Side) (P : Path) :
    Option Why :=
  let bound := norm (substUsing (pin J.C [] oA oA) (J.C.memories oA oA) (.br .bltu (.var J.k) J.N))
  (firstFail oA.pc P [
    ("sum jump: its own check (SumSpec.check)", fun _ => J.check I dec c D, fun _ => []),
    ("sum jump: exit cut shape", fun _ => J.E.slotsL.isEmpty &&
        J.E.vars.all (fun v => v == J.s || J.fixed.contains v) &&
        J.E.regsL.all (fun q => Tm.within J.E.vars J.E.mem q.2) &&
        J.E.facts.all (Tm.within J.E.vars J.E.mem), fun _ => [])]).orElse fun _ =>
  (cutWhy I dec J.C oA P).orElse fun _ =>
  firstFail oA.pc P [
    ("sum jump: counter below bound at entry", fun _ => dec P bound == some true,
      fun _ => [bound]),
    ("sum jump: path or memory above the jump's fresh variables", fun _ =>
        P.all (fun q => q.1.under (fb d)) && oA.mem.under (fb d) && oA.mem.isM, fun _ => []),
    ("sum jump: stable", fun _ => J.stable d oA, fun _ => [])]

/-- Why a map jump is rejected at the explored state `oA`. -/
def MapSpec.jumpWhy (J : MapSpec) (c : Img) (D : DomT) (d : Nat) (oA : Rel.Side) (P : Path) :
    Option Why :=
  let bound := Tm.br .bltu (J.subT oA J.k0) (J.subT oA J.N)
  (firstFail oA.pc P [
    ("map jump: its own check (MapSpec.check)", fun _ => J.check I dec c D, fun _ => []),
    ("map jump: exit cut shape", fun _ => J.E.slotsL.isEmpty && J.E.vars.all J.fixed.contains &&
        J.E.regsL.all (fun q => Tm.within J.E.vars J.E.mem q.2) &&
        J.E.facts.all (Tm.within J.E.vars J.E.mem), fun _ => [])]).orElse fun _ =>
  (cutWhy I dec J.C oA P).orElse fun _ =>
  firstFail oA.pc P [
    ("map jump: counter starts at k0", fun _ =>
        eqUnder dec 4 P (J.subT oA (.var J.k)) (J.subT oA J.k0),
      fun _ => [.br .beq (J.subT oA (.var J.k)) (J.subT oA J.k0)]),
    ("map jump: k0 below bound", fun _ => dec P bound == some true, fun _ => [bound]),
    ("map jump: path or memory above the jump's fresh variables", fun _ =>
        P.all (fun q => q.1.under (fb d)) && oA.mem.under (fb d) && oA.mem.isM, fun _ => []),
    ("map jump: stable", fun _ => J.stable d oA, fun _ => []),
    ("map jump: a store before the head may meet the buffer (missOk)", fun _ =>
        (stores oA.mem).all (fun p => decide (p.2 ≤ 8) && J.missOk dec oA P p.1 p.2),
      fun _ => ((stores oA.mem).filter (fun p => !(decide (p.2 ≤ 8) && J.missOk dec oA P p.1 p.2))).map
        (·.1))]

def Jmp.jumpWhy (J : Jmp) (c : Img) (D : DomT) (d : Nat) (oA : Rel.Side) (P : Path) : Option Why :=
  match J with
  | .sum J => J.jumpWhy I dec c D d oA P
  | .map J => J.jumpWhy I dec c D d oA P

variable (S : Spec)

/-- `Spec.goWith` over reports. -/
def Spec.goWithW (c : Img) (D : DomT) (before : List JRec → JRec → Path → Bool)
    (after : JRec → Path → Path) : Nat → Nat → List JRec → Rel.Side → Path →
    Except Why (List (Rel.Side × Path × List JRec))
  | 0, _, _, σ, P => .error (Why.at σ.pc "jumps nested deeper than jdepth" P)
  | n + 1, d, rs, σ, P =>
    match exploreW I (S.cfg I c D) S.fuel [] σ (S.seedPath d P) with
    | .error e => .error e
    | .ok outs =>
      let step (o : Rel.Side × Path) : Except Why (List (Rel.Side × Path × List JRec)) :=
        match o.1.pc.bind S.findJ with
        | some J =>
          if J.jumpOk I dec c D d o.1 o.2 then
            if before rs (J, d, o.1) o.2 then
              let r : JRec := (J, d, o.1)
              let P' := J.contPath d o.1 o.2
              let extra := after r P'
              Spec.goWithW c D before after n (d + 1) (rs ++ [r]) (J.cont d o.1)
                (if extra.isEmpty then P' else P' ++ extra)
            else .error (Why.at o.1.pc "jump: the `before` premise check failed" o.2)
          else .error ((J.jumpWhy I dec c D d o.1 o.2).getD
            (Why.at o.1.pc "jump rejected (no part named)" o.2))
        | none => .ok [(o.1, o.2, rs)]
      outs.foldlM (fun acc o => return acc ++ (← step o)) []

/-- `Spec.runs` over reports. -/
def Spec.runsW (c : Img) (D : DomT) : Except Why (List (Rel.Side × Path × List JRec)) :=
  if S.static then S.goWithW I dec c D (fun _ _ _ => true) (fun _ _ => [])
    (S.jdepth + 1) 0 [] S.start (factsPath S.C.facts)
  else .error (Why.at (some S.h) "head cut not static (variables above fb 0)" [])

/-- Why one path end fails `Spec.endOk`. -/
def Spec.endWhy (o : Rel.Side × Path × List JRec) : Option Why :=
  let P := o.2.1
  (firstFail o.1.pc P [
    ("end: writes outside the zone or cells (writesOk)", fun _ => S.writesOk I dec o,
      fun _ => ((stores o.1.mem).filter (fun p => !storeOk I dec S.wz S.wzh
        (S.cells.map (S.sT dec)) P p.1 p.2)).map (·.1)),
    ("end: buffer invariants (bufsOk)", fun _ => S.bufsOk, fun _ => [])]).orElse fun _ =>
  match o.1.pc with
  | some p =>
    if p == S.h then
      (cutWhy I dec S.C o.1 P).orElse fun _ =>
      let rk := eqT (S.eT o.1 S.rank) (.rop .add (S.sT dec S.rank) (.lit 1))
      let lt := Tm.br .bltu (S.eT o.1 S.rank) (S.sT dec S.N)
      let nn := eqT (S.eT o.1 S.N) (S.sT dec S.N)
      firstFail o.1.pc P [
        ("back edge: rank increases by one", fun _ => dec P rk == some true, fun _ => [rk]),
        ("back edge: rank below N", fun _ => dec P lt == some true, fun _ => [lt]),
        ("back edge: N unchanged", fun _ => dec P nn == some true, fun _ => [nn]),
        ("back edge: buffer invariants", fun _ => S.bufs.all (fun B => B.endOk dec S.C 3 o),
          fun _ => [])]
    else if p == S.exit then
      let last := eqT (.rop .add (S.sT dec S.rank) (.lit 1)) (S.sT dec S.N)
      (firstFail o.1.pc P [
        ("exit: last iteration (rank + 1 = N)", fun _ => dec P last == some true,
          fun _ => [last])]).orElse fun _ =>
      match S.exitC with
      | some C => (cutWhy I dec C o.1 P).orElse fun _ =>
          firstFail o.1.pc P [
            ("exit: cut well-formed and at the exit", fun _ => C.wf && C.pcLo == some S.exit &&
              C.pcR == S.exit && C.memRight == none, fun _ => []),
            ("exit: buffer preconditions", fun _ => S.exitBufs.all (fun B => decide (32 ≤ B.cv) &&
              !C.vars.contains B.cv && Tm.within C.vars C.mem B.base && Tm.within C.vars C.mem B.N &&
              B.preOk dec C 3 o), fun _ => [])]
      | none => none
    else some (Why.at (some p) "end at neither the head nor the exit" P)
  | none => some (Why.at none "end at a return" P)

/-- `Spec.check` over reports: the precondition, the exploration, then every path end. -/
def Spec.checkW (c : Img) (D : DomT) : List Why :=
  if !S.pre I then [Why.at (some S.h) "side precondition (Spec.pre)" []] else
  match S.runsW I dec c D with
  | .error e => [e]
  | .ok outs => outs.filterMap (S.endWhy I dec)

end

end NoCompiler.Rel.Reorder
