import NoCompiler.Rel.Certificate

/-
The relational checker over an arbitrary instruction set (docs/specification/equivalence.md, "AArch64").

Rel/Check.lean's checker with the one instruction-set-dependent part, the symbolic execution of
one instruction, taken as a parameter (`Isa.sym`). Terms, normal forms, the decision of
conditions, the comparison of results and memories, and the certificates (`Cut`, `Cert`) are
Rel/'s, shared. The registers are the certificate's numbering 0 to 31 with no zero register (an
instruction set with one maps it in its symbolic step); slots from 32 on may hold further
per-ISA state, e.g. AArch64's flags as conditions (`Mach.nB`).

Soundness: Rel/Gen/Sound.lean, for a machine (`Mach`) and a symbolic step proved to represent its
steps (`Sym`).
-/
namespace NoCompiler.Rel.Gen

/-- A register's term (no zero register here). -/
def get (σ : Side) (r : Nat) : Tm := σ.regs r

def set (σ : Side) (r : Nat) (t : Tm) : Side :=
  { σ with regs := fun x => if x = r then t else σ.regs x }

/-- A word: a word term, or a conditional between words (a select, `csel`). -/
def isWT : Tm → Bool
  | .ite _ a b => isWT a && isWT b
  | t => t.isW

/-- An instruction set's symbolic execution, as the checker uses it. Parameterized over the code
    image type `Img` (e.g. fixed-width `Code` or mixed-width `NoCompiler.ISA.Armv7EM.Code`) and code domain type
    `DomT` (`Dom` or `Dom32`), with PCs embedded into the shared 64-bit `Word` space. -/
structure Isa (Img : Type := Code) (DomT : Type := Dom) where
  /-- Membership of a (zero-extended) PC in a code domain. -/
  inDom : DomT → Word → Bool
  /-- The instruction of the image at `pc` on a symbolic state, given the load simplifier under
      the current path (its value must be the load's). -/
  sym : Img → (LdOp → Tm → Tm → Tm) → Word → Side → Res
  /-- The register holding the return address at the entry (`var ra`); a jump to it returns. -/
  ra : Nat
  /-- The stack pointer (`var sp` at the entry): the stack zone lies below it. -/
  sp : Nat
  /-- Extra per-ISA well-formedness check at cuts and returns (e.g. `itState = 0` on Thumb-2). -/
  cutOk : Side → Side → Bool := fun _ _ => true
  /-- Calls may be summarized (`summ`): the instruction set keeps no state beyond the registers
      below 32 and memory (`Sym.calls_ok`). -/
  calls : Bool := false

/-- **A call contract**: a callee entered at `e` returns to its return address with the
    registers `outs` set to `uf k` of its three argument registers `args` (each `(r, k)`), every
    other register and the memory unchanged, provided the condition `pre` of the arguments holds.
    The contract is proved once for the callee (`CallC.Sem`, Gen/Sound.lean) and applied at every
    call: the checker does not execute the callee's code again. -/
structure CallC where
  e : Word
  args : Nat × Nat × Nat
  pre : Tm → Tm → Tm → Tm
  outs : List (Nat × Nat)
  /-- Return addresses the contract accepts (the machine's `retOk`, decided). -/
  retB : Word → Bool

/-- The argument terms of a call from `σ`. -/
def CallC.argT (C : CallC) (σ : Side) : Tm × Tm × Tm :=
  (get σ C.args.1, get σ C.args.2.1, get σ C.args.2.2)

/-- A callee's entry as a side: every register its entry variable, the entry memory. -/
def CallC.entry (e : Word) : Side := ⟨some e, fun r => .var r, .mvar 0⟩

/-- The side after a contracted call returning to `ret`. -/
def CallC.post (C : CallC) (σ : Side) (ret : Word) : Side :=
  { pc := some ret
    regs := fun r => if r < 32 then
        match C.outs.lookup r with
        | some k => .uf k (C.argT σ).1 (C.argT σ).2.1 (C.argT σ).2.2
        | none => σ.regs r
      else σ.regs r
    mem := σ.mem }

/-- Per-side exploration configuration generalized over the ISA's code image and domain types. -/
structure Cfg (Img DomT : Type) where
  c : Img
  D : DomT
  inDom : DomT → Word → Bool
  cuts : List (Word × Nat)
  dec : Path → Tm → Option Bool
  ldf : Path → LdOp → Tm → Tm → Tm := fun _ op m a => nf (.ld op m a)
  /-- Callee entries whose calls are one step (`summ`). -/
  calls : List Word := []
  /-- Exit addresses (`Cert.exits`): a path reaching one outside the domain ends there. -/
  exits : List Word := []
  /-- Call contracts (`CallC`): a call of a listed entry is one step by its contract. -/
  ccs : List CallC := []

/-- Shared schedule for discovery and replay. The caller handles arrivals
    that end the segment and arrivals that must still take a step. -/
def arriveWith {Img DomT α : Type} (K : Cfg Img DomT)
    (stop : Side → Path → α) (k : List (Word × Nat) → Side → Path → α)
    (cnt : List (Word × Nat)) (σ : Side) (P : Path) : α :=
  match σ.pc with
  | none => stop σ P
  | some p =>
    if K.exits.contains p then stop σ P else
    match K.cuts.lookup p with
    | some n =>
      let m := (cnt.lookup p).getD 0 + 1
      if n ≤ m then stop σ P else k (bump cnt p m) σ P
    | none => k cnt σ P

/-- After a step: stop at a return or at the visit of a cut point that ends the segment. -/
def arrive {Img DomT : Type} (K : Cfg Img DomT)
    (k : List (Word × Nat) → Side → Path → Option (List (Side × Path)))
    (cnt : List (Word × Nat)) (σ : Side) (P : Path) : Option (List (Side × Path)) :=
  arriveWith K (fun s path => some [(s, path)]) k cnt σ P

/-- The most path ends one exploration may return (more: rejected, instead of exponential work). -/
def pathCap : Nat := 4096

section
variable {Img DomT : Type} (I : Isa Img DomT)

def cfgL (dec : Path → Tm → Option Bool) (X : Cert) (c : Img) (D : DomT) : Cfg Img DomT :=
  ⟨c, D, I.inDom, (X.cuts.filter (!·.retL)).map (fun C => (C.pcL, C.kL)), dec, resolveP dec,
    X.calls, X.exits, []⟩

def cfgR (dec : Path → Tm → Option Bool) (X : Cert) (c : Img) (D : DomT) : Cfg Img DomT :=
  ⟨c, D, I.inDom, X.cuts.map (fun C => (C.pcR, C.kR)), dec, resolveP dec, X.calls, X.exits, []⟩

/-- The two ends of a fork on `c` as one side: a register or the memory the ends disagree on is
    `ite c a b`. -/
def mergeSide (c : Tm) (a b : Side) : Option Side :=
  if a.pc == b.pc then
    some ⟨a.pc, fun r => if a.regs r == b.regs r then a.regs r else .ite c (a.regs r) (b.regs r),
      if a.mem == b.mem then a.mem else .ite c a.mem b.mem⟩
  else none

/-- A call as one step: the callee's code from `σ` until the pc is `ret` (at least one step;
    `ret = none`: until it returns to the entry's `ra`),
    deciding nothing. A fork whose condition does not normalize to a literal continues both ways,
    and the two ends are merged (`mergeSide`). `none`: a path leaves the domain, needs an
    unsupported instruction or runs out of fuel. -/
def summ (c : Img) (D : DomT) (ld : LdOp → Tm → Tm → Tm) (ret : Option Word) : Nat → Side → Option Side
  | 0, _ => none
  | fuel + 1, σ =>
    match σ.pc with
    | none => none
    | some pc =>
      if I.inDom D pc then
        match I.sym c ld pc σ with
        | .next σ' => if σ'.pc == ret then some σ' else summ c D ld ret fuel σ'
        | .fork cnd t f =>
          match norm cnd with
          | .blit true => if t.pc == ret then some t else summ c D ld ret fuel t
          | .blit false => if f.pc == ret then some f else summ c D ld ret fuel f
          | _ =>
            match (if t.pc == ret then some t else summ c D ld ret fuel t),
                (if f.pc == ret then some f else summ c D ld ret fuel f) with
            | some a, some b => mergeSide cnd a b
            | _, _ => none
        | _ => none
      else none

/-- Verify a contract precondition by looking up a fact or its conjuncts. -/
def callPreOk (dec : Path → Tm → Option Bool) (P : Path) : Tm → Bool
  | .ite p q (.blit false) =>
    (callPreOk dec P p && callPreOk dec P q) ||
      dec P (.ite p q (.blit false)) == some true || dec P (norm (.ite p q (.blit false))) == some true
  | t => dec P t == some true || dec P (norm t) == some true

/-- At a listed callee entry with a literal return address: the side after the call. -/
def callAt (K : Cfg Img DomT) (fuel : Nat) (pc : Word) (σ : Side) (P : Path) : Option Side :=
  match K.ccs.find? (fun C => C.e == pc) with
  | some C =>
    if I.calls && C.args.1 < 32 && C.args.2.1 < 32 && C.args.2.2 < 32 then
      match get σ I.ra with
      | .lit r =>
        if C.retB r && callPreOk K.dec P (C.pre (C.argT σ).1 (C.argT σ).2.1 (C.argT σ).2.2) then
          some (C.post σ r)
        else none
      | _ => none
    else none
  | none =>
  if I.calls && K.calls.contains pc then
    match get σ I.ra with
    | .lit r => summ I K.c K.D (K.ldf P) (some r) fuel σ
    | _ => none
  else none

/-- Every path from `σ` to a return, a cut point or an exit address, with the conditions it took;
    `none` if a path leaves the code region elsewhere, needs an unsupported instruction or runs
    out of fuel. -/
def explore (K : Cfg Img DomT) : Nat → List (Word × Nat) → Side → Path → Option (List (Side × Path))
  | 0, _, _, _ => none
  | fuel + 1, cnt, σ, P =>
    match σ.pc with
    | none => some [(σ, P)]
    | some pc =>
      if K.inDom K.D pc then
        match callAt I K fuel pc σ P with
        | some σ' => arrive K (explore K fuel) cnt σ' P
        | none =>
        match I.sym K.c (K.ldf P) pc σ with
        | .stuck => none
        | .dead => some []
        | .next σ' => arrive K (explore K fuel) cnt σ' P
        | .fork cnd t f =>
          match K.dec P cnd with
          | some true => arrive K (explore K fuel) cnt t P
          | some false => arrive K (explore K fuel) cnt f P
          | none =>
            let l := litOf cnd
            match arrive K (explore K fuel) cnt t ((l.1, l.2) :: P),
                  arrive K (explore K fuel) cnt f ((l.1, !l.2) :: P) with
            | some a, some b => if (a ++ b).length ≤ pathCap then some (a ++ b) else none
            | _, _ => none
      else none

/-- The `w` bytes at `a` lie in the `z` bytes below the entry sp. -/
def inZone (z : Nat) (a : Tm) (w : Nat) : Bool :=
  match ((lin a).sub (lin (.var I.sp))).const? with
  | some k => decide (w ≤ (-k).toNat ∧ (-k).toNat ≤ z ∧ z < 2 ^ 64)
  | none => false

/-- The `w` bytes at `a` of the two memories as one load (2, 4 or 8 bytes): equal words have
    equal bytes, and a word load passes a store it misses with one disjointness query where the
    bytes take one each. -/
def wordEq (eq : Tm → Tm → Bool) (ML MR a : Tm) (w : Nat) : Bool :=
  (w == 2 || w == 4 || w == 8) && eq (nf (.ld (ldOfWidth w) ML a)) (nf (.ld (ldOfWidth w) MR a))

/-- The two memories agree on every byte (outside the zone below the entry sp, if given): each
    store's footprint as a word, else byte by byte. -/
def memEq (eq : Tm → Tm → Bool) (z : Option Nat) (ML MR : Tm) : Bool :=
  ML == MR ||
    (Rel.base ML == Rel.base MR &&
      (stores ML ++ stores MR).all fun p =>
        (match z with | some z => inZone I z p.1 p.2 | none => false) ||
          wordEq eq ML MR p.1 p.2 ||
          (List.range p.2).all fun i => eq (byteAt ML p.1 i) (byteAt MR p.1 i))

/-- The value of variable `v` at the end of a segment: a register or slot that holds it, or the
    carried value. -/
def pinBase (C : Cut) (cr : List (Nat × Tm)) (σL σR : Side) (v : Nat) : Option Tm :=
  if v ∈ C.vars then
    match C.regsL.find? (fun p => p.2 == .var v) with
    | some p => some (get σL p.1)
    | none =>
      match C.regsR.find? (fun p => p.2 == .var v) with
      | some p => some (get σR p.1)
      | none =>
        match C.slotsL.find? (fun s => s.2.2 == .var v) with
        | some s => some (nf (.ld (ldOfWidth s.2.1) σL.mem s.1))
        | none =>
          match C.slotsR.find? (fun s => s.2.2 == .var v) with
          | some s => some (nf (.ld (ldOfWidth s.2.1) σR.mem s.1))
          | none => cr.lookup v
  else none

/-- Every variable of `t` in `vs` has a value under `θ`. -/
def pinnedIn (vs : List Nat) (θ : Nat → Option Tm) : Tm → Bool
  | .var i => !vs.contains i || (θ i).isSome
  | .rop _ a b | .rwop _ a b | .br _ a b | .ld _ a b => pinnedIn vs θ a && pinnedIn vs θ b
  | .uop _ a | .sh _ a _ | .shw _ a _ | .b2w a | .bnot a => pinnedIn vs θ a
  | .uf _ a b c | .ite a b c | .st _ a b c => pinnedIn vs θ a && pinnedIn vs θ b && pinnedIn vs θ c
  | _ => true

/-- `x / k` for a linear form all of whose coefficients `k` divides (`k = ±1`: always). -/
def _root_.NoCompiler.Rel.LinW.divBy (k : Word) (x : LinW) : Option LinW :=
  let d : Word → Option Word := fun c =>
    if k * k == 1 then some (k * c) else if k != 0 && k * (c / k) == c then some (c / k) else none
  match d x.c, x.ts.mapM (fun t => (d t.1).map (·, t.2)) with
  | some c, some ts => some ⟨c, ts⟩
  | _, _ => none

/-- `v` from a left register equation `r = t` with `t = k·v + rest` (`k ≠ 0`) whose other cut
    variables `θ` pins: `v = (r - rest) / k`, when `k` divides every coefficient of `r - rest` (a
    down-counter `s5 = n - k`, a pointer `ra = A + k`, an even index `slot = 2j`). Only a candidate:
    `checkCut` checks every equation with it. -/
def pinLin (C : Cut) (θ : Nat → Option Tm) (σL σR : Side) (v : Nat) : Option Tm :=
  C.regsL.findSome? fun q =>
    let l := lin q.2
    match l.ts.find? (fun a => a.2 == .var v) with
    | some (k, _) =>
      let rest : LinW := ⟨l.c, l.ts.filter (fun a => a.2 != .var v)⟩
      if pinnedIn C.vars θ rest.toTm then
        ((lin (get σL q.1)).sub (lin (substUsing θ (C.memories σL σR) rest.toTm))).divBy k
          |>.map LinW.toTm
      else none
    | none => none

/-- Rounds of `pinLin` over what the previous rounds pin. -/
def pinIt (C : Cut) (cr : List (Nat × Tm)) (σL σR : Side) : Nat → Nat → Option Tm
  | 0 => pinBase C cr σL σR
  | n + 1 => fun v =>
    match pinIt C cr σL σR n v with
    | some t => some t
    | none => if v ∈ C.vars then pinLin C (pinIt C cr σL σR n) σL σR v else none

def pin (C : Cut) (cr : List (Nat × Tm)) (σL σR : Side) (v : Nat) : Option Tm :=
  if v ∈ C.vars then pinIt C cr σL σR C.vars.length v else none

variable (dec : Path → Tm → Option Bool)

/-- The invariant of `C` holds at the end of a segment. -/
def checkCut (C : Cut) (cr : List (Nat × Tm)) (σL σR : Side) (P : Path) : Bool :=
  let θ := pin C cr σL σR
  let μ := C.memories σL σR
  I.cutOk σL σR &&
    C.vars.all (fun v => match θ v with | some t => isWT t | none => false) && (C.base σL σR).isM && (C.memRight.isNone || (C.memRight != some C.mem && σR.mem.isM)) &&
    C.regsL.all (fun q => eqUnder dec 4 P (substUsing θ μ q.2) (get σL q.1)) &&
    C.regsR.all (fun q => eqUnder dec 4 P (substUsing θ μ q.2) (get σR q.1)) &&
    memEq I (eqUnder dec 4 P) none (substUsing θ μ C.memL) σL.mem &&
    memEq I (eqUnder dec 4 P) none (substUsing θ μ C.memR) σR.mem &&
    C.facts.all (fun f => dec P (norm (simpP dec P (substUsing θ μ f))) == some true)

/-- Split-entry runs frame each initial memory separately at return. -/
def checkFinalMemory (X : Cert) (L R : Tm) (P : Path) : Bool :=
  if X.entryMemR = 0 then
    memEq I (eqUnder dec 4 P) (some X.zone) L R
  else
    memEq I (eqUnder dec 4 P) (some X.zone) L (.mvar 0) &&
    memEq I (eqUnder dec 4 P) (some X.zone) R (.mvar X.entryMemR)

/-- Two path ends. `keep`: registers compared at a return besides the certificate's results
    (the instruction set's callee-saved ones). Two ends at the same exit address (`Cert.exits`)
    are compared like two returns (`checks.final`). -/
def checkPairUsing (checks : SegmentChecks) (X : Cert) (cr : List (Nat × Tm)) (σL σR : Side) (P : Path) : Bool :=
  match σL.pc, σR.pc with
  | none, none => checks.final σL σR P
  | some pL, some pR =>
    match X.cuts.find? (fun C => !C.retL && C.pcL == pL && C.pcR == pR) with
    | some C => checkCut I dec C cr σL σR P && checks.cut C cr σL σR P
    | none => pL == pR && X.exits.contains pL && checks.final σL σR P
  | none, some pR =>
    match X.cuts.find? (fun C => C.retL && C.pcR == pR) with
    | some C => checkCut I dec C cr σL σR P && checks.cut C cr σL σR P
    | none => false
  | _, _ => false

/-- The existing return observations and ordinary cut conditions. -/
def defaultChecks (keep : List Reg) (X : Cert) : SegmentChecks where
  final := fun L R P =>
    I.cutOk L R &&
      ((X.outs ++ keep).all (fun r => eqUnder dec 4 P (get L r) (get R r)) &&
        checkFinalMemory I dec X L.mem R.mem P)

def checkPair (keep : List Reg) (X : Cert) (cr : List (Nat × Tm)) (L R : Side) (P : Path) : Bool :=
  checkPairUsing I dec (defaultChecks I dec keep X) X cr L R P

/-- One side of a segment: its paths to the next points, or, when it waits, where it is. -/
def sideRun (K : Cfg Img DomT) (fuel : Nat) (step : Bool) (σ : Side) (P : Path) :
    Option (List (Side × Path)) :=
  if step then explore I K fuel [] σ P else some [(σ, P)]

/-- One segment: every left path, then every right path under its conditions. -/
def checkSegWith (checks : SegmentChecks) (extend : Side → Side → Path → Path) (X : Cert) (cL : Img) (DL : DomT) (cR : Img) (DR : DomT)
    (stL stR : Bool) (cr : List (Nat × Tm)) (σL σR : Side) (P : Path) : Bool :=
  match sideRun I (cfgL I dec X cL DL) X.fuel stL σL P with
  | none => false
  | some outsL => outsL.all fun oL =>
    match sideRun I (cfgR I dec X cR DR) X.fuel stR σR oL.2 with
    | none => false
    | some outsR => outsR.all fun oR => checkPairUsing I dec checks X cr oL.1 oR.1 (extend oL.1 oR.1 oR.2)

/-- Verify the entry segment from two supplied symbolic states, then every cut. -/
def checkWithChecks (checks : SegmentChecks) (extend : Side → Side → Path → Path) (cL : Img) (DL : DomT) (cR : Img) (DR : DomT)
    (X : Cert) (left right : Side) (cutFacts : Cut → List Tm := fun _ => []) : Bool :=
  X.cuts.all (fun C => C.wf && C.keepsEntryMemories X) &&
    checkSegWith I dec checks extend X cL DL cR DR true true [] left right
      (factsPath X.pre) &&
    (X.cuts.all fun C =>
      checkSegWith I dec checks extend X cL DL cR DR C.stepL C.stepR C.carry
        (cutSide false C.pcLo C.regsL C.slotsL C.mem)
        (cutSide true (some C.pcR) C.regsR C.slotsR C.rightMemory) (factsPath (C.facts ++ cutFacts C))) &&
    X.exits.all (fun p => !I.inDom DL p && !I.inDom DR p)

/-- Check from the certificate's right entry, with its permitted stack zone. The legacy
zone encoding uses register slot 2; a zero-sized zone needs no slot convention. -/
def checkWithZoneChecks (checks : SegmentChecks) (extend : Side → Side → Path → Path)
    (cL : Img) (DL : DomT) (cR : Img) (DR : DomT) (X : Cert) (left : Side) (eR : Word)
    (cutFacts : Cut → List Tm := fun _ => []) : Bool :=
  X.zoneOk && (X.entryZone == 0 || I.sp == 2) &&
    checkWithChecks I dec checks extend cL DL cR DR X left (X.rightEntryZ eR) cutFacts

def checkSegUsing (extend : Side → Side → Path → Path) (keep : List Reg) (X : Cert)
    (cL : Img) (DL : DomT) (cR : Img) (DR : DomT) (stL stR : Bool)
    (cr : List (Nat × Tm)) (L R : Side) (P : Path) : Bool :=
  checkSegWith I dec (defaultChecks I dec keep X) extend X cL DL cR DR stL stR cr L R P

def checkWithUsing (extend : Side → Side → Path → Path) (keep : List Reg) (cL : Img) (DL : DomT)
    (cR : Img) (DR : DomT) (X : Cert) (L R : Side) : Bool :=
  checkWithChecks I dec (defaultChecks I dec keep X) extend cL DL cR DR X L R

def checkSeg (keep : List Reg) (X : Cert) (cL : Img) (DL : DomT) (cR : Img) (DR : DomT)
    (stL stR : Bool) (cr : List (Nat × Tm)) (σL σR : Side) (P : Path) : Bool :=
  checkSegUsing I dec (fun _ _ path => path) keep X cL DL cR DR stL stR cr σL σR P

def checkWithFrom (keep : List Reg) (cL : Img) (DL : DomT) (cR : Img) (DR : DomT)
    (X : Cert) (left right : Side) : Bool :=
  checkWithUsing I dec (fun _ _ path => path) keep cL DL cR DR X left right

/-- Verify the certificate with its standard entry sides. -/
def checkWith (keep : List Reg) (cL : Img) (DL : DomT) (eL : Word) (cR : Img) (DR : DomT)
    (eR : Word) (X : Cert) : Bool :=
  checkWithFrom I (decLem X.lemmas dec) keep cL DL cR DR X (entrySide eL) (X.rightEntry eR)
end

end NoCompiler.Rel.Gen
