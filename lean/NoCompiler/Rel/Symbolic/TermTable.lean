import NoCompiler.Rel.Symbolic.Lemma
import NoCompiler.Rel.Symbolic.Decision.Table.Certificate

/-!
Shared tables for generated replay data: terms as a DAG (`TermTable`, each node names its children
by their index in the table), paths as lists of term indices, and table rows, hints, symbolic
sides and row certificates by index.

Nothing here needs a correctness proof. The checkers that read the decoded values
(`decOk_sound`, `hintChecks_sound`, `certRowsOk_sound`, `spec_seg`) hold for every input, and the
decoded values are ordinary `Tm`, `Path`, `TabN`, … values. An index out of range decodes to
`default`, which can only make a check fail.
-/
namespace NoCompiler.Rel

/-- One node of a term; the children are indices of earlier nodes. -/
inductive TmNode where
  | var (i : Nat)
  | hv (side : Bool) (r : Nat)
  | lit (w : Word)
  | rop (op : ROp) (a b : Nat)
  | rwop (op : RWOp) (a b : Nat)
  | uop (op : UOp) (a : Nat)
  | sh (op : ShOp) (a : Nat) (n : Nat)
  | shw (op : ShWOp) (a : Nat) (n : Nat)
  | ld (op : LdOp) (m a : Nat)
  | uf (k : Nat) (a b c : Nat)
  | b2w (c : Nat)
  | blit (b : Bool)
  | br (op : BrOp) (a b : Nat)
  | bnot (c : Nat)
  | ite (c a b : Nat)
  | mvar (j : Nat)
  | st (w : Nat) (m a v : Nat)

/-- Terms in topological order: a node's children come before it. -/
abbrev TermTable := Array TmNode

namespace TmNode

/-- The term of a node, its children taken from the terms decoded so far. -/
def toTm (done : Array Tm) : TmNode → Tm
  | .var i => .var i
  | .hv s r => .hv s r
  | .lit w => .lit w
  | .rop op a b => .rop op done[a]! done[b]!
  | .rwop op a b => .rwop op done[a]! done[b]!
  | .uop op a => .uop op done[a]!
  | .sh op a n => .sh op done[a]! n
  | .shw op a n => .shw op done[a]! n
  | .ld op m a => .ld op done[m]! done[a]!
  | .uf k a b c => .uf k done[a]! done[b]! done[c]!
  | .b2w c => .b2w done[c]!
  | .blit b => .blit b
  | .br op a b => .br op done[a]! done[b]!
  | .bnot c => .bnot done[c]!
  | .ite c a b => .ite done[c]! done[a]! done[b]!
  | .mvar j => .mvar j
  | .st w m a v => .st w done[m]! done[a]! done[v]!

end TmNode

/-- The terms of a table, in order (shared subterms are shared in memory). -/
def TermTable.decode (t : TermTable) : Array Tm :=
  t.foldl (fun done n => done.push (n.toTm done)) #[]

/-- A path by term indices: a condition's index and its value. -/
abbrev PathIds := List (Nat × Bool)

/-- The decoded terms and the paths of one generated file. -/
structure Pool where
  terms : Array Tm
  paths : Array PathIds

namespace Pool
variable (p : Pool)

def tm (i : Nat) : Tm := p.terms.getD i default
def tms (ids : List Nat) : List Tm := ids.map p.tm
def path (i : Nat) : Path := (p.paths.getD i []).map fun (j, b) => (p.tm j, b)

/-- A table row by indices: the path, the condition, its value. -/
abbrev RowIds := Nat × Nat × Bool

def row (r : RowIds) : Path × Tm × Bool := (p.path r.1, p.tm r.2.1, r.2.2)
def tabN (rows : List RowIds) : TabN := rows.map p.row

/-- Hinted rows: the lemma, its terms by index, the row. -/
def hints (rows : List (NLemma × List Nat × RowIds)) : List (Hint × (Path × Tm × Bool)) :=
  rows.map fun (lem, args, r) => ({ lem, args := p.tms args }, p.row r)

/-- A symbolic side: the pc, the registers' terms by index (register `r` at position `r`; past the
    array, `.var r`, as the emitted literal sides have it), the memory's term. -/
def side (pc : Option Word) (regs : Array Nat) (mem : Nat) : Side :=
  { pc, regs := fun r => (regs[r]?.map p.tm).getD (.var r), mem := p.tm mem }

end Pool

/-- Row certificates by index into a table of distinct certificates. -/
def RowCert.ofIds (table : Array RowCert) (ids : List (Option Nat)) : List (Option RowCert) :=
  ids.map (·.map fun i => table.getD i default)

example : TermTable.decode #[.var 1, .lit 0, .rop .add 0 1, .br .beq 2 1] =
    #[.var 1, .lit 0, .rop .add (.var 1) (.lit 0), .br .beq (.rop .add (.var 1) (.lit 0)) (.lit 0)] := by
  decide

end NoCompiler.Rel
