import NoCompiler.A64.Spec
import NoCompiler.Crc.Basic

/-
The one statement both crc32 bodies of Info-ZIP unzip 6.0 are proved against (the compiled
table-driven C in `Unzip/Crc32Table*.lean`, the `crc32x` rewrite in `Unzip/Crc32X*.lean`).
Two bodies that meet it give the same caller-visible result from every entry state: that is
the equivalence (benchmarks/optimization/unzip/PLAN.md, step 5).

`crc32(crc, buf, len)` (crc32.c):
* `buf = 0`: returns 0 and calls nothing;
* otherwise calls `get_crc_table()` once, then returns, zero-extended to 64 bits,
  `~~~ crcBytes (~~~ crc[31:0]) buf[0..len)`, over the bytes of `buf` at entry.

`get_crc_table` is not proved here: it is a contract (`gctSpec`) a caller assumes, as the typed
checker's `extern`s are. It may read a region `H` and write the regions `W`, and returns a
pointer `t` to 256 entries of 8 bytes inside `H` whose low 32 bits are `Crc.tab`
(`TableOk`): what `make_crc_table` writes and nothing overwrites afterwards (the precondition
the run-time-checked rewrite does not need; PLAN.md, step 5). `H` and `W` are ghost
parameters, fixed at entry, so the permission of a run is known before the call.
-/
namespace NoCompiler.Unzip

open NoCompiler.A64 NoCompiler.Crc

/-- The `n` bytes from `a`, in address order. -/
def bytesAt (m : Arm64.Memory) (a : Word) (n : Nat) : List (BitVec 8) :=
  (List.range n).map fun i => m.read8 (a + BitVec.ofNat 64 i)

/-- The little-endian 32-bit value of the 4 bytes from `a` (the low half of a 64-bit `ulg`). -/
def le32 (m : Arm64.Memory) (a : Word) : BitVec 32 :=
  m.read8 (a + 3#64) ++ m.read8 (a + 2#64) ++ m.read8 (a + 1#64) ++ m.read8 a

/-- `t` points to the CRC-32 table: entry `i` (8 bytes at `t + 8 i`) has low half `tab i`. -/
def TableOk (t : Word) (m : Arm64.Memory) : Prop :=
  ∀ i, i < 256 → le32 m (t + BitVec.ofNat 64 (8 * i)) = tab i

/-- No byte of `r` lies in `q`. -/
def Apart (r q : Region) : Prop := ∀ x, r.mem x → ¬ q.mem x

/-- Stack bytes `get_crc_table` may use below its entry sp (malloc included); an assumption,
    the same bound as the typed annotations of asm/crc32_x.s. -/
def gctStack : Nat := 4096

/-- The contract of `get_crc_table` (ghost `(H, W)`): reads `H`, writes `W`, returns `t` with
    the table in `H`. -/
def gctSpec : A64.Spec (Region × List Region) where
  pre _ _ := True
  post a _ s' := ∃ t : Word, reg s' 0 = t ∧ a.1.covers t 2048 ∧ TableOk t s'.mem
  reads a _ := [a.1]
  writes a _ := a.2
  stack := gctStack

/-- The arguments of one call of crc32, with the ghost regions of `get_crc_table`. -/
structure Args where
  crc : Word
  buf : Word
  len : Nat
  H : Region
  W : List Region

/-- Stack bytes crc32 may use: its 48-byte frame and the callee's. -/
def crc32Stack : Nat := 48 + gctStack

/-- What crc32 returns: the C function's result. -/
def crc32Result (a : Args) (m : Arm64.Memory) : Word :=
  if a.buf = 0 then 0
  else (~~~ crcBytes (~~~ a.crc.setWidth 32) (bytesAt m a.buf a.len)).setWidth 64

/-- The specification of `ulg crc32(ulg crc, const uch *buf, extent len)`. -/
def crc32Spec : A64.Spec Args where
  pre a s :=
    reg s 0 = a.crc ∧ reg s 1 = a.buf ∧ reg s 2 = BitVec.ofNat 64 a.len ∧
    a.buf.toNat + a.len < 2 ^ 64 ∧ crc32Stack ≤ (reg s Reg.sp).toNat ∧
    Apart ⟨a.buf, a.len⟩ (A64.Spec.stackRegion s crc32Stack) ∧
    Apart a.H (A64.Spec.stackRegion s crc32Stack) ∧
    (∀ w ∈ a.W, Apart w (A64.Spec.stackRegion s crc32Stack) ∧ Apart ⟨a.buf, a.len⟩ w)
  post a s s' := reg s' 0 = crc32Result a s.mem
  reads a _ := [⟨a.buf, a.len⟩, a.H]
  writes a _ := a.W
  stack := crc32Stack

/-- What each body's theorem says: given `get_crc_table` at `g` (code region `Dg`) meets its
    contract, the crc32 at `entry` (code region `D`, which contains `Dg`) meets `crc32Spec`. -/
def Crc32Correct (c : Code) (D Dg : Dom) (entry g : Word) : Prop :=
  VerifiedImgF c Dg g gctSpec → VerifiedImgF c D entry crc32Spec

end NoCompiler.Unzip
