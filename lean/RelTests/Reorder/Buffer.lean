import RelTests.Reorder.Map

/-! # A buffer invariant at a unit head (Rel/Reorder/Buf.lean)

`RelTests.ReorderMap`'s forward copy refills the buffer `[sp, sp + 8·a3)` with `in[k]` in every
unit, so at every head visit after the first the buffer holds `in[j]` at `sp + 8j`, `j < a3`: a
head invariant (`bufs`) a hand-proved link could read. The rule checks it at the unit's end back
at the head: the end memory's word at a fresh index `j < a3` is, through the cell store, the map
summary's stored word at `j`, which is `in[j]`.
Rejected: a wrong word (`in[j + 1]`); a bound past what the loop fills (`a3 + 1`).
-/

namespace RelTests.ReorderBuf
open NoCompiler NoCompiler.Rel NoCompiler.Rel.Reorder RelTests.Reorder RelTests.ReorderMap

/-- The invariant as the certificate tool writes it (relcert.rs `reorder_buf_src`: `buf L index j
    base sp count a3 word lbu(M1, a1 + j)`; its test `reorder_buf_block`). -/
def bufL : BufInv :=
  { base := (.var 2), N := (.var 13), cv := 8388608,
    h := (.ld .lbu (.mvar 1) (.rop .add (.var 11) (.var 8388608))) }

def RB : ReorderCert := { RM with left := { RM.left with bufs := [bufL] } }

theorem rb_ok : RB.check I dec fm Dm bwd Db = true := by native_decide

/- The word is wrong (`in[j + 1]`): refused. -/
#guard ({ RM with left := { RM.left with bufs := [{ bufL with
  h := .ld .lbu (.mvar 1) (.rop .add (.rop .add (.var 11) (.var 8388608)) (.lit 1)) }] } } :
  ReorderCert).check I dec fm Dm bwd Db = false
/- The bound is past what the loop fills (`a3 + 1`): refused. -/
#guard ({ RM with left := { RM.left with bufs := [{ bufL with
  N := .rop .add (.var 13) (.lit 1) }] } } : ReorderCert).check I dec fm Dm bwd Db = false

end RelTests.ReorderBuf
