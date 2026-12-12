# The guard's false branch

`guard_left.s`: `conv_patch.s` + `nc_conv_guard` from `conv_fast.s`, entered at `nc_conv_patch`.
`guard_right.s`: a jump to the fallback. In both, a stub `nc_fallback` comes first, at the linked
base `0x11120`. That address is the certificates' `exit`; the tool never counts `nc_fallback` as a
callee.

`nc_conv_guard` is branchless after its alignment check: every condition is a 0/1 value combined
with `&`. So patch + guard has three ends: misaligned → fallback, ok = 0 → fallback, ok ≠ 0 → body.

Not Guard is checked as two certificates with the same entry facts. Those facts: the four
structures the guard reads (params and the input, filter and output shapes) lie above the 112-byte
frame, without wrapping. That is the call site's layout, since they are the caller's locals.

- `guard_misaligned.cert`: some pointer misaligned (~1.5 s);
- `guard_aligned.cert`: every pointer aligned and the guard's result 0 (~5 min, nearly all of it
  the Lean stage).

```
nocompiler equiv prove guard_left.s:nc_conv_patch guard_right.s:nc_conv_patch --outs a0 --cert guard_aligned.cert
```

`Person.ConvGuard.guard_false_img` (`../../lean/Person/Conv/Guard/Image.lean`) checks the two at the
image's addresses and puts them together by cases on the alignment.

`guard.cert` is the one-certificate form: a disjunction as `pre`, and the structures only disjoint
from the frame. Each of the guard's ~30 loads then splits four ways in every alias query (17–29 s
per load), and the run takes over 15 minutes. It is not used.

`guard_mul32.lem` / `.lean`: proved rewrite lemmas for 2^32-shifted products (`mulhu`, `srl`). Not
needed by the two certificates; kept for goals over the guard's size products.
