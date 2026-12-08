# The guard's false branch (handed to Q)

`guard_left.s`: `conv_patch.s` + `nc_conv_guard` from `conv_fast.s` (body and fallback as absolute
symbols). `guard_right.s`: a jump to the fallback. `guard.cert`: outs = every register but t0..t6,
zone 96, `sep` facts so the guard's loads pass the wrapper's stack stores.

```
nocompiler equiv prove guard_left.s:nc_conv_patch guard_right.s:nc_conv_patch --outs a0 --cert guard.cert
```

`nc_conv_guard` is branchless after its alignment check (Q's draft): every condition is a 0/1 value
combined with `&`, so patch + guard has three ends (misaligned → fallback, ok = 0 → fallback,
ok ≠ 0 → body).

Without a precondition the one failing pair is the guard-true path (left to the body, right to the
fallback). Conditions of that path found so far, in the checker's syntax (the rest follow
`nc_conv_guard` in `conv_fast.c` / `conv_fast.s`):

- `lw(M0, a5 + 8) == 1`, `lw(M0, a5 + 12) == 1` (dims_ is at offset 4)
- `addw(lwu(M0, a3 + 16), 0) == lw(M0, a5 + 16)`
- `lhu(M0, a0 + 10) == 1`, `lhu(M0, a0 + 12) == 1` (stride_width, stride_height)
