# Typed signatures of the conv candidate: drafts

`nc_pair_dot` (`nc_pair_dot.s`) and `nc_conv_guard` (`conv_fast.s`) are typed and checked in
place. The two below wait on typed-checker rules (owned by Q, asked in coord.md). They go into
the `.s` files when the rules land. `NAME?` marks syntax that does not exist yet.

## nc_conv_body (`conv_fast.s`)

Frame: `addi sp,-2032`, 13 saves at 1928…2024, `addi sp,-256` (2288 in all). Stack arguments
above it at 2288 (`bias`), 2296 (`output_shape`, unused) and 2304 (`output_data`). Slots
(offsets from the final `sp`): 16 `max(P,1)`, 24 `D` (`lwu`), 32 `mult`, 40 `shift`, 48 `in`,
56 `2D`, 64 `P`, 72 `f + ch·D`, 80 `out + 1 + ch`, 88 `ch`, 96 `bias + 4ch + 4`,
104 `bias + 4ch`, 112 `D/8`, 120 `mult + 4ch`, 128 `OD`. Weights array `int64_t[256]` at
136…2184.

```
#: fn nc_conv_body [π, μ, σ, ι, x, φ, f, β, sa, b, ω, o, H, W, D, OD, P, NI, NF, NO, nb]
#:   in a0: int(π), a1: int(μ), a2: int(σ), a3: int(ι), a4: int(x), a5: int(φ), a6: int(f), a7: int(β)
#:   in sp: int(sa)
#:   borrow π ↦ bytes[48] ro,
#:          ι ↦ bytes[28] ro {8: i32(H), 12: i32(W), 16: i32(D)},
#:          φ ↦ bytes[28] ro {4: i32(OD)},
#:          μ ↦ bytes[4OD] ro, σ ↦ bytes[4OD] ro, x ↦ bytes[NI] ro, f ↦ bytes[NF] ro,
#:          b ↦ bytes[nb] ro, o ↦ bytes[NO] rw,
#:          sa ↦ bytes[24] ro {0: int(b), 8: int(ω), 16: int(o)}
#:   where 4 ∣ π, 4 ∣ μ, 4 ∣ σ, 4 ∣ ι, 4 ∣ φ, 4 ∣ b,
#:         1 ≤ H ≤ 128, 1 ≤ W ≤ 128, 1 ≤ D ≤ 256, 8 ∣ D, 1 ≤ OD ≤ 256, 2 ∣ OD,
#:         P = H * W, NI = P * D, NF = OD * D, NO = P * OD,
#:         (b = 0 ∧ nb = 0) ∨ (b ≠ 0 ∧ nb = 4OD),
#:         sa ≤ 18446744073709551592
#:   stack 2288
#:   frame 2288 split 2032 slots 1928, 1936, …, 2024  array? 136 2048
```

- `lwu a4, 16(a3)` reads the `i32(D)` field zero-extended (fine for `D ≥ 1`: rule needed if
  only `lw` is supported on `i32` fields).
- `D/8` by `sraiw/srliw/addw/sraiw` (coord.md, question 4).

Loop heads:

```
.LBB1_3:  #: inv [ch, cd] a6: int(f + cd), [sp + 88]: int(ch), [sp + 80]: int(o + 1 + ch)
          #:   where cd = ch * D, 0 ≤ ch < OD, 2 ∣ ch decreases OD − ch
.LBB1_5:  #: inv [c] a0: int(sp? + 136 + 8c), a1: int(D − c), a2: int(f + cd + c)
          #:   where 0 ≤ c < D decreases D − c
.LBB1_9:  #: inv [px, pd, po] s5: int(x + pd), s7: int(o + 1 + ch + po), s4: int(P − px),
          #:   s2: int(σ + 4ch), s3: int(σ + 4ch + 4), s6: int(μ + 4ch + 4),
          #:   [sp + 104]: int(b + 4ch), [sp + 120]: int(μ + 4ch), [sp + 96]: int(b + 4ch + 4)
          #:   where pd = px * D, po = px * OD, 0 ≤ px < P decreases P − px
```

- `.LBB1_5` writes the weights array (`sd a3, 0(a0)`) and `.LBB1_9` lends it to `nc_pair_dot`
  (`a1 = sp + 136`, `w ↦ bytes[64·(D/8)] ro`): coord.md, question 3.
- The stores `sb …, -1(s7)` and `sb …, 0(s7)` are `o + ch + po` and `o + ch + 1 + po`, inside
  `o ↦ bytes[NO]` by `ch + 1 < OD` (`ch`, `OD` even) and the row-major bound
  `po ≤ NO − OD`.
- The bias loads are under `bnez s8` (`b ≠ 0 ⇒ nb = 4OD`).

## conv_patch wrapper (`conv_patch.s`)

The wrapper is entered with the original ConvPerChannel's signature (Q's), so its precondition
is that signature's; its frame is 96 bytes (`ra` at 24, `a0…a7` at 32…88, the three stack
arguments copied to 0, 8, 16 for the calls).

```
#: fn nc_conv_patch [ …the original's names… ]
#:   in …the original's…
#:   borrow …the original's…
#:   stack 96 + 2288
#:   frame 96 slots 0, 8, 16, 24, 32, 40, 48, 56, 64, 72, 80, 88
```

Two rules are missing:
1. Calling a function typed with `in sp` (coord.md, question 1).
2. `call nc_conv_body` needs the body's precondition (the dimension facts and the
   separation of `o`), and only the guard's result (`beqz t0`) tells the wrapper it holds. That
   needs a conditional output fact in the guard's signature, e.g.
   `out a0: int(r) where r = 0 ∨ (H, W, D, OD facts ∧ separation)`. The checker would have to
   derive that fact from the guard's 0/1 arithmetic (`seqz`, `sltiu`, `and`, `or`, `andn`).
   The alternative is to state it as the guard's contract and prove it outside the typed
   checker (the guard is one path: the path checker could discharge it).
