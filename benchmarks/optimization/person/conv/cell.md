# ConvPerChannel: the per-cell segment (draft)

This is the per-cell half of the proof. The reorder rule (Q) reduces "the original nest and the
candidate nest leave the same output" to "for every cell, the original's and the candidate's
computation of that cell store the same byte". This file fixes the two segments of one cell, what
each segment may assume on entry, and what the relational checker has to show. The original is the
spec; neither side is changed.

## Cell, address, entry facts

- Cell `(p, oc)` with `p < H·W` and `oc < OD`. The byte is at `out + p·OD + oc`.
- Entry facts on both sides come from the signatures (decision (i): typed checker with products,
  4-byte fields, row-major bounds):
  - every input is an `ro` borrow and `out ↦ bytes[H·W·OD] rw`, all separate;
  - the dimensions are fields of the shape borrows: `is.dims = [1, H, W, D]`,
    `fs.dims = [OD, 1, 1, D]`, `os.dims = [1, H, W, OD]`;
  - under the guard: stride 1, pad 0, `input_offset = 128`, `8 ∣ D ≤ 256`, `2 ∣ OD ≤ 256`,
    `H, W ≤ 128`.
- `x_p = in + p·D` (the pixel's `D` input bytes); `f_oc = flt + oc·D` (the filter row).

## Original segment: one `oc` iteration (person-orig.elf, ConvPerChannel)

| | |
|---|---|
| entry | `0x8d69c`, `s1 = oc`, `t3` = the output-channel counter (= `oc`), stack slots: `112(sp) = b = 0`, `144(sp) = y`, `152(sp) = x`, `120(sp) = out`, `128(sp) = OD`, `72(sp)` = filters per group, `176(sp) = bias` |
| exit | the `sb a0, 0(a1)` at `0x8d680`; output: `a0` (the byte) and `a1` (its address) |
| calls | `0x8d624`: `MultiplyByQuantizedMultiplier` (`RqCall` contract, image-proved) |

Inside, in order:
1. `divw a3, s1, 72(sp)` → group `oc / (OD / groups)`, with `groups = D / D = 1`, so group = 0 and
   `a7 = 0`.
2. The `fy` loop (head `0x8d718`, `filter_height = 1` iteration) and the `fx` loop (head `0x8d76c`,
   `filter_width = 1`). Their padding tests `0 ≤ in_y < H`, `0 ≤ in_x < W` hold, because
   `in_y = y`, `in_x = x` (stride 1, pad 0).
3. The `ic` loop (head `0x8d794`, `s5 = D` down to 0):
   `acc ← acc +₃₂ (128 +₃₂ lb(x_p + c)) ·₃₂ lb(f_oc + c)`.
4. `0x8d5f4`: if `bias ≠ 0`, `acc ← acc +₃₂ lw(bias + 4oc)`; then
   `a0 ← rq(acc, lw(mult + 4oc), lw(shift + 4oc))`, `+₃₂ output_offset`, `max act_min`,
   `min act_max`.
5. `Offset(os, b, y, x, oc) = ((b·H + y)·W + x)·OD + oc` (32-bit `mulw`/`addw`), `sb`.

## Candidate segment: one pixel iteration, lanes `2j` and `2j+1` (conv_fast.s, `nc_conv_body`)

| | |
|---|---|
| entry | body index 112 (`.LBB1_9`), `s5 = x_p`, `s7 = out + p·OD + 2j + 1`, `s2 = shift + 8j`, `s3 = shift + 8j + 4`, `s6 = mult + 8j + 4`; `104(sp) = bias + 8j`, `96(sp) = bias + 8j + 4`, `120(sp) = mult + 8j`, `112(sp) = D/8`; scratch `[sp+136, sp+136+8D)` = packed pair `j` |
| exit | lane lo: `sb a0, -1(s7)` at index 133; lane hi: `sb a0, 0(s7)` at index 106 |
| calls | `nc_pair_dot` at index 115 (proved: `ConvPairDot.pair_dot`), requant at 129 and 102 (`RqCall`) |

Inside, in order:
1. `pd = nc_pair_dot(x_p, buf, D/8) = Σ_{c<D} buf[c] · (lb(x_p + c) + 128)` (64-bit).
2. lo: `a4 = srai(slli(pd, 40), 40)`; hi: `s0 = srli(pd − a4, 24)`.
3. lo lane: `+₃₂ lw(bias + 8j)` (if bias), `rq(·, lw(mult + 8j), lw(shift + 8j))`, `+₃₂ oo`, clamp,
   `sb -1(s7)`.
4. hi lane: `+₃₂ lw(bias + 8j + 4)` (if bias), `rq(sext.w ·, lw(mult + 8j + 4), lw(shift + 8j + 4))`,
   `+₃₂ oo`, clamp, `sb 0(s7)`.

The scratch buffer: `buf[c] = (lb(f_{2j+1} + c) << 24) + lb(f_{2j} + c)` is the pair's setup
(packing loop, indices 65–77). It is either the rule's hoisted setup or the segment's precondition
(question 2 to Q in coord.md, open).

## What the relational check has to show

Pair the original segment at `oc = 2j` with the candidate's lo lane, and `oc = 2j + 1` with the hi
lane:
- **the same address:** `out + (((0·H + y)·W + x)·OD + oc mod 2^32) = out + p·OD + oc` with
  `p = y·W + x`. This uses the row-major bound `p·OD + oc < H·W·OD < 2^22` (no 32-bit wrap; a
  product fact);
- **the same byte:** the requant arguments are equal, then the shared tail (`+ oo`, clamp, `sb`) is
  the same code shape.
  - mult/shift: `lw(mult + 4oc)` and `lw(mult + 8j)` / `lw(mult + 8j + 4)` are the same loads for
    `oc = 2j` / `2j + 1`;
  - the accumulator: original `acc₃₂ = Σ_{c<D} (128 + x_c)·f_{oc,c}` (32-bit wrap) vs candidate
    lane `= cdot` (sign-extended from 24 bits for lo, `>>> 24` for hi).

The accumulator equality is the one step the checker cannot do by symbolic execution: the
original's `ic` loop takes `D` steps of one byte, `nc_pair_dot` takes `D/8` steps of 8 packed
words. Proposal: a **sum summary** for both loops, in the same checker change as products:
- a loop whose only effect is `acc ← acc + g(c)` over `c < N` with `g` depending only on `c` and on
  memory the loop does not write is summarized as `acc₀ + Σ_{c<N} g(c)`;
  - `nc_pair_dot` already has this summary in Lean (`ConvPairDot.pair_dot`, `pd`);
- then the remaining obligation is a closed lemma over sums, given to the checker as hints:
  - `ConvFuse.fuse_lo`: lo lane of `Σ wpk·(x + 128)` = `Σ (x + 128)·f₀` mod 2^24, sign-extended;
  - `ConvFuse.fuse_hi`: `(pd − lo) >>> 24` = `Σ (x + 128)·f₁`;
  - `ConvFuse.cdot_bound` (`|Σ| ≤ 32640·D < 2^23` for `D ≤ 256`), so the 24-bit lane and the
    32-bit wrap are both exact.

## Not covered here

- The requant callee itself (`RqCall` per image; on the optimized image `requant_fast` vs GCC,
  RqFastL4).
- The order of cells and the frame (callee-saved registers, stack): the reorder rule and the
  signatures.
