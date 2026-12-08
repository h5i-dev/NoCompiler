# The hot patch for ConvPerChannel (int8), entered at the original's entry with its arguments:
# a0 params, a1 output_multiplier, a2 output_shift, a3 input_shape, a4 input_data, a5 filter_shape,
# a6 filter_data, a7 bias_shape; on the stack bias_data, output_shape, output_data.
# If nc_conv_guard holds, nc_conv_body computes the output and the patch returns; otherwise every
# register but t0..t6 (the declared scratch set), sp and memory outside [sp - 96, sp) are as on
# entry, and it jumps to the fallback, the original body (nc_conv_fallback, placed by the tool).
# Stack below the entry sp: 96 here, 2288 in nc_conv_body (zone 2400).
# Typed: the wrapper has the original ConvPerChannel's signature (conv_orig.typed.s); the stack
# arguments are copied to an address-taken range [0, 24) of its frame and lent to the callees,
# which type 'in sp'. The fallback is the original (its signature, as an extern).
# Callee declarations (as in conv_fast.s).
#: unsafe fn nc_conv_guard [π, μ, σ, ι, x, φ, f, β, sa, b, ω, o, D, OD]
#:   in a0: int(π), a1: int(μ), a2: int(σ), a3: int(ι), a4: int(x), a5: int(φ), a6: int(f), a7: int(β)
#:   in sp: int(sa)
#:   borrow π ↦ bytes[48] ro, ι ↦ bytes[24] ro {16: i32(D)}, φ ↦ bytes[24] ro {4: i32(OD)},
#:          ω ↦ bytes[24] ro, sa ↦ bytes[24] ro {0: int(b), 8: int(ω), 16: int(o)}
#:   where 4 ∣ π, 4 ∣ ι, 4 ∣ φ, 4 ∣ ω, sa ≤ 18446744073709551592
#:   out a0: int(r)
#:   where r = 0 ∨ (8 ∣ D ∧ 2 ∣ OD)
#:   stack 16
#:   frame 16 slots 8

#: fn nc_conv_body [π, μ, σ, ι, x, φ, f, β, sa, b, ω, o, H, W, D, OD, P, NI, NF, NO, nb]
#:   in a0: int(π), a1: int(μ), a2: int(σ), a3: int(ι), a4: int(x), a5: int(φ), a6: int(f),
#:      a7: int(β), sp: int(sa)
#:   borrow π |-> bytes[48] ro,
#:          ι |-> bytes[24] ro {8: i32(H), 12: i32(W), 16: i32(D)},
#:          φ |-> bytes[24] ro {4: i32(OD)},
#:          μ |-> bytes[4OD] ro, σ |-> bytes[4OD] ro, x |-> bytes[NI] ro, f |-> bytes[NF] ro,
#:          b |-> bytes[nb] ro, o |-> bytes[NO] rw,
#:          sa |-> bytes[24] ro {0: int(b), 8: int(ω), 16: int(o)}
#:   where 4 | π, 4 | μ, 4 | σ, 4 | ι, 4 | φ, 4 | b,
#:         1 <= H <= 128, 1 <= W <= 128, 1 <= D <= 256, 8 | D, 1 <= OD <= 256, 2 | OD,
#:         P = H * W, NI = P * D, NF = OD * D, NO = P * OD,
#:         P <= 16384, NI <= 4194304, NF <= 65536, NO <= 4194304,
#:         b = 0 || nb = 4 * OD,
#:         sa <= 18446744073709551592
#:   stack 2288
#:   frame 2288 split 2032 slots 16, 24, 32, 40, 48, 56, 64, 72, 80, 88, 96, 104, 112, 120, 128, 2184, 2192, 2200, 2208, 2216, 2224, 2232, 2240, 2248, 2256, 2264, 2272, 2280 addr [136, 2184)

#: extern fn nc_conv_fallback [π, μ, σ, ι, xi, φ, fd, sa, b, ω, o, H, W, D, OD, HW, NI, NF, NO]
#:   in a0: int(π), a1: int(μ), a2: int(σ), a3: int(ι), a4: int(xi), a5: int(φ), a6: int(fd),
#:      sp: int(sa)
#:   borrow π |-> bytes[48] ro, μ |-> bytes[4OD] ro, σ |-> bytes[4OD] ro,
#:          ι |-> bytes[24] ro {4: i32(1), 8: i32(H), 12: i32(W), 16: i32(D)},
#:          xi |-> bytes[NI] ro,
#:          φ |-> bytes[24] ro {4: i32(OD), 8: i32(1), 12: i32(1), 16: i32(D)},
#:          fd |-> bytes[NF] ro,
#:          sa |-> bytes[24] ro {0: int(b), 8: int(ω), 16: int(o)},
#:          b |-> bytes[4OD] ro,
#:          ω |-> bytes[24] ro {4: i32(1), 8: i32(H), 12: i32(W), 16: i32(OD)},
#:          o |-> bytes[NO] rw
#:   where 4 | π, 4 | μ, 4 | σ, 4 | ι, 4 | φ, 4 | b, 4 | ω,
#:         1 <= H <= 128, 1 <= W <= 128, 1 <= D <= 256, 1 <= OD <= 256,
#:         HW = H * W, NI = HW * D, NF = OD * D, NO = HW * OD,
#:         HW <= 16384, NI <= 4194304, NF <= 65536, NO <= 4194304,
#:         sa <= 18446744073709551600
#:   stack 352

#: fn nc_conv_patch [π, μ, σ, ι, xi, φ, fd, sa, b, ω, o, H, W, D, OD, HW, NI, NF, NO]
#:   in a0: int(π), a1: int(μ), a2: int(σ), a3: int(ι), a4: int(xi), a5: int(φ), a6: int(fd),
#:      sp: int(sa)
#:   borrow π |-> bytes[48] ro, μ |-> bytes[4OD] ro, σ |-> bytes[4OD] ro,
#:          ι |-> bytes[24] ro {4: i32(1), 8: i32(H), 12: i32(W), 16: i32(D)},
#:          xi |-> bytes[NI] ro,
#:          φ |-> bytes[24] ro {4: i32(OD), 8: i32(1), 12: i32(1), 16: i32(D)},
#:          fd |-> bytes[NF] ro,
#:          sa |-> bytes[24] ro {0: int(b), 8: int(ω), 16: int(o)},
#:          b |-> bytes[4OD] ro,
#:          ω |-> bytes[24] ro {4: i32(1), 8: i32(H), 12: i32(W), 16: i32(OD)},
#:          o |-> bytes[NO] rw
#:   where 4 | π, 4 | μ, 4 | σ, 4 | ι, 4 | φ, 4 | b, 4 | ω,
#:         1 <= H <= 128, 1 <= W <= 128, 1 <= D <= 256, 1 <= OD <= 256,
#:         HW = H * W, NI = HW * D, NF = OD * D, NO = HW * OD,
#:         HW <= 16384, NI <= 4194304, NF <= 65536, NO <= 4194304,
#:         sa <= 18446744073709551600
#:   stack 2384
#:   frame 96 slots 24, 32, 40, 48, 56, 64, 72, 80, 88 addr [0, 24)
    .text
    .globl nc_conv_patch
    .p2align 2
nc_conv_patch:
    addi  sp, sp, -96
    sd    ra, 24(sp)
    sd    a0, 32(sp)
    sd    a1, 40(sp)
    sd    a2, 48(sp)
    sd    a3, 56(sp)
    sd    a4, 64(sp)
    sd    a5, 72(sp)
    sd    a6, 80(sp)
    sd    a7, 88(sp)
    ld    t0, 96(sp)
    sd    t0, 0(sp)
    ld    t0, 104(sp)
    sd    t0, 8(sp)
    ld    t0, 112(sp)
    sd    t0, 16(sp)
#: with b := b, ω := ω, o := o
    call  nc_conv_guard
    mv    t0, a0
    ld    a0, 32(sp)
    ld    a1, 40(sp)
    ld    a2, 48(sp)
    ld    a3, 56(sp)
    ld    a4, 64(sp)
    ld    a5, 72(sp)
    ld    a6, 80(sp)
    ld    a7, 88(sp)
    beqz  t0, .Lfallback
#: with b := b, ω := ω, o := o, nb := 4 * OD, P := HW, NI := NI, NF := NF, NO := NO
    call  nc_conv_body
    ld    ra, 24(sp)
    addi  sp, sp, 96
    ret
.Lfallback:
    ld    ra, 24(sp)
    addi  sp, sp, 96
#: with H := H, W := W, D := D, OD := OD, HW := HW, NI := NI, NF := NF, NO := NO, b := b, ω := ω, o := o
    tail  nc_conv_fallback
    .size nc_conv_patch, .-nc_conv_patch
