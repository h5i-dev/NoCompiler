# The hot patch for ConvPerChannel (int8), entered at the original's entry with its arguments:
# a0 params, a1 output_multiplier, a2 output_shift, a3 input_shape, a4 input_data, a5 filter_shape,
# a6 filter_data, a7 bias_shape; on the stack bias_data, output_shape, output_data.
# If nc_conv_guard holds, nc_conv_body computes the output and the patch returns; otherwise every
# register but t0..t6 (the declared scratch set), sp and memory outside [sp - 96, sp) are as on
# entry, and it jumps to the fallback, the original body (`nc_fallback`: the tool binds it to the trampoline that replays the displaced prologue and jumps back).
# Stack below the entry sp: 96 here, 2288 in nc_conv_body (zone 2400).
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
    call  nc_conv_body
    ld    ra, 24(sp)
    addi  sp, sp, 96
    ret
.Lfallback:
    ld    ra, 24(sp)
    addi  sp, sp, 96
    tail  nc_fallback
    .size nc_conv_patch, .-nc_conv_patch
