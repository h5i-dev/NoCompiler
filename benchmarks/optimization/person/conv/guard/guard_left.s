# The hot patch for ConvPerChannel (int8), entered at the original's entry with its arguments:
# a0 params, a1 output_multiplier, a2 output_shift, a3 input_shape, a4 input_data, a5 filter_shape,
# a6 filter_data, a7 bias_shape; on the stack bias_data, output_shape, output_data.
# If nc_conv_guard holds, nc_conv_body computes the output and the patch returns; otherwise every
# register but t0..t6 (the declared scratch set), sp and memory outside [sp - 96, sp) are as on
# entry, and it jumps to the fallback, the original body (`nc_fallback`: the tool binds it to the trampoline that replays the displaced prologue and jumps back).
# Stack below the entry sp: 96 here, 2288 in nc_conv_body (zone 2400).
    .text
    .globl nc_fallback
    .p2align 2
# The fallback stands for the trampoline (the displaced prologue replay and the jump back into the
# original); placed first so it has the same address in both files (the checker's `exit`).
nc_fallback:
    ebreak
    .size nc_fallback, .-nc_fallback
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

	.globl	nc_conv_guard
	.p2align	2
	.type	nc_conv_guard,@function
nc_conv_guard:
	addi	sp, sp, -16
	sd	s0, 8(sp)
	ld	t3, 24(sp)
	ld	t1, 16(sp)
	or	a7, a1, a0
	or	a7, a7, a2
	or	a7, a7, a3
	or	a7, a7, a5
	or	a7, a7, t1
	or	a7, a7, t3
	andi	t0, a7, 3
	li	a7, 0
	bnez	t0, .LBB0_2
	ld	t0, 32(sp)
	#APP
	#NO_APP
	lwu	t2, 16(a3)
	lw	a7, 4(a5)
	lw	t4, 8(a5)
	lw	t5, 12(a5)
	lw	t6, 8(a3)
	lw	a5, 16(a5)
	xori	t4, t4, 1
	xori	t5, t5, 1
	or	t4, t4, t5
	xor	a5, a5, t2
	lhu	t5, 10(a0)
	or	a5, t4, a5
	lhu	t4, 12(a0)
	sext.w	a5, a5
	xori	t5, t5, 1
	or	a5, a5, t5
	xori	t4, t4, 1
	lhu	t5, 2(a0)
	lhu	s0, 4(a0)
	or	a5, a5, t4
	lw	t4, 12(a3)
	lw	a3, 4(a3)
	or	t5, s0, t5
	or	a5, a5, t5
	lw	t5, 4(t3)
	xori	a3, a3, 1
	or	a3, a3, a5
	lw	a5, 8(t3)
	xori	t5, t5, 1
	or	a3, t5, a3
	lw	t5, 12(t3)
	xor	a5, a5, t6
	lw	t3, 16(t3)
	or	a3, a5, a3
	xor	a5, t5, t4
	or	a3, a5, a3
	xor	a5, t3, a7
	or	a3, a5, a3
	seqz	a3, a3
	addiw	a5, t6, -1
	addiw	t3, t4, -1
	or	a5, t3, a5
	sltiu	a5, a5, 128
	and	a3, a5, a3
	addiw	a5, t2, -1
	sltiu	a5, a5, 256
	and	a3, a5, a3
	andi	a5, t2, 7
	seqz	a5, a5
	and	a3, a5, a3
	lw	a5, 20(a0)
	addiw	a0, a7, -1
	sltiu	a0, a0, 256
	and	a0, a0, a3
	addi	a3, a5, -128
	seqz	a3, a3
	slli	a5, t6, 32
	slli	t3, t4, 32
	mulhu	t3, t3, a5
	slli	t4, a7, 32
	srli	t5, t4, 32
	mul	a5, t3, t5
	mul	t3, t3, t2
	sltu	t6, a4, t0
	sub	s0, t0, a4
	sltu	t3, s0, t3
	xori	t3, t3, 1
	and	t3, t6, t3
	xori	t6, t6, 1
	sub	a4, a4, t0
	sltu	a4, a4, a5
	xori	a4, a4, 1
	and	a4, t6, a4
	or	a4, t3, a4
	mul	t2, t5, t2
	sltu	t3, a6, t0
	sub	t5, t0, a6
	sltu	t2, t5, t2
	xori	t2, t2, 1
	and	t2, t3, t2
	xori	t3, t3, 1
	sub	a6, a6, t0
	sltu	a6, a6, a5
	xori	a6, a6, 1
	and	a6, t3, a6
	or	a6, t2, a6
	and	a4, a4, a6
	seqz	a6, t1
	srli	t2, t4, 30
	sltu	t3, t1, t0
	sub	t4, t0, t1
	sltu	t4, t4, t2
	xori	t4, t4, 1
	and	t4, t3, t4
	xori	t3, t3, 1
	sub	t1, t1, t0
	sltu	t1, t1, a5
	xori	t1, t1, 1
	and	t1, t3, t1
	or	t1, t4, t1
	or	a6, a6, t1
	and	a4, a4, a6
	sltu	a6, a1, t0
	sub	t1, t0, a1
	sltu	t1, t1, t2
	xori	t1, t1, 1
	and	t1, a6, t1
	xori	a6, a6, 1
	sub	a1, a1, t0
	sltu	a1, a1, a5
	xori	a1, a1, 1
	and	a1, a6, a1
	or	a1, t1, a1
	and	a1, a1, a4
	sltu	a4, a2, t0
	sub	a6, t0, a2
	sltu	a6, a6, t2
	xori	a6, a6, 1
	and	a6, a4, a6
	xori	a4, a4, 1
	sub	a2, a2, t0
	sltu	a2, a2, a5
	xori	a2, a2, 1
	and	a2, a4, a2
	or	a2, a6, a2
	and	a1, a2, a1
	andn	a1, a1, a7
	and	a1, a1, a3
	and	a7, a0, a1
.LBB0_2:
	mv	a0, a7
	ld	s0, 8(sp)
	addi	sp, sp, 16
	ret
.Lfunc_end0:
	.size	nc_conv_guard, .Lfunc_end0-nc_conv_guard


    .globl nc_conv_body
    .set nc_conv_body, 0x700000
