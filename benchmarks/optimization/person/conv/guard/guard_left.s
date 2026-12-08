# The hot patch for ConvPerChannel (int8), entered at the original's entry with its arguments:
# a0 params, a1 output_multiplier, a2 output_shift, a3 input_shape, a4 input_data, a5 filter_shape,
# a6 filter_data, a7 bias_shape; on the stack bias_data, output_shape, output_data.
# If nc_conv_guard holds, nc_conv_body computes the output and the patch returns; otherwise every
# register but t0..t6 (the declared scratch set), sp and memory outside [sp - 96, sp) are as on
# entry, and it jumps to the fallback, the original body (nc_conv_fallback, placed by the tool).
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
    tail  nc_conv_fallback
    .size nc_conv_patch, .-nc_conv_patch

	.globl	nc_conv_guard
	.p2align	2
	.type	nc_conv_guard,@function
nc_conv_guard:
	ld	t3, 8(sp)
	ld	t0, 0(sp)
	or	a7, a1, a0
	or	a7, a7, a2
	or	a7, a7, a3
	or	a7, a7, a5
	or	a7, a7, t0
	or	a7, a7, t3
	andi	t1, a7, 3
	li	a7, 0
	beqz	t1, .LBB0_2
.LBB0_1:
	mv	a0, a7
	ret
.LBB0_2:
	#APP
	#NO_APP
	lw	t1, 8(a5)
	li	a7, 1
	bne	t1, a7, .LBB0_18
	lw	t1, 12(a5)
	bne	t1, a7, .LBB0_18
	lwu	t2, 16(a3)
	lw	a7, 16(a5)
	sext.w	t1, t2
	bne	a7, t1, .LBB0_18
	lhu	t4, 10(a0)
	li	a7, 1
	bne	t4, a7, .LBB0_18
	lhu	t4, 12(a0)
	bne	t4, a7, .LBB0_18
	lhu	t4, 2(a0)
	li	a7, 0
	bnez	t4, .LBB0_1
	lhu	t4, 4(a0)
	li	a7, 0
	bnez	t4, .LBB0_1
	lw	t4, 4(a3)
	li	a7, 1
	bne	t4, a7, .LBB0_18
	lw	t4, 4(t3)
	bne	t4, a7, .LBB0_18
	lw	t4, 8(a3)
	lw	a7, 8(t3)
	bne	a7, t4, .LBB0_18
	lw	a3, 12(a3)
	lw	a7, 12(t3)
	bne	a7, a3, .LBB0_18
	lwu	t5, 4(a5)
	lw	a7, 16(t3)
	sext.w	a5, t5
	xor	a7, a7, a5
	seqz	a7, a7
	sgtz	t3, t4
	and	a7, a7, t3
	slti	t3, t4, 129
	and	a7, a7, t3
	sgtz	t3, a3
	and	a7, a7, t3
	slti	t3, a3, 129
	and	a7, a7, t3
	sgtz	t3, t1
	and	a7, a7, t3
	slti	t3, t1, 257
	and	t3, a7, t3
	li	a7, 0
	beqz	t3, .LBB0_1
	andi	a7, t1, 7
	seqz	a7, a7
	sgtz	t3, a5
	and	a7, a7, t3
	slti	t3, a5, 257
	and	a7, a7, t3
	andi	t3, a5, 1
	seqz	t3, t3
	and	t3, a7, t3
	li	a7, 0
	beqz	t3, .LBB0_1
	lw	a0, 20(a0)
	li	a7, 128
	bne	a0, a7, .LBB0_18
	ld	a0, 16(sp)
	mulw	a3, a3, t4
	slli	a3, a3, 32
	srli	a7, a3, 32
	mul	a3, a7, t5
	bltu	a4, a0, .LBB0_19
	sub	a4, a4, a0
	sltu	a4, a4, a3
	j	.LBB0_20
.LBB0_18:
	li	a0, 0
	ret
.LBB0_19:
	mul	a7, a7, t2
	sub	a4, a0, a4
	sltu	a4, a4, a7
.LBB0_20:
	li	a7, 0
	bnez	a4, .LBB0_1
	bltu	a6, a0, .LBB0_23
	sub	a4, a6, a0
	sltu	a4, a4, a3
	j	.LBB0_24
.LBB0_23:
	mulw	a4, a5, t1
	slli	a4, a4, 32
	srli	a4, a4, 32
	sub	a6, a0, a6
	sltu	a4, a6, a4
.LBB0_24:
	li	a7, 0
	bnez	a4, .LBB0_1
	slli	a4, a5, 34
	srli	a4, a4, 32
	beqz	t0, .LBB0_30
	bltu	t0, a0, .LBB0_28
	sub	a5, t0, a0
	sltu	a5, a5, a3
	j	.LBB0_29
.LBB0_28:
	sub	a5, a0, t0
	sltu	a5, a5, a4
.LBB0_29:
	li	a7, 0
	bnez	a5, .LBB0_1
.LBB0_30:
	bltu	a1, a0, .LBB0_32
	sub	a1, a1, a0
	sltu	a1, a1, a3
	j	.LBB0_33
.LBB0_32:
	sub	a1, a0, a1
	sltu	a1, a1, a4
.LBB0_33:
	li	a7, 0
	bnez	a1, .LBB0_1
	bltu	a2, a0, .LBB0_36
	sub	a0, a2, a0
	sltu	a0, a0, a3
	j	.LBB0_37
.LBB0_36:
	sub	a0, a0, a2
	sltu	a0, a0, a4
.LBB0_37:
	xori	a7, a0, 1
	mv	a0, a7
	ret
.Lfunc_end0:
	.size	nc_conv_guard, .Lfunc_end0-nc_conv_guard


    .globl nc_conv_body
    .set nc_conv_body, 0x700000
    .globl nc_conv_fallback
    .set nc_conv_fallback, 0x710000
