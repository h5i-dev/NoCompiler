	.text
	.attribute	4, 16
	.attribute	5, "rv64i2p0_m2p0_a2p0_f2p0_d2p0_zbb1p0"
	.file	"conv_fast.c"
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

	.globl	nc_conv_body
	.p2align	2
	.type	nc_conv_body,@function
nc_conv_body:
	addi	sp, sp, -2032
	sd	ra, 2024(sp)
	sd	s0, 2016(sp)
	sd	s1, 2008(sp)
	sd	s2, 2000(sp)
	sd	s3, 1992(sp)
	sd	s4, 1984(sp)
	sd	s5, 1976(sp)
	sd	s6, 1968(sp)
	sd	s7, 1960(sp)
	sd	s8, 1952(sp)
	sd	s9, 1944(sp)
	sd	s10, 1936(sp)
	sd	s11, 1928(sp)
	addi	sp, sp, -256
	lw	a5, 4(a5)
	sd	a4, 48(sp)
	sd	a2, 40(sp)
	sd	a1, 32(sp)
	sd	a5, 128(sp)
	blez	a5, .LBB1_13
	sd	zero, 88(sp)
	lui	a1, 1
	addiw	a1, a1, -1792
	add	a1, sp, a1
	ld	a1, 0(a1)
	lui	a2, 1
	addiw	a2, a2, -1808
	add	a2, sp, a2
	ld	s8, 0(a2)
	lw	s9, 28(a0)
	lwu	a4, 16(a3)
	lw	a2, 12(a3)
	lw	a3, 8(a3)
	lw	s11, 40(a0)
	lw	s1, 44(a0)
	sext.w	s10, a4
	mulw	a2, a2, a3
	sraiw	a0, a4, 31
	srliw	a0, a0, 29
	sd	a4, 24(sp)
	addw	a0, a4, a0
	sraiw	a0, a0, 3
	sd	a0, 112(sp)
	li	a0, 1
	sd	a2, 64(sp)
	maxu	a0, a2, a0
	sd	a0, 16(sp)
	slli	a0, s10, 1
	sd	a0, 56(sp)
	addi	a0, a1, 1
	sd	a0, 80(sp)
	j	.LBB1_3
.LBB1_2:
	ld	a1, 88(sp)
	addi	a1, a1, 2
	ld	a6, 72(sp)
	ld	a0, 56(sp)
	add	a6, a6, a0
	ld	a0, 80(sp)
	addi	a0, a0, 2
	sd	a0, 80(sp)
	ld	a0, 128(sp)
	sd	a1, 88(sp)
	bge	a1, a0, .LBB1_13
.LBB1_3:
	blez	s10, .LBB1_6
	addi	a0, sp, 136
	ld	a1, 24(sp)
	mv	a2, a6
.LBB1_5:
	add	a3, a2, s10
	lb	a3, 0(a3)
	lb	a4, 0(a2)
	slli	a3, a3, 24
	add	a3, a3, a4
	sd	a3, 0(a0)
	addi	a0, a0, 8
	addi	a1, a1, -1
	addi	a2, a2, 1
	bnez	a1, .LBB1_5
.LBB1_6:
	sd	a6, 72(sp)
	ld	a0, 64(sp)
	beqz	a0, .LBB1_2
	ld	a0, 88(sp)
	slli	a0, a0, 2
	add	a1, s8, a0
	sd	a1, 104(sp)
	ld	a2, 32(sp)
	add	a1, a2, a0
	sd	a1, 120(sp)
	ld	a1, 40(sp)
	add	s2, a1, a0
	ori	a0, a0, 4
	add	a3, s8, a0
	sd	a3, 96(sp)
	add	s6, a2, a0
	add	s3, a1, a0
	ld	s5, 48(sp)
	ld	s7, 80(sp)
	ld	s4, 16(sp)
	j	.LBB1_9
.LBB1_8:
	lw	a1, 0(s6)
	lw	a2, 0(s3)
	sext.w	a0, s0
	call	_ZN6tflite5micro29MultiplyByQuantizedMultiplierEiii
	addw	a0, a0, s9
	max	a0, a0, s11
	min	a0, a0, s1
	sb	a0, 0(s7)
	addi	s4, s4, -1
	ld	a0, 128(sp)
	add	s7, s7, a0
	add	s5, s5, s10
	beqz	s4, .LBB1_2
.LBB1_9:
	addi	a1, sp, 136
	mv	a0, s5
	ld	a2, 112(sp)
	call	nc_pair_dot
	slli	a1, a0, 40
	srai	a4, a1, 40
	mv	a3, a4
	beqz	s8, .LBB1_11
	ld	a1, 104(sp)
	lw	a1, 0(a1)
	addw	a3, a1, a4
.LBB1_11:
	ld	a1, 120(sp)
	lw	a1, 0(a1)
	lw	a2, 0(s2)
	sub	a0, a0, a4
	srli	s0, a0, 24
	mv	a0, a3
	call	_ZN6tflite5micro29MultiplyByQuantizedMultiplierEiii
	addw	a0, a0, s9
	max	a0, a0, s11
	min	a0, a0, s1
	sb	a0, -1(s7)
	beqz	s8, .LBB1_8
	ld	a0, 96(sp)
	lw	a0, 0(a0)
	addw	s0, a0, s0
	j	.LBB1_8
.LBB1_13:
	addi	sp, sp, 256
	ld	ra, 2024(sp)
	ld	s0, 2016(sp)
	ld	s1, 2008(sp)
	ld	s2, 2000(sp)
	ld	s3, 1992(sp)
	ld	s4, 1984(sp)
	ld	s5, 1976(sp)
	ld	s6, 1968(sp)
	ld	s7, 1960(sp)
	ld	s8, 1952(sp)
	ld	s9, 1944(sp)
	ld	s10, 1936(sp)
	ld	s11, 1928(sp)
	addi	sp, sp, 2032
	ret
.Lfunc_end1:
	.size	nc_conv_body, .Lfunc_end1-nc_conv_body

	.ident	"clang version 15.0.7 (AWS 15.0.7-3.amzn2023.0.4)"
	.section	".note.GNU-stack","",@progbits
	.addrsig
