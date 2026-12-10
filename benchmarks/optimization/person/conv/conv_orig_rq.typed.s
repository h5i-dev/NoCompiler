# conv_orig with requant (person-orig 0x8dbf4) under the contract conv assumes of it.
# The original ConvPerChannel (person-orig.elf 0x8d3e8, P's disassembly), typed under the facts
# nc_conv_guard establishes: 1x1 filter, batch 1, output H x W x OD, input H x W x D, shapes as
# read-only i32 fields. Strides, pads, dilations and the quantization parameters stay unknown
# (the code checks the input coordinates itself). bias is non-null (the person model's convs have one).
#! expect conv_orig: accept
    .text

#: fn conv_orig [π, μ, σ, ι, xi, φ, fd, sa, b, ω, o, H, W, D, OD, HW, NI, NF, NO]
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
#:   frame 352 slots 8, 16, 24, 32, 40, 48, 56, 64, 72, 80, 88, 96, 104, 112, 120, 128, 136, 144, 152, 160, 168, 176, 184, 192, 200, 208, 216, 224, 232, 240, 248, 256, 264, 272, 280, 288, 296, 304, 312, 320, 328, 336, 344
    .globl conv_orig
    .p2align 2
    .type conv_orig,@function
conv_orig:
    addi	sp, sp, -352
    sd	ra, 344(sp)
    sd	s0, 336(sp)
    sd	s1, 328(sp)
    sd	s2, 320(sp)
    sd	s3, 312(sp)
    sd	s4, 304(sp)
    sd	s5, 296(sp)
    sd	s6, 288(sp)
    sd	s7, 280(sp)
    sd	s8, 272(sp)
    sd	s9, 264(sp)
    sd	s10, 256(sp)
    sd	s11, 248(sp)
    ld	a7, 360(sp)
    sd	a3, 104(sp)
    lw	a3, 4(a3)
    sd	a7, 136(sp)
    lw	a7, 4(a7)
    min	a3, a7, a3
    sd	a6, 96(sp)
    sd	a4, 88(sp)
    sd	a2, 168(sp)
    sd	a1, 160(sp)
    sd	a3, 8(sp)
    blez	a3, .L_8d48c
    lw	a1, 4(a5)
    ld	a3, 136(sp)
    lw	a2, 16(a3)
    lw	a4, 8(a3)
    lw	a3, 12(a3)
    min	a2, a2, a1
    sd	a4, 40(sp)
    slti	a1, a4, 1
    sd	a2, 128(sp)
    slti	a2, a2, 1
    sd	a3, 64(sp)
    slti	a3, a3, 1
    or	a1, a1, a3
    or	a1, a1, a2
    beqz	a1, .L_8d4c8
.L_8d48c:
    ld	ra, 344(sp)
    ld	s0, 336(sp)
    ld	s1, 328(sp)
    ld	s2, 320(sp)
    ld	s3, 312(sp)
    ld	s4, 304(sp)
    ld	s5, 296(sp)
    ld	s6, 288(sp)
    ld	s7, 280(sp)
    ld	s8, 272(sp)
    ld	s9, 264(sp)
    ld	s10, 256(sp)
    ld	s11, 248(sp)
    addi	sp, sp, 352
    ret	
.L_8d4c8:
    ld	a1, 368(sp)
    sd	a1, 120(sp)
    ld	a2, 352(sp)
    lw	a1, 28(a0)
    sd	a1, 184(sp)
    lwu	a3, 8(a5)
    lw	a1, 40(a0)
    sd	a1, 216(sp)
    lw	a1, 44(a0)
    sd	a1, 208(sp)
    sd	a3, 240(sp)
    sext.w	a1, a3
    sd	a2, 176(sp)
    blez	a1, .L_8d7c4
    lwu	s3, 12(a5)
    sext.w	a1, s3
    blez	a1, .L_8d888
    lw	s6, 16(a5)
    blez	s6, .L_8d94c
    li	t2, 0
    lw	s10, 20(a0)
    lh	a3, 10(a0)
    lh	a1, 12(a0)
    sd	a1, 32(sp)
    lh	s11, 14(a0)
    lh	s7, 16(a0)
    lh	a4, 2(a0)
    ld	a2, 104(sp)
    lw	a1, 16(a2)
    lh	a0, 4(a0)
    sd	a0, 24(sp)
    lw	s8, 8(a2)
    lw	s9, 12(a2)
    divw	a0, a1, s6
    ld	a1, 128(sp)
    divw	a0, a1, a0
    sd	a0, 72(sp)
    sd	a4, 48(sp)
    neg	a0, a4
    sd	a0, 16(sp)
    sd	a5, 80(sp)
    sd	a3, 56(sp)
    j	.L_8d580
.L_8d574:
    addiw	t2, t2, 1
    ld	a0, 8(sp)
    bge	t2, a0, .L_8d48c
.L_8d580:
    li	a4, 0
    sd	t2, 112(sp)
    j	.L_8d598
.L_8d58c:
    addiw	a4, a4, 1
    ld	a0, 40(sp)
    bge	a4, a0, .L_8d574
.L_8d598:
#: inv [y, sw, pw] a4: int(y), a3: int(sw), [sp + 56]: int(sw), [sp + 48]: int(pw),
#:   [sp + 16]: int(0 - pw), a5: int(φ), t2: int(0)
#:   where 0 <= y < H, -32768 <= sw < 32768, -32768 <= pw < 32768 decreases H - y
    li	a6, 0
    ld	a0, 32(sp)
    mulw	a0, a4, a0
    ld	a1, 24(sp)
    subw	s0, a0, a1
    ld	a0, 16(sp)
    sd	a0, 224(sp)
    sd	a4, 144(sp)
#: with P := 0
    j	.L_8d5d8
.L_8d5bc:
    addiw	a6, a6, 1
    ld	a3, 56(sp)
    ld	a0, 224(sp)
    addw	a0, a0, a3
    sd	a0, 224(sp)
    ld	a0, 64(sp)
#: with P := P + sw
    bge	a6, a0, .L_8d58c
.L_8d5d8:
#: inv [x, ox, P] a6: int(x), [sp + 224]: int(ox), a3: int(sw), a4: int(y), a5: int(φ),
#:   t2: int(0)
#:   where 0 <= x < W, P = x * sw, 2^32 | P - pw - ox, -2147483648 <= ox < 2147483648
#:   decreases W - x
    li	t3, 0
    li	s1, 0
    mulw	a0, a6, a3
    ld	a1, 48(sp)
    subw	s4, a0, a1
    sd	a6, 152(sp)
    j	.L_8d69c
.L_8d5f4:
    ld	a1, 176(sp)
    beqz	a1, .L_8d7bc
    ld	s1, 192(sp)
    sh2add	a1, s1, a1
    lw	a1, 0(a1)
    addw	a0, a1, a0
.L_8d60c:
    ld	a1, 160(sp)
    sh2add	a1, s1, a1
    lw	a1, 0(a1)
    ld	a2, 168(sp)
    sh2add	a2, s1, a2
    lw	a2, 0(a2)
    call	mbqm
    ld	a1, 184(sp)
    addw	a0, a0, a1
    ld	a1, 216(sp)
    max	a0, a0, a1
    ld	a3, 136(sp)
    lw	a1, 8(a3)
    ld	a2, 208(sp)
    min	a0, a2, a0
    lw	a2, 12(a3)
    lw	a3, 16(a3)
    ld	t2, 112(sp)
    mulw	a1, a1, t2
    ld	a4, 144(sp)
    addw	a1, a1, a4
    mulw	a1, a1, a2
    ld	a6, 152(sp)
    addw	a1, a1, a6
    mulw	a1, a1, a3
    addw	a1, a1, s1
    ld	a2, 120(sp)
    add	a1, a2, a1
    sb	a0, 0(a1)
    addi	s1, s1, 1
    ld	t3, 200(sp)
    addiw	t3, t3, 1
    ld	a0, 128(sp)
    ld	a5, 80(sp)
    beq	s1, a0, .L_8d5bc
.L_8d69c:
#: inv [oc] s1: int(oc), t3: int(oc), a5: int(φ), t2: int(0) where 0 <= oc < OD decreases OD - oc
    li	a1, 0
    li	a2, 0
    li	a0, 0
    ld	a3, 72(sp)
    sd	s1, 192(sp)
    divw	a3, s1, a3
    mulw	a7, a3, s6
    ld	a4, 104(sp)
    lw	t1, 8(a4)
    lw	a6, 12(a5)
    lw	a3, 16(a5)
    lw	t0, 8(a5)
    lw	a5, 12(a4)
    sd	a5, 232(sp)
    lw	a5, 16(a4)
    mul	a6, a6, a3
    sd	t3, 200(sp)
    mulw	t0, t0, t3
    mul	t0, a6, t0
    ld	a4, 96(sp)
    add	s2, a4, t0
    ld	a4, 88(sp)
    add	t0, a4, a7
    mulw	t1, t2, t1
    mulw	t2, s11, a5
    j	.L_8d718
.L_8d704:
    addi	a1, a1, 1
    addiw	a2, a2, 1
    add	s2, s2, a6
    ld	a4, 240(sp)
    beq	a1, a4, .L_8d5f4
.L_8d718:
    mulw	a7, a2, s7
    addw	a7, a7, s0
    slti	t3, a7, 0
    slt	t4, a7, s8
    xori	t4, t4, 1
    or	t3, t4, t3
    bnez	t3, .L_8d704
    li	t4, 0
    addw	a7, t1, a7
    ld	a4, 232(sp)
    mulw	a7, a4, a7
    ld	a4, 224(sp)
    addw	a7, a4, a7
    mulw	t5, a5, a7
    mv	a7, s2
    j	.L_8d76c
.L_8d758:
    addi	t3, t3, 1
    addiw	t4, t4, 1
    add	a7, a7, a3
    addw	t5, t5, t2
    beq	t3, s3, .L_8d704
.L_8d76c:
    mulw	t6, t4, s11
    addw	t6, t6, s4
    slti	s5, t6, 0
    xori	s5, s5, 1
    slt	t6, t6, s9
    and	t6, s5, t6
    beqz	t6, .L_8d758
    add	ra, t0, t5
    mv	s5, s6
    mv	t6, a7
.L_8d794:
#: inv [k, t, fo] s5: int(D - k), ra: int(xi + t + k), t6: int(fd + fo + k)
#:   where 0 <= k < D, 0 <= t, t + D <= NI, 0 <= fo, fo + D <= NF decreases D - k
    lb	s1, 0(ra)
    lb	a4, 0(t6)
    addw	s1, s10, s1
    mulw	a4, s1, a4
    addw	a0, a4, a0
    addi	t6, t6, 1
    addi	s5, s5, -1
    addi	ra, ra, 1
    bnez	s5, .L_8d794
    j	.L_8d758
.L_8d7bc:
    ld	s1, 192(sp)
    j	.L_8d60c
.L_8d7c4:
    li	s0, 0
    beqz	a2, .L_8da24
    ld	s7, 136(sp)
    ld	s9, 64(sp)
    ld	s10, 128(sp)
    ld	s11, 120(sp)
    ld	s8, 184(sp)
.L_8d7e0:
    li	s1, 0
.L_8d7e4:
    li	s2, 0
.L_8d7e8:
    li	s3, 0
    mv	s4, a2
    ld	s5, 168(sp)
    ld	s6, 160(sp)
.L_8d7f8:
    lw	a0, 0(s4)
    lw	a1, 0(s6)
    lw	a2, 0(s5)
    call	mbqm
    addw	a0, a0, s8
    ld	a1, 216(sp)
    max	a0, a0, a1
    lw	a1, 8(s7)
    ld	a2, 208(sp)
    min	a0, a2, a0
    lw	a2, 12(s7)
    lw	a3, 16(s7)
    mulw	a1, a1, s0
    addw	a1, a1, s1
    mulw	a1, a1, a2
    addw	a1, a1, s2
    mulw	a1, a1, a3
    addw	a1, a1, s3
    add	a1, s11, a1
    sb	a0, 0(a1)
    addi	s3, s3, 1
    addi	s6, s6, 4
    addi	s5, s5, 4
    addi	s4, s4, 4
    bne	s10, s3, .L_8d7f8
    addiw	s2, s2, 1
    ld	a2, 176(sp)
    blt	s2, s9, .L_8d7e8
    addiw	s1, s1, 1
    ld	a0, 40(sp)
    blt	s1, a0, .L_8d7e4
    addiw	s0, s0, 1
    ld	a0, 8(sp)
    blt	s0, a0, .L_8d7e0
    j	.L_8d48c
.L_8d888:
    li	s0, 0
    beqz	a2, .L_8dad4
    ld	s7, 136(sp)
    ld	s9, 64(sp)
    ld	s10, 128(sp)
    ld	s11, 120(sp)
    ld	s8, 184(sp)
.L_8d8a4:
    li	s1, 0
.L_8d8a8:
    li	s2, 0
.L_8d8ac:
    li	s3, 0
    mv	s4, a2
    ld	s5, 168(sp)
    ld	s6, 160(sp)
.L_8d8bc:
    lw	a0, 0(s4)
    lw	a1, 0(s6)
    lw	a2, 0(s5)
    call	mbqm
    addw	a0, a0, s8
    ld	a1, 216(sp)
    max	a0, a0, a1
    lw	a1, 8(s7)
    ld	a2, 208(sp)
    min	a0, a2, a0
    lw	a2, 12(s7)
    lw	a3, 16(s7)
    mulw	a1, a1, s0
    addw	a1, a1, s1
    mulw	a1, a1, a2
    addw	a1, a1, s2
    mulw	a1, a1, a3
    addw	a1, a1, s3
    add	a1, s11, a1
    sb	a0, 0(a1)
    addi	s3, s3, 1
    addi	s6, s6, 4
    addi	s5, s5, 4
    addi	s4, s4, 4
    bne	s10, s3, .L_8d8bc
    addiw	s2, s2, 1
    ld	a2, 176(sp)
    blt	s2, s9, .L_8d8ac
    addiw	s1, s1, 1
    ld	a0, 40(sp)
    blt	s1, a0, .L_8d8a8
    addiw	s0, s0, 1
    ld	a0, 8(sp)
    blt	s0, a0, .L_8d8a4
    j	.L_8d48c
.L_8d94c:
    li	s0, 0
    ld	s7, 136(sp)
    ld	s8, 40(sp)
    ld	s9, 64(sp)
    ld	s10, 128(sp)
    ld	s11, 120(sp)
    j	.L_8d974
.L_8d968:
    addiw	s0, s0, 1
    ld	a0, 8(sp)
    bge	s0, a0, .L_8d48c
.L_8d974:
    li	s1, 0
    j	.L_8d984
.L_8d97c:
    addiw	s1, s1, 1
    bge	s1, s8, .L_8d968
.L_8d984:
    li	s2, 0
    j	.L_8d994
.L_8d98c:
    addiw	s2, s2, 1
    bge	s2, s9, .L_8d97c
.L_8d994:
    li	s3, 0
    mv	s4, a2
    ld	s5, 168(sp)
    ld	s6, 160(sp)
    j	.L_8da18
.L_8d9a8:
    lw	a0, 0(s4)
.L_8d9ac:
    lw	a1, 0(s6)
    lw	a2, 0(s5)
    call	mbqm
    ld	a1, 184(sp)
    addw	a0, a0, a1
    ld	a1, 216(sp)
    max	a0, a0, a1
    lw	a1, 8(s7)
    ld	a2, 208(sp)
    min	a0, a2, a0
    lw	a2, 12(s7)
    lw	a3, 16(s7)
    mulw	a1, a1, s0
    addw	a1, a1, s1
    mulw	a1, a1, a2
    addw	a1, a1, s2
    mulw	a1, a1, a3
    addw	a1, a1, s3
    add	a1, s11, a1
    sb	a0, 0(a1)
    addi	s3, s3, 1
    addi	s6, s6, 4
    addi	s5, s5, 4
    addi	s4, s4, 4
    ld	a2, 176(sp)
    beq	s10, s3, .L_8d98c
.L_8da18:
    bnez	a2, .L_8d9a8
    li	a0, 0
    j	.L_8d9ac
.L_8da24:
    ld	s6, 136(sp)
    ld	s7, 40(sp)
    ld	s8, 64(sp)
    ld	s9, 128(sp)
    ld	s10, 120(sp)
    ld	s11, 184(sp)
.L_8da3c:
    li	s1, 0
.L_8da40:
    li	s2, 0
.L_8da44:
    li	s3, 0
    ld	s4, 168(sp)
    ld	s5, 160(sp)
.L_8da50:
    lw	a1, 0(s5)
    lw	a2, 0(s4)
    li	a0, 0
    call	mbqm
    addw	a0, a0, s11
    ld	a1, 216(sp)
    max	a0, a0, a1
    lw	a1, 8(s6)
    ld	a2, 208(sp)
    min	a0, a2, a0
    lw	a2, 12(s6)
    lw	a3, 16(s6)
    mulw	a1, a1, s0
    addw	a1, a1, s1
    mulw	a1, a1, a2
    addw	a1, a1, s2
    mulw	a1, a1, a3
    addw	a1, a1, s3
    add	a1, s10, a1
    sb	a0, 0(a1)
    addi	s3, s3, 1
    addi	s5, s5, 4
    addi	s4, s4, 4
    bne	s9, s3, .L_8da50
    addiw	s2, s2, 1
    blt	s2, s8, .L_8da44
    addiw	s1, s1, 1
    blt	s1, s7, .L_8da40
    addiw	s0, s0, 1
    ld	a0, 8(sp)
    blt	s0, a0, .L_8da3c
    j	.L_8d48c
.L_8dad4:
    ld	s6, 136(sp)
    ld	s7, 40(sp)
    ld	s8, 64(sp)
    ld	s9, 128(sp)
    ld	s10, 120(sp)
    ld	s11, 184(sp)
.L_8daec:
    li	s1, 0
.L_8daf0:
    li	s2, 0
.L_8daf4:
    li	s3, 0
    ld	s4, 168(sp)
    ld	s5, 160(sp)
.L_8db00:
    lw	a1, 0(s5)
    lw	a2, 0(s4)
    li	a0, 0
    call	mbqm
    addw	a0, a0, s11
    ld	a1, 216(sp)
    max	a0, a0, a1
    lw	a1, 8(s6)
    ld	a2, 208(sp)
    min	a0, a2, a0
    lw	a2, 12(s6)
    lw	a3, 16(s6)
    mulw	a1, a1, s0
    addw	a1, a1, s1
    mulw	a1, a1, a2
    addw	a1, a1, s2
    mulw	a1, a1, a3
    addw	a1, a1, s3
    add	a1, s10, a1
    sb	a0, 0(a1)
    addi	s3, s3, 1
    addi	s5, s5, 4
    addi	s4, s4, 4
    bne	s9, s3, .L_8db00
    addiw	s2, s2, 1
    blt	s2, s8, .L_8daf4
    addiw	s1, s1, 1
    blt	s1, s7, .L_8daf0
    addiw	s0, s0, 1
    ld	a0, 8(sp)
    blt	s0, a0, .L_8daec
    j	.L_8d48c

#: fn mbqm
#:   in  a0: int, a1: int, a2: int
#:   out a0: int
#:   stack 0
	.section .text.mbqm,"ax",@progbits
	.globl	mbqm
	.p2align	2
mbqm:
	max a3, a2, zero
	sllw a0, a0, a3
	lui a3, 524288
	xor a4, a0, a3
	xor a5, a1, a3
	or a4, a5, a4
	bne a4, zero, .Lt8dc20
	addiw a0, a3, -1
	bge zero, a2, .Lt8dc4c
.Lt8dc18:
	addi a1, zero, 0
	jal zero, .Lt8dc50
.Lt8dc20:
	mul a0, a0, a1
	lui a1, 262144
	bge a0, zero, .Lt8dc34
	lui a1, 786432
	addiw a1, a1, 1
.Lt8dc34:
	add a0, a1, a0
	srai a1, a0, 63
	srli a1, a1, 33
	add a0, a0, a1
	srai a0, a0, 31
	blt zero, a2, .Lt8dc18
.Lt8dc4c:
	sub a1, zero, a2
.Lt8dc50:
	addi a2, zero, -1
	sll a2, a2, a1
	xori a3, a2, -1
	andn a2, a0, a2
	addiw a2, a2, 0
	sraiw a3, a3, 1
	srliw a4, a0, 31
	add a3, a4, a3
	sraw a0, a0, a1
	slt a1, a3, a2
	addw a0, a0, a1
	jalr zero, 0(ra)
