# The candidate's body (nc_conv_body, nc_pair_dot; final image 0x10e2e0) with the fast requant
# at 0x8dbf4 under the signature the body calls it with (int x int x int -> int, no stack):
# the typing the candidate's termination composes with (the patch and guard explored loop-free).
#! expect _ZN6tflite5micro29MultiplyByQuantizedMultiplierEiii: accept
#! expect nc_conv_body: accept
#! expect nc_pair_dot: accept
    .text

#: fn nc_conv_body [π, μ, σ, ι, xi, φ, fd, sa, b, ω, o, H, W, D, OD, HW, NI, NF, NO]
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
#:         1 <= H <= 128, 1 <= W <= 128, 8 <= D <= 256, 8 | D, 2 | OD, 2 <= OD <= 256,
#:         HW = H * W, NI = HW * D, NF = OD * D, NO = HW * OD,
#:         1 <= HW <= 16384, D <= NI <= 4194304, 2D <= NF <= 65536, 2 <= NO <= 4194304,
#:         sa <= 1152921504606846975
#:   stack 2288
#:   frame 2288 slots 16, 24, 32, 40, 48, 56, 64, 72, 80, 88, 96, 104, 112, 120, 128, 2184, 2192, 2200, 2208, 2216, 2224, 2232, 2240, 2248, 2256, 2264, 2272, 2280 addr [136, 2184) split 2032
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
#: with three := 3, c := OD, remaining := NF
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
#: with three := 3, c := c - 2, remaining := remaining - 2D
	bge	a1, a0, .LBB1_13
.LBB1_3:
#: inv [oc, f, three, c, remaining] a6: int(fd + f), s10: int(D), [sp + 88]: int(oc), [sp + 80]: int(o + oc + 1) where 0 <= oc, 2 | oc, oc + 2 <= OD, f = oc * D, c + oc = OD, remaining = c * D, f + remaining = NF, 0 <= f, f + 2D <= NF, three = 3, 3D = three * D decreases OD - oc
	blez	s10, .LBB1_6
	addi	a0, sp, 136
	ld	a1, 24(sp)
	mv	a2, a6
.LBB1_5:
#: inv [k] a0: int(sa - 2152 + 8D - 8k), a1: int(k), a2: int(fd + f + D - k), a6: int(fd + f), s10: int(D) where 1 <= k <= D decreases k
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
#: with ix := NI, oy := NO, one := 1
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
#: with ix := ix - D, oy := oy - OD, one := 1
	beqz	s4, .LBB1_2
.LBB1_9:
#: inv [k, u, v, ix, oy, one] s4: int(k), s5: int(xi + u), s7: int(o + oc + v + 1) where 1 <= k <= HW, 0 <= u, 0 <= v, ix = k * D, oy = k * OD, one = 1, D = one * D, OD = one * OD, D <= ix, OD <= oy, u + ix <= NI, v + oy <= NO decreases k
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
#: fn nc_pair_dot [X,P,n]
#:   in a0: int(X), a1: int(P), a2: int(n)
#:   borrow X |-> bytes[8n] ro, P |-> bytes[64n] ro
#:   where 1 <= n <= 32, 8 | P
#:   out a0: int
#:   stack 0
.globl nc_pair_dot
.type nc_pair_dot,@function
nc_pair_dot:
li a3, 0
#: inv [k] a0: int(X + 8n - 8k), a1: int(P + 64n - 64k), a2: int(k), a3: int where 1 <= k <= n decreases k
.Lchunk:
lb a4, 0(a0)
ld a5, 0(a1)
addi a4, a4, 128
mul a5, a5, a4
add a3, a3, a5
lb a4, 1(a0)
ld a5, 8(a1)
addi a4, a4, 128
mul a5, a5, a4
add a3, a3, a5
lb a4, 2(a0)
ld a5, 16(a1)
addi a4, a4, 128
mul a5, a5, a4
add a3, a3, a5
lb a4, 3(a0)
ld a5, 24(a1)
addi a4, a4, 128
mul a5, a5, a4
add a3, a3, a5
lb a4, 4(a0)
ld a5, 32(a1)
addi a4, a4, 128
mul a5, a5, a4
add a3, a3, a5
lb a4, 5(a0)
ld a5, 40(a1)
addi a4, a4, 128
mul a5, a5, a4
add a3, a3, a5
lb a4, 6(a0)
ld a5, 48(a1)
addi a4, a4, 128
mul a5, a5, a4
add a3, a3, a5
lb a4, 7(a0)
ld a5, 56(a1)
addi a4, a4, 128
mul a5, a5, a4
add a3, a3, a5
addi a0, a0, 8
addi a1, a1, 64
addi a2, a2, -1
bnez a2, .Lchunk
mv a0, a3
ret
.size nc_pair_dot, .-nc_pair_dot

#: fn _ZN6tflite5micro29MultiplyByQuantizedMultiplierEiii
#:   in  a0: int, a1: int, a2: int
#:   out a0: int
#:   stack 0
	.section .text.mbqm,"ax",@progbits
	.globl	_ZN6tflite5micro29MultiplyByQuantizedMultiplierEiii
	.p2align	2
_ZN6tflite5micro29MultiplyByQuantizedMultiplierEiii:
	max	a3, a2, zero
	lui	a7, 524288
	sllw	a0, a0, a3
	min	a2, zero, a2
	addiw	a7, a7, -1
	lui	a5, 262144
	addi	a4, zero, 1
	mul	a0, a0, a1
	sub	a2, zero, a2
	add	a0, a0, a5
	sll	a4, a4, a2
	srai	a5, a0, 63
	srai	a0, a0, 31
	addi	a6, a2, 1
	add	a4, a4, a5
	min	a0, a0, a7
	sh1add	a0, a0, a4
	sra	a0, a0, a6
	jalr	zero, 0(ra)
	addi	zero, zero, 0
	addi	zero, zero, 0
	addi	zero, zero, 0
	addi	zero, zero, 0
	addi	zero, zero, 0
	addi	zero, zero, 0
	addi	zero, zero, 0
	addi	zero, zero, 0
	addi	zero, zero, 0
	addi	zero, zero, 0
	addi	zero, zero, 0
	addi	zero, zero, 0
	addi	zero, zero, 0
	addi	zero, zero, 0
	addi	zero, zero, 0
	addi	zero, zero, 0
