	.text
	.attribute	4, 16
	.attribute	5, "rv64i2p0_m2p0_a2p0_f2p0_d2p0_zbb1p0"
	.file	"conv_fast.c"
# Typed: reads fields of params (48 B) and the shapes of input, filter and output (28 B each);
# compares the other pointers only. Stack arguments: bias, output_shape, output_data.
#: extern fn _ZN6tflite5micro29MultiplyByQuantizedMultiplierEiii
#:   in a0: int, a1: int, a2: int
#:   out a0: int
#:   stack 0

# Declared (defined in nc_pair_dot.s).
#: fn nc_pair_dot [s, w, n]
#:   in a0: int(s), a1: int(w), a2: int(n)
#:   borrow s ↦ bytes[8n] ro, w ↦ bytes[64n] ro
#:   where 1 ≤ n ≤ 32, 8 ∣ w
#:   out a0: int
#:   stack 0

# The guard's contract (assumed here, body not typed): a nonzero result means D (the input depth)
# is a multiple of 8 and OD (the output depth) is even. Discharged in Lean by the guard's path
# proof and Person.ConvGuardSpec.spec_of_guard (Spec.bounds: D % 8 = 0, OD % 2 = 0).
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
#: with ch1 := 1, cd1 := D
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
#: with ch1 := ch1 + 2, cd1 := cd1 + 2 * D
	bge	a1, a0, .LBB1_13
.LBB1_3:
#: inv [j, q, cd, ch1, cd1] a6: int(f + cd), [sp + 88]: int(2 * j), [sp + 80]: int(o + 1 + 2 * j),
#:   [sp + 16]: int(P), [sp + 24]: int(D), [sp + 32]: int(μ), [sp + 40]: int(σ), [sp + 48]: int(x),
#:   [sp + 56]: int(2 * D), [sp + 64]: int(P), [sp + 112]: int(q), [sp + 128]: int(OD),
#:   s8: int(b), s10: int(D)
#:   where 8 * q = D, 0 <= cd, ch1 = 2 * j + 1, cd1 = cd + D, cd1 = ch1 * D, 0 <= j, ch1 < OD
#:   decreases OD - 2 * j
	blez	s10, .LBB1_6
	addi	a0, sp, 136
	ld	a1, 24(sp)
	mv	a2, a6
.LBB1_5:
#: inv [c] a0: int(sa - 2152 + 8 * c), a1: int(D - c), a2: int(f + cd + c), a6: int(f + cd),
#:   [sp + 88]: int(2 * j), [sp + 80]: int(o + 1 + 2 * j),
#:   [sp + 16]: int(P), [sp + 24]: int(D), [sp + 32]: int(μ), [sp + 40]: int(σ), [sp + 48]: int(x),
#:   [sp + 56]: int(2 * D), [sp + 64]: int(P), [sp + 112]: int(q), [sp + 128]: int(OD),
#:   s8: int(b), s10: int(D)
#:   where 0 <= c < D decreases D - c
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
#: inv [px, pd, po] s5: int(x + pd), s7: int(o + 1 + 2 * j + po), s4: int(P - px),
#:   s2: int(σ + 8 * j), s3: int(σ + 8 * j + 4), s6: int(μ + 8 * j + 4),
#:   [sp + 104]: int(b + 8 * j), [sp + 120]: int(μ + 8 * j), [sp + 96]: int(b + 8 * j + 4),
#:   [sp + 72]: int(f + cd), [sp + 88]: int(2 * j), [sp + 80]: int(o + 1 + 2 * j),
#:   [sp + 16]: int(P), [sp + 24]: int(D), [sp + 32]: int(μ), [sp + 40]: int(σ), [sp + 48]: int(x),
#:   [sp + 56]: int(2 * D), [sp + 64]: int(P), [sp + 112]: int(q), [sp + 128]: int(OD),
#:   s8: int(b), s10: int(D)
#:   where pd = px * D, po = px * OD, 0 <= px < P decreases P - px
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
