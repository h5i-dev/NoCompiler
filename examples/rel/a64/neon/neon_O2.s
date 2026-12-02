	.text
	.file	"neon.c"
	.globl	add4
	.p2align	2
	.type	add4,@function
add4:
	ldr	q0, [x1]
	ldr	q1, [x2]
	add	v0.4s, v1.4s, v0.4s
	str	q0, [x0]
	ret
.Lfunc_end0:
	.size	add4, .Lfunc_end0-add4

	.globl	add16
	.p2align	2
	.type	add16,@function
add16:
	ldr	q0, [x1]
	ldr	q1, [x2]
	add	v0.16b, v1.16b, v0.16b
	str	q0, [x0]
	ret
.Lfunc_end1:
	.size	add16, .Lfunc_end1-add16

	.globl	mla4
	.p2align	2
	.type	mla4,@function
mla4:
	ldr	q0, [x1]
	ldr	q1, [x2]
	ldr	q2, [x0]
	mla	v2.4s, v1.4s, v0.4s
	str	q2, [x0]
	ret
.Lfunc_end2:
	.size	mla4, .Lfunc_end2-mla4

	.globl	sub8h
	.p2align	2
	.type	sub8h,@function
sub8h:
	ldr	q0, [x1]
	ldr	q1, [x2]
	sub	v0.8h, v0.8h, v1.8h
	str	q0, [x0]
	ret
.Lfunc_end3:
	.size	sub8h, .Lfunc_end3-sub8h

	.ident	"clang version 15.0.7 (AWS 15.0.7-3.amzn2023.0.4)"
	.section	".note.GNU-stack","",@progbits
	.addrsig
