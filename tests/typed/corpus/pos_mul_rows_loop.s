# Rows of a B×W byte matrix (N = B * W): the row base q = b * W is loop-carried (q + W ≤ N, a
# product step at each row, kept by the linearized products), every byte written in bounds.
#! expect f: accept
#: fn f [p, B, W, N]
#:   in a0: int(p), a1: int(B), a2: int(W)
#:   borrow p |-> bytes[N] rw
#:   where 1 <= B <= 1024, 1 <= W <= 1024, N = B * W
#:   stack 0
	.text
	.globl f
	.type f,@function
f:
	li	a3, 0
	li	a4, 0
.Lrow:	#: inv [b, q] a3: int(b), a4: int(q)
	#:   where 0 <= b < B, q = b * W, q + W <= N
	#:   decreases B - b
	li	a5, 0
.Lcol:	#: inv [j] a5: int(j)
	#:   where 0 <= j < W
	#:   decreases W - j
	add	a6, a4, a5
	add	a6, a0, a6
	sb	zero, 0(a6)
	addi	a5, a5, 1
	blt	a5, a2, .Lcol
	add	a4, a4, a2
	addi	a3, a3, 1
	blt	a3, a1, .Lrow
	ret
	.size f, .-f
