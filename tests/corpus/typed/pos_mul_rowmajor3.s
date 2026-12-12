# Three-level row-major index ((y*W + x)*D + c) < H*W*D: y*W gets the corner y*W + W <= H*W
# from the product fact HW = H*W, so the second product gets (y*W + x)*D + D <= HW*D.
#! expect f: accept
#: fn f [p, H, W, D, HW, N, y, x, c]
#:   in a0: int(p), a1: int(y), a2: int(x), a3: int(c), a4: int(W), a5: int(D)
#:   borrow p |-> bytes[N] rw
#:   where 1 <= H <= 128, 1 <= W <= 128, 1 <= D <= 256, HW = H * W, N = HW * D,
#:         0 <= y < H, 0 <= x < W, 0 <= c < D, N <= 4194304
#:   stack 0
	.text
	.globl f
	.type f,@function
f:
	mulw	a1, a1, a4
	addw	a1, a1, a2
	mulw	a1, a1, a5
	addw	a1, a1, a3
	add	a0, a0, a1
	sb	zero, 0(a0)
	ret
	.size f, .-f
