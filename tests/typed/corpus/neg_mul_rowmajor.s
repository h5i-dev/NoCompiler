# Row-major index with j <= W: can reach N, out of bounds.
#! expect f: reject mem-bounds
#: fn f [p, H, W, N, i, j] in a0: int(p), a1: int(i), a2: int(j), a3: int(H), a4: int(W) borrow p |-> bytes[N] ro where 1 <= H <= 128, 1 <= W <= 128, N = H * W, 0 <= i < H, 0 <= j <= W out a0: int stack 0
	.text
	.globl f
	.type f,@function
f:
	mulw	a1, a1, a4
	add	a1, a1, a2
	add	a0, a0, a1
	lbu	a0, 0(a0)
	ret
	.size f, .-f
