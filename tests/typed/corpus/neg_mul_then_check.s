# t = D*a checked only up to a <= HW: t + c may reach N.
#! expect f: reject mem-bounds
#: fn f [p, HW, D, N, a, c]
#:   in a0: int(p), a1: int(a), a2: int(c), a3: int(HW), a5: int(D)
#:   borrow p |-> bytes[N] rw
#:   where 1 <= HW <= 16384, 1 <= D <= 256, N = HW * D, N <= 4194304,
#:         -2147483648 <= a < 2147483648, 0 <= c < D
#:   stack 0
	.text
	.globl f
	.type f,@function
f:
	mulw	t5, a5, a1
	bltz	a1, .Lout
	blt	a3, a1, .Lout
	add	t5, t5, a2
	add	a0, a0, t5
	sb	zero, 0(a0)
.Lout:
	ret
	.size f, .-f
