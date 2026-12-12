# t = D*a is computed before a is checked; after 0 <= a < HW, the query-time corner of the
# product facts t = D*a and N = HW*D gives t + D <= N, so t + c is in bounds.
#! expect f: accept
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
	bge	a1, a3, .Lout
	add	t5, t5, a2
	add	a0, a0, t5
	sb	zero, 0(a0)
.Lout:
	ret
	.size f, .-f
