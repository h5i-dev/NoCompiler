# Bounds checks combined with or / and of comparison results: a | b = 0 iff both are 0,
# a & b != 0 only if both are nonzero.
#! expect f: accept
#! expect g: accept
#: fn f [p, n, i] in a0: int(p), a1: int(i), a2: int(n) borrow p |-> bytes[n] rw
#:   where 1 <= n <= 1000, -2147483648 <= i < 2147483648 stack 0
	.text
	.globl f
	.type f,@function
f:
	slti	a3, a1, 0
	slt	a4, a1, a2
	xori	a4, a4, 1
	or	a3, a4, a3
	bnez	a3, .Lf
	add	a0, a0, a1
	sb	zero, 0(a0)
.Lf:
	ret
	.size f, .-f

#: fn g [p, n, i] in a0: int(p), a1: int(i), a2: int(n) borrow p |-> bytes[n] rw
#:   where 1 <= n <= 1000, -2147483648 <= i < 2147483648 stack 0
	.globl g
	.type g,@function
g:
	slti	a3, a1, 0
	xori	a3, a3, 1
	slt	a4, a1, a2
	and	a4, a3, a4
	beqz	a4, .Lg
	add	a0, a0, a1
	sb	zero, 0(a0)
.Lg:
	ret
	.size g, .-g
