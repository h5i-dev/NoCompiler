# The checks compare against n + 1 (slt with a5 = n + 1): i = n passes.
#! expect f: reject mem-bounds
#! expect g: reject mem-bounds
#: fn f [p, n, i] in a0: int(p), a1: int(i), a2: int(n) borrow p |-> bytes[n] rw
#:   where 1 <= n <= 1000, -2147483648 <= i < 2147483648 stack 0
	.text
	.globl f
	.type f,@function
f:
	slti	a3, a1, 0
	addi	a5, a2, 1
	slt	a4, a1, a5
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
	addi	a5, a2, 1
	slt	a4, a1, a5
	and	a4, a3, a4
	beqz	a4, .Lg
	add	a0, a0, a1
	sb	zero, 0(a0)
.Lg:
	ret
	.size g, .-g
