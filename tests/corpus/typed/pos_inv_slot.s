# A loop counter kept in a frame slot, typed in the inv ([sp + 8]: int(i)); the slot instantiates i.
#! expect f: accept
#: fn f [p, n] in a0: int(p), a1: int(n) borrow p |-> bytes[n] rw where 1 <= n <= 1000
#:   stack 16
#:   frame 16 slots 0, 8
	.text
	.globl f
	.type f,@function
f:
	addi	sp, sp, -16
	sd	zero, 8(sp)
.L1:
#: inv [i] [sp + 8]: int(i) where 0 <= i < n decreases n - i
	ld	a2, 8(sp)
	add	a3, a0, a2
	sb	zero, 0(a3)
	addi	a2, a2, 1
	sd	a2, 8(sp)
	blt	a2, a1, .L1
	addi	sp, sp, 16
	ret
	.size f, .-f
