# A loop that runs once (n = 1): its back edge is never taken, so its head needs no 'inv';
# the state at the back edge is contradictory.
#! expect f: accept
#: fn f [n] in a0: int(n) where n = 1 out a0: int(1) stack 0
	.text
	.globl f
	.type f,@function
f:
	li	a1, 0
.L1:
	addi	a1, a1, 1
	bne	a1, a0, .L1
	mv	a0, a1
	ret
	.size f, .-f
