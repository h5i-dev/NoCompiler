# A back edge without an inv that may be taken (n = 2): rejected.
#! expect f: reject cfg
#: fn f [n] in a0: int(n) where 1 <= n <= 2 out a0: int stack 0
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
