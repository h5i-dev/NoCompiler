# lwu of an i32 field: the word modulo 2^32; sext.w gives the field back (and min of two equal fields).
#! expect f: accept
#: fn f [p, n] in a0: int(p) borrow p |-> bytes[8] ro {4: i32(n)} where 4 | p, 1 <= n <= 9 out a0: int(n), a1: int(n) stack 0
	.text
	.globl f
	.type f,@function
f:
	lwu a1, 4(a0)
	sext.w a1, a1
	lw a2, 4(a0)
	min a2, a2, a1
	mv a0, a2
	ret
	.size f, .-f
