# x = (i < n) xor 1 is 1 - (i < n), a 0/1 value; the index i + x stays in bytes[n + 1].
#! expect xb: accept
#: fn xb [p, i, n] in a0: int(p), a1: int(i), a2: int(n) borrow p |-> bytes[n + 1] ro where 0 <= i < n out a0: int stack 0
	.text
	.globl xb
	.type xb,@function
xb:
	slt a3, a1, a2
	xori a3, a3, 1
	add a1, a1, a3
	add a0, a0, a1
	lbu a0, 0(a0)
	ret
	.size xb, .-xb
