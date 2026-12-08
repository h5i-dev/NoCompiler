# i xor 1 for 0 <= i <= 2 is not 1 - i (2 xor 1 = 3): the access at p + (i xor 1) may reach byte 3 of 3.
#! expect xb_bad: reject mem-bounds
#: fn xb_bad [p, i] in a0: int(p), a1: int(i) borrow p |-> bytes[3] ro where 0 <= i <= 2 out a0: int stack 0
	.text
	.globl xb_bad
	.type xb_bad,@function
xb_bad:
	xori a1, a1, 1
	add a0, a0, a1
	lbu a0, 0(a0)
	ret
	.size xb_bad, .-xb_bad
