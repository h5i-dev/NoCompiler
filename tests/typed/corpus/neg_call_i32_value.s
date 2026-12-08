# The callee needs its 'i32' field to be 2; the held field is 1.
#! expect h: external
#! expect g: reject call-cap
#: extern fn h [p]
#:   in a0: int(p)
#:   borrow p |-> bytes[8] ro {0: i32(2)}
#:   where 4 | p
#:   stack 0

#: fn g [q]
#:   in a0: int(q)
#:   borrow q |-> bytes[16] ro {8: i32(1)}
#:   where 4 | q
#:   stack 16
#:   frame 16 slots 8
	.text
	.globl g
	.type g,@function
g:
	addi sp, sp, -16
	sd ra, 8(sp)
	addi a0, a0, 8
	call h
	ld ra, 8(sp)
	addi sp, sp, 16
	ret
	.size g, .-g
