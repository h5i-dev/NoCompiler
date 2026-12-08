# The callee's 'i32' field is at q + 4; the held capability has none at that address.
#! expect h: external
#! expect g: reject call-cap
#: extern fn h [p, n]
#:   in a0: int(p)
#:   borrow p |-> bytes[8] ro {0: i32(n)}
#:   where 4 | p
#:   out a0: int(n)
#:   stack 0

#: fn g [q, d]
#:   in a0: int(q)
#:   borrow q |-> bytes[16] ro {8: i32(1), 12: i32(d)}
#:   where 4 | q
#:   out a0: int
#:   stack 16
#:   frame 16 slots 8
	.text
	.globl g
	.type g,@function
g:
	addi sp, sp, -16
	sd ra, 8(sp)
	addi a0, a0, 4
	call h
	ld ra, 8(sp)
	addi sp, sp, 16
	ret
	.size g, .-g
