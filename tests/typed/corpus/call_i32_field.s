# A callee's clause with an 'i32' field: lent from a held capability's 'i32' field at the same
# address with the same (exact) value; a bare field variable is instantiated from it.
#! expect h: external
#! expect g: accept
#: extern fn h [p, n]
#:   in a0: int(p)
#:   borrow p |-> bytes[8] ro {4: i32(n)}
#:   where 4 | p
#:   out a0: int(n)
#:   stack 0

#: fn g [q, d]
#:   in a0: int(q)
#:   borrow q |-> bytes[16] ro {8: i32(1), 12: i32(d)}
#:   where 4 | q, 1 <= d <= 256
#:   out a0: int(d)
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
