# The callee borrows 16 bytes of stack arguments; the caller's address-taken range has 8.
#! expect f: external
#! expect g: reject call-cap
#: extern fn f [sa, b, c]
#:   in sp: int(sa)
#:   borrow sa |-> bytes[16] ro {0: int(b), 8: int(c)}
#:   where sa <= 18446744073709551600
#:   out a0: int(b + c)
#:   stack 0

#: fn g [x, y]
#:   in a0: int(x), a1: int(y)
#:   out a0: int
#:   stack 32
#:   frame 32 slots 8, 24 addr [0, 8)
	.text
	.globl g
	.type g,@function
g:
	addi sp, sp, -32
	sd ra, 24(sp)
	sd a0, 0(sp)
	sd a1, 8(sp)
	call f
	ld ra, 24(sp)
	addi sp, sp, 32
	ret
	.size g, .-g
