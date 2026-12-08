# A call of a function typing 'in sp': the caller's sp instantiates the callee's 'sa', and the
# callee's stack-argument borrow is lent from an address-taken range of the caller's frame
# ('addr [0, 16)'), whose stored words give the borrow's fields.
#! expect f: accept
#! expect g: accept
#: fn f [sa, b, c]
#:   in sp: int(sa)
#:   borrow sa |-> bytes[16] ro {0: int(b), 8: int(c)}
#:   where sa <= 18446744073709551600
#:   out a0: int(b + c)
#:   stack 0
	.text
	.globl f
	.type f,@function
f:
	ld a0, 0(sp)
	ld a1, 8(sp)
	add a0, a0, a1
	ret
	.size f, .-f

#: fn g [x, y]
#:   in a0: int(x), a1: int(y)
#:   out a0: int(x + y)
#:   stack 32
#:   frame 32 slots 24 addr [0, 16)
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
