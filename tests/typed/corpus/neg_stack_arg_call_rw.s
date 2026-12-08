# The callee borrows its stack argument read-write with no field: the caller's stored value is
# not kept across the call, so its result type does not follow.
#! expect f: external
#! expect g: reject ret-out
#: extern fn f [sa]
#:   in sp: int(sa)
#:   borrow sa |-> bytes[8] rw
#:   where sa <= 18446744073709551608
#:   stack 0

#: fn g [x]
#:   in a0: int(x)
#:   out a0: int(x)
#:   stack 32
#:   frame 32 slots 24 addr [0, 16)
	.text
	.globl g
	.type g,@function
g:
	addi sp, sp, -32
	sd ra, 24(sp)
	sd a0, 0(sp)
	call f
	ld a0, 0(sp)
	ld ra, 24(sp)
	addi sp, sp, 32
	ret
	.size g, .-g
