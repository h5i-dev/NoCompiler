# A call of a function typing 'in sp' whose argument area is a plain frame slot, not an
# address-taken range: nothing to lend the borrow from.
#! expect f: reject call-cap
#: extern fn h [sa] in sp: int(sa) borrow sa |-> bytes[8] ro stack 0

#: fn f
#:   stack 16
#:   frame 16 slots 0
	.text
	.globl f
	.type f,@function
f:
	addi sp, sp, -16
	sd ra, 0(sp)
	call h
	ld ra, 0(sp)
	addi sp, sp, 16
	ret
	.size f, .-f
