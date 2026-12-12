# A split prologue (clang's for frames past the 12-bit immediate): sp down 16, ra saved there,
# sp down 16 more; ra is the slot at 24 of the full frame. The epilogue in reverse.
#! expect f: accept
#: fn f [n]
#:   in a0: int(n)
#:   out a0: int(n + 1)
#:   stack 32
#:   frame 32 split 16 slots 24 addr [0, 16)
	.text
	.globl f
	.type f,@function
f:
	addi	sp, sp, -16
	sd	ra, 8(sp)
	addi	sp, sp, -16
	sd	a0, 0(sp)
	ld	a1, 0(sp)
	addi	a0, a1, 1
	ld	ra, 24(sp)
	addi	sp, sp, 16
	ld	ra, 8(sp)
	addi	sp, sp, 16
	ret
	.size f, .-f
