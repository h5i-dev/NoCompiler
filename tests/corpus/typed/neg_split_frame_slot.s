# At the split depth, 0(sp) is offset 16 of the full frame, not a slot: the store has no capability.
#! expect f: reject mem-bounds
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
	sd	ra, 0(sp)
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
