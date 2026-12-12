# New-segment candidate for `inc3` in caller_note.elf: 25 words (100 bytes), more than the
# file's unused text: placed automatically in a new segment (the PT_NOTE header becomes a
# PT_LOAD).
#: fn inc3 [x]
#:   in     a0: int(x)
#:   out    a0: int
#:   stack  0
	.text
	.globl	inc3
	.p2align	2
inc3:
	addi	a0, a0, 1
	addi	zero, zero, 0
	addi	zero, zero, 0
	addi	zero, zero, 0
	addi	zero, zero, 0
	addi	zero, zero, 0
	addi	zero, zero, 0
	addi	zero, zero, 0
	addi	zero, zero, 0
	addi	zero, zero, 0
	addi	zero, zero, 0
	addi	zero, zero, 0
	addi	zero, zero, 0
	addi	zero, zero, 0
	addi	zero, zero, 0
	addi	zero, zero, 0
	addi	zero, zero, 0
	addi	zero, zero, 0
	addi	zero, zero, 0
	addi	zero, zero, 0
	addi	zero, zero, 0
	addi	zero, zero, 0
	addi	zero, zero, 0
	addi	a0, a0, 2
	ret
