// Info-ZIP unzip 6.0 crc32(crc, buf, len), rewritten with the AArch64 CRC32 instructions.
// Same contract as the compiled C (crc32.c): returns 0 when buf == NULL; otherwise calls
// get_crc_table() (kept: on the first call it builds the table, an observable side effect),
// then returns ~CRC(~(uint32)crc, buf[0..len)) zero-extended to 64 bits.
// Reads exactly buf[0..len) (8 bytes per crc32x, then 1 byte per crc32b); same stack frame
// as the clang -O2 original. Equal to the original only if get_crc_table() returns the
// standard reflected CRC-32 table (polynomial 0xEDB88320): see PLAN.md.
	.text
	.arch	armv8-a+crc
	.globl	crc32
	.p2align	2
	.type	crc32,@function
crc32:
	cbz	x1, .Lnull
	stp	x29, x30, [sp, #-48]!
	str	x21, [sp, #16]
	stp	x20, x19, [sp, #32]
	mov	x29, sp
	mov	x19, x2
	mov	x20, x1
	mov	x21, x0
	bl	get_crc_table
	mvn	w8, w21
	cmp	x19, #8
	b.lo	.Ltail
.Lloop8:
	ldr	x9, [x20], #8
	sub	x19, x19, #8
	crc32x	w8, w8, x9
	cmp	x19, #7
	b.hi	.Lloop8
.Ltail:
	cbz	x19, .Ldone
.Lloop1:
	ldrb	w9, [x20], #1
	subs	x19, x19, #1
	crc32b	w8, w8, w9
	b.ne	.Lloop1
.Ldone:
	mvn	w0, w8
	ldp	x20, x19, [sp, #32]
	ldr	x21, [sp, #16]
	ldp	x29, x30, [sp], #48
	ret
.Lnull:
	mov	x0, xzr
	ret
.Lfunc_end:
	.size	crc32, .Lfunc_end-crc32
