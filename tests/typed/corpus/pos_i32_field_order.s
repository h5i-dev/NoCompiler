# An i32 field typed by a parameter listed before one the `in` clause names first: the
# exported point types must use the signature's numbering for the field (H, not q).
#! expect f: accept
#: fn f [p, H, q] in a0: int(p), a1: int(q)
#:   borrow p |-> bytes[8] ro {4: i32(H)}, q |-> bytes[100] rw
#:   where 4 | p, 1 <= H <= 100 stack 0
	.text
	.globl f
	.type f,@function
f:
	lw	a2, 4(a0)
	addi	a2, a2, -1
	add	a1, a1, a2
	sb	zero, 0(a1)
	ret
	.size f, .-f
