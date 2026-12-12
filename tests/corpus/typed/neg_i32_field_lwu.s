# lwu of an i32 field that may be negative: the zero-extended word, not the field.
#! expect f: reject ret-out
#: fn f [p, n] in a0: int(p) borrow p |-> bytes[8] ro {4: i32(n)} where 4 | p, -5 <= n <= 9 out a0: int(n) stack 0
	.text
	.globl f
	.type f,@function
f:
	lwu a0, 4(a0)
	ret
	.size f, .-f
