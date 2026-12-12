# divw by a symbolic positive i32 (TFLite's group arithmetic): x / n = 0 for x < n, n / n = 1,
# x / 1 = x.
#! expect f: accept
#: fn f [x, n]
#:   in a0: int(x), a1: int(n)
#:   where 0 <= x < n, n <= 1000
#:   out a0: int(0), a1: int(1), a2: int(x)
#:   stack 0
	.text
	.globl f
	.type f,@function
f:
	li	a4, 1
	divw	a2, a0, a4
	divw	a3, a1, a1
	divw	a0, a0, a1
	mv	a1, a3
	ret
	.size f, .-f
