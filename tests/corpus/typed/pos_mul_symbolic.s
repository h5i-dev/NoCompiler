# mul of D by oc < OD (a symbolic bound only): the product fact and its corner D*oc + D <= NF.
#! expect f: accept
#: fn f [p, OD, D, NF, oc, k] in a0: int(p), a1: int(oc), a2: int(D), a3: int(k)
#:   borrow p |-> bytes[NF] ro
#:   where 1 <= OD <= 256, 1 <= D <= 256, NF = OD * D, 0 <= oc < OD, 0 <= k < D stack 0
	.text
	.globl f
	.type f,@function
f:
	mul	a1, a2, a1
	add	a0, a0, a1
	add	a0, a0, a3
	lbu	a0, 0(a0)
	ret
	.size f, .-f
