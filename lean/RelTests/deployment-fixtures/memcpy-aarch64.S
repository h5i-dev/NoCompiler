.global _start
_start:
    mov x3, x0
    cbz x2, .Ldone
.Lloop:
#ifdef EXTRA
    ldrb w5, [x1]
    strb w5, [x3]
#else
    ldrb w4, [x1]
    strb w4, [x3]
#endif
    add x1, x1, #1
    add x3, x3, #1
    subs x2, x2, #1
    b.ne .Lloop
.Ldone:
    ret
