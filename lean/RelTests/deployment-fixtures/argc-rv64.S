.option norvc
.global _start
_start:
    ld a0, 0(sp)
#ifdef EXTRA
    addi a0, a0, 0
#endif
    li a7, 93
    ecall

#ifdef BSS
.section .data
.byte 42
.section .bss
.space 15
#endif
