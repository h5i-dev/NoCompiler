.option norvc
.global _start
.text
_start:
    li a0, 0
    li a7, 214
    ecall
    mv s0, a0
    addi a0, s0, 16
    ecall
    addi t0, s0, 16
    bne a0, t0, failed
    li t0, 65
    sb t0, 0(s0)
    fence iorw, iorw
    lbu t1, 0(s0)
    bne t0, t1, failed
    li a0, 1
    mv a1, s0
    li a2, 1
    li a7, 64
    ecall
    li t0, 1
    bne a0, t0, failed
    li a0, 0
    j exit
failed:
    li a0, 1
exit:
    li a7, 93
    ecall
.bss
.balign 4096
.space BSS_SIZE
