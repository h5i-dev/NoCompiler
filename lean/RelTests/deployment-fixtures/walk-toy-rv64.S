// The walker's zone toy (RelTests/WalkZoneToy) as a linked executable: main calls f twice.
// -DCAND: f′ keeps a1 at 0(sp) instead of 8(sp) and loads into t0 (same size, same layout).
.option norvc
.text
.global _start
_start:
main:
    mv   s1, a0
    jal  ra, f
    mv   a1, a0
    mv   a0, s1
    jal  ra, f
    li   a7, 93
    ecall
f:
    addi sp, sp, -16
#ifdef CAND
    sd   a1, 0(sp)
    ld   t0, 0(a0)
    ld   a1, 0(sp)
    add  a0, t0, a1
#else
    sd   a1, 8(sp)
    ld   a0, 0(a0)
    ld   a1, 8(sp)
    add  a0, a0, a1
#endif
    addi sp, sp, 16
    ret
