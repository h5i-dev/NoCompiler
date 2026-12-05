// Negative fixtures of the walker (crates/nocompiler-rel/tests/walk-neg.sh, RelTests/WalkNeg.lean):
// the zone toy (walk-toy-rv64.S, main at 0x11104 calls f at 0x11120 twice) with one change each.
// -DCAND: f′ instead of f (as in walk-toy-rv64.S).
// -DCCHG: one instruction of the unchanged code differs (li a7, 94 instead of 93).
// -DCUSE: after the first call main reads t1, a caller-saved register.
// -DZREAD: after the first call main loads -8(sp), a byte the call may leave different.
// -DJR: an indirect jump (jr a0) in main, whose targets nothing proves.
// -DSHIFT: a nop before main: the same code one word higher (another binary).
.option norvc
.text
.global _start
_start:
#ifdef SHIFT
    nop
#endif
main:
    mv   s1, a0
    jal  ra, f
#if defined(CUSE)
    add  a1, a0, t1
#elif defined(ZREAD)
    ld   a1, -8(sp)
#elif defined(JR)
    jr   a0
#else
    mv   a1, a0
#endif
    mv   a0, s1
    jal  ra, f
#ifdef CCHG
    li   a7, 94
#else
    li   a7, 93
#endif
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
