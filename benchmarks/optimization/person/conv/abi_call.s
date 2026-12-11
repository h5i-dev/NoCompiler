# long nc_abi_call(void *fn, const long *a /* a0..a7 */, const long *stk /* 3 stack args */,
#                  long *depth)
# Calls fn(a0..a7; stk[0..2] on the stack) the way a compiled caller does, and checks the
# LP64 contract the Lean theorem states (Person.ConvFn.AbiObs):
#   bit i (0..11)  s_i not preserved;   bit 12  sp not restored;   bit 13  gp/tp changed;
# and returns in *depth how many bytes below the entry sp of fn the call wrote (the stack bound):
# the 8192 bytes below are painted first and the lowest changed word is reported.
    .option norvc
    .text
    .globl nc_abi_call
    .p2align 2
nc_abi_call:
    addi  sp, sp, -160
    sd    ra, 128(sp)
    sd    s0, 32(sp)
    sd    s1, 40(sp)
    sd    s2, 48(sp)
    sd    s3, 56(sp)
    sd    s4, 64(sp)
    sd    s5, 72(sp)
    sd    s6, 80(sp)
    sd    s7, 88(sp)
    sd    s8, 96(sp)
    sd    s9, 104(sp)
    sd    s10, 112(sp)
    sd    s11, 120(sp)
    sd    a0, 136(sp)          # fn
    sd    a3, 144(sp)          # depth
    sd    gp, 152(sp)
    # the stack arguments at fn's entry sp
    ld    t0, 0(a2)
    sd    t0, 0(sp)
    ld    t0, 8(a2)
    sd    t0, 8(sp)
    ld    t0, 16(a2)
    sd    t0, 16(sp)
    lla   t0, nc_abi_sp
    sd    sp, 0(t0)
    lla   t0, nc_abi_tp
    sd    tp, 0(t0)
    # paint [sp - 8192, sp)
    li    t1, 0x5ca1ab1e5ca1ab1e
    addi  t0, sp, -8
    li    t2, -8192
    add   t2, sp, t2
1:  sd    t1, 0(t0)
    addi  t0, t0, -8
    bgeu  t0, t2, 1b
    # canaries in s0..s11
    li    s0, 0x5a00000000000000
    li    s1, 0x5a00000000000101
    li    s2, 0x5a00000000000202
    li    s3, 0x5a00000000000303
    li    s4, 0x5a00000000000404
    li    s5, 0x5a00000000000505
    li    s6, 0x5a00000000000606
    li    s7, 0x5a00000000000707
    li    s8, 0x5a00000000000808
    li    s9, 0x5a00000000000909
    li    s10, 0x5a00000000000a0a
    li    s11, 0x5a00000000000b0b
    mv    t6, a0
    mv    t5, a1
    ld    a0, 0(t5)
    ld    a1, 8(t5)
    ld    a2, 16(t5)
    ld    a3, 24(t5)
    ld    a4, 32(t5)
    ld    a5, 40(t5)
    ld    a6, 48(t5)
    ld    a7, 56(t5)
    jalr  ra, 0(t6)
    # check
    li    a0, 0
    .macro chk reg, val, bit
    li    t1, \val
    beq   \reg, t1, 2f
    ori   a0, a0, (1 << \bit)
2:
    .endm
    chk   s0, 0x5a00000000000000, 0
    chk   s1, 0x5a00000000000101, 1
    chk   s2, 0x5a00000000000202, 2
    chk   s3, 0x5a00000000000303, 3
    chk   s4, 0x5a00000000000404, 4
    chk   s5, 0x5a00000000000505, 5
    chk   s6, 0x5a00000000000606, 6
    chk   s7, 0x5a00000000000707, 7
    chk   s8, 0x5a00000000000808, 8
    chk   s9, 0x5a00000000000909, 9
    chk   s10, 0x5a00000000000a0a, 10
    lla   t0, nc_abi_sp
    ld    t0, 0(t0)
    li    t1, 0x5a00000000000b0b
    beq   s11, t1, 3f
    li    t1, (1 << 11)
    or    a0, a0, t1
3:  beq   sp, t0, 4f
    li    t1, (1 << 12)
    or    a0, a0, t1
    mv    sp, t0               # continue with the caller's sp
4:  lla   t0, nc_abi_tp
    ld    t0, 0(t0)
    ld    t1, 152(sp)
    bne   tp, t0, 5f
    beq   gp, t1, 6f
5:  li    t1, (1 << 13)
    or    a0, a0, t1
6:  # depth: lowest word below sp that is no longer the paint
    li    t1, 0x5ca1ab1e5ca1ab1e
    li    t2, -8192
    add   t0, sp, t2
7:  bgeu  t0, sp, 8f
    ld    t3, 0(t0)
    bne   t3, t1, 8f
    addi  t0, t0, 8
    j     7b
8:  sub   t0, sp, t0
    ld    t3, 144(sp)
    sd    t0, 0(t3)
    ld    gp, 152(sp)
    ld    ra, 128(sp)
    ld    s0, 32(sp)
    ld    s1, 40(sp)
    ld    s2, 48(sp)
    ld    s3, 56(sp)
    ld    s4, 64(sp)
    ld    s5, 72(sp)
    ld    s6, 80(sp)
    ld    s7, 88(sp)
    ld    s8, 96(sp)
    ld    s9, 104(sp)
    ld    s10, 112(sp)
    ld    s11, 120(sp)
    addi  sp, sp, 160
    ret
    .size nc_abi_call, .-nc_abi_call

    .bss
    .p2align 3
nc_abi_sp: .zero 8
nc_abi_tp: .zero 8
