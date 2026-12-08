    .text
    .globl nc_fallback
    .p2align 2
# The fallback stands for the trampoline (the displaced prologue replay and the jump back into the
# original); placed first so it has the same address in both files (the checker's `exit`).
nc_fallback:
    ebreak
    .size nc_fallback, .-nc_fallback
    .globl nc_conv_patch
nc_conv_patch:
    tail nc_fallback
