    .text
    .globl nc_conv_fallback
    .p2align 2
# The fallback stands for the trampoline (the displaced prologue replay and the jump back into the
# original); placed first so it has the same address in both files (the checker's `exit`).
nc_conv_fallback:
    ebreak
    .size nc_conv_fallback, .-nc_conv_fallback
    .globl nc_conv_patch
nc_conv_patch:
    tail nc_conv_fallback
