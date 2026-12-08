    .text
    .globl nc_conv_patch
nc_conv_patch:
    tail nc_conv_fallback
    .set nc_conv_fallback, 0x710000
