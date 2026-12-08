# nc_pair_dot from A (pair-dot-optimized.s, gen-pair-dot.py): sum of (int8 src[i] + 128) * packed[i] over 8n bytes.
.text
.globl nc_pair_dot
.type nc_pair_dot,@function
nc_pair_dot:
li a3, 0
.Lchunk:
lb a4, 0(a0)
ld a5, 0(a1)
addi a4, a4, 128
mul a5, a5, a4
add a3, a3, a5
lb a4, 1(a0)
ld a5, 8(a1)
addi a4, a4, 128
mul a5, a5, a4
add a3, a3, a5
lb a4, 2(a0)
ld a5, 16(a1)
addi a4, a4, 128
mul a5, a5, a4
add a3, a3, a5
lb a4, 3(a0)
ld a5, 24(a1)
addi a4, a4, 128
mul a5, a5, a4
add a3, a3, a5
lb a4, 4(a0)
ld a5, 32(a1)
addi a4, a4, 128
mul a5, a5, a4
add a3, a3, a5
lb a4, 5(a0)
ld a5, 40(a1)
addi a4, a4, 128
mul a5, a5, a4
add a3, a3, a5
lb a4, 6(a0)
ld a5, 48(a1)
addi a4, a4, 128
mul a5, a5, a4
add a3, a3, a5
lb a4, 7(a0)
ld a5, 56(a1)
addi a4, a4, 128
mul a5, a5, a4
add a3, a3, a5
addi a0, a0, 8
addi a1, a1, 64
addi a2, a2, -1
bnez a2, .Lchunk
mv a0, a3
ret
.size nc_pair_dot, .-nc_pair_dot
