#!/bin/sh
# Links conv_cand.o (scripts/build-obj.sh) in place of the original ConvPerChannel and runs tests/test_link.c
# under qemu (QEMU, default ~/.local/bin/qemu-riscv64 -cpu rv64,zba=true,zbb=true):
# 1. the link: nc_fallback := conv_orig (the original), requant := mbqm (the original's), both
#    ordinary symbol references resolved by ld.lld;
# 2. the run: original vs candidate on fast-path and fallback shapes, ABI and stack bound checked;
# 3. the bytes: conv_cand.o linked at 0x10e000 with nc_fallback = 0x10e61c and requant = 0x8dbf4
#    (the layout of Person.Program.Replacement.Hot) is the proofs' code, Person.ConvGuard.codeI, word for word.
set -e
cd "$(dirname "$0")/.."
: "${QEMU:=$HOME/.local/bin/qemu-riscv64 -cpu rv64,zba=true,zbb=true}"
W=$(mktemp -d)
trap 'rm -rf "$W"' EXIT
OUT=$W scripts/build-obj.sh > "$W/relocs.txt"
CF="--target=riscv64-unknown-linux-gnu -march=rv64gc_zba_zbb -mabi=lp64d"
clang $CF -O1 -ffreestanding -fno-builtin -fno-stack-protector -c -o "$W/t.o" tests/test_link.c
clang $CF -c -o "$W/abi.o" src/abi_call.s
RQ=_ZN6tflite5micro29MultiplyByQuantizedMultiplierEiii
ld.lld -static -e _start --defsym=nc_fallback=conv_orig --defsym=$RQ=mbqm \
  -o "$W/test_link" "$W/t.o" "$W/abi.o" "$W/conv_orig.o" "$W/conv_cand.o"
chmod +x "$W/test_link"
$QEMU "$W/test_link"
# 3. the bytes at the proofs' layout
ld.lld -r -o "$W/cand-only.o" "$W/conv_cand.o"
ld.lld -static -e nc_conv_patch --Ttext=0x10e000 --defsym=nc_fallback=0x10e61c \
  --defsym=$RQ=0x8dbf4 -o "$W/placed" "$W/cand-only.o"
llvm-objcopy -O binary --only-section=.text "$W/placed" "$W/placed.bin"
od -An -v -tx4 -w4 "$W/placed.bin" | tr -d ' ' > "$W/placed.words"
grep -o 'def codeI : Code := .*' ../lean/Person/Conv/Guard/ImageCode.lean | grep -o '0x[0-9a-f]\{8\}#32' |
  sed 's/^0x//; s/#32$//' | head -n "$(wc -l < "$W/placed.words")" > "$W/codeI.words"
if cmp -s "$W/placed.words" "$W/codeI.words"; then
  echo "conv_cand.o at 0x10e000 = Person.ConvGuard.codeI ($(wc -l < "$W/placed.words") words)"
else
  echo "conv_cand.o at 0x10e000 differs from Person.ConvGuard.codeI"; diff "$W/placed.words" "$W/codeI.words" | head; exit 1
fi
