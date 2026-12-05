#!/usr/bin/env bash
# Patch a crc32 rewrite in place into an unzip ELF and bind the rewrite's typed-assembly proof to
# the patched image (step 6 of PLAN.md).
# Usage: bind.sh UNZIP ASM OUT   (e.g. bind.sh ~/.cache/nocompiler-unzip/build-v2/unzip asm/crc32_x.s OUT)
#   OUT/unzip        the patched ELF (patch.py: byte-identical outside crc32, udf padding)
#   OUT/small.elf    the rewrite alone at crc32's address, a stub get_crc_table at its address
#   OUT/Bind.lean    one Lean file: the checker's export for OUT/small.elf (its proof of the
#                    signature), `safe image-proof` of the patched range of OUT/unzip, and
#                    lean/BindTail.lean.in: crc32_in_unzip, the signature in every image that
#                    holds the patched words (the whole patched unzip), under the contract of
#                    get_crc_table on its linked domain (its code, the PLT, the shared libraries)
# Kernel-checks Bind.lean (nc-lean, lake env lean) and prints the axioms. Needs target/release
# nocompiler and the Lean modules NoCompiler.A64.Sound.Prog and NoCompiler.Rel.{RegionSlice,
# LinkedBranch,LinkedRegion} built.
set -euo pipefail
HERE=$(cd "$(dirname "$0")" && pwd); ROOT=$(cd "$HERE/../../.." && pwd)
UNZIP=${1:?usage: bind.sh UNZIP ASM OUT}; ASM=$(realpath "${2:?}"); OUT=${3:?}
NC=${NC:-$ROOT/target/release/nocompiler}
mkdir -p "$OUT"; OUT=$(realpath "$OUT")
python3 -I "$HERE/patch.py" "$UNZIP" "$ASM" "$OUT/unzip" | tee "$OUT/patch.txt"
read -r _ START _ END < <(tail -1 "$OUT/patch.txt")
sym() { llvm-nm -S --defined-only "$1" | awk -v n="$2" '$4 == n { print "0x" $1, "0x" $2 }'; }
read -r GCT GCTSIZE < <(sym "$UNZIP" get_crc_table)
read -r PLT PLTSIZE < <(llvm-readelf -SW "$UNZIP" | awk '$2 == ".plt" { print "0x" $4, "0x" $6 }')
# above every PT_LOAD of the image, rounded up to 4 MiB
LIBS=$(llvm-readelf -lW "$UNZIP" | awk '$1 == "LOAD" { e = strtonum($3) + strtonum($6); if (e > m) m = e } END { printf "0x%x", int((m + 0x3fffff) / 0x400000) * 0x400000 }')
# the rewrite alone at crc32's address, a stub get_crc_table (never part of the proof) at its own
printf '\t.section .gct,"ax",@progbits\n\t.globl get_crc_table\n\t.type get_crc_table,@function\nget_crc_table:\n\tmov x0, xzr\n\tret\n\t.size get_crc_table, .-get_crc_table\n' > "$OUT/stub.s"
clang --target=aarch64-unknown-elf -c "$OUT/stub.s" -o "$OUT/stub.o"
clang --target=aarch64-unknown-elf -c "$ASM" -o "$OUT/rewrite.o"
ld.lld --entry=0 --no-relax --section-start=.text="$START" --section-start=.gct="$GCT" \
  -o "$OUT/small.elf" "$OUT/rewrite.o" "$OUT/stub.o"
NS=$(basename "$ASM" .s)
cp "$ASM" "$OUT/$NS.s"
"$NC" safe check "$OUT/$NS.s" --target aarch64 --image "$OUT/small.elf" --export-lean "$OUT/$NS.lean"
"$NC" safe image-proof "$OUT/unzip" --start "$START" --end "$END" --namespace UnzipCrc32 -o "$OUT/Image.lean"
{
  grep -h '^import ' "$OUT/$NS.lean" "$OUT/Image.lean" | sort -u
  grep -hv '^import ' "$OUT/$NS.lean"
  grep -hv '^import ' "$OUT/Image.lean"
  sed -e "s/@NS@/$NS/g" -e "s/@GCT@/$GCT/g" -e "s/@GCTSIZE@/$((GCTSIZE))/g" -e "s/@PLT@/$PLT/g" \
      -e "s/@PLTSIZE@/$((PLTSIZE))/g" -e "s/@LIBS@/$LIBS/g" "$HERE/lean/BindTail.lean.in"
} > "$OUT/Bind.lean"
cd "$ROOT/lean"
/usr/bin/time -f "Bind.lean: %e s, %M KB" nc-lean -t 3600 -- lake env lean "$OUT/Bind.lean" 2>&1 | tee "$OUT/bind.log"
grep -q "crc32_in_unzip' depends on axioms: \[propext, Classical.choice, Quot.sound\]" "$OUT/bind.log"
echo "bound: $OUT/Bind.lean (UnzipCrc32Bind.crc32_in_unzip), patched image $OUT/unzip"
