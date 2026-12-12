#!/usr/bin/env python3
"""The ConvHot image: the tool's hot-patched ELF (`verify ... conv_cand.s:nc_conv_patch
--stack-zone 2400 --no-build --keep DIR`, DIR/cand.elf) with the requantization replaced in place
by the verified candidate's 140 bytes (`Person.RqFastL4.codeR`, the words `L4FastImg` patches in).

usage: image.py DIR/cand.elf OUT.elf
"""
import re
import struct
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
DEFS = HERE.parent.parent / "lean" / "Person" / "Requant" / "Defs.lean"
RQ_VA, RQ_LEN = 0x8DBF4, 140


def main() -> None:
    src, out = Path(sys.argv[1]), Path(sys.argv[2])
    line = next(l for l in DEFS.read_text().splitlines() if l.startswith("def codeR : Code"))
    base = int(re.search(r"⟨(0x[0-9a-f]+)#64", line).group(1), 16)
    words = [int(w, 16) for w in re.findall(r"(0x[0-9a-f]+)#32", line)]
    assert base == RQ_VA and 4 * len(words) == RQ_LEN, (hex(base), len(words))
    elf = bytearray(src.read_bytes())
    # the file offset of RQ_VA: the PT_LOAD segment containing it
    phoff, phentsize, phnum = struct.unpack_from("<QHH", elf, 0x20)[0], *struct.unpack_from("<HH", elf, 0x36)
    for i in range(phnum):
        p_type, _, p_offset, p_vaddr, _, p_filesz = struct.unpack_from("<IIQQQQ", elf, phoff + phentsize * i)
        if p_type == 1 and p_vaddr <= RQ_VA and RQ_VA + RQ_LEN <= p_vaddr + p_filesz:
            fo = p_offset + RQ_VA - p_vaddr
            break
    else:
        sys.exit("no PT_LOAD segment holds the requantization")
    elf[fo : fo + RQ_LEN] = b"".join(struct.pack("<I", w) for w in words)
    out.write_bytes(elf)


if __name__ == "__main__":
    main()
