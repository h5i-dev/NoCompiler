#!/usr/bin/env python3
"""Exercise the public replay command and the exact Lean summary bridge."""
import pathlib
import re
import shutil
import struct
import subprocess
import sys
import tempfile

ROOT = pathlib.Path(__file__).resolve().parents[3]
LEAN = ROOT / "lean"
REL = pathlib.Path(sys.argv[1]).resolve()
CLI = pathlib.Path(sys.argv[2]).resolve()


def replay(*args, unified=False, reject=None):
    command = [str(CLI), "equiv"] if unified else [str(REL)]
    result = subprocess.run(
        [*command, "cert", "replay", "--lean-dir", str(LEAN), *map(str, args)],
        cwd=ROOT, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, timeout=100,
    )
    print(result.stdout, end="")
    if reject is None:
        result.check_returncode()
        assert "verified replay bundle" in result.stdout
        assert "kernel audit" in result.stdout
    else:
        assert result.returncode != 0 and reject in result.stdout


def pack_elf(path):
    """Place Examples.PackCorrect's existing checked words in a linked ELF fixture."""
    source = (LEAN / "Examples" / "PackCorrect.lean").read_text()
    callee = re.search(r"def code : Code := ⟨0x2000, #\[(.*?)\]⟩", source, re.S)[1]
    caller = re.search(r"def replayCaller : Code := ⟨code.base, code.words \+\+ #\[(.*?)\]⟩", source)[1]
    words = [int(w, 16) for w in re.findall(r"0x[0-9a-f]+", callee + "," + caller)]
    assert len(words) == 10
    # Reuse the static one-LOAD fixture header; move it to the checked addresses.
    data = bytearray((ROOT / "examples/deployment/rv64-add3_l.elf").read_bytes()[:120])
    data.extend(bytes(0x1000 - len(data)))
    data.extend(struct.pack("<10I", *words))
    struct.pack_into("<Q", data, 24, 0x201C)  # e_entry
    struct.pack_into("<Q", data, 40, 0)       # strip the section table
    struct.pack_into("<HHH", data, 58, 0, 0, 0)
    struct.pack_into("<QQQQ", data, 80, 0x1000, 0x1000, len(data), len(data))
    path.write_bytes(data)


with tempfile.TemporaryDirectory(prefix="nc-replay-workflow-") as tmp:
    tmp = pathlib.Path(tmp)
    original = ROOT / "examples/deployment/rv64-add3_l.elf"
    leaf = tmp / "leaf"
    replay("--elf", original, "--range", "0x100078:8", "--name", "Leaf", "--out", leaf)

    relocated = tmp / "relocated"
    shutil.copytree(leaf, relocated, ignore=shutil.ignore_patterns("*.olean", "*.log"))
    replay("--recheck", "--out", relocated)
    image = relocated / "image.elf"
    original_image = image.read_bytes()
    changed = bytearray(original_image)
    changed[0x7a] ^= 0x10
    image.write_bytes(changed)
    replay("--recheck", "--out", relocated, reject="ELF binding: selected bytes")
    assert not (relocated / "ReplayVerified.olean").exists()

    mixed = tmp / "mixed"
    cuts = [0x8d48c, 0x8d69c, 0x8d7c4, 0x8d888, 0x8d94c]
    replay("--elf", ROOT / "benchmarks/optimization/person/elf/person-orig.elf",
           "--range", "0x8d3e8:0x2b4", "--name", "Prelude", "--fuel", "256",
           *(item for pc in cuts for item in ("--cut", f"{pc:#x}:1")),
           "--out", mixed)
    plans = mixed / "ReplayPlans.lean"
    plans.write_text(plans.read_text().replace("(0x8d69c, 1)", "(0x8d69c, 2)"))
    replay("--recheck", "--out", mixed, reject="ELF bindings and schedules:")

    pack = tmp / "pack.elf"
    pack_elf(pack)
    bundle = tmp / "pack"
    def pack_plans(name, continuation):
        """Two plans and the summary contract, as a plans file."""
        path = tmp / f"{name}.toml"
        path.write_text(
            f'contract = "{ROOT / "crates/nocompiler-rel/tests/pack-workflow.lean"}:PackWorkflow.contract"\n'
            '[[plan]]\nname = "PackEntry"\nrange = "0x201c:4"\ncuts = ["0x2000:1"]\nfuel = 1\n'
            '[[plan]]\nname = "PackContinuation"\nrange = "0x2020:8"\nfuel = 2\n'
            'seeds = ["ld(M0, sp - 32) == 0"]\n' + continuation)
        return path

    replay("--elf", pack, "--plans",
           pack_plans("pack", 'cuts = ["0x2028:1"]\nchoose = ["0x2024:false"]\n'),
           "--out", bundle, unified=True)
    # Another valid schedule is not the schedule used by the existing bridge.
    replay("--elf", pack, "--plans", pack_plans("wrong", 'cuts = ["0x2024:1"]\n'),
           "--out", tmp / "wrong-contract", reject="caller and summary contract:")
    # This byte lies in the verified callee, outside both replay slices.
    image = bundle / "image.elf"
    pack_image = image.read_bytes()
    changed = bytearray(pack_image)
    changed[0x1002] ^= 0x10
    image.write_bytes(changed)
    replay("--recheck", "--out", bundle, reject="summary image binding: enclosing code")
    assert not (bundle / "ReplayVerified.olean").exists()

    image.write_bytes(pack_image)
    contract = bundle / "ReplayContract.lean"
    contract.write_text(re.sub(r"  pipeline p := .*", "  pipeline _ := by sorry", contract.read_text()))
    replay("--recheck", "--out", bundle, reject="axiom audit rejected: sorryAx")
    assert not (bundle / "ReplayVerified.olean").exists()
