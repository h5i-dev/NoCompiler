#!/usr/bin/env bash
# Run from lean/ using the changed CLI and a built Lean library.
set -euo pipefail
ulimit -c 0
export LEAN_NUM_THREADS=2
cli=$(realpath "$1")
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT

cat > "$tmp/runtime.S" <<'ASM'
.option norvc
.option norelax
.text
.globl copy_caller
copy_caller:
    li a2, 4
    jal ra, copy_leaf
    nop
.ifdef PAD
    nop
.endif
.globl copy_leaf
copy_leaf:
    lwu t0, 0(a1)
    sw t0, 0(a0)
    ret
.globl copy_end
copy_end:
ASM

for variant in Left Right; do
    if [[ $variant == Left ]]; then
        base=0x10000
        leaf=0x1000c
        end=0x10018
        slot=3
        pad=()
    else
        base=0x28000
        leaf=0x28010
        end=0x2801c
        slot=4
        pad=(-Wa,-defsym,PAD=1)
    fi
    clang --target=riscv64-unknown-elf -march=rv64im "${pad[@]}" -c "$tmp/runtime.S" -o "$tmp/$variant.o"
    ld.lld --no-relax -m elf64lriscv -e copy_caller "-Ttext=$base" "$tmp/$variant.o" -o "$tmp/$variant.elf"
    "$cli" safe image-proof "$tmp/$variant.elf" --start "$base" --end "$end" --namespace "$variant" -o "$tmp/$variant.lean"

    cat > "$tmp/${variant}Call.lean" <<LEAN
import $variant
import NoCompiler.Rel.Compose

open NoCompiler

namespace ${variant}Call

private def callee : Dom := [($leaf#64, 12)]
private def caller : Dom := callee ++ [($base#64, 8)]

theorem callerCopy (P : Perm) (s : State) (pc : s.pc = $base#64) (live : s.exit = none)
    (read : P.canRead (s.reg 11) 4) (write : P.canWrite (s.reg 10) 4)
    (alignRead : aligned (s.reg 11) 4) (alignWrite : aligned (s.reg 10) 4) :
    ∃ entry, entry.reg 10 = s.reg 10 ∧ entry.reg 11 = s.reg 11 ∧ entry.reg 12 = 4 ∧
      entry.mem = s.mem ∧ entry.reg 1 = $base#64 + 8 ∧
      Reach $variant.image P caller (Rel.Runtime.Memcpy.WordPost entry) s := by
  let a := (s.setReg 12 4).setPc ($base#64 + 4)
  let entry := (a.setReg 1 ($base#64 + 8)).setPc $leaf#64
  have fromCaller : Reach $variant.image P caller (· = entry) s := by
    refine Reach.exec_step (i := .iop .addi 12 0 4)
      (by rw [pc]; decide +kernel) live (by rw [pc]; decide +kernel) trivial ?_
    have first : exec (.iop .addi 12 0 4) s = some a := by simp only [exec, pc]; rfl
    rw [first, Reach.opt_some]
    refine Reach.exec_step (s := a) (i := .jal 1 $((leaf-base-4)))
      (by change caller.mem ($base#64+4); decide +kernel) live
      (by change $variant.image.instr ($base#64+4) = _; decide +kernel) trivial ?_
    have second : exec (.jal 1 $((leaf-base-4))) a = some entry := by
      have target : a.pc+($((leaf-base-4)) : BitVec 21).signExtend 64 = $leaf#64 := rfl
      simp only [exec,jumpTo,target,ite_eq_left (by decide : aligned $leaf#64 4)] <;> rfl
    rw [second, Reach.opt_some]
    exact .done rfl
  have contains : callee.sub caller := by
    intro addr inside
    change (callee ++ [($base#64,8)]).any _ = true
    rw [List.any_append]
    change callee.any _ = true at inside
    rw [inside]
    rfl
  have body : Exec $variant.image P callee (Rel.Runtime.Memcpy.WordPost entry) entry :=
    ($variant.linked_memcpy_word_$slot $variant.imageBinds).run rfl live
      ⟨rfl,read,write,alignRead,alignWrite,by change aligned ($base#64+8) 4; decide⟩
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by change ¬ callee.mem ($base#64+8); decide +kernel)
  refine ⟨entry,rfl,rfl,rfl,rfl,rfl, Rel.reach_of_call (returned := Rel.Runtime.Memcpy.WordPost entry) fromCaller contains (Perm.le_refl P) ?_ ?_⟩
  · intro u ueq; subst u; exact body
  · intro _ _ post; exact .done post

#print axioms callerCopy
end ${variant}Call
LEAN
done

lake env bash -c '
    set -euo pipefail
    export LEAN_PATH="$1:$LEAN_PATH"
    cd "$1"
    for variant in Left Right; do
        /usr/bin/time -f "$variant image seconds=%e maxrss_kb=%M" lean -j2 -M3600 -o "$variant.olean" "$variant.lean"
        /usr/bin/time -f "$variant caller seconds=%e maxrss_kb=%M" lean -j2 -M3600 "${variant}Call.lean"
    done
' bash "$tmp"
