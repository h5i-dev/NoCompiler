#!/usr/bin/env bash
# End-to-end check of `nocompiler-rel cert explore --emit replay` on a 4-instruction RV64 pair
# (each side stores 7 through a0): the emitted replay data for L and R is wrapped in one Lean
# file whose theorems state that both sides write 7. Run by hand (no CI job calls it); needs
# clang/ld.lld for riscv64 and nc-lean (run as `nc-lean -t 45`). Both phases print their time.
#
#   scripts/rel/check-reorder-replay.sh
set -euo pipefail

cd "$(dirname "$0")/../.."
repo=$PWD
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT

cargo build --release -p nocompiler-rel
cli="$repo/target/release/nocompiler-rel"
cat > "$work/unit.cert" <<'CERT'
reorder L 0x1000 exit 0x100c R 0x2000 exit 0x200c
  L free t1
  R free t2
  rank L 0
  rank R 0
  count L 1
  count R 1
  cell L a0
  cell R a0
  out a0
  len 1
CERT

left='0x00700313, 0x00030463, 0x00650023, 0x00008067'
right='0x00700393, 0x00038463, 0x00750023, 0x00008067'
cat > "$work/unit.s" <<ASM
.text
.globl _start
_start:
.word $left
.org 0x1000
.word $right
ASM
clang --target=riscv64-unknown-elf -c "$work/unit.s" -o "$work/unit.o"
ld.lld -static -e _start -Ttext=0x1000 -o "$work/unit.elf" "$work/unit.o"

for side in L R; do
    /usr/bin/time -f "Rust $side %e s" "$cli" cert explore "$work/unit.cert" \
        --elf "$work/unit.elf" --side "$side" --emit replay > "$work/$side.lean"
done

{
    cat <<'LEAN'
import NoCompiler.Rel.Reorder.Certificate
import NoCompiler.Rel.Reorder.Value
import NoCompiler.Rel.Symbolic.Decision.Table.Linear
import NoCompiler.ISA.RV64.Rel.LoweredSound
import NoCompiler.Tactic

open NoCompiler NoCompiler.Rel NoCompiler.Rel.Gen NoCompiler.Rel.Reorder
LEAN
    for side in L R; do
        printf 'namespace %s\n' "$side"
        cat "$work/$side.lean"
        printf 'end %s\n' "$side"
    done
    printf 'def codeL : Code := ⟨0x1000, #[%s]⟩\n' "$left"
    printf 'def codeR : Code := ⟨0x2000, #[%s]⟩\n' "$right"
    cat <<'LEAN'
def DL : Dom := [(0x1000, 16)]
def DR : Dom := [(0x2000, 16)]
abbrev I := Lowered.isa
abbrev valueL := L.replayValues
abbrev valueR := R.replayValues
abbrev d (table : TabN) := decN (decTabN table Path.lookup)

theorem factsL : TabNOk L.replayFacts := decOk_sound lookup_sound (by decide)
theorem factsR : TabNOk R.replayFacts := decOk_sound lookup_sound (by decide)
def SL : Reorder.Spec := { L.replaySpec with tab := L.replayFacts, tabOk := factsL }
def SR : Reorder.Spec := { R.replaySpec with tab := R.replayFacts, tabOk := factsR }
theorem leftSide : SL.check I (d L.replayFacts) codeL DL = true := by native_decide
theorem rightSide : SR.check I (d R.replayFacts) codeR DR = true := by native_decide
theorem leftValues : SL.valOk I (d L.replayFacts) valueL codeL DL = true := by native_decide
theorem rightValues : SR.valOk I (d R.replayFacts) valueR codeR DR = true := by native_decide
theorem wrongValue : SR.valOk I (d R.replayFacts) [.lit 8] codeR DR = false := by native_decide

def WritesSeven (S : Reorder.Spec) (code : Code) (D : Dom) : Prop :=
  ∀ {tr : List Event} {w0 : Nat → Word} {a finish : (traceMach tr).S} {n : Nat},
    S.Inv (traceMach tr) I w0 1 0 a →
    Core.Run.N ((traceMach tr).step code) ((traceMach tr).inD D) n a finish →
    ∃ b, S.Exit (traceMach tr) I w0 b ∧
      read8 ((traceMach tr).mem b) ((traceMach tr).reg a 10) = 7

theorem writesSeven {S : Reorder.Spec} {code : Code} {D : Dom} {vals : List Tm} {facts : TabN}
    (valid : TabNOk facts)
    (ok : S.check I (d facts) code D = true) (values : S.valOk I (d facts) vals code D = true)
    (noCalls : S.ccs = []) (member : (.reg 10, vals.head!) ∈ S.cells.zip vals)
    (value : ∀ ρ, vals.head!.W ρ = 7) : WritesSeven S code D := by
  intro tr w0 a finish n inv run
  have sound := decN_sound (decTabN_sound valid lookup_sound)
  obtain ⟨b, m, _, _, _, _, seg, _, exit⟩ :=
    spec_seg (traceSym tr) sound ok
      (callsOk_nil noCalls) w0 1 0 a n finish inv (by decide) run
  obtain ⟨ρ, _, _, _, _, _, _, result⟩ :=
    Spec.val_sound sound ok values seg member
  exact ⟨b, exit rfl, result.trans (value ρ)⟩

theorem writtenL : WritesSeven SL codeL DL :=
  writesSeven factsL leftSide leftValues rfl (by decide) (fun _ => by
    change ((7 : Word) &&& 255) = 7
    decide)

theorem writtenR : WritesSeven SR codeR DR :=
  writesSeven factsR rightSide rightValues rfl (by decide) (fun _ => by
    change ((7 : Word) &&& 255) = 7
    decide)

#print axioms writtenL
#print axioms writtenR
LEAN
} > "$work/Replay.lean"

cd "$repo/lean"
/usr/bin/time -f 'Lean %e s' nc-lean -t 45 -- lake env lean "$work/Replay.lean"
