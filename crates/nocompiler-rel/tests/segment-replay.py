#!/usr/bin/env python3
"""Check Rust-emitted replay trees against the real Lean examples."""
import argparse
from pathlib import Path
import re
import subprocess
import tempfile


ROOT = Path(__file__).resolve().parents[3]
LEAN = ROOT / "lean"


def fixture(module, name="code"):
    source = (LEAN / "Examples" / f"{module}.lean").read_text()
    definition = re.search(
        rf"^def {name} : Code := ⟨(0x[\da-f]+)(?:#64)?,\s*#\[(.*?)\]⟩",
        source, re.MULTILINE | re.DOTALL,
    )
    base, words = definition.groups()
    return ["--base", base, "--words", ",".join(re.findall(r"0x[\da-f]+", words))]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("bin", type=Path, help="built nocompiler-rel executable")
    args = parser.parse_args()
    compiler = str(args.bin.resolve())
    with tempfile.TemporaryDirectory(prefix="nc-replay-") as tmp:
        tmp = Path(tmp)

        witness = tmp / "ReplayWitness.lean"
        witness.write_text(r"""
import NoCompiler.ISA.RV64.Rel.Composition.Segment.Replay
namespace ReplayWitness
open NoCompiler NoCompiler.ISA.RV64 NoCompiler.Rel NoCompiler.ISA.RV64.Rel

def inputs : List Tm := [.br .beq (.var 11) (.var 10), .br .beq (.var 10) (.lit 0)]
def query : Tm := nf (.br .beq (.var 11) (.lit 0))
def hint : Path := (query, false) :: factsPath inputs
def hand : HandRefs := [hint]

theorem hint_ok : HandGoal hint := by
  intro ρ h
  have fact (t : Tm) (ht : t ∈ inputs) : t.B ρ = true := by
    have known := h (litOf (norm t)) (List.mem_cons_of_mem _ (List.mem_map_of_mem ht))
    rw [← norm_B, litOf_B, known, beq_self_eq_true]
  have rejected := h (query, false) List.mem_cons_self
  unfold query at rejected
  rw [nf_B] at rejected
  have a := fact (.br .beq (.var 11) (.var 10)) (by simp [inputs])
  have b := fact (.br .beq (.var 10) (.lit 0)) (by simp [inputs])
  change (ρ.w 11 == ρ.w 10) = true at a
  change (ρ.w 10 == 0) = true at b
  change (ρ.w 11 == 0) = false at rejected
  exact beq_eq_false_iff_ne.mp rejected ((beq_iff_eq.mp a).trans (beq_iff_eq.mp b))

theorem hand_ok : HandOk hand := HandOk.cons hint_ok HandOk.nil
end ReplayWitness
""")
        subprocess.run(
            ["lake", "env", "lean", "-j1", "-M2600", "-R", str(tmp),
             "-o", str(witness.with_suffix(".olean")), str(witness)],
            cwd=LEAN, check=True, timeout=45,
        )

        def segment(name, options, reject=False):
            path = tmp / f"{name}.lean"
            subprocess.run(
                [compiler, "dev", "segment", *options, "--namespace", name, "--emit-lean", str(path)], check=True, timeout=30
            )
            artifact = "\n".join(
                line for line in path.read_text().splitlines()
                if not line.startswith("import ")
            ) + "\n"
            if reject:
                artifact, count = re.subn(
                    r"^[ \t]*(theorem accepted : .*) = true := by decide \+kernel\n"
                    r"[ \t]*theorem checked : .*\n",
                    r"\1 = false := by decide +kernel\n",
                    artifact, flags=re.MULTILINE,
                )
                assert count == 1
            return artifact

        sum_code = fixture("SumCorrect")
        async_code = fixture("AsyncLoop", "right")
        pack_code = fixture("PackCorrect")
        loop_cuts = ["--cut", "0x3000:1", "--cut", "0x300c:1"]
        prefix = ["--cut", "0x1008:1", "--cut", "0x101c:1"]
        artifacts = [
            segment("Straight", sum_code + ["--entry", "0x101c"]),
            segment("Branches", async_code + loop_cuts),
            segment("Scratch", pack_code + ["--entry", "0x200c", "--cut", "0x2010:1"]),
            segment("LoadLoop", sum_code + ["--entry", "0x1008", "--resolve-loads"] + prefix),
            segment("Seeded", sum_code + prefix + ["--seed", "x11 != 0", "--choose", "0x1004:false"]),
            segment("Arithmetic", sum_code + prefix + [
                "--seed", "x11 == x10", "--seed", "x10 == 0",
                "--choose", "0x1004:true", "--arithmetic",
            ]),
            segment("Witnessed", sum_code + prefix + [
                "--seed", "x11 == x10", "--seed", "x10 == 0",
                "--choose", "0x1004:true", "--hand-witnesses", "ReplayWitness",
            ]),
            segment("MissingBranch", async_code + loop_cuts + ["--choose", "0x3008:false"], reject=True),
            segment("WrongPrune", sum_code + prefix + ["--seed", "x11 != 0", "--choose", "0x1004:true"], reject=True),
        ]
        auto = segment("Automatic", [
            "--base", "0x1000", "--words",
            "0x00800293,0x00557863,0x00058263,0x00058463,0x00008067,0x00008067",
            "--fuel", "8", "--seed", "a0 <u 4", "--auto-witnesses",
        ])
        assert ".pick 0x1004 0x00557863 false" in auto
        assert ".pick 0x100c 0x00058463 true" in auto
        assert ".pick 0x100c 0x00058463 false" in auto
        artifacts.append(auto)
        caller_words = pack_code[:3] + [pack_code[3] + ",0xfe5ff0ef,0xfe013283,0x00029463"]
        artifacts.append(segment("PackCall", caller_words + [
            "--entry", "0x201c", "--cut", "0x2000:1", "--fuel", "1",
        ]))
        artifacts.append(segment("PackSuffix", caller_words + [
            "--entry", "0x2020", "--cut", "0x2028:1", "--fuel", "2",
            "--seed", "ld(M0, sp - 32) == 0", "--auto-witnesses",
        ]))
        elf = tmp / "linked.elf"
        elf.write_bytes((ROOT / "examples/deployment/rv64-add3_l.elf").read_bytes())
        artifacts.append(segment("Linked", ["--image", f"{elf}:0x100078:8"]))
        # Export a second copy against the original file, then change one
        # instruction in that file before Lean reads it for the binding.
        changed_elf = tmp / "changed.elf"
        changed_elf.write_bytes(elf.read_bytes())
        bad = segment("ChangedElf", ["--image", f"{changed_elf}:0x100078:8"])
        bad = "\n".join(line for line in bad.splitlines()
                        if not line.startswith(("theorem imageBound", "theorem imageFetch", "theorem certified"))) + "\n"
        artifacts.append(bad)
        data = bytearray(changed_elf.read_bytes())
        data[0x7A] ^= 0x10
        changed_elf.write_bytes(data)
        for invalid, diagnostic in [
            (f"{elf}:0x100000:4", "unsupported instruction width"),
            (f"{elf}:0x100080:4", "executable file-backed PT_LOAD"),
        ]:
            failure = subprocess.run([compiler, "dev", "segment", "--image", invalid,
                                      "--emit-lean", str(tmp / "BadRange.lean")],
                                     capture_output=True, text=True, timeout=30)
            assert failure.returncode != 0 and diagnostic in failure.stderr
        failed = subprocess.run(
            [compiler, "dev", "segment", "--base", "0x2000", "--words", "0x00000073",
             "--emit-lean", str(tmp / "Unsupported.lean")],
            capture_output=True, text=True, timeout=30,
        )
        assert failed.returncode != 0 and "ecall" in failed.stderr
        assert not (tmp / "Unsupported.lean").exists()

        check = tmp / "ReplayRegression.lean"
        check.write_text(
            "import NoCompiler.ISA.RV64.Rel.Composition.Replay.Elf\n"
            "import NoCompiler.ISA.RV64.Rel.Composition.Replay.Summary\n"
            "import NoCompiler.Tactic.SegmentVC\nimport ReplayWitness\n"
            "import Examples.SumCorrect\nimport Examples.AsyncLoop\nimport Examples.PackCorrect\n"
            + "".join(artifacts) + r"""
open NoCompiler NoCompiler.ISA.RV64 NoCompiler.Rel NoCompiler.ISA.RV64.Rel

example : Straight.code = Examples.SumCorrect.code := rfl
example : Branches.code = Examples.AsyncLoop.right := rfl
example : Scratch.code = Examples.PackCorrect.code := rfl

example : Branches.outcomes.length = 2 := rfl
example : Seeded.outcomes.length = 1 := rfl
example : Branches.outcomes.map (NoCompiler.ISA.RV64.Rel.SegmentObservation.project [1, 10, 11]) =
    List.map (NoCompiler.ISA.RV64.Rel.SegmentObservation.project [1, 10, 11])
      ((exploreSegment Branches.code Branches.domain Branches.cuts Branches.fuel Branches.entry).getD []) := rfl
example : Arithmetic.outcomes.length = 1 := by decide +kernel
example : Witnessed.outcomes.length = 1 := by decide +kernel
example : (replaySegment Witnessed.code Witnessed.domain Witnessed.cuts Witnessed.fuel
    Witnessed.entry Witnessed.seed Witnessed.tree).isSome = false := by decide +kernel

def changed : Code := ⟨Branches.code.base, Branches.code.words.set! 1 0x00350513⟩
example : replaySegment changed Branches.domain Branches.cuts Branches.fuel Branches.entry []
    Branches.tree = none := rfl
example : replaySegment Branches.code Branches.domain [(0x3000, 2), (0x300c, 1)]
    Branches.fuel Branches.entry [] Branches.tree = none := rfl
example : replaySegment Branches.code Branches.domain Branches.cuts 2 Branches.entry []
    Branches.tree = none := rfl
example : replaySegment ⟨0x1000, #[0x00000073]⟩ [(0x1000, 4)] [] 1 0x1000 []
    (.dead 0x1000 0x00000073) = none := rfl

theorem scratch_replay {s sf : State} {n : Nat}
    (entry : s.pc = Scratch.entry) (live : s.exit = none)
    (ra : aligned (s.reg 1) 4)
    (run : Gen.RunN (M := traceMach s.trace) Scratch.code Scratch.domain n s sf) :
    ∃ u m, (u.pc = 0x2010 ∧ WriteFrame [⟨s.reg 2 + 16, 8⟩] s u) ∧
      Steps Scratch.code Scratch.domain s u ∧ m < n ∧
      Gen.RunN (M := traceMach u.trace) Scratch.code Scratch.domain m u sf := by
  refine consume_replay [2] Scratch.checked entry live ra (by simp [Scratch.seed, factsPath, Path.Holds]) run ?_
  segment_vcs
  exact ⟨pc, frame⟩

theorem seeded_replay {s sf : State} {n : Nat}
    (entry : s.pc = Seeded.entry) (live : s.exit = none)
    (ra : aligned (s.reg 1) 4) (positive : s.reg 11 ≠ 0)
    (run : Gen.RunN (M := traceMach s.trace) Seeded.code Seeded.domain n s sf) :
    ∃ u m, u.pc = 0x1008 ∧ Steps Seeded.code Seeded.domain s u ∧ m < n ∧
      Gen.RunN (M := traceMach u.trace) Seeded.code Seeded.domain m u sf := by
  have holds : Seeded.seed.Holds (entryEnv s) := by
    apply factsPath_holds
    intro t ht
    change t ∈ [Tm.br .bne (.var 11) (.lit 0)] at ht
    cases List.mem_singleton.mp ht
    change (s.reg 11 != (0 : Word)) = true
    simpa [bne] using positive
  refine consume_replay [] Seeded.checked entry live ra holds run ?_
  segment_vcs
  exact pc

noncomputable def linkedImage : RV64Mixed.Image :=
  NoCompiler.Deployment.RV64.Elf.textImage (NoCompiler.Deployment.RV64.Elf.treeBytes 7 Linked.imageSize Linked.imageTree)
    0x100078 0x78 8

theorem linked_mixed_replay {s sf : State} {n : Nat} (initial : RV64Mixed.State)
    (entry : s.pc = Linked.entry) (live : s.exit = none) (ra : aligned (s.reg 1) 4)
    (run : Gen.RunN (M := traceMach s.trace) Linked.code Linked.domain n s sf) :
    ∃ u m, u.pc = s.reg 1 ∧ Core.Steps (RV64Mixed.Step linkedImage Perm.top)
      (fun v => Linked.domain.mem v.integer.pc) { initial with integer := s }
        { initial with integer := u } ∧
      m < n ∧ Gen.RunN (M := traceMach u.trace) Linked.code Linked.domain m u sf := by
  refine consume_bound_mixed_replay (by decide +kernel) initial lookup_sound
    (fun ρ _ op m a _ => nf_eval ρ (.ld op m a)) [] Linked.checked
    entry live ra (by simp [Linked.seed, factsPath, Path.Holds]) run ?_
  segment_vcs
  exact pc

example : PackCall.code = Examples.PackCorrect.replayCaller := rfl
example : PackCall.tree = Examples.PackCorrect.replayCallTree := rfl
example : PackSuffix.tree = Examples.PackCorrect.replayPackSuffixTree := rfl
example : PackSuffix.seed = Examples.PackCorrect.replayPackedSeed := rfl

example : Automatic.outcomes.length = 2 := by decide +kernel
example : replayElfBound ChangedElf.imageSize ChangedElf.imageRead ChangedElf.code = false :=
  by decide +kernel
example : replaySegmentWith Automatic.code Automatic.domain [] Automatic.decision Automatic.loads
    8 Automatic.entry [] Automatic.tree = none := by decide +kernel

def corruptContext : Gen.Replay :=
  .next 0x1000 0x00800293 (.pick 0x1004 0x00557863 false
    (.fork 0x1008 0x00058263
      (.pick 0x100c 0x00058463 true (.next 0x1014 0x00008067 (.stop none)))
      (.pick 0x100c 0x00058463 true (.next 0x1014 0x00008067 (.stop none)))))
example : replaySegmentWith Automatic.code Automatic.domain [] Automatic.decision Automatic.loads
    8 Automatic.entry Automatic.seed corruptContext = none := by decide +kernel

section
open NoCompiler.Typed

def boundSig : Sig where
  params := [0, 1]
  inRegs := [(10, .var 0), (11, .var 1)]
  pre := .and (.le (.lit 0) (.var 0)) (.lt (.var 0) (.lit 4))

def boundFn : Fn := Id.run do
  let regVar := keptRegs.zipIdx.map fun (r, i) => (r, 10 + i)
  let regs := (regVar.map fun (r, x) => (r, IExpr.var x)) ++ boundSig.inRegs
  let facts := [Constr.le (.lit 0) (.var 0), Constr.lt (.var 0) (.lit 4)]
  let entry : STy := { regs, facts }
  let body : STy := { entry with regs := (5, .lit 8) :: regs }
  return {
    sig := boundSig
    entry := 0x1000
    size := 6
    regVar := regVar
    fresh := 30
    types := [(0, entry), (1, body), (2, body), (3, body), (4, body), (5, body)] }

def boundFacts : List Tm := [.br .bltu (.hv false 10) (.lit 4)]

theorem boundCheck : boundFn.check Automatic.code = true := by decide +kernel
example : uniCheck false boundFn 0x1000 boundFacts = true := by decide +kernel

theorem automatic_typed_replay {T : TokEnv} {a : Val × TokFp} {s : State}
    (entry : Entry Automatic.domain Automatic.entry s) (pre : (boundSig.spec T).pre a s) :
    ReplayPrefix Automatic.code Automatic.domain s (fun u => u.pc = s.reg 1) := by
  intro n sf run
  have structureOk := check_struct boundCheck
  have points := pointsHold_of_check boundCheck rfl rfl
    (fun k hk => boundFn.pcOf_mem structureOk hk) entry pre
  have seed := pointSeed_of_point points (.refl s) structureOk entry.pc entry.live
    (side := false) (entry := Tm.var) (facts := boundFacts) (by decide) (by decide)
    (by simp [boundFacts, tmVars])
  refine consume_replayWith Automatic.decision_sound Automatic.loads_sound [] Automatic.checked
    entry.pc entry.live entry.retAligned seed run ?_
  segment_vcs <;> exact pc

end

#print axioms Linked.certified
#print axioms linked_mixed_replay
#print axioms Examples.SumCorrect.sum_correct
#print axioms Examples.SumCorrect.sum_correct_nat
#print axioms Examples.AsyncLoop.loop_equiv
#print axioms Automatic.checked
#print axioms automatic_typed_replay
#print axioms NoCompiler.ISA.RV64.Rel.consume_replaySliceWith
#print axioms NoCompiler.ISA.RV64.Rel.replayPrefix_of_point
#print axioms NoCompiler.ISA.RV64.Rel.replay_summary_replay
#print axioms Examples.PackCorrect.replay_verified_pack_call
#print axioms Examples.PackCorrect.replay_pack_block
#print axioms NoCompiler.Rel.Gen.replay_sound
#print axioms NoCompiler.ISA.RV64.Rel.consume_replayWith
#print axioms scratch_replay
#print axioms seeded_replay
#print axioms Seeded.checked
#print axioms Arithmetic.checked
#print axioms Witnessed.checked
#print axioms Witnessed.decision_sound
"""
        )
        result = subprocess.run(
            ["lake", "env", "env", f"LEAN_PATH={tmp}:{LEAN / '.lake/build/lib/lean'}",
             "lean", "-j1", "-M2600", "-DmaxHeartbeats=300000", str(check)],
            cwd=LEAN, text=True, capture_output=True, timeout=45,
        )
        print(result.stdout, end="")
        if result.stderr:
            print(result.stderr, end="")
        result.check_returncode()
        allowed = {"propext", "Classical.choice", "Quot.sound"}
        audits = re.findall(r"depends on axioms: \[([^]]*)\]", result.stdout)
        assert audits and all(set(line.replace("\n", "").split(", ")) <= allowed for line in audits)


if __name__ == "__main__":
    main()
