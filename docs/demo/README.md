# NoCompiler demo film: Not Only Compilers

A 55-second 3D film, rendered in Blender (EEVEE), with captions and no
voice-over. The story is in [SCRIPT.md](SCRIPT.md). The production method follows the
[h5i film](https://github.com/h5i-dev/h5i/tree/main/docs/demo/film): every shot,
caption and sound is driven from one timeline, and the whole build is
deterministic.

A workshop. The Compiler, an old craftsman robot in a leather apron, turns
sheets of source code into machine-code blocks and ships them alone, past an
empty inspection bench. A sheet of safe Rust comes in, and the block he builds
from it reads freed memory. The Checker rises into the bench and stops the
block at `lw`. An AI agent darts in and rebuilds an `-O3` block shorter, and
the bench proves the two equivalent. The camera finds the Lean theorem
engraved on the bench's base. At the end, the Compiler and the agent work side
by side and every block passes the bench, and the word `NoCompiler` opens into
`Not Only Compilers`.

| Time | Shot | Caption |
| --- | --- | --- |
| 0:00–0:08 | `workshop`: the Compiler builds alone; the bench is dark | Compilers build and optimize nearly all machine code. / Why rely only on compilers? |
| 0:08–0:15 | `build_bug`: the Rust sheet, the block, `lw` pulses red | Compilers have soundness bugs. / rustc compiles this safe Rust into a use-after-free. |
| 0:15–0:23 | `gate_reject`: the Checker rises; the capability chip disappears at `dealloc`; red at `lw`; the screen shows `REJECTED` | NoCompiler verifies memory safety on the machine code itself. / The read of freed memory is rejected. |
| 0:23–0:30 | `optimize`: the agent scans the `-O3` block and builds a shorter one; the Compiler squints | AI agents can optimize machine code beyond -O3: up to 62% fewer estimated cycles. |
| 0:30–0:38 | `gate_accept`: both blocks on the bench, `≡`, green | NoCompiler proves each rewrite equivalent to the original. |
| 0:38–0:44 | `lean`: a raking light across the engraved theorem | The checker's soundness is proved in Lean 4. |
| 0:44–0:50 | `together`: both builders; every block through the bench | Compiler, human, or AI agent: verify the machine code that runs. |
| 0:50–0:55 | `endcard`: NoCompiler → Not Only Compilers | nocompiler.dev |

## What is real and what is illustrated

`film/content.py` reads everything that appears as code from the repository at
build time.

- **The bug block** shows the three instructions the pinned nightly emits for
  `borrowck_soundness_bug`, as recorded in
  [`examples/rust-typed/fixtures/borrowck_uaf/README.md`](../../examples/rust-typed/fixtures/borrowck_uaf/README.md).
  The Rust sheet is that fixture's `src/main.rs`; its header names
  rust-lang/rust#160525.
- **The rejection** on the bench screen is the output recorded in the same
  README: `REJECTED …/annotated.s:193: [mem-bounds] no capability provably
  covers the 4-byte access at q2`. The film did not re-run it (the RV64 Rust
  frontend's toolchain is not part of the film build).
- **The `-O3` and AI blocks** are `examples/rel/tflm/rdpot_O3.s` (Clang 15
  `-O3`, 12 instructions) and `rdpot_widened.s` (written by `gpt-6.2-sol`,
  8 instructions). [examples/rel/tflm/README.md](../../examples/rel/tflm/README.md)
  models them at 7.04 and 5.03 cycles on the SiFive U74 (−29%).
- **The equivalence** on the bench screen is a real run, in
  `examples/rel/tflm`, with z3 as the solver:

  ```
  $ L=$(nocompiler equiv link rdpot_O3.s:rounding_divide_by_pot o3)
  $ R=$(nocompiler equiv link rdpot_widened.s:rounding_divide_by_pot ai)
  $ nocompiler equiv check --left $L --right $R --sext a0,a1 --range a1:0:31
  equal by the Rust checker (45 atoms, 54 values, 508.645971ms)
  ```

  The screen also names the Lean theorem `widened_equiv` in
  `examples/rel/tflm/rdpot_Proof.lean`, which states the same equivalence.
- **The engraving** is the statement of `Fn.check_sound` from
  `lean/NoCompiler/Typed/Sound/Main.lean`: a function that passes the checker
  meets its typed contract.
- **The everyday blocks** in shots 1 and 7 are other functions from
  `examples/rel` (`sum`, `alias_l`, `copysum_l`, `diamonds_l`, `sumalign_l`,
  `MultiplyByQuantizedMultiplier`), and the other sheets are C and Rust from
  `examples/`.

Illustrated: the characters, the workshop, the chip that stands for the heap
capability, the scan lines, and the `›` markers and capability line in the
middle of the rejection screen (the checker prints only the final line).
The `<function>: checked` lines on the screen in shot 7 are in the checker's
output format but were not produced by a run.

The shot-4 caption, "up to 62% fewer estimated cycles", is the benchmark's
result for `fix16_sadd` on the SiFive U74 (8.0 → 3.0 cycles, see the README
and the [blog post](../blog/ai-optimize-beyond-o3.md)). The blocks on screen
are the `RoundingDivideByPOT` pair, because its code is in `examples/rel/tflm`.

Changes from the script: the human hands at the start and end are left out
(the sheets come down a chute instead); the issue number moved from the caption
to the Rust sheet's header, and the shot-2 caption is split in two.

## Building

`film/build.sh` runs the whole pipeline.

| Step | File | Output |
| --- | --- | --- |
| Timing | `film/timeline.py` | Shot times, captions and story beats, shared by every step |
| Choreography | `film/story.py` | When sheets land, when the hammer strikes, where each block is |
| Content | `film/content.py` | The code on blocks, sheets, the screen and the engraving, read from the repo |
| Assets | `film/assets.py` | `out/polyhaven/`: CC0 textures and props, every URL and SHA-256 pinned in `film/assets.lock.json` |
| Textures | `film/textures.py` | `out/tex/`: block faces, sheets, the theorem, and the bench screen per frame (Pillow) |
| Characters | `film/robots.py` | The Compiler, the AI agent and the Checker, posed by two-bone IK |
| 3D frames | `film/scene.py` | `out/frames/NNNN.png`. It builds the workshop and drives everything from `update(t)` |
| Soundtrack | `film/audio.py` | `out/soundtrack.wav`: the score and every sound, synthesized |
| Finish | `film/compose.py` | `out/nocompiler-demo.mp4`: lens effects, bloom, grain, captions, the end card, the audio |

```bash
PY=python3.12 film/build.sh --publish   # ~3 h on one A10G; copies the MP4 to media/demo/
blender -b --factory-startup -P film/scene.py -- out --stills 12.8,34.5 --pct 50 --samples 16 --no-blur  # quick 3D stills
python3 film/compose.py out --still 12.8,52                                                               # finished stills
python3 film/contact.py sheet.png out/stills/*.png                                                        # a contact sheet
```

You need Blender 5.x and a Python with `pillow numpy scipy fonttools
imageio-ffmpeg`. The fonts are the site's, Archivo and IBM Plex Mono, fetched
from google/fonts at a pinned commit and checked by SHA-256; DejaVu Sans Mono
fills in the symbols Plex lacks (`∀`, `∃`, `≡`), and `NOC_FILM_SYMBOLS` points
elsewhere if it is not at the Fedora path. `out/` is git-ignored.

## Credits

Everything the film downloads is CC0 (public domain) or OFL.

- Textures from [Poly Haven](https://polyhaven.com): `concrete_floor_worn_001`
  (floor), `factory_brick` (walls), `wood_table_001` (benches and crate),
  `metal_plate` (the inspection bench), `rusty_metal_02` (the Compiler's paint).
- Models from [Poly Haven](https://polyhaven.com): `metal_tool_chest`,
  `steel_frame_shelves_03`, `drill_press_01`, `Barrel_01`, `cardboard_box_01`,
  `caged_hanging_light`.
- Fonts: [Archivo](https://fonts.google.com/specimen/Archivo) and
  [IBM Plex Mono](https://fonts.google.com/specimen/IBM+Plex+Mono) (OFL).

The robots, the conveyor, the inspection bench, the blocks and the room are
built in `scene.py` and `robots.py`.
