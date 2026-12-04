"""Shared timeline for the NoCompiler demo film.

Every other script (textures.py, scene.py, audio.py, compose.py) reads its
timing from here, so a beat moves in one place. Times are in seconds; frames
are 1-based like Blender's. See ../SCRIPT.md for the story.
"""

FPS = 24
W, H = 1920, 1080

# (name, start, end) in seconds. Shots are hard cuts unless compose.py fades.
SHOTS = [
    ("workshop", 0.0, 8.0),       # the Compiler builds every block alone; the bench is empty
    ("build_bug", 8.0, 15.0),     # safe Rust in, a use-after-free block out
    ("gate_reject", 15.0, 23.0),  # the Checker takes the bench and stops the block at `lw`
    ("optimize", 23.0, 30.0),     # the AI agent rebuilds the -O3 block shorter
    ("gate_accept", 30.0, 38.0),  # both blocks on the bench: equivalent, green
    ("lean", 38.0, 44.0),         # the theorem engraved on the bench's base
    ("together", 44.0, 50.0),     # both builders, every block through the bench
    ("endcard", 50.0, 55.0),      # NoCompiler -> Not Only Compilers
]
TOTAL = SHOTS[-1][2]
NFRAMES = round(TOTAL * FPS)

# Lower-third captions: (start, end, text). compose.py fades them in and out.
CAPTIONS = [
    (0.7, 4.1, "Compilers build and optimize nearly all machine code."),
    (4.5, 7.7, "Why rely only on compilers?"),
    (8.5, 11.0, "Compilers have soundness bugs."),
    (11.3, 14.8, "rustc compiles this safe Rust into a use-after-free."),
    (15.5, 19.0, "NoCompiler verifies memory safety on the machine code itself."),
    (19.4, 22.8, "The read of freed memory is rejected."),
    (23.6, 29.7, "AI agents can optimize machine code beyond -O3: up to 62% fewer estimated cycles."),
    (30.6, 37.7, "NoCompiler proves each rewrite equivalent to the original."),
    (38.6, 43.7, "The checker's soundness is proved in Lean 4."),
    (44.5, 49.7, "Compiler, human, or AI agent: verify the machine code that runs."),
]

# Story beats shared by scene.py (motion), textures.py (the bench screen) and audio.py (cues).
BEAT = {
    # shot 1: a block leaves the Compiler's bench every PERIOD seconds
    "period": 2.0,
    # shot 2
    "rust_sheet": 8.4,     # the Rust sheet lands on the bench
    "bug_build": 9.6,      # the Compiler starts hammering the block
    "bug_built": 12.0,     # the block is complete
    "bug_pulse": 12.6,     # the `lw` line pulses red
    "bug_push": 13.6,      # he slides it onto the conveyor
    # shot 3
    "checker_up": 15.2,    # the Checker rises into the bench
    "scan0": 17.3,         # the block is under the arch; the scan starts
    "dealloc": 18.1,       # the scan reaches `call ...dealloc`: the capability disappears
    "reject": 18.9,        # the scan reaches `lw`: rejected
    "turn": 20.2,          # the Compiler turns to look
    "rebuild": 21.4,       # and rebuilds
    # shot 4
    "ai_in": 23.2,         # the AI agent darts in
    "ai_scan": 24.6,       # scans the -O3 block
    "ai_build": 26.0,      # builds the shorter block
    "ai_done": 28.0,
    # shot 5
    "pair_in": 30.2,       # both blocks slide onto the bench
    "pair_scan": 32.0,
    "equiv": 34.2,         # they merge at the equivalence sign
    "accept": 34.8,        # green
    # shot 7: blocks pass the arch every PERIOD2 seconds
    "period2": 1.5,
}


def frame(t):
    """Seconds -> 1-based frame number."""
    return int(round(t * FPS)) + 1


def shot(name):
    for n, a, b in SHOTS:
        if n == name:
            return a, b
    raise KeyError(name)


def shot_at(t):
    for n, a, b in SHOTS:
        if a <= t < b:
            return n
    return SHOTS[-1][0]
