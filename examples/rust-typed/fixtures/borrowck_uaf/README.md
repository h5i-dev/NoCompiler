# A use after free that rustc accepts

rustc issue [rust-lang/rust#160525](https://github.com/rust-lang/rust/issues/160525)
("ConstantIndex and Index not flagged as potential aliases", `I-unsound`, open as of
2026-12-04) is a borrow-checker soundness bug. In this example, rustc does not see that the
moved place `arr[0]` (a `ConstantIndex`) can be the same element as the later runtime index
`arr[0][i]`. It therefore accepts this code, which reads a freed `Box`:

```rust
let mut arr = [[Box::new(value)]];
let alias = &mut arr[0][{ let [row] = arr; drop(row); 0 }];
**alias
```

The pinned nightly (`nightly-2026-09-17`) compiles it to:

```asm
sw    s0, 0(a0)       # Box::new(value)
call  ...dealloc      # drop(row)
lw    a0, 0(s1)       # **alias: reads the freed allocation
```

NoCompiler does not trust rustc's borrow checker. It checks the linked machine code, so it
rejects the read:

```sh
nocompiler compile \
    --manifest-path examples/rust-typed/fixtures/borrowck_uaf/Cargo.toml \
    --bin borrowck_uaf \
    --function borrowck_soundness_bug \
    --function borrowck_control \
    -o /tmp/borrowck_uaf
```

```
borrowck_control: checked (5 queries, ...)
borrowck_soundness_bug: REJECTED .../annotated.s:193: [mem-bounds] no capability provably covers the 4-byte access at q2
```

The exit code is 1. The `dealloc` call consumes the heap capability for the box, so no
capability covers the following `lw`. `borrowck_control` has the same shape but borrows
`&arr` instead of moving it. The box is still live, so the function is checked. This shows
that the rejection is caused by the use after free, not by an unsupported feature.

The issue's original version calls `println!` and needs `std`. This fixture is the same code
as a `no_std` function for the RV64 Rust frontend, with the probe allocator from
[`global_alloc_probe`](../global_alloc_probe).
