//! New-segment placement end to end: `verify caller_note.elf:inc3 inc3_huge.s`. The 100-byte
//! candidate fits neither `inc3`'s slot nor any unused text, so the tool turns the file's
//! `PT_NOTE` header into an executable `PT_LOAD` for it, and the whole-program theorem keeps
//! H-phdr as an `environment` hypothesis. Heavy (one L4 Lean build): runs only with
//! `NOCOMPILER_LEAN_TESTS=1` and the Lean library built (`lake build NoCompiler`).

use std::path::PathBuf;
use std::process::Command;

use serde_json::Value;

fn root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../..")
}

fn enabled() -> bool {
    if std::env::var("NOCOMPILER_LEAN_TESTS").as_deref() != Ok("1") {
        eprintln!("SKIPPED: set NOCOMPILER_LEAN_TESTS=1 (heavy: one L4 Lean build)");
        return false;
    }
    for f in [
        "tests/fixtures/l4gen/caller_note.elf",
        "tests/fixtures/l4gen/inc3_huge.s",
        "lean/.lake/build/lib/lean/NoCompiler.olean",
    ] {
        assert!(
            root().join(f).is_file(),
            "NOCOMPILER_LEAN_TESTS=1 but {f} is missing (build the Lean library first)"
        );
    }
    true
}

/// Remove the generated modules.
struct Cleanup(PathBuf);

impl Drop for Cleanup {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

#[test]
fn candidate_in_a_new_segment_is_verified() {
    if !enabled() {
        return;
    }
    let name = "NewSegTest";
    let _clean = Cleanup(root().join(format!("lean/L4Gen/{name}")));
    let keep = tempfile::tempdir().unwrap();
    let out = Command::new(env!("CARGO_BIN_EXE_nocompiler-rel"))
        .current_dir(root())
        .args([
            "prove",
            "tests/fixtures/l4gen/caller_note.elf",
            "tests/fixtures/l4gen/inc3_huge.s",
            "--function",
            "inc3",
            "--name",
            name,
            "--overwrite",
            "--lean-dir",
            "lean",
            "--keep",
        ])
        .arg(keep.path())
        .output()
        .unwrap();
    let stdout = String::from_utf8_lossy(&out.stdout);
    let first = stdout
        .lines()
        .find(|l| l.starts_with('{'))
        .unwrap_or_default();
    let v: Value = serde_json::from_str(first.trim()).unwrap_or_else(|_| {
        panic!(
            "no JSON report:\n{stdout}\n{}",
            String::from_utf8_lossy(&out.stderr)
        )
    });
    assert_eq!(out.status.code(), Some(0), "{v}");
    assert_eq!(v["status"], "proved", "{v}");
    assert_eq!(v["verified"], true, "{v}");
    let pl = &v["placement"];
    assert_eq!(pl["kind"], "new-segment", "{v}");
    assert_eq!(pl["segment"]["replaces"], "PT_NOTE", "{v}");
    // the new segment lies past every old one, page-aligned
    let vaddr = u64::from_str_radix(
        pl["segment"]["vaddr"]
            .as_str()
            .unwrap()
            .trim_start_matches("0x"),
        16,
    )
    .unwrap();
    assert_eq!(vaddr % 0x1000, 0, "{v}");
    // H-phdr is kept, as an environment hypothesis
    let hphdr = v["assumptions"]
        .as_array()
        .unwrap()
        .iter()
        .find(|a| a["name"] == "hphdr")
        .unwrap_or_else(|| panic!("no hphdr assumption: {v}"));
    assert_eq!(hphdr["kind"], "environment", "{v}");
}
