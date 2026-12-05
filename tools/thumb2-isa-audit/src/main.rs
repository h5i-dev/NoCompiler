mod decode_audit;
mod diff_exec;
mod elf;
mod lean;

use std::env;
use std::path::PathBuf;

use crate::lean::LeanRunner;

fn main() {
    let args: Vec<String> = env::args().collect();
    let mode = args.get(1).map(|s| s.as_str()).unwrap_or("all");
    let lean_bin = args
        .get(2)
        .map(PathBuf::from)
        .unwrap_or_else(|| PathBuf::from("lean/.lake/build/bin/armv7emaudit"));

    let mut runner = LeanRunner::spawn(&lean_bin).unwrap_or_else(|e| {
        eprintln!("Error spawning Lean runner: {e}");
        std::process::exit(1);
    });

    let res = match mode {
        "decode" => decode_audit::run_decode_audit(&mut runner),
        "diff" => diff_exec::run_diff_exec(&mut runner),
        "all" => decode_audit::run_decode_audit(&mut runner)
            .and_then(|_| diff_exec::run_diff_exec(&mut runner)),
        other => Err(format!("unknown mode `{other}` (use decode | diff | all)")),
    };

    if let Err(e) = res {
        eprintln!("Audit failed: {e}");
        std::process::exit(1);
    }
}
