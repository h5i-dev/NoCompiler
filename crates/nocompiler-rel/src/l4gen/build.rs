//! Building and auditing the generated modules: `lake build` of the instance, the import closure, and the diagnosis of a failed build.

use super::*;

/// The library modules (`NoCompiler.*`) the generated modules in `dir` import: the audit's
/// trusted roots (the caller adds the generated modules elaborated before any hand-written one).
pub(crate) fn generated_imports(dir: &Path) -> Vec<String> {
    let mut out = BTreeSet::new();
    if let Ok(rd) = fs::read_dir(dir) {
        for e in rd.flatten() {
            let Ok(text) = fs::read_to_string(e.path()) else {
                continue;
            };
            for l in text.lines() {
                if let Some(m) = l.strip_prefix("import ").map(str::trim)
                    && m.starts_with("NoCompiler.")
                {
                    out.insert(m.to_owned());
                }
            }
        }
    }
    out.into_iter().collect()
}

/// Build a generated L4 instance and audit its theorem (`nocompiler_proof::audit`): the proof
/// counts only when the build succeeds, the audit accepts the theorem in kernel mode (standard
/// axioms only, the generated statement, no elaboration-changing hand-written module), and the
/// input files are unchanged. Fail-closed: every other outcome is an error.
pub(crate) struct ProofBuild<'a> {
    pub(crate) lean: &'a Path,
    pub(crate) lean_dir: &'a Path,
    pub(crate) dir: &'a Path,
    pub(crate) keep: &'a Path,
    pub(crate) module: String,
    pub(crate) theorem: String,
    pub(crate) trusted: Vec<String>,
    pub(crate) untrusted: Vec<String>,
    /// `(role, path, sha256)` of each input the theorem is about; re-hashed after the build.
    pub(crate) artifacts: Vec<(String, PathBuf, String)>,
    pub(crate) tag: &'a str,
}

/// The prefix of an error from a failed build (`reason: build-failed`).
pub(crate) const BUILD_FAILED: &str = "lake build";

/// The prefix of an error from a failed proof audit (`reason: audit-failed`).
pub(crate) const AUDIT_FAILED: &str = "proof audit failed";

impl ProofBuild<'_> {
    pub(crate) fn build_and_audit(&self, report: &mut serde_json::Value) -> Result<(), String> {
        let target = &self.module;
        let generated: Vec<(PathBuf, String)> = fs::read_dir(self.dir)
            .map_err(|e| e.to_string())?
            .flatten()
            .filter(|e| e.path().extension().is_some_and(|x| x == "lean"))
            .map(|e| {
                let p = e.path();
                let h = fs::read(&p).map(|b| sha256_hex(&b)).unwrap_or_default();
                (p, h)
            })
            .collect();
        let nc = Command::new("sh")
            .args(["-c", "command -v nc-lean"])
            .output();
        let mut cmd = if nc.is_ok_and(|o| o.status.success()) {
            let mut c = Command::new("nc-lean");
            c.args(["-t", "5400", "--", "lake", "build", target]);
            c
        } else {
            let mut c = Command::new("lake");
            c.args(["build", target]);
            c
        };
        let out = cmd
            .current_dir(self.lean)
            .output()
            .map_err(|e| e.to_string())?;
        let log = String::from_utf8_lossy(&out.stdout).into_owned()
            + &String::from_utf8_lossy(&out.stderr);
        fs::write(self.keep.join("build.log"), &log).map_err(|e| e.to_string())?;
        if !out.status.success() {
            for d in diagnose(self.dir, &log) {
                eprintln!("{}: {d}", self.tag);
            }
            return Err(format!(
                "{BUILD_FAILED} {target} failed (log: {})",
                self.keep.join("build.log").display()
            ));
        }
        eprintln!("{}: built {target}", self.tag);
        report["built"] = serde_json::json!(true);
        let spec = nocompiler_proof::audit::AuditSpec {
            imports: std::iter::once(target.clone())
                .chain(self.untrusted.iter().cloned())
                .collect(),
            trusted: self.trusted.clone(),
            untrusted: self.untrusted.clone(),
            theorem: Some((self.theorem.clone(), target.clone())),
            expected: None,
        };
        let audit = nocompiler_proof::audit::run_audit(
            self.lean_dir,
            &spec,
            nocompiler_proof::axioms::AxiomPolicy::configured(),
        );
        if let Some(r) = &audit.report {
            report["audit"] = serde_json::json!({
                "theorem": r.theorem,
                "axioms": r.axioms,
                "untrusted_modules": r.untrusted_modules,
                "statement_deps": r.statement_deps,
                "violations": r.violations,
            });
        }
        let axioms = audit.verdict.map_err(|e| format!("{AUDIT_FAILED}: {e}"))?;
        // The generated modules and the inputs are the ones the theorem was built from.
        for (p, h) in &generated {
            if fs::read(p).map(|b| sha256_hex(&b)).ok().as_ref() != Some(h) {
                return Err(format!(
                    "{AUDIT_FAILED}: {} changed during the build",
                    p.display()
                ));
            }
        }
        let mut artifacts = serde_json::Map::new();
        for (role, path, h) in &self.artifacts {
            if fs::read(path).map(|b| sha256_hex(&b)).ok().as_ref() != Some(h) {
                return Err(format!(
                    "{AUDIT_FAILED}: {} changed during verification",
                    path.display()
                ));
            }
            artifacts.insert(
                role.clone(),
                serde_json::json!({"path": path.display().to_string(), "sha256": h}),
            );
        }
        report["axioms"] = serde_json::json!(axioms);
        report["artifacts"] = serde_json::Value::Object(artifacts);
        report["trust"] =
            serde_json::json!(nocompiler_proof::report::Trust::of_axioms(&axioms).as_str());
        report["verified"] = serde_json::json!(true);
        Ok(())
    }
}

/// What a failing generated theorem checks, for the build log's errors in `dir`.
pub(crate) fn diagnose(dir: &Path, log: &str) -> Vec<String> {
    let mut out = Vec::new();
    for l in log.lines() {
        let Some(rest) = l.strip_prefix("error: ") else {
            continue;
        };
        let Some((file, pos)) = rest.split_once(".lean:") else {
            continue;
        };
        let module = file.rsplit('/').next().unwrap_or(file);
        let line: usize = pos
            .split(':')
            .next()
            .and_then(|n| n.parse().ok())
            .unwrap_or(0);
        let src = fs::read_to_string(dir.join(format!("{module}.lean"))).unwrap_or_default();
        let thm = src
            .lines()
            .take(line)
            .filter_map(|x| {
                x.strip_prefix("theorem ")
                    .and_then(|t| t.split_whitespace().next())
            })
            .last()
            .unwrap_or("?");
        let what = match (module, thm.trim_end_matches(|c: char| c.is_ascii_digit())) {
            ("RegionOk", "left_ok" | "left_leaf") => "the original's typed check of the region",
            ("RegionOk", "right_ok") => "the candidate's typed check",
            ("RegionOk", "rel_ok") => "the region certificate (rel check)",
            ("RegionOk", "sig_ok") => "the signatures: precondition, weaker, memory-free candidate",
            ("Parsed", _) => "the ELF header parse differs from the generated `elfL`",
            ("Elf", "bindL" | "bindR") => "the region words in the code images",
            ("Elf", "noFp_ok") => "the candidate has an entry capability or a stack frame (noFpR)",
            ("Elf", _) => "an image fact (generator bug: please report)",
            ("Cfi", "walk_") => {
                "a static successor (jump, branch, fall-through) of an instruction outside the region lies in it, in this chunk of file offsets"
            }
            ("Cfi", "atEntry") => "the ELF entry point lies in the region",
            ("Hyps", "calls_all") => {
                "a call site is not a 4-byte `jalr ra` with an aligned return address outside the region"
            }
            ("Hyps", "region_scan") => {
                "a region instruction writes ra or sp, is a call, an ecall or a jump other than `ret`, or leaves word alignment"
            }
            ("Hyps", "free_ok") => "the signature has facts, capabilities or a stack (freePre)",
            ("Hyps", "noEcall_scan") => "a halfword of the region fetches as ecall",
            ("Addr", "text_") => {
                "an auipc/lui pair in this chunk may materialize the entry (address taken)"
            }
            ("Addr", "data_") => {
                "a 4-byte value equal to the entry in this chunk of file offsets (address taken)"
            }
            _ => "",
        };
        out.push(format!(
            "{module}.{thm} (line {line}) failed{}{what}",
            if what.is_empty() { "" } else { ": " }
        ));
    }
    out.dedup();
    out
}
