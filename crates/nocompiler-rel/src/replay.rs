//! Generate and check a relocatable ELF replay bundle.
use crate::segment::{PlanArgs, PlanCode, ReplayPlan, generate_segment, lean_name, read_plans};
use clap::Args;
use nocompiler_proof::{
    axioms::{AxiomPolicy, Evidence, axiom_command},
    lean_runtime::{self, Extra, Limits, Mode},
};
use sha2::{Digest, Sha256};
use std::{
    collections::BTreeSet,
    ffi::OsString,
    fs,
    path::{Path, PathBuf},
    process::ExitCode,
};

/// `cert replay`: a replay bundle for a linked RV64 ELF, generated and checked in Lean.
#[derive(Args)]
pub struct ReplayArgs {
    /// Final linked ELF. Its bytes are copied into the bundle.
    #[arg(long, required_unless_present = "recheck", conflicts_with = "recheck")]
    elf: Option<PathBuf>,
    /// The plans, in composition order (TOML: `[[plan]]` tables with `name`, `range =
    /// "START:SIZE"`, and optionally `entry`, `cuts = ["PC:VISITS"]`, `fuel`, `seeds`,
    /// `choose = ["PC:BOOL"]`, `hand_witnesses`, `auto_witnesses`, `arithmetic`,
    /// `resolve_loads`, `prune_constants`; a top-level `contract = "FILE:DECL"` for two plans).
    #[arg(
        long,
        value_name = "FILE.toml",
        requires = "elf",
        conflicts_with = "range"
    )]
    plans: Option<PathBuf>,
    /// One plan: its executable virtual range in the ELF.
    #[arg(long, value_name = "START:SIZE", requires = "elf")]
    range: Option<String>,
    /// The name of the one plan (`--range`).
    #[arg(long, default_value = "Segment", requires = "range")]
    name: String,
    #[command(flatten)]
    plan: PlanArgs,
    /// New bundle directory, or an existing one with --recheck.
    #[arg(long)]
    out: PathBuf,
    /// Recheck the saved schedule against the saved ELF, without regenerating.
    #[arg(long)]
    recheck: bool,
    /// Lean project with compiled imports (defaults to the NoCompiler project).
    #[arg(long)]
    lean_dir: Option<PathBuf>,
    /// Per-module verification time limit, in seconds.
    #[arg(long, default_value_t = 120, value_parser = clap::value_parser!(u64).range(1..))]
    timeout: u64,
    /// Per-module Lean memory limit.
    #[arg(long, default_value = "4G")]
    mem: String,
}

fn file_error(path: &Path, error: std::io::Error) -> String {
    format!("{}: {error}", path.display())
}

fn write(dir: &Path, file: &str, contents: impl AsRef<[u8]>) -> Result<(), String> {
    let path = dir.join(file);
    fs::write(&path, contents).map_err(|error| file_error(&path, error))
}

impl ReplayArgs {
    /// The plans and the contract reference: from `--plans`, or the one `--range` plan.
    fn plans(&self, image: &str) -> Result<(Vec<ReplayPlan>, Option<String>), String> {
        match (&self.plans, &self.range) {
            (Some(file), _) => {
                if self.plan.is_set() {
                    return Err("with --plans, give the schedule and options in the file".into());
                }
                read_plans(file, image)
            }
            (None, Some(range)) => Ok((
                vec![self.plan.plan(
                    self.name.clone(),
                    PlanCode::Image(format!("{image}:{range}")),
                )],
                None,
            )),
            (None, None) => Err("give --range START:SIZE or --plans FILE.toml".into()),
        }
    }

    fn generate(&self, dir: &Path, elf: &Path) -> Result<(), String> {
        let image = dir.join("image.elf");
        let image_text = image.to_str().ok_or("the bundle path must be UTF-8")?;
        let (plans, contract) = self.plans(image_text)?;
        let mut names = BTreeSet::new();
        for plan in &plans {
            let name = &plan.namespace;
            lean_name(name)?;
            if name.contains('.') || name.starts_with("Replay") {
                return Err(format!(
                    "plan {name}: use a simple Lean identifier without the Replay prefix"
                ));
            }
            if !names.insert(name) {
                return Err(format!("duplicate plan {name}"));
            }
        }
        let contract = if let Some(reference) = &contract {
            if plans.len() != 2 {
                return Err("a contract requires exactly two plans, prefix then suffix".into());
            }
            let (source, decl) = reference
                .rsplit_once(':')
                .ok_or("contract: expected FILE:DECL")?;
            lean_name(decl)?;
            Some((
                fs::read(source).map_err(|e| format!("contract source {source}: {e}"))?,
                decl,
            ))
        } else {
            None
        };
        let names: Vec<&str> = plans.iter().map(|p| p.namespace.as_str()).collect();
        let bytes = fs::read(elf).map_err(|error| file_error(elf, error))?;
        if bytes.is_empty() {
            return Err("ELF input is empty".into());
        }
        fs::create_dir(dir).map_err(|error| file_error(dir, error))?;
        write(dir, "image.elf", &bytes)?;
        let depth = bytes.len().div_ceil(8).next_power_of_two().ilog2();
        write(
            dir,
            "ReplayImage.lean",
            format!(
                "import NoCompiler.ISA.RV64.Rel.Composition.Replay.Workflow\nopen NoCompiler.Deployment.RV64.Elf\nnamespace ReplayImage\nnoncomputable def tree : PTree {depth} := file_tree \"image.elf\" {depth}\ndef size : Nat := file_size \"image.elf\"\nnoncomputable def read (i : Nat) : Option UInt8 := if i < size then getP {depth} tree i else none\nend ReplayImage\n"
            ),
        )?;

        let mut imports = BTreeSet::new();
        let mut body = String::new();
        for plan in &plans {
            let name = &plan.namespace;
            eprintln!("replay: producing plan {name}");
            let source = generate_segment(plan, true).map_err(|e| format!("plan {name}: {e}"))?;
            for line in source.lines() {
                if line.starts_with("import ") {
                    imports.insert(line.to_owned());
                } else {
                    body.push_str(line);
                    body.push('\n');
                }
            }
        }
        write(
            dir,
            "ReplayPlans.lean",
            format!(
                "{}\n{body}",
                imports.into_iter().collect::<Vec<_>>().join("\n")
            ),
        )?;

        let mut verified = String::from("import Lean\nimport ReplayPlans\n");
        if contract.is_some() {
            verified.push_str("import ReplayContract\n");
        }
        verified.push_str(
            "namespace ReplayVerified\nopen NoCompiler NoCompiler.ISA.RV64 NoCompiler.Rel NoCompiler.ISA.RV64.Rel\n",
        );
        let mut evidence = names
            .iter()
            .map(|name| format!("{name}.certified"))
            .collect::<Vec<_>>();
        let mut claims = names
            .iter()
            .map(|name| format!("{name}.plan.CertifiedAt ReplayImage.size ReplayImage.read"))
            .collect::<Vec<_>>();
        if let Some((source, decl)) = contract {
            write(dir, "ReplayContract.lean", source)?;
            verified.push_str(&format!(
                "noncomputable def bridge : NoCompiler.ISA.RV64.Rel.Composition.ReplayWorkflow.Contract {}.plan {}.plan := {}\n",
                names[0], names[1], decl
            ));
            verified.push_str(
                "theorem image : replayElfBound ReplayImage.size ReplayImage.read bridge.full = true := by\n  first | decide +kernel | fail \"summary image binding: enclosing code does not match the ELF\"\ntheorem run (i : bridge.Inputs) : ReplayPrefix bridge.full bridge.domain (bridge.start i) (bridge.post i) :=\n  fun run => bridge.sound i run\n"
            );
            evidence.push("image".into());
            evidence.push("(@run)".into());
            claims.push(
                "(replayElfBound ReplayImage.size ReplayImage.read bridge.full = true)".into(),
            );
            claims.push("(∀ i : bridge.Inputs, ReplayPrefix bridge.full bridge.domain (bridge.start i) (bridge.post i))".into());
        }
        let evidence = evidence
            .into_iter()
            .reduce(|a, b| format!("(And.intro {a} {b})"))
            .ok_or("no plans")?;
        let claim = claims
            .into_iter()
            .reduce(|a, b| format!("({a} ∧ {b})"))
            .ok_or("no plans")?;
        verified.push_str(&format!(
            "theorem evidence : {claim} := {evidence}\nend ReplayVerified\n"
        ));
        verified.push_str(&axiom_command("ReplayVerified.evidence"));
        write(dir, "ReplayVerified.lean", verified)?;
        write(
            dir,
            "image.sha256",
            format!("{:x}  image.elf\n", Sha256::digest(bytes)),
        )?;
        Ok(())
    }

    fn verify(&self, dir: &Path) -> Result<(), String> {
        let project = self.lean_dir.clone().unwrap_or_else(crate::cli::lean_dir);
        let limits = Limits {
            wall_secs: Some(self.timeout),
            memory: Some(&self.mem),
            peak_memory: true,
            ..Default::default()
        };
        let accepted = dir.join("ReplayVerified.olean");
        let pending = dir.join("ReplayVerified.pending.olean");
        for path in [&accepted, &pending] {
            match fs::remove_file(path) {
                Ok(()) => (),
                Err(error) if error.kind() == std::io::ErrorKind::NotFound => (),
                Err(error) => return Err(file_error(path, error)),
            }
        }
        let mut modules = vec![
            ("ReplayImage", "ELF input"),
            ("ReplayPlans", "ELF bindings and schedules"),
        ];
        if dir.join("ReplayContract.lean").is_file() {
            modules.push(("ReplayContract", "caller and summary contract"));
        }
        modules.push(("ReplayVerified", "composition and transitive axiom audit"));
        for (module, phase) in modules {
            let source = dir.join(format!("{module}.lean"));
            let mut root = OsString::from("--root=");
            root.push(dir);
            let output = if module == "ReplayVerified" {
                pending.clone()
            } else {
                dir.join(format!("{module}.olean"))
            };
            let extra = Extra {
                lean_path: Some(dir.to_owned()),
                lean_args: vec![
                    root,
                    "-j1".into(),
                    "-DmaxHeartbeats=3500000".into(),
                    "-o".into(),
                    output.into_os_string(),
                ],
            };
            let run = lean_runtime::run_with(&project, &source, Mode::Env, limits, &extra);
            write(dir, &format!("{module}.log"), &run.out)?;
            if !run.success() {
                return Err(format!(
                    "{phase}: {:?}: {} (see {module}.log)",
                    run.completion,
                    run.diagnostic()
                ));
            }
            if module == "ReplayVerified" {
                let audit = Evidence {
                    theorem: "ReplayVerified.evidence",
                    policy: AxiomPolicy::Kernel,
                };
                let axioms = audit
                    .report(&run)
                    .ok_or("composition: missing transitive axiom report")?;
                let extra = audit.policy.unexpected(&axioms);
                if !extra.is_empty() {
                    return Err(format!("axiom audit rejected: {}", extra.join(", ")));
                }
                eprintln!("replay: kernel audit [{}]", axioms.join(", "));
            }
            eprintln!("replay: {phase} checked in {:.2}s", run.secs);
        }
        let image = dir.join("image.elf");
        let data = fs::read(&image).map_err(|e| file_error(&image, e))?;
        let digest = dir.join("image.sha256");
        let expected = fs::read_to_string(&digest).map_err(|e| file_error(&digest, e))?;
        if expected != format!("{:x}  image.elf\n", Sha256::digest(data)) {
            return Err("ELF snapshot digest differs from the saved bundle".into());
        }
        fs::rename(&pending, &accepted).map_err(|e| file_error(&accepted, e))
    }

    pub fn run(self) -> ExitCode {
        let result = (|| {
            if !lean_runtime::memory_bytes(&self.mem).is_some_and(|size| size > 0) {
                return Err("invalid --mem limit".into());
            }
            if self.recheck && self.plan.is_set() {
                return Err("--recheck uses the saved schedule; give no plan options".into());
            }
            let dir = std::path::absolute(&self.out).map_err(|e| e.to_string())?;
            if let Some(elf) = &self.elf {
                self.generate(&dir, elf)
                    .map_err(|e| format!("generation: {e}"))?;
            }
            self.verify(&dir)?;
            println!("verified replay bundle: {}", dir.display());
            Ok::<_, String>(())
        })();
        match result {
            Ok(()) => ExitCode::SUCCESS,
            Err(error) => {
                eprintln!("replay: {error}");
                ExitCode::from(3)
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use clap::Parser;

    #[derive(Parser)]
    struct T {
        #[command(flatten)]
        a: ReplayArgs,
    }

    fn plans(args: &str, file: Option<&str>) -> Result<Vec<ReplayPlan>, String> {
        let dir = tempfile::tempdir().unwrap();
        let mut line = format!("t --elf e --out o {args}");
        if let Some(text) = file {
            let path = dir.path().join("p.toml");
            fs::write(&path, text).unwrap();
            line += &format!(" --plans {}", path.display());
        }
        let t = T::try_parse_from(line.split_whitespace()).map_err(|e| e.to_string())?;
        t.a.plans("img").map(|(p, _)| p)
    }

    #[test]
    fn plans_are_typed_from_flags_or_a_file() {
        let one = plans("--range 0x100:8 --name Leaf --cut 0x104:1 --fuel 9", None).unwrap();
        assert!(matches!(&one[0].code, PlanCode::Image(r) if r == "img:0x100:8"));
        assert_eq!((one[0].namespace.as_str(), one[0].fuel), ("Leaf", 9));
        assert_eq!(one[0].cuts, [(0x104, 1)]);
        let two = plans(
            "",
            Some(
                "contract = \"c.lean:C\"\n[[plan]]\nname = \"A\"\nrange = \"0x10:4\"\n\
                 cuts = [\"0x10:1\"]\nfuel = 1\n[[plan]]\nname = \"B\"\nrange = \"0x14:8\"\n\
                 choose = [\"0x18:false\"]\nseeds = [\"ld(M0, sp - 32) == 0\"]\n",
            ),
        )
        .unwrap();
        assert_eq!(two.len(), 2);
        assert_eq!(two[1].choices, [(0x18, false)]);
        assert_eq!(two[1].fuel, crate::segment::DEFAULT_FUEL);
        // per-plan options belong in the file; unknown keys and bad values are errors
        assert!(
            plans(
                "--fuel 3",
                Some("[[plan]]\nname = \"A\"\nrange = \"0:4\"\n")
            )
            .is_err()
        );
        assert!(
            plans(
                "",
                Some("[[plan]]\nname = \"A\"\nrange = \"0:4\"\nfule = 3\n")
            )
            .is_err()
        );
        assert!(
            plans(
                "",
                Some("[[plan]]\nname = \"A\"\nrange = \"0:4\"\ncuts = [\"3:1\"]\n")
            )
            .is_err()
        );
        assert!(plans("--range 0:4 --plans x", None).is_err());
        assert!(plans("", None).is_err());
    }
}
