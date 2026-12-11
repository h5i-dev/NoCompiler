//! Generate and check a relocatable ELF replay bundle.
use crate::segment::{SegmentArgs, lean_name};
use clap::{Args, Command, FromArgMatches};
use nocompiler_proof::{
    axioms::{AxiomPolicy, Evidence, axiom_command},
    lean_runtime::{self, Extra, Limits, Mode},
};
use sha2::{Digest, Sha256};
use std::{
    collections::{BTreeMap, BTreeSet},
    ffi::OsString,
    fs,
    path::{Path, PathBuf},
    process::ExitCode,
};

#[derive(Args)]
pub struct ReplayArgs {
    /// Final linked ELF. Its bytes are copied into the bundle.
    #[arg(long, required_unless_present = "recheck", conflicts_with = "recheck")]
    elf: Option<PathBuf>,
    /// Plan name and executable virtual range, in composition order.
    #[arg(
        long,
        value_name = "PLAN:START:SIZE",
        required_unless_present = "recheck",
        conflicts_with = "recheck"
    )]
    range: Vec<String>,
    #[arg(long, value_name = "PLAN:PC", requires = "elf")]
    entry: Vec<String>,
    #[arg(long, value_name = "PLAN:PC:VISITS", requires = "elf")]
    cut: Vec<String>,
    #[arg(long, value_name = "PLAN:TERM", requires = "elf")]
    seed: Vec<String>,
    #[arg(long, value_name = "PLAN:STEPS", requires = "elf")]
    fuel: Vec<String>,
    #[arg(long, value_name = "PLAN:PC:BOOL", requires = "elf")]
    choose: Vec<String>,
    #[arg(long, value_name = "PLAN:MODULE[:NAMESPACE]", requires = "elf")]
    hand_witnesses: Vec<String>,
    #[arg(long, value_name = "PLAN", requires = "elf")]
    auto_witnesses: Vec<String>,
    #[arg(long, value_name = "PLAN", requires = "elf")]
    arithmetic: Vec<String>,
    #[arg(long, value_name = "PLAN", requires = "elf")]
    resolve_loads: Vec<String>,
    #[arg(long, value_name = "PLAN", requires = "elf")]
    prune_constants: Vec<String>,
    /// Lean source and its ReplayWorkflow.Contract declaration for two plans.
    #[arg(long, value_name = "FILE:DECL", requires = "elf")]
    contract: Option<String>,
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

fn args_for(
    opts: &[String],
    flag: &str,
    plans: &mut BTreeMap<String, Vec<String>>,
) -> Result<(), String> {
    for opt in opts {
        let (name, value) = opt
            .split_once(':')
            .ok_or_else(|| format!("{flag}: expected PLAN:VALUE"))?;
        let args = plans
            .get_mut(name)
            .ok_or_else(|| format!("{flag}: unknown plan {name}"))?;
        args.extend([flag.to_owned(), value.to_owned()]);
    }
    Ok(())
}

impl ReplayArgs {
    fn generate(&self, dir: &Path, elf: &Path) -> Result<(), String> {
        let mut names = Vec::new();
        let mut plans = BTreeMap::new();
        let image = dir.join("image.elf");
        let image_text = image.to_str().ok_or("the bundle path must be UTF-8")?;
        for range in &self.range {
            let (name, extent) = range
                .split_once(':')
                .ok_or("--range: expected PLAN:START:SIZE")?;
            lean_name(name)?;
            if name.contains('.') || name.starts_with("Replay") {
                return Err(
                    "--range: use a simple Lean identifier without the Replay prefix".into(),
                );
            }
            let args = vec![
                "segment".into(),
                "--image".into(),
                format!("{image_text}:{extent}"),
                "--namespace".into(),
                name.into(),
                "--emit-lean".into(),
                "unused.lean".into(),
            ];
            if plans.insert(name.to_owned(), args).is_some() {
                return Err(format!("duplicate plan {name}"));
            }
            names.push(name);
        }
        for (opts, flag) in [
            (&self.entry, "--entry"),
            (&self.cut, "--cut"),
            (&self.seed, "--seed"),
            (&self.fuel, "--fuel"),
            (&self.choose, "--choose"),
            (&self.hand_witnesses, "--hand-witnesses"),
        ] {
            args_for(opts, flag, &mut plans)?;
        }
        for (opts, flag) in [
            (&self.auto_witnesses, "--auto-witnesses"),
            (&self.arithmetic, "--arithmetic"),
            (&self.resolve_loads, "--resolve-loads"),
            (&self.prune_constants, "--prune-constants"),
        ] {
            for name in opts {
                plans
                    .get_mut(name)
                    .ok_or_else(|| format!("{flag}: unknown plan {name}"))?
                    .push(flag.to_owned());
            }
        }
        let contract = if let Some(reference) = &self.contract {
            if names.len() != 2 {
                return Err("--contract requires exactly two ranges, prefix then suffix".into());
            }
            let (source, decl) = reference
                .rsplit_once(':')
                .ok_or("--contract: expected FILE:DECL")?;
            lean_name(decl)?;
            Some((
                fs::read(source).map_err(|e| format!("contract source {source}: {e}"))?,
                decl,
            ))
        } else {
            None
        };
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
                "import NoCompiler.Rel.Composition.ReplayWorkflow\nopen NoCompiler.Rel.ReplaceMixedElf\nnamespace ReplayImage\nnoncomputable def tree : PTree {depth} := file_tree \"image.elf\" {depth}\ndef size : Nat := file_size \"image.elf\"\nnoncomputable def read (i : Nat) : Option UInt8 := if i < size then getP {depth} tree i else none\nend ReplayImage\n"
            ),
        )?;

        let mut imports = BTreeSet::new();
        let mut body = String::new();
        for name in &names {
            let args = SegmentArgs::augment_args(Command::new("segment"))
                .try_get_matches_from(&plans[*name])
                .map_err(|e| format!("plan {name}: {e}"))?;
            let plan =
                SegmentArgs::from_arg_matches(&args).map_err(|e| format!("plan {name}: {e}"))?;
            eprintln!("replay: producing plan {name}");
            let source = plan.render(true).map_err(|e| format!("plan {name}: {e}"))?;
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
        verified.push_str("namespace ReplayVerified\nopen NoCompiler NoCompiler.Rel\n");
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
                "noncomputable def bridge : ReplayWorkflow.Contract {}.plan {}.plan := {}\n",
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
