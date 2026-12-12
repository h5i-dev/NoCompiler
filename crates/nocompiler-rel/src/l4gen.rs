//! `nocompiler-rel l4`: the L4 theorem instance for replacing one function of a static RV64 ELF
//! in place (docs/specification/replacement.md).
//!
//! From `ORIG.elf:START:END` and a typed candidate `CAND.s[:FUNCTION]`, it
//! 1. reads the ELF (static `ET_EXEC`, RV64, no relocation sections, no `PT_DYNAMIC`/`PT_INTERP`),
//!    finds the executable LOAD segment holding the region, and disassembles the region's words
//!    into typed assembly (the candidate's `#:` signature, labels for in-region targets);
//! 2. proves the region pair with `nocompiler-rel prove … --outs <all 31> --zone 0 --infer lean
//!    --kernel`, both sides linked at `START` (an `LD_LLD` wrapper adds `-Ttext=START`);
//! 3. finds the call sites (`auipc ra` + `jalr ra` targeting `START`) and prechecks the scans the
//!    kernel will decide (static jumps into the region, the address-taken scan);
//! 4. writes the Lean modules `L4Gen.<NAME>.{Region, RegionOk, Elf, Parsed, Cfi, Hyps, Addr,
//!    Main}` (a linear import chain, so a build stays sequential); `Main.l4_contracts` is the L4
//!    theorem under the input contracts and the environment assumption only;
//! 5. with `--build`, builds them (through `nc-lean` when it is on `PATH`).

use std::collections::BTreeSet;
use std::fmt::Write as _;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, ExitCode};

mod a64;
pub(crate) mod addr_origins;
pub(crate) mod assumptions;
mod continuations;
mod deadstack;
mod deadx;
pub(crate) mod export;
pub(crate) mod fnmask;
pub(crate) mod isa;
pub(crate) mod place;
mod rv64;
/// Text bytes per kernel walk (`walkT`) of the control-flow and immediate-pair scans. A walk's
/// memory grows with its chunk: 0xc000 bytes peaked at 8.8 GB (Person.Addr, benchmarks/optimization/person), 0x3000
/// stays under 3 GB.
const TEXT_CHUNK: u64 = 0x3000;
/// File bytes per kernel walk of the data scan (0x20000 bytes: 4.5 GB; 0x10000 about half).
const DATA_CHUNK: u64 = 0x10000;

#[derive(clap::Args, Default)]
pub struct L4Args {
    /// The original static RV64 ELF and the replaced region: hex addresses (END exclusive), or a
    /// function symbol of the ELF's `.symtab`.
    #[arg(value_name = "ORIG.elf:START:END | ORIG.elf:FUNC")]
    pub(crate) region: String,
    /// The candidate: typed assembly with a `#:` signature header.
    #[arg(value_name = "CAND.s[:FUNCTION]")]
    pub(crate) cand: String,
    /// Annotated assembly for the original region, with the same function name as the candidate.
    /// Its linked words must match the original ELF region.
    #[arg(long)]
    pub(crate) original_asm: Option<PathBuf>,
    /// Independently linked candidate at the original region address, with shared ELF context.
    #[arg(long)]
    pub(crate) linked_candidate: Option<PathBuf>,
    /// Module name: the modules are `L4Gen.<NAME>.*` (an identifier starting with a capital).
    #[arg(long)]
    pub(crate) name: String,
    /// The Lean project directory.
    #[arg(long, default_value = "lean")]
    pub(crate) lean: PathBuf,
    /// Work directory: the disassembled original, the prove artifacts, the candidate ELF.
    #[arg(long)]
    pub(crate) keep: Option<PathBuf>,
    /// Proposer for the region certificate. Lean always checks the resulting certificate.
    #[arg(long, default_value = "lean", value_parser = ["lean", "rust"])]
    pub(crate) infer: String,
    /// Use a supplied region cut certificate instead of inferring one.
    #[arg(long)]
    pub(crate) cert: Option<PathBuf>,
    /// Build the generated modules (`lake build L4Gen.<NAME>.Main`, through `nc-lean` if found).
    #[arg(long)]
    pub(crate) build: bool,
    /// Write the modules even if a precheck of a kernel scan fails.
    #[arg(long)]
    pub(crate) force: bool,
    /// Replace an existing `L4Gen/<NAME>` directory.
    #[arg(long)]
    pub(crate) overwrite: bool,
    /// A hand-written region proof `(module, theorem)` in place of the checker's certificate:
    /// `theorem : ∀ T, RegionEqV R.codeL R.codeR (regionDL R.fnL []) R.fnL.entry
    /// (sigPreRdV R.fnL R.fnR T) Elf.obsV` (Rel/ReplaceMixedDead; the module imports
    /// `L4Gen.<NAME>.Region`). Wired to a CLI flag by the caller.
    #[arg(skip)]
    pub region_proof: Option<(String, String)>,
    /// A hand-written region proof `MODULE:THEOREM` in place of the checker's certificate (sets
    /// `region_proof`): the module imports `L4Gen.<NAME>.Region` (written first by `proof export
    /// ORIG.elf:FUNC CAND.s --name NAME`) and the theorem states `proof export`'s
    /// `Obligation.region_obligation`.
    #[arg(long = "region-proof", value_name = "MODULE:THEOREM")]
    pub(crate) region_proof_arg: Option<String>,
    /// Export only (`proof export ORIG.elf:FUNC CAND.s`): write the region's definitions
    /// (`Region`) and the region equivalence a hand-written proof must give (`Obligation`),
    /// whatever the checkers say; no other module, no build.
    #[arg(skip)]
    pub export_only: bool,
    /// With `export_only`: write one Lean file here (`nocompiler export … -o FILE`,
    /// `l4gen/export.rs`) instead of the `L4Gen.<NAME>` modules.
    #[arg(skip)]
    pub export_file: Option<PathBuf>,
    /// The namespace of `export_file`.
    #[arg(skip)]
    pub export_ns: String,
    /// The region's stack zone: the bytes below the entry `sp` the candidate may leave different
    /// (`prove --zone N`). With `N > 0` they are followed after the region by the stack map
    /// (`Replacement/Mixed/DeadStackScan`, `stackOk`) until the original program overwrites
    /// them, under the obligations H-retsp and H-deadstack.
    #[arg(long, default_value_t = 0)]
    pub(crate) stack_zone: u64,
    /// Candidate indirect call edge SOURCE:ENTRY (hex). The caller must prove coverage in Lean.
    /// Used for RV64 hot-patch placement with a stack zone.
    #[arg(long = "indirect-call", value_parser = continuations::parse_edge)]
    pub(crate) indirect_calls: Vec<(u64, u64)>,
    /// The registers that may differ after the region (comma-separated ABI names), for the dead
    /// maps' walks; default: the caller-saved registers but the candidate's results. A smaller
    /// set needs the region's certificate (or hand proof) to observe the others.
    #[arg(long, hide = true, value_name = "REGS")]
    pub(crate) dead_regs: Option<String>,
    /// Opt-in: also generate per-binary Lean scan modules under `L4GenScan.<NAME>.*`
    /// (`Parsed`, `Cfi`, `Hyps`, `Addr`, `Scan`). By default, image scans are checked by this
    /// tool and listed as tool-checked hypotheses on `L4Gen.<NAME>.Main.l4_contracts`.
    #[arg(long)]
    pub(crate) kernel_scans: bool,
    /// Out-of-place placement address inside `.text` (hex). When omitted and the candidate is
    /// larger than the slot, free dead space inside `.text` is selected automatically.
    #[arg(long, value_name = "HEX")]
    pub(crate) place: Option<String>,
    /// Hot-patch mode: keep the original body in place, overwrite only the first `k` bytes with a
    /// jump to free space, and emit a fallback trampoline replaying the displaced `k` bytes.
    /// Unnecessary: a candidate that jumps to `nc_fallback` (undefined in it) is a hot patch, the
    /// symbol bound to the trampoline. Kept for compatibility; to be removed.
    #[arg(long, hide = true)]
    pub(crate) hot_patch: bool,
    /// Extra `.text` ranges `[lo, hi)` reserved by the caller (e.g., `l4multi` other regions).
    #[arg(skip)]
    pub(crate) reserved: Vec<(u64, u64)>,
    /// A new segment (no unused text holds the candidate) goes below the lowest `PT_LOAD`, at or
    /// above this address (the deployment's `vm.mmap_min_addr`), so the program break stays.
    #[arg(skip)]
    pub(crate) low_segment: Option<u64>,
}

/// The statement a hand-written region proof gives (`--region-proof`), over `L4Gen.<NAME>.R`
/// (`open NoCompiler NoCompiler.Rel NoCompiler.Rel.ReplaceCtxRV64 NoCompiler.Rel.ReplaceMixed`
/// and the instance's `R`). `Elf.region_equiv` takes it with `obsV` unfolded.
pub(crate) fn region_obligation(obs: &str) -> String {
    format!(
        "∀ T : Typed.TokEnv,\n    RegionEqV codeL codeR (regionDL fnL []) fnL.entry (sigPreRdV fnL fnR T)\n      (obsOf [{obs}])"
    )
}

/// The opens `region_obligation` needs, for instance `p`.
pub(crate) fn obligation_opens(p: &str) -> String {
    format!(
        "open NoCompiler NoCompiler.Rel NoCompiler.Rel.ReplaceCtxRV64 NoCompiler.Rel.ReplaceMixed\nopen {p}.R"
    )
}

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

/// Build a generated L4 instance and audit its theorem (`nocompiler_typed::audit`): the proof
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
            nocompiler_typed::prove::AxiomPolicy::configured(),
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

#[derive(PartialEq, Eq)]
pub(crate) struct Seg {
    pub(crate) vaddr: u64,
    pub(crate) off: u64,
    pub(crate) filesz: u64,
    pub(crate) memsz: u64,
    pub(crate) flags: u32,
}

pub(crate) struct ElfFile {
    pub(crate) machine: u16,
    pub(crate) bytes: Vec<u8>,
    pub(crate) entry: u64,
    pub(crate) phdr: u64,
    pub(crate) phnum: u64,
    pub(crate) segs: Vec<Seg>,
}

fn rd(b: &[u8], at: usize, n: usize) -> Result<u64, String> {
    let s = b.get(at..at + n).ok_or("truncated ELF")?;
    Ok(s.iter().rev().fold(0u64, |a, &x| (a << 8) | x as u64))
}

pub(crate) fn parse_elf(bytes: Vec<u8>) -> Result<ElfFile, String> {
    let b = &bytes[..];
    if b.len() < 64 || &b[0..4] != b"\x7fELF" {
        return Err("not an ELF file".into());
    }
    if b[4] != 2 || b[5] != 1 {
        return Err("not a little-endian ELF64 file".into());
    }
    if rd(b, 16, 2)? != 2 {
        return Err("not ET_EXEC: only static executables are supported".into());
    }
    let machine = rd(b, 18, 2)? as u16;
    isa::isa_for_machine(machine)?;
    let entry = rd(b, 24, 8)?;
    let phoff = rd(b, 32, 8)?;
    let shoff = rd(b, 40, 8)?;
    let phnum = rd(b, 56, 2)?;
    let shnum = rd(b, 60, 2)?;
    if rd(b, 54, 2)? != 56 {
        return Err("unexpected program header size".into());
    }
    let mut segs = Vec::new();
    for i in 0..phnum {
        let p = (phoff + 56 * i) as usize;
        match rd(b, p, 4)? {
            1 => segs.push(Seg {
                flags: rd(b, p + 4, 4)? as u32,
                off: rd(b, p + 8, 8)?,
                vaddr: rd(b, p + 16, 8)?,
                filesz: rd(b, p + 32, 8)?,
                memsz: rd(b, p + 40, 8)?,
            }),
            2 => return Err("PT_DYNAMIC: only static executables are supported".into()),
            3 => return Err("PT_INTERP: only static executables are supported".into()),
            _ => {}
        }
    }
    if shoff != 0 {
        for i in 0..shnum {
            let s = (shoff + 64 * i) as usize;
            let ty = rd(b, s + 4, 4)?;
            if ty == 4 || ty == 9 {
                return Err(
                    "the file has a relocation section (.rela/.rel): the address-taken scan \
                     needs an image without relocations"
                        .into(),
                );
            }
        }
    }
    let holder: Vec<&Seg> = segs
        .iter()
        .filter(|s| s.off <= phoff && phoff < s.off + s.filesz)
        .collect();
    let [s] = holder[..] else {
        return Err("the program headers are not in exactly one LOAD segment".into());
    };
    let phdr = s.vaddr + phoff - s.off;
    Ok(ElfFile {
        machine,
        bytes,
        entry,
        phdr,
        phnum,
        segs,
    })
}

/// The text segment as a reader of halfwords and words at virtual addresses.
pub(crate) struct Text<'a> {
    bytes: &'a [u8],
    base: u64,
    off: u64,
    size: u64,
}

impl Text<'_> {
    fn get(&self, va: u64, n: u64) -> Option<u32> {
        if va < self.base || va.checked_add(n)? > self.base.checked_add(self.size)? {
            return None;
        }
        let at = usize::try_from(self.off.checked_add(va - self.base)?).ok()?;
        rd(self.bytes, at, n as usize).ok().map(|v| v as u32)
    }
}

pub(crate) fn hex(v: u64) -> String {
    format!("0x{v:x}")
}

pub(crate) fn parse_hex(s: &str) -> Result<u64, String> {
    u64::from_str_radix(s.trim_start_matches("0x"), 16).map_err(|_| format!("bad hex address {s}"))
}

pub(crate) fn fill(template: &str, vars: &[(&str, String)]) -> String {
    let mut out = template.to_owned();
    for (k, v) in vars {
        out = out.replace(&format!("@{k}@"), v);
    }
    out
}

/// The chunk boundaries `[a, b)` of walks over `[lo, hi)`, at multiples of `c`.
fn chunks(lo: u64, hi: u64, c: u64) -> Vec<(u64, u64)> {
    let mut v = Vec::new();
    let mut a = lo;
    while a < hi {
        let b = hi.min((a / c + 1) * c);
        v.push((a, b));
        a = b;
    }
    v
}

/// The by-cases chain picking the walk of a chunk: `walks x h1 h2 : ∃ lo hi, …`.
pub(super) fn pick_chain(out: &mut String, cs: &[(u64, u64)], walk: &str) {
    let n = cs.len();
    for (i, (a, b)) in cs.iter().enumerate() {
        if i + 1 < n {
            let _ = writeln!(
                out,
                "  by_cases h{i} : x < {}\n  · exact ⟨_, _, (by omega : {} ≤ x), h{i}, {walk}_{i}⟩",
                hex(*b),
                hex(*a)
            );
        } else {
            let _ = writeln!(
                out,
                "  · exact ⟨_, _, (by omega : {} ≤ x), (by omega : x < {}), {walk}_{i}⟩",
                hex(*a),
                hex(*b)
            );
        }
    }
}

struct Gen {
    vars: Vec<(&'static str, String)>,
}

impl L4Args {
    /// The proposer (`--infer`; `lean` when built in code with `Default`).
    fn infer(&self) -> &str {
        if self.infer.is_empty() {
            "lean"
        } else {
            &self.infer
        }
    }

    pub fn run(mut self) -> ExitCode {
        if let Some(a) = self.region_proof_arg.take() {
            match a.split_once(':') {
                Some((m, t)) if !m.is_empty() && !t.is_empty() => {
                    self.region_proof = Some((m.to_owned(), t.to_owned()));
                }
                _ => {
                    eprintln!("nocompiler-rel l4: --region-proof takes MODULE:THEOREM, got `{a}`");
                    return ExitCode::from(2);
                }
            }
        }
        match self.generate() {
            Ok(report) => {
                println!("{report}");
                ExitCode::SUCCESS
            }
            Err(e) => {
                eprintln!("nocompiler-rel l4: {e}");
                ExitCode::from(3)
            }
        }
    }

    /// Generate (and with `build`, build) the L4 modules; the report (`verify` and `l4multi`
    /// call this; `l4` prints it).
    pub(crate) fn generate(&self) -> Result<serde_json::Value, String> {
        let parts: Vec<&str> = self.region.rsplitn(3, ':').collect();
        let (path, range) = match parts[..] {
            [end, start, path] if parse_hex(start).is_ok() && parse_hex(end).is_ok() => {
                (path.to_owned(), Some((parse_hex(start)?, parse_hex(end)?)))
            }
            _ => match self.region.rsplit_once(':') {
                Some((path, _)) => (path.to_owned(), None),
                None => return Err("expected ORIG.elf:START:END or ORIG.elf:FUNC".into()),
            },
        };
        let path = path.as_str();
        if !self
            .name
            .chars()
            .next()
            .is_some_and(|c| c.is_ascii_uppercase())
            || !self.name.chars().all(|c| c.is_ascii_alphanumeric())
        {
            return Err("--name must be an identifier starting with a capital letter".into());
        }
        let elf_path = fs::canonicalize(path).map_err(|e| format!("{path}: {e}"))?;
        let elf = parse_elf(fs::read(&elf_path).map_err(|e| format!("{path}: {e}"))?)?;
        let isa = isa::isa_for_machine(elf.machine)?;
        let (lo, hi) = match range {
            Some(r) => r,
            None => {
                let sym = self.region.rsplit_once(':').map_or("", |x| x.1);
                let (v, n) = find_symbol(&elf.bytes, sym)?;
                eprintln!("l4: {sym} = [{}, {})", hex(v), hex(v + n));
                (v, v + n)
            }
        };
        let dir = self.lean.join("L4Gen").join(&self.name);
        let lean_dir = fs::canonicalize(&self.lean).map_err(|e| e.to_string())?;
        let lakefile = fs::read_to_string(self.lean.join("lakefile.toml"))
            .map_err(|e| format!("{}: {e}", self.lean.join("lakefile.toml").display()))?;
        let to_file = self.export_only && self.export_file.is_some();
        if !to_file && !lakefile.contains("name = \"L4Gen\"") {
            return Err(format!(
                "{}: no `L4Gen` lean_lib (add `[[lean_lib]] name = \"L4Gen\" globs = [\"L4Gen.+\"]`)",
                self.lean.join("lakefile.toml").display()
            ));
        }
        if !to_file && dir.exists() && !self.overwrite {
            return Err(format!(
                "{} exists (--overwrite replaces it)",
                dir.display()
            ));
        }
        let fsize = elf.bytes.len() as u64;
        let len = hi
            .checked_sub(lo)
            .filter(|l| *l > 0 && l % 4 == 0 && lo % 4 == 0)
            .ok_or("the region must be non-empty, 4-aligned and a whole number of words")?;
        if hi >= 1 << 32 {
            return Err("the region must lie below 4 GiB (4-byte data scan)".into());
        }
        let xs: Vec<&Seg> = elf.segs.iter().filter(|s| s.flags & 1 != 0).collect();
        let [ts] = xs[..] else {
            return Err("expected exactly one executable LOAD segment".into());
        };
        if ts.filesz != ts.memsz || lo < ts.vaddr || hi > ts.vaddr + ts.filesz || ts.vaddr < 2 {
            return Err("the region is not inside the file part of the executable segment".into());
        }
        let text = Text {
            bytes: &elf.bytes,
            base: ts.vaddr,
            off: ts.off,
            size: ts.filesz,
        };
        let fo = ts.off + lo - ts.vaddr;
        // Segment coverage of the text (segmentAt_of_covers): no other segment's pages meet it.
        let page = |a: u64| a - a % 4096;
        let page_end = |a: u64| a.div_ceil(4096) * 4096;
        for s in &elf.segs {
            if !std::ptr::eq(s, ts)
                && !(page_end(s.vaddr + s.memsz) <= ts.vaddr
                    || ts.vaddr + ts.filesz <= page(s.vaddr))
            {
                return Err("another LOAD segment shares a page with the text".into());
            }
        }

        let linked_words = self
            .linked_candidate
            .as_ref()
            .map(|path| linked_candidate_words(path, &elf, ts, lo, hi, isa))
            .transpose()?;

        // The candidate: function name and signature header.
        let (cand_path, cand_fn) = match self.cand.rsplit_once(':') {
            Some((p, f)) if !p.is_empty() => (p.to_owned(), Some(f.to_owned())),
            _ => (self.cand.clone(), None),
        };
        let cand_src = fs::read_to_string(&cand_path).map_err(|e| format!("{cand_path}: {e}"))?;
        // A candidate that jumps back into the original (`nc_fallback`, undefined in it) is a hot
        // patch: the tool binds the symbol to the trampoline replaying the displaced prologue.
        let hot_patch = self.hot_patch || uses_fallback(&cand_src);
        if hot_patch && !self.hot_patch {
            eprintln!("l4: the candidate jumps to `{FALLBACK}`: hot patch");
        }
        // Functions of the original the candidate calls by name: bound to their addresses.
        let callees = original_callees(&cand_src, &elf.bytes);
        for (n, a) in &callees {
            eprintln!(
                "l4: the candidate calls `{n}` of the original, at {}",
                hex(*a)
            );
        }
        let header: Vec<&str> = cand_src.lines().filter(|l| l.starts_with("#:")).collect();
        let fname = match cand_fn {
            Some(f) => f,
            None => header
                .iter()
                .find_map(|l| {
                    l.strip_prefix("#: fn ")
                        .and_then(|r| r.split_whitespace().next())
                })
                .ok_or("the candidate has no `#: fn NAME` signature")?
                .to_owned(),
        };

        // The region, disassembled.
        let mut orig = isa.disassemble_region(&text, &header, &fname, lo, hi)?;

        // Placement only: a hot patch with a stack zone, not built. Its theorem is composed by
        // hand (no generated template covers it, e.g. `Person.ConvHot`); the tool places the
        // candidate, binds its symbols and reports the placement and the stack map.
        let place_only = !self.build
            && hot_patch
            && self.stack_zone > 0
            && self.region_proof.is_none()
            && !self.export_only;
        if !self.indirect_calls.is_empty() && (!place_only || elf.machine != 243) {
            return Err("--indirect-call needs RV64 hot-patch placement with a stack zone".into());
        }
        let indirect_calls = continuations::IndirectCalls::new(
            &text,
            &deadx::functions(&elf.bytes),
            &self.indirect_calls,
        )?;
        // The observed registers: the ABI outputs when the registers they leave out are dead
        // after every return site (`dead_map`), else all.
        let mut rets = isa.return_sites(&isa.call_sites(&text, ts.vaddr, ts.vaddr + ts.filesz, lo));
        rets.extend(indirect_calls.return_sites(lo));
        rets.sort_unstable();
        rets.dedup();
        let outs_r = isa.sig_outs(&cand_src, &fname);
        // The registers that may differ after the region: `--dead-regs`, else the caller-saved
        // ones but the results.
        let dead_regs = isa.dead_regs(self.dead_regs.as_deref(), outs_r.as_deref())?;
        let dead = dead_regs
            .as_ref()
            .and_then(|k0| isa.dead_map(&text, &rets, k0, lo, hi));
        // A hand-written region proof always takes the dead-register route (an empty dead map
        // and all registers observed when the walk does not close).
        let dead_closed = dead.is_some();
        let hand_route = self.region_proof.is_some() || self.export_only;
        let dead = if hand_route {
            Some(dead.unwrap_or_default())
        } else {
            dead
        };
        // The region's stack zone, followed after the region by the stack map.
        let stack = if self.stack_zone > 0 {
            if hand_route {
                return Err("--stack-zone with a hand-written region proof or export".into());
            }
            let k = dead.clone().unwrap_or_default();
            let s = isa.stack_map(
                &text,
                &elf.bytes,
                &rets,
                &k,
                self.stack_zone,
                lo,
                hi,
                &indirect_calls,
            )?;
            eprintln!(
                "l4: stack map: {} pcs; H-deadstack reads at {} pcs, jumps at {} pcs",
                s.map.len(),
                s.xr.len(),
                s.xj.len()
            );
            Some(s)
        } else {
            None
        };

        let abi_outs = isa.abi_outs(outs_r.as_deref());
        // Where the plain scan gives up: the dead map with exceptions (`deadx`), whose jumps
        // the input contract H-deadjump covers (reported only; `Rel/ReplaceMixedDeadX`).
        // It stops at the region's entry, listing the registers still dead when the region is
        // entered again (`Rel/Replacement/Mixed/DeadEntry`); `dead_map_x` in the report.
        let dead_xmap = match (dead_closed, &dead_regs) {
            (false, Some(k0)) => isa.dead_map_x(&text, &elf.bytes, &rets, k0, lo, hi),
            _ => None,
        };
        let dead_x = dead_xmap
            .as_ref()
            .map(|(_, xs)| xs.iter().map(|x| hex(*x)).collect::<Vec<_>>());
        if let Some(xs) = &dead_x {
            eprintln!(
                "l4: dead map with the jump contract H-deadjump at {}",
                xs.join(", ")
            );
        }
        eprintln!(
            "l4: observed registers: {}",
            if dead.is_some() {
                "ABI outputs and callee-saved (dead map)"
            } else {
                "all"
            }
        );

        // The region proof (with automatic out-of-place fallback if candidate does not fit in slot).
        let explicit_place = self.place.as_deref().map(parse_hex).transpose()?;
        let mut dead = dead;
        if (explicit_place.is_some() || hot_patch) && !hand_route && self.stack_zone == 0 {
            dead = None;
        }
        let keep = match &self.keep {
            Some(k) => k.clone(),
            None => std::env::temp_dir().join(format!("nocompiler-l4-{}", self.name)),
        };
        fs::create_dir_all(&keep).map_err(|e| format!("{}: {e}", keep.display()))?;
        let keep = fs::canonicalize(&keep).map_err(|e| e.to_string())?;
        let orig_s = keep.join("orig.s");
        if let Some(path) = &self.original_asm {
            orig = fs::read_to_string(path).map_err(|e| format!("{}: {e}", path.display()))?;
        }
        fs::write(&orig_s, &orig).map_err(|e| e.to_string())?;
        let ld = std::env::var("LD_LLD").unwrap_or_else(|_| "ld.lld".into());
        let wrapper = keep.join("ld-at.sh");
        let pdir = keep.join("prove");
        let hand = self.region_proof.clone();
        // Where `nc_fallback` is bound in the next link (hot patch only).
        let fallback_at: std::cell::Cell<Option<u64>> = std::cell::Cell::new(None);
        let run_prove = |right_va: u64,
                         use_dead: bool|
         -> Result<(serde_json::Value, String, Option<String>), String> {
            write_ld_wrapper(&wrapper, &ld, lo, right_va, fallback_at.get(), &callees)?;
            if right_va == lo {
                eprintln!("l4: proving the region pair ({} bytes at {})", len, hex(lo));
            } else {
                eprintln!(
                    "l4: proving the out-of-place region pair (orig {} bytes at {}, cand at {})",
                    len,
                    hex(lo),
                    hex(right_va)
                );
            }
            let mut prove = crate::prove::self_command("prove")?;
            prove
                .arg(format!("{}:{fname}", orig_s.display()))
                .arg(format!("{cand_path}:{fname}"))
                .args([
                    "--target",
                    isa.target_name(),
                    "--outs",
                    if use_dead { &abi_outs } else { isa.all_outs() },
                    "--zone",
                    &self.stack_zone.to_string(),
                    "--infer",
                    self.infer(),
                    "--kernel",
                    "--no-dag",
                    "--keep",
                ])
                .arg(&pdir)
                .env("NOCOMPILER_LEAN_DIR", &lean_dir)
                .env("LD_LLD", &wrapper);
            if let Some(cert) = &self.cert {
                prove.arg("--cert").arg(cert);
            }
            if place_only {
                // placement only: the two linked sides, no checker, no typed definitions
                prove.arg("--sides");
            } else {
                prove.arg("--require-typed");
            }
            if hand_route || place_only {
                prove.env("REL_EXPORT_REJECTED", "1");
            }
            let out = prove.output().map_err(|e| e.to_string())?;
            fs::write(keep.join("prove.stdout"), &out.stdout).map_err(|e| e.to_string())?;
            fs::write(keep.join("prove.stderr"), &out.stderr).map_err(|e| e.to_string())?;
            let stdout = String::from_utf8_lossy(&out.stdout);
            let report: serde_json::Value = serde_json::from_str(stdout.trim()).map_err(|_| {
                format!(
                    "prove failed:\n{stdout}{}",
                    String::from_utf8_lossy(&out.stderr)
                )
            })?;
            let accepted = report["status"] == "checker-accepted" && report["typed"] == true;
            if !accepted && !(hand_route && report["typed"] == true) && !place_only {
                let why: Vec<String> = report["error"]
                    .as_str()
                    .into_iter()
                    .chain(
                        report["why"]
                            .as_array()
                            .into_iter()
                            .flatten()
                            .filter_map(serde_json::Value::as_str),
                    )
                    .map(|why| format!("  why: {why}"))
                    .collect();
                if hand.is_some() && report["typed"] != true {
                    return Err(format!(
                        "--region-proof needs both functions' typed definitions, and one side has none \
                         (no signature, or the typed checker stopped before checking the body: see \
                         {}/prove.stderr, lines `typed left:` and `typed right:`)",
                        keep.display()
                    ));
                }
                return Err(format!(
                    "the region pair is not accepted: status {}, typed {} (the original disassembled is {}; \
                     prove artifacts in {}){}{}",
                    report["status"],
                    report["typed"],
                    orig_s.display(),
                    pdir.display(),
                    if why.is_empty() { "" } else { "\n" },
                    why.join("\n")
                ));
            }
            if place_only {
                // the code lines `code_words`/`region_words` read, from the linked sides
                let code = |k: &str| -> Result<String, String> {
                    let sd = &report["sides"][k];
                    let base = sd["base"].as_u64().ok_or("prove --sides: no base")?;
                    let ws: Vec<String> = sd["words"]
                        .as_array()
                        .ok_or("prove --sides: no words")?
                        .iter()
                        .map(|w| format!("0x{:08x}#32", w.as_u64().unwrap_or(0)))
                        .collect();
                    Ok(format!(
                        "def code{k} : Code := ⟨{}#64, #[{}]⟩",
                        hex(base),
                        ws.join(", ")
                    ))
                };
                let stage1 = format!("{}\n{}\n", code("L")?, code("R")?);
                return Ok((report, stage1, None));
            }
            let stage1 = fs::read_to_string(pdir.join("Stage1.lean")).map_err(|e| e.to_string())?;
            let cert = if !hand_route && !place_only {
                Some(fs::read_to_string(pdir.join("cert.lean")).map_err(|e| e.to_string())?)
            } else {
                None
            };
            Ok((report, stage1, cert))
        };

        let pass1_right_va = explicit_place.unwrap_or(lo);
        if hot_patch {
            // a placeholder past the slot: the candidate's size does not depend on it
            fallback_at.set(Some(hi));
        }
        let (mut report, mut stage1, mut cert) = run_prove(pass1_right_va, dead.is_some())?;
        let left = region_words(&stage1, "L", lo, len)?;
        if left.iter().copied().ne((lo..hi)
            .step_by(4)
            .map(|pc| text.get(pc, 4).expect("validated original region")))
        {
            return Err("the original assembly's linked words differ from the ELF region".into());
        }
        let mut words = code_words(&stage1, "R", pass1_right_va)?;
        let mut cand_len = words.len() as u64 * 4;

        struct OopInfo {
            placement: place::Placement,
            code_len: u64,
            entry_patch: Vec<u8>,
            trampoline: Option<place::HotPatchTrampoline>,
            /// No unused text was large enough: the candidate is in a new segment.
            new_seg: Option<place::NewSegment>,
        }
        let oop: Option<OopInfo> = if cand_len != len || explicit_place.is_some() || hot_patch {
            if !hand_route && !place_only && self.stack_zone > 0 {
                return Err(
                    "--stack-zone with out-of-place placement currently requires --region-proof"
                        .into(),
                );
            }
            let tramp_extra = if hot_patch {
                let (k, _) = isa.displaced_prefix(&text, lo, hi, 4)?;
                k + 4
            } else {
                0
            };
            let need = cand_len + tramp_extra;
            let mut reserved_all = self.reserved.clone();
            reserved_all.push((lo, hi));
            // Unused text first; else (no `--place`) a new segment.
            let (mut placement, new_seg) = match place::find_free_space(
                &elf,
                &text,
                isa,
                lo,
                hi,
                need,
                &reserved_all,
                explicit_place,
            ) {
                Ok(pl) => (pl, None),
                Err(e) if explicit_place.is_none() => {
                    let (pl, seg) = place::new_segment(&elf, isa, lo, need, self.low_segment)
                        .map_err(|e2| format!("{e}; {e2}"))?;
                    eprintln!(
                        "l4: no unused text of {need} bytes: new segment at {} (program header {})",
                        hex(seg.vaddr),
                        seg.phdr_index
                    );
                    (pl, Some(seg))
                }
                Err(e) => return Err(e),
            };
            eprintln!(
                "l4: out-of-place placement: [{}, {}) ({} bytes, source={})",
                hex(placement.start),
                hex(placement.end),
                need,
                placement
                    .source_symbol
                    .as_deref()
                    .unwrap_or("padding/explicit")
            );
            if hot_patch {
                // the trampoline follows the candidate's code
                fallback_at.set(Some(placement.start + cand_len));
            }
            if pass1_right_va != placement.start || hot_patch || (dead.is_some() && !hand_route) {
                dead = None;
                let (r2, s2, c2) = run_prove(placement.start, false)?;
                report = r2;
                stage1 = s2;
                cert = c2;
                words = code_words(&stage1, "R", placement.start)?;
                cand_len = words.len() as u64 * 4;
                if cand_len + tramp_extra > placement.end - placement.start {
                    return Err(format!(
                        "relinked candidate ({} bytes) exceeded placement [{}, {})",
                        cand_len + tramp_extra,
                        hex(placement.start),
                        hex(placement.end)
                    ));
                }
            }
            placement.end = placement.start + cand_len + tramp_extra;
            let (entry_patch, trampoline) = if hot_patch {
                let tramp = place::build_hot_patch_trampoline(
                    &text,
                    isa,
                    lo,
                    hi,
                    placement.start,
                    placement.start + cand_len,
                )?;
                (tramp.entry_patch.clone(), Some(tramp))
            } else {
                (isa.encode_jump(lo, placement.start)?, None)
            };
            Some(OopInfo {
                placement,
                code_len: cand_len,
                entry_patch,
                trampoline,
                new_seg,
            })
        } else {
            None
        };

        let placement_of = |o: &OopInfo| {
            let mut m = serde_json::json!({
                "mode": if o.trampoline.is_some() { "hot-patch" } else { "out-of-place" },
                "start": hex(o.placement.start),
                "end": hex(o.placement.end),
                "code_end": hex(o.placement.start + o.code_len),
                "code_bytes": o.code_len,
                "jump_bytes": o.entry_patch.len(),
                "source_symbol": o.placement.source_symbol,
                "kind": if o.new_seg.is_some() { "new-segment" } else { "unused-text" },
            });
            if let Some(ref seg) = o.new_seg {
                m["segment"] = serde_json::json!({
                    "vaddr": hex(seg.vaddr),
                    "file_offset": hex(seg.offset),
                    "program_header": seg.phdr_index,
                    "replaces": "PT_NOTE",
                });
            }
            if let Some(ref tramp) = o.trampoline {
                m["displaced_bytes"] = serde_json::json!(tramp.displaced_len);
                m["trampoline_pc"] = serde_json::json!(hex(o.placement.start + o.code_len));
                m["trampoline_bytes"] = serde_json::json!(tramp.trampoline_bytes.len());
            }
            m
        };

        // The candidate's region entered with the registers the dead map lists at its entry.
        let dead_map_x = dead_xmap.as_ref().map(|(map, xs)| {
            let kin: BTreeSet<u8> = map
                .iter()
                .find(|(pc, _)| *pc == lo)
                .map(|(_, k)| k.iter().copied().collect())
                .unwrap_or_default();
            let inner = deadx::region_map(&words, lo, &kin);
            let inner_ret = deadx::region_map_ret(&words, lo, &kin);
            let regs = |k: &[u8]| k.iter().map(|r| format!("x{r}")).collect::<Vec<_>>();
            serde_json::json!({
                "map": map.iter().map(|(pc, k)| (hex(*pc), regs(k))).collect::<Vec<_>>(),
                "jumps": xs.iter().map(|x| hex(*x)).collect::<Vec<_>>(),
                "entry": regs(&kin.iter().copied().collect::<Vec<_>>()),
                "region": inner.map(|m| m.iter().map(|(pc, k)| (hex(*pc), regs(k))).collect::<Vec<_>>()),
                "region_ret": inner_ret.map(|m| m.iter().map(|(pc, k)| (hex(*pc), regs(k))).collect::<Vec<_>>()),
            })
        });
        if linked_words.is_some_and(|linked| linked != words) {
            return Err("linked candidate words differ from the checked assembly".into());
        }
        let mut cand_elf = elf.bytes.clone();
        if let Some(ref o) = oop
            && let Some(ref seg) = o.new_seg
        {
            let fo_jump = (ts.off + lo - ts.vaddr) as usize;
            cand_elf[fo_jump..fo_jump + o.entry_patch.len()].copy_from_slice(&o.entry_patch);
            let mut code: Vec<u8> = words.iter().flat_map(|w| w.to_le_bytes()).collect();
            if let Some(ref tramp) = o.trampoline {
                code.extend_from_slice(&tramp.trampoline_bytes);
            }
            place::write_new_segment(&mut cand_elf, seg, &code);
        } else if let Some(ref o) = oop {
            let fo_jump = (ts.off + lo - ts.vaddr) as usize;
            cand_elf[fo_jump..fo_jump + o.entry_patch.len()].copy_from_slice(&o.entry_patch);
            let fo_place = (ts.off + o.placement.start - ts.vaddr) as usize;
            for (k, w) in words.iter().enumerate() {
                let at = fo_place + 4 * k;
                cand_elf[at..at + 4].copy_from_slice(&w.to_le_bytes());
            }
            if let Some(ref tramp) = o.trampoline {
                let fo_tramp = fo_place + o.code_len as usize;
                cand_elf[fo_tramp..fo_tramp + tramp.trampoline_bytes.len()]
                    .copy_from_slice(&tramp.trampoline_bytes);
            }
        } else {
            for (k, w) in words.iter().enumerate() {
                let at = fo as usize + 4 * k;
                cand_elf[at..at + 4].copy_from_slice(&w.to_le_bytes());
            }
        }
        fs::write(keep.join("cand.elf"), &cand_elf).map_err(|e| e.to_string())?;
        if place_only {
            // The composed theorem's scans: around the displaced entry and the callees (composed
            // in place), seeded also at the resume pc; K and S as a Lean module.
            // Without a signature: caller-saved but the possible results (a0, a1).
            let hot_k0 = match &dead_regs {
                Some(k) => Some(k.clone()),
                None => isa.dead_regs(None, Some(&[10, 11]))?,
            };
            let hot = match (&oop, &hot_k0) {
                (
                    Some(
                        o @ OopInfo {
                            trampoline: Some(t),
                            ..
                        },
                    ),
                    Some(k0),
                ) => {
                    let funcs = deadx::functions(&elf.bytes);
                    let callee_regions: Vec<(u64, u64)> = callees
                        .iter()
                        .filter_map(|(_, a)| {
                            funcs.iter().find(|(f, _)| f == a).map(|&(f, n)| (f, f + n))
                        })
                        .collect();
                    let callee_rets: Vec<u64> = callee_regions
                        .iter()
                        .flat_map(|&(f, _)| {
                            isa.return_sites(&isa.call_sites(
                                &text,
                                ts.vaddr,
                                ts.vaddr + ts.filesz,
                                f,
                            ))
                            .into_iter()
                            .chain(indirect_calls.return_sites(f))
                        })
                        .collect::<std::collections::BTreeSet<_>>()
                        .into_iter()
                        .collect();
                    let h = isa.hot_scans(
                        &text,
                        &elf.bytes,
                        &rets,
                        &callee_rets,
                        k0,
                        &callee_regions,
                        lo,
                        t.displaced_len,
                        self.stack_zone,
                        &indirect_calls,
                    )?;
                    let p = format!("L4Gen.{}", self.name);
                    let words = |xs: &[u64]| {
                        format!(
                            "[{}]",
                            xs.iter().map(|x| hex(*x)).collect::<Vec<_>>().join(", ")
                        )
                    };
                    let scans = format!(
                        "import NoCompiler.Rel.Replacement.Mixed.DeadStack\n\n/-! Generated by `nocompiler-rel l4` (place only, hot patch): the dead map `K` and the stack\n    map `S` around the displaced entry and the callees, seeded at the return sites and the\n    resume pc {}; `Xd`, `Xr`, `Xj`: the pcs of the H-deadjump, H-deadstack read and jump\n    contracts; `rets`: the return sites of the function's callers. -/\n\nnamespace {p}.HotScans\nopen NoCompiler NoCompiler.Rel.ReplaceMixed\n\ndef K : DeadMap := [{}]\n\ndef S : StackMap := {}\n\ndef Xd : List Word := {}\n\ndef Xr : List Word := {}\n\ndef Xj : List Word := {}\n\ndef rets : List Word := {}\n\n/-- Candidate edges; coverage by the reached steps is a separate proof obligation. -/\ndef jumpEdges : List (Word × Word) := [{}]\ndef indirectLinks : List (Word × Word × Word) := [{}]\n\nend {p}.HotScans\n",
                        hex(lo + t.displaced_len),
                        h.dead
                            .0
                            .iter()
                            .map(|(pc, k)| format!("({pc:#x}, {k:?})"))
                            .collect::<Vec<_>>()
                            .join(", "),
                        deadstack::lean_map(&h.stack),
                        words(&h.dead.1),
                        words(&h.stack.xr),
                        words(&h.stack.xj),
                        words(&rets),
                        h.jumps
                            .iter()
                            .map(|(pc, dst)| format!("({pc:#x}, {dst:#x})"))
                            .collect::<Vec<_>>()
                            .join(", "),
                        indirect_calls
                            .links()
                            .map(|(pc, dst, link)| format!("({pc:#x}, {dst:#x}, {link:#x})"))
                            .collect::<Vec<_>>()
                            .join(", "),
                    );
                    fs::create_dir_all(&dir).map_err(|e| format!("{}: {e}", dir.display()))?;
                    fs::write(dir.join("HotScans.lean"), scans).map_err(|e| e.to_string())?;
                    if let Some(seg) = &o.new_seg {
                        let elf_mod = hot_patch_elf(&HotElf {
                            p: &p,
                            elf: &elf,
                            elf_path: &elf_path,
                            dir: &dir,
                            name: path,
                            cand: &cand_path,
                            cand_elf: &cand_elf,
                            seg,
                            code_len: o.code_len,
                            entry_patch: &o.entry_patch,
                            tramp_len: t.trampoline_bytes.len() as u64,
                            k: t.displaced_len,
                            lo,
                            hi,
                            callees: &callee_regions,
                            ts,
                            isa,
                        })?;
                        fs::write(dir.join("Elf.lean"), elf_mod).map_err(|e| e.to_string())?;
                    }
                    eprintln!(
                        "l4: hot patch scans: dead map {} pcs, stack map {} pcs (regions: entry + {} callees)",
                        h.dead.0.len(),
                        h.stack.map.len(),
                        callee_regions.len()
                    );
                    Some(serde_json::json!({
                        "modules": [format!("L4Gen.{}.HotScans", self.name), format!("L4Gen.{}.Elf", self.name)],
                        "regions": std::iter::once((lo, lo + t.displaced_len)).chain(callee_regions.iter().copied())
                            .map(|(a, b)| [hex(a), hex(b)]).collect::<Vec<_>>(),
                        "resume": {"pc": hex(lo + t.displaced_len), "dead": h.resume_dead, "window": deadstack::lean_win(&h.resume_win)},
                        "dead_pcs": h.dead.0.len(),
                        "dead_jump_contract": h.dead.1.iter().map(|x| hex(*x)).collect::<Vec<_>>(),
                        "stack_pcs": h.stack.map.len(),
                        "stack_read_contract": h.stack.xr.iter().map(|x| hex(*x)).collect::<Vec<_>>(),
                        "stack_jump_contract": h.stack.xj.iter().map(|x| hex(*x)).collect::<Vec<_>>(),
                    }))
                }
                _ => None,
            };
            return Ok(serde_json::json!({
                "hot_scans": hot,
                "status": "placed",
                "keep": keep.display().to_string(),
                "candidate_elf": keep.join("cand.elf").display().to_string(),
                "candidate_sha256": sha256_hex(&cand_elf),
                "original_elf": {"path": elf_path.display().to_string(), "sha256": sha256_hex(&elf.bytes)},
                "region": [hex(lo), hex(hi)],
                "placement": oop.as_ref().map(placement_of),
                "fallback": fallback_at.get().map(hex),
                "callees": callees.iter().map(|(n, a)| serde_json::json!({"name": n, "pc": hex(*a)})).collect::<Vec<_>>(),
                "dead_stack": stack.as_ref().map(|s| serde_json::json!({
                    "zone": self.stack_zone,
                    "pcs": s.map.len(),
                    "read_contract": s.xr.iter().map(|x| hex(*x)).collect::<Vec<_>>(),
                    "jump_contract": s.xj.iter().map(|x| hex(*x)).collect::<Vec<_>>(),
                })),
                "checker": {"status": report["status"], "typed": report["typed"]},
                "theorem": hot.as_ref().map(|_| format!("L4Gen.{}.Elf.hot_patch", self.name)),
                "remaining_obligations": [{
                    "name": "hfast",
                    "kind": "named-hypothesis",
                    "statement": "the hot region's fast path (on Guard) matches the original's run in Drc",
                }, {
                    "name": "hfalse",
                    "kind": "named-hypothesis",
                    "statement": "on ¬ Guard the hot region reaches a related pair from which both images run the original's body",
                }],
            }));
        }

        if let (true, Some(out)) = (self.export_only, &self.export_file) {
            let ns = &self.export_ns;
            let exports = isa.stage1_exports(&stage1, ns)?;
            let code_r = stage1
                .lines()
                .find(|l| l.starts_with("def codeR : Code"))
                .ok_or("Stage1.lean: no `def codeR : Code`")?
                .to_owned();
            // The certificate, when the relational checker produced one (definitions only).
            let cert = match fs::read_to_string(pdir.join("cert.lean")) {
                Ok(c) => Some(cert_defs(c.trim())?.0),
                Err(_) => None,
            };
            let typed = export::TypedPart {
                exports,
                code_r,
                fname: fname.clone(),
                cert,
                obligation: region_obligation(&isa.obs_list(dead_closed, outs_r.as_deref())),
                cand_path: fs::canonicalize(&cand_path)
                    .map_or(cand_path.clone(), |p| p.display().to_string()),
                cand_sha: sha256_hex(cand_src.as_bytes()),
                checker: serde_json::json!({"status": report["status"], "typed": report["typed"]}),
            };
            let func = self.region.rsplit_once(':').map_or("", |x| x.1);
            let b = export::Bound {
                elf_abs: &elf_path,
                elf: &elf,
                ts,
                lo,
                hi,
                func,
            };
            fs::write(out, export::source(ns, &b, Some(&typed))?)
                .map_err(|e| format!("{}: {e}", out.display()))?;
            return Ok(export::report(ns, out, &b, Some(&typed)));
        }
        if self.export_only {
            let p = format!("L4Gen.{}", self.name);
            fs::create_dir_all(&dir).map_err(|e| format!("{}: {e}", dir.display()))?;
            let region =
                isa.region_module(&p, &stage1, None, &fname, path, &cand_path, self.infer())?;
            fs::write(dir.join("Region.lean"), region).map_err(|e| format!("Region.lean: {e}"))?;
            let obs = isa.obs_list(dead_closed, outs_r.as_deref());
            let statement = region_obligation(&obs);
            fs::write(
                dir.join("Obligation.lean"),
                format!(
                    "import {p}.Region\nimport NoCompiler.Rel.Replacement.Mixed.Dead\n\n/-!\nGenerated by `proof export` (crates/nocompiler-rel/src/l4gen.rs): the region equivalence a\nhand-written proof must give for `--region-proof` (`Elf.region_equiv` uses it).\n-/\nnamespace {p}.Obligation\n{}\n\ndef region_obligation : Prop :=\n  {statement}\n\nend {p}.Obligation\n",
                    obligation_opens(&p)
                ),
            )
            .map_err(|e| format!("Obligation.lean: {e}"))?;
            let sha = sha256_hex(&elf.bytes);
            return Ok(serde_json::json!({
                "modules": [format!("{p}.Region"), format!("{p}.Obligation")],
                "dir": dir.display().to_string(),
                "keep": keep.display().to_string(),
                "checker": {"status": report["status"], "typed": report["typed"]},
                "obligation": format!("{p}.Obligation.region_obligation"),
                "statement": statement,
                "opens": obligation_opens(&p),
                "remaining_obligations": [{
                    "name": "region_equiv",
                    "kind": "candidate-obligation",
                    "statement": statement,
                }],
                "artifacts": {
                    "original_elf": {"path": elf_path.display().to_string(), "sha256": sha},
                    "candidate": {"path": cand_path, "sha256": sha256_hex(cand_src.as_bytes())},
                },
            }));
        }

        // Call sites, and the prechecks of the kernel scans.
        let (mut sites, mut problems) = isa.precheck_text(&text, lo, hi);
        sites.extend(
            indirect_calls
                .links()
                .filter_map(|(pc, entry, _)| (entry == lo).then_some(pc)),
        );
        // Data: the file part of the LOAD segments, merged, without the region.
        let mut ranges: Vec<(u64, u64)> = Vec::new();
        let mut parts: Vec<(u64, u64)> =
            elf.segs.iter().map(|s| (s.off, s.off + s.filesz)).collect();
        parts.sort();
        for (a, b) in parts {
            match ranges.last_mut() {
                Some(l) if a <= l.1 => l.1 = l.1.max(b),
                _ => ranges.push((a, b)),
            }
        }
        let ranges: Vec<(u64, u64)> = ranges
            .into_iter()
            .flat_map(|(a, b)| {
                if fo + len <= a || b <= fo {
                    vec![(a, b)]
                } else {
                    vec![(a, fo), (fo + len, b)]
                }
            })
            .filter(|(a, b)| a + 4 <= *b)
            .collect();
        for (a, b) in &ranges {
            for x in *a..b - 3 {
                if rd(&elf.bytes, x as usize, 4)? == lo {
                    problems.push(format!(
                        "file offset {}: the entry as data (data_free)",
                        hex(x)
                    ));
                }
            }
        }
        if let Some(ref o) = oop {
            for &site in &sites {
                let ret_pc = site + 4;
                if o.placement.start <= ret_pc && ret_pc < o.placement.end {
                    problems.push(format!(
                        "call site {}: return address {} lies inside out-of-place placement [{}, {})",
                        hex(site),
                        hex(ret_pc),
                        hex(o.placement.start),
                        hex(o.placement.end)
                    ));
                }
            }
        }
        if !problems.is_empty() {
            for p in &problems {
                eprintln!("l4: precheck: {p}");
            }
            if !self.force {
                return Err(
                    "a precheck of a kernel scan failed (--force writes the modules anyway)".into(),
                );
            }
        }

        // The Lean modules.
        let p = format!("L4Gen.{}", self.name);
        let d = (0..64).find(|d| 8u64 << d >= fsize).unwrap_or(63);
        let seg = |s: &Seg| {
            format!(
                "⟨{}, {}, {}, {}, {}⟩",
                hex(s.vaddr),
                hex(s.off),
                hex(s.filesz),
                hex(s.memsz),
                s.flags
            )
        };
        let segs = format!(
            "[{}]",
            elf.segs.iter().map(seg).collect::<Vec<_>>().join(", ")
        );
        let sites_l = format!(
            "[{}]",
            sites.iter().map(|s| hex(*s)).collect::<Vec<_>>().join(", ")
        );
        let sha = sha256_hex(&elf.bytes);
        let (t0, tsz, base) = (ts.off, ts.filesz, ts.vaddr);
        let lean = isa.lean();
        // H-pre and H-rdz: checked (`freePre`, `noFpR`) when the signatures allow, else input
        // contracts.
        let (sig_l, sig_r) = sig_lines(&stage1)?;
        let (free, nofp) = (free_pre(&sig_l), no_fp(&sig_r));
        if oop.is_some() && !nofp && !hand_route {
            return Err(
                "out-of-place automatic proof requires a memory/stack-free candidate signature (noFpR); \
                 use --region-proof for candidates with stack frames or borrows"
                    .into(),
            );
        }
        let contract = |b: bool, s: &str| if b { String::new() } else { s.to_owned() };
        let pre_param_str = format!(
            "\n    (hpre : PreHyp E imgL fullDom ({}) fnL T)",
            lean.init_l
        );
        let pre_param = contract(free, &pre_param_str);
        let rd_param = contract(
            nofp,
            "\n    (hrd : RdHyp E imgL fullDom (initM elfL inL chL fp) fnL fnR T Z)",
        );
        let (xr, xj) = stack
            .as_ref()
            .map_or((vec![], vec![]), |s| (s.xr.clone(), s.xj.clone()));
        let hexs = |v: &[u64]| {
            format!(
                "[{}]",
                v.iter().map(|x| hex(*x)).collect::<Vec<_>>().join(", ")
            )
        };
        let sig_pre_str = match &cert {
            Some(c) => isa.sig_pre_thms(c)?,
            None => String::new(),
        };
        let dec = nocompiler_typed::prove::decide_tactic();
        let free_str = if free {
            format!("theorem free_ok : freePre fnL.sig = true := by {dec}\n")
        } else {
            String::new()
        };
        let pre_arg = if free {
            "(preHyp_of_free free_ok)"
        } else {
            "hpre"
        };
        let rd_arg = if nofp {
            "(rdHyp_of_noFp _ _ _ _ noFp_ok)"
        } else {
            "hrd"
        };
        let pscan = format!("L4GenScan.{}", self.name);
        let tcs = chunks(t0, t0 + tsz, TEXT_CHUNK);
        let cfi_body = isa.cfi_body(&tcs, base, t0, tsz, fsize, d, lo, &sites_l);
        let hyps_body = isa.hyps_body(
            &pscan,
            base,
            lo,
            len,
            len / 4,
            len / 2,
            &sites_l,
            elf.entry,
            &free_str,
            &pre_param,
            pre_arg,
        );
        let cfi_scan_ty = isa.cfi_scan_ty("fnL", "callSites");
        let call_scan_ty = isa.call_scan_ty("fnL", "callSites");
        let cfi_from_scan = isa.cfi_from_scan("zero_out", "hscan_cfi");
        let entry_from_scan = isa.entry_from_scan(
            "hcfi",
            "hscan_cfi",
            "zero_out",
            "hscan_reg",
            "hscan_calls",
            pre_arg,
            "entry_mem",
            "init_out",
            "hcall",
            "hcallsp",
        );
        let fp_binder_at0 = if lean.fp_binder.is_empty() {
            String::new()
        } else {
            format!(" {}", lean.fp_binder.trim_end())
        };
        let oop_dom = "regionDL fnL [] ++ regionDR fnR []";
        let oop_pre_param = contract(free, &isa.oop_pre_param("fnL", oop_dom, "hpre"));
        let oop_pre_arg = isa.oop_pre_arg(free, "free_ok", "hpre");
        let (
            jump_bytes_lean,
            jump_len_str,
            jump_hi_str,
            fo_jump_str,
            fo_place_str,
            place_start_str,
            place_end_str,
            place_len_str,
            himax_str,
            oop_hfetch,
        ) = if let Some(ref o) = oop {
            let p_start = o.placement.start;
            let p_code_end = p_start + o.code_len;
            let j_len = o.entry_patch.len() as u64;
            let j_hi = lo + j_len;
            let fo_jump = ts.off + lo - ts.vaddr;
            let fo_place = ts.off + p_start - ts.vaddr;
            let himax = match &o.new_seg {
                // the new segment's pages are in `Z`
                Some(_) => j_hi.max((p_code_end).div_ceil(0x1000) * 0x1000),
                None => j_hi.max(p_code_end),
            };
            let in_any = |x: u64| (lo <= x && x < hi) || (p_start <= x && x < p_code_end);
            let mut prevs = Vec::new();
            for start in [lo, p_start] {
                if let Some(prev) = isa.straddle_prev(start)
                    && !in_any(prev)
                {
                    prevs.push(hex(prev));
                }
            }
            let jb = o
                .entry_patch
                .iter()
                .map(|b| format!("0x{b:02x}"))
                .collect::<Vec<_>>()
                .join(", ");
            let hf = isa.multi_hfetch_proof("", base, &[(lo, hi), (p_start, p_code_end)], &prevs);
            (
                jb,
                j_len.to_string(),
                hex(j_hi),
                hex(fo_jump),
                hex(fo_place),
                hex(p_start),
                hex(p_code_end),
                o.code_len.to_string(),
                hex(himax),
                hf,
            )
        } else {
            (
                String::new(),
                "0".into(),
                hex(lo),
                hex(fo),
                hex(fo),
                hex(lo),
                hex(hi),
                len.to_string(),
                hex(hi),
                String::new(),
            )
        };
        // `enterX`: pcs outside the placement whose static successors (as the Lean scan decodes
        // every 2-aligned pc) enter it, closed backwards; the placement check showed none is
        // reachable. Empty for a new segment or an untouched placement.
        let enter_x: Vec<u64> = match &oop {
            Some(o) => place::entering_closure(&text, isa, o.placement.start, o.placement.end)
                .into_iter()
                .collect(),
            None => Vec::new(),
        };
        let reached_scan = isa.oop_reached_scan();
        if !enter_x.is_empty() && !reached_scan {
            return Err(format!(
                "{} pcs decode as static jumps into the placement; this ISA's proof needs none",
                enter_x.len()
            ));
        }
        let mut oop_cfi_scan_ty = isa.oop_cfi_scan_ty(oop_dom, "fnL", "callSites");
        let (oop_xdef, oop_xparams, oop_hscanr, scan_arg) = if !reached_scan {
            (String::new(), String::new(), String::new(), "hscan_cfi")
        } else {
            let reached_ty = format!(
                "∀ l, ReachedM E imgL fullDom ({}) l → cfiOk imgL.fetch ({oop_dom}) 0 l.integer.pc = true",
                lean.init_l
            );
            if enter_x.is_empty() {
                (
                    String::new(),
                    String::new(),
                    format!("  have hscanR : {reached_ty} := fun l _ => hscan_cfi l.integer.pc\n"),
                    "hscanR",
                )
            } else {
                let xs: Vec<String> = enter_x.iter().map(|x| hex(*x)).collect();
                oop_cfi_scan_ty = format!(
                    "∀ pc, (enterX.contains pc || cfiOk imgL.fetch ({oop_dom}) 0 pc) = true"
                );
                (
                    format!(
                        "/-- The pcs outside the placement whose decodings (in the middle of an \
                         instruction, or dead code) jump into it, closed backwards under static \
                         successors. -/\ndef enterX : List Word := [{}]\n\n",
                        xs.join(", ")
                    ),
                    format!(
                        "\n    (hscan_avoid : ∀ pc, avoidOk imgL.fetch enterX pc = true)\n    \
                         (hdynX : DynAvoid E imgL fullDom ({}) enterX)",
                        lean.init_l
                    ),
                    format!(
                        "  have hscanR : {reached_ty} :=\n    \
                         scanR_of_avoid hscan_cfi hscan_avoid\n      \
                         (show enterX.contains elfL.entry = false by\n        \
                         rw [show elfL.entry = {} from rfl]; decide) hdynX\n",
                        hex(elf.entry)
                    ),
                    "hscanR",
                )
            }
        };
        let oop_call_scan_ty = isa.oop_call_scan_ty(oop_dom, "fnL", "callSites");
        let oop_cfi_hyp = if reached_scan {
            "cfiHyp_of_scanR (fun l r => cfiOk_strict _ zero_out_D (hscanR l r)) atEntry0_D hdyn"
                .to_owned()
        } else {
            format!(
                "cfiHyp_of_scan {} atEntry0_D hdyn",
                isa.cfi_from_scan("zero_out_D", "hscan_cfi")
            )
        };
        let oop_inv_term = isa.oop_inv_term(
            "disj_LR",
            "entry_mem",
            "hcfi",
            scan_arg,
            "zero_out_D",
            "hscan_reg",
            "hscan_calls",
            "entry_out_D",
            "hcall",
            "hcallsp",
            "reach",
        );
        let oop_entry_term = isa.oop_entry_term(
            "disj_LR",
            "entry_mem",
            "hcfi",
            scan_arg,
            "zero_out_D",
            "hscan_reg",
            "hscan_calls",
            &oop_pre_arg,
            "entry_out_D",
            "hcall",
            "hcallsp",
        );
        let mut g = Gen {
            vars: vec![
                ("P", p.clone()),
                ("PSCAN", pscan.clone()),
                ("MULTI_ELF_IMPORTS", lean.multi_elf_imports.to_owned()),
                ("MULTI_ELF_OPENS", lean.multi_elf_opens.to_owned()),
                ("AGMINIT", lean.agm_init.to_owned()),
                ("AGM_PRED", lean.agm_pred.to_owned()),
                ("OOPNS", isa.oop_ns().to_owned()),
                ("JUMPBYTES", jump_bytes_lean),
                ("JUMPLEN", jump_len_str),
                ("JUMPHI", jump_hi_str),
                ("FOJUMP", fo_jump_str),
                ("FOPLACE", fo_place_str),
                ("PLACESTART", place_start_str),
                ("PLACEEND", place_end_str),
                ("PLACELEN", place_len_str),
                ("HIMAX", himax_str),
                ("OOP_HFETCH", oop_hfetch),
                ("OOP_CFISCAN_TY", oop_cfi_scan_ty),
                ("OOP_CALLSCAN_TY", oop_call_scan_ty),
                ("OOP_CFIHYP", oop_cfi_hyp),
                ("OOP_XDEF", oop_xdef),
                ("OOP_XPARAMS", oop_xparams),
                ("OOP_HSCANR", oop_hscanr),
                ("OOP_PREPARAM", oop_pre_param),
                ("OOP_INV_TERM", oop_inv_term),
                ("OOP_ENTRY_TERM", oop_entry_term),
                ("LIVE_PRED", isa.live_pred().to_owned()),
                ("PC_OF", isa.pc_of().to_owned()),
                ("EMACHINE", lean.emachine.to_string()),
                ("ISALABEL", lean.isa_label.to_owned()),
                ("PAGERULES", lean.page_rules.to_owned()),
                ("IMGTYPE", lean.image_type.to_owned()),
                ("CHOICETYPE", lean.choice_type.to_owned()),
                ("COUPLED", lean.coupled_pred.to_owned()),
                ("FPBINDER", lean.fp_binder.to_owned()),
                ("FPBINDER_AT0", fp_binder_at0),
                ("FPIMP", lean.fp_imp_binder.to_owned()),
                ("FPARG", lean.fp_arg.to_owned()),
                ("INITL", lean.init_l.to_owned()),
                ("INITR", lean.init_r.to_owned()),
                ("NOSYSNAME", lean.no_sys_name.to_owned()),
                ("CFISCAN_TY", cfi_scan_ty),
                ("CALLSCAN_TY", call_scan_ty),
                ("CFIFROMSCAN", cfi_from_scan),
                ("ENTRYFROMSCAN", entry_from_scan),
                ("REGIONOK_IMPORTS", lean.region_ok_imports.to_owned()),
                ("REGIONOK_OPENS", lean.region_ok_opens.to_owned()),
                ("REGIONOK_BODY", isa.region_ok_body(&sig_pre_str)),
                ("ELF_IMPORTS", lean.elf_imports.to_owned()),
                ("ELF_OPENS", lean.elf_opens.to_owned()),
                ("FETCHBEFORE", isa.elf_fetch_before(base, lo)),
                ("HFETCHBODY", isa.elf_hfetch_proof(lo - base, len)),
                ("INVM", isa.elf_invm_expr(&p)),
                ("ELFL4BODY", isa.elf_l4_proof(&p, rd_arg)),
                ("CFI_IMPORTS", lean.cfi_imports.to_owned()),
                ("CFI_OPENS", lean.cfi_opens.to_owned()),
                ("CFIBODY", cfi_body),
                ("HYPS_IMPORTS", lean.hyps_imports.to_owned()),
                ("HYPS_OPENS", lean.hyps_opens.to_owned()),
                ("HYPSBODY", hyps_body),
                ("ADDR_IMPORTS", lean.addr_imports.to_owned()),
                ("ADDR_OPENS", lean.addr_opens.to_owned()),
                ("MAIN_IMPORTS", lean.main_imports.to_owned()),
                ("MAIN_OPENS", lean.main_opens.to_owned()),
                ("ELFPATH", relative(&elf_path, &dir)),
                ("ELFNAME", path.to_owned()),
                ("CAND", cand_path.clone()),
                ("SHA", sha.clone()),
                ("D", d.to_string()),
                ("FS", fsize.to_string()),
                ("SEGS", segs),
                ("TEXTSEG", seg(ts)),
                ("ENTRY", hex(elf.entry)),
                ("PHDR", hex(elf.phdr)),
                ("PHNUM", elf.phnum.to_string()),
                ("FO", hex(fo)),
                ("LEN", len.to_string()),
                ("LO", hex(lo)),
                ("HI", hex(hi)),
                ("BASE", hex(base)),
                ("T0", hex(t0)),
                ("TS", hex(tsz)),
                ("JLO", hex(lo - base)),
                ("JHI", hex(hi - base)),
                ("NW", (len / 4).to_string()),
                ("NH", (len / 2).to_string()),
                ("SITES", sites_l),
                ("DECIDE", dec.to_owned()),
                (
                    "OUTSOK",
                    if dead.is_some() || cert.is_none() {
                        String::new()
                    } else {
                        format!("theorem outs_ok : outsAll cert = true := by {dec}\n")
                    },
                ),
                (
                    "DEADK",
                    match &dead {
                        None if stack.is_some() => "[]".into(),
                        Some(k) => format!(
                            "[{}]",
                            k.iter()
                                .map(|(pc, rs)| format!(
                                    "({}, [{}])",
                                    hex(*pc),
                                    rs.iter().map(u8::to_string).collect::<Vec<_>>().join(", ")
                                ))
                                .collect::<Vec<_>>()
                                .join(", ")
                        ),
                        None => String::new(),
                    },
                ),
                ("SIGPRE", sig_pre_str),
                (
                    "OBSV",
                    match (&cert, &hand) {
                        (Some(_), _) => "outsV cert".to_string(),
                        (None, _) => {
                            format!("obsOf [{}]", isa.obs_list(dead_closed, outs_r.as_deref()))
                        }
                    },
                ),
                (
                    "REGIONEQPF",
                    match &hand {
                        Some((_, thm)) => format!("{thm} T"),
                        None => format!(
                            "by\n  rw [show obsV = outsV cert from rfl]\n  exact regionEqV_typed T {p}.RegionOk.region_ok tab_ok zone_ok (noEcall_bindB bindR _)\n    dom_ok entry_ok"
                        ),
                    },
                ),
                (
                    "ZONEOK",
                    if cert.is_some() {
                        format!(
                            "theorem zone_ok : cert.zone = {} := by {dec}\n",
                            self.stack_zone
                        )
                    } else {
                        String::new()
                    },
                ),
                ("FREE", free_str),
                ("PREARG", pre_arg.into()),
                ("PREUSE", contract(free, " hpre")),
                ("PREPARAM", pre_param),
                (
                    "NOFP",
                    if nofp {
                        format!("theorem noFp_ok : noFpR fnR = true := by {dec}\n")
                    } else {
                        String::new()
                    },
                ),
                ("RDARG", rd_arg.into()),
                ("RDUSE", contract(nofp, " hrd")),
                ("RDPARAM", rd_param),
                (
                    "CONTRACTS",
                    match (free, nofp) {
                        (true, true) => String::new(),
                        (false, true) => " H-pre (`PreHyp`),".into(),
                        (true, false) => " H-rdz (`RdHyp`),".into(),
                        (false, false) => " H-pre (`PreHyp`), H-rdz (`RdHyp`),".into(),
                    },
                ),
                ("ZONE", self.stack_zone.to_string()),
                (
                    "STACKS",
                    stack.as_ref().map_or("[]".into(), deadstack::lean_map),
                ),
                ("STACKXR", hexs(&xr)),
                ("STACKXJ", hexs(&xj)),
                ("RETS", hexs(&rets)),
                (
                    "STACKRDPARAM",
                    contract(
                        xr.is_empty(),
                        "\n    (hrds : DeadStackReadHyp E imgL fullDom (initM elfL inL chL fp) stackS stackXr)",
                    ),
                ),
                (
                    "STACKRDARG",
                    if xr.is_empty() {
                        "deadStackReadHyp_nil"
                    } else {
                        "hrds"
                    }
                    .into(),
                ),
                ("STACKRDUSE", contract(xr.is_empty(), " hrds")),
                (
                    "STACKJPARAM",
                    contract(
                        xj.is_empty(),
                        "\n    (hjs : DeadStackJumpHyp E imgL fullDom (initM elfL inL chL fp) stackS stackXj)",
                    ),
                ),
                (
                    "STACKJARG",
                    if xj.is_empty() {
                        "deadStackJumpHyp_nil"
                    } else {
                        "hjs"
                    }
                    .into(),
                ),
                ("STACKJUSE", contract(xj.is_empty(), " hjs")),
                (
                    "STACKCONTRACTS",
                    contract(
                        xr.is_empty(),
                        "; at the reads of `Elf.stackXr`, the read misses the zone's bytes still different (`DeadStackReadHyp`)",
                    ) + &contract(
                        xj.is_empty(),
                        "; at the dynamic jumps of `Elf.stackXj`, the window where the jump lands covers the one before it (`DeadStackJumpHyp`)",
                    ),
                ),
            ],
        };
        fs::create_dir_all(&dir).map_err(|e| format!("{}: {e}", dir.display()))?;
        let write = |m: &str, s: String| {
            fs::write(dir.join(format!("{m}.lean")), s).map_err(|e| format!("{m}.lean: {e}"))
        };
        write(
            "Region",
            isa.region_module(
                &p,
                &stage1,
                cert.as_deref(),
                &fname,
                path,
                &cand_path,
                self.infer(),
            )?,
        )?;
        match &hand {
            Some((module, _)) => write(
                "RegionOk",
                g.fill(&format!(
                    "import @P@.Region\nimport {module}\n\n/-!\nGenerated by `nocompiler-rel l4`: the region's equivalence is the hand-written proof in\n`{module}` (`Elf.region_equiv` fixes its statement), not the checker's certificate.\n-/\n"
                )),
            )?,
            None => write("RegionOk", g.fill(include_str!("l4gen/RegionOk.lean.in")))?,
        }
        use nocompiler_proof::report::AssumptionKind as K;
        let main: (String, &assumptions::Template);
        if let Some(seg) = oop.as_ref().and_then(|o| o.new_seg.as_ref()) {
            let o = oop.as_ref().unwrap();
            g.vars.extend(new_seg_vars(
                &elf,
                seg,
                o.code_len,
                lo,
                len,
                base,
                isa,
                lean.init_l,
            ));
            write("Elf", g.fill(include_str!("l4gen/ElfNewSeg.lean.in")))?;
            main = (
                g.fill(include_str!("l4gen/MainNewSeg.lean.in")),
                &assumptions::MAIN_NEW_SEG,
            );
        } else if oop.is_some() {
            write("Elf", g.fill(include_str!("l4gen/ElfOop.lean.in")))?;
            main = (
                g.fill(include_str!("l4gen/MainOop.lean.in")),
                &assumptions::MAIN,
            );
        } else {
            let l4thm = if stack.is_some() {
                include_str!("l4gen/ElfL4Stack.lean.in")
            } else if dead.is_some() {
                include_str!("l4gen/ElfL4Dead.lean.in")
            } else {
                include_str!("l4gen/ElfL4.lean.in")
            };
            let mut elf_in = include_str!("l4gen/Elf.lean.in").replace("@L4THM@", l4thm);
            if stack.is_some() {
                elf_in = elf_in.replacen(
                    "@ELF_IMPORTS@\n",
                    "@ELF_IMPORTS@\nimport NoCompiler.Rel.Replacement.Mixed.DeadStackScan\n",
                    1,
                );
            }
            write("Elf", g.fill(&elf_in))?;
            main = if stack.is_some() {
                (
                    g.fill(include_str!("l4gen/MainStack.lean.in")),
                    &assumptions::MAIN_STACK,
                )
            } else if dead.is_some() {
                (
                    g.fill(include_str!("l4gen/MainDead.lean.in")),
                    &assumptions::MAIN_DEAD,
                )
            } else {
                (
                    g.fill(include_str!("l4gen/Main.lean.in")),
                    &assumptions::MAIN,
                )
            };
        }
        // the hypotheses the theorem keeps: the template's, and those its placeholders add
        let (main, template) = main;
        let mut declared = assumptions::Declared::of(template);
        if !free {
            declared.add("hpre", K::OriginalProgramObligation);
        }
        if oop.is_none() && !nofp {
            // the candidate's readable footprint misses the replaced bytes
            declared.add("hrd", K::CandidateObligation);
        }
        if oop.is_none() && stack.is_some() {
            if !xr.is_empty() {
                declared.add("hrds", K::OriginalProgramObligation);
            }
            if !xj.is_empty() {
                declared.add("hjs", K::OriginalProgramObligation);
            }
        }
        if oop.is_some() && reached_scan && !enter_x.is_empty() {
            declared.add("hscan_avoid", K::ToolChecked);
            declared.add("hdynX", K::OriginalProgramObligation);
        }
        let assumptions = declared.assumptions(&main, "l4_contracts")?;
        write("Main", main)?;
        let scan_dir = self.lean.join("L4GenScan").join(&self.name);
        if self.kernel_scans && oop.is_none() {
            fs::create_dir_all(&scan_dir).map_err(|e| format!("{}: {e}", scan_dir.display()))?;
            let write_scan = |m: &str, body: String| -> Result<(), String> {
                fs::write(scan_dir.join(format!("{m}.lean")), body)
                    .map_err(|e| format!("{m}.lean: {e}"))
            };
            write_scan("Parsed", g.fill(include_str!("l4gen/Parsed.lean.in")))?;
            write_scan("Cfi", g.fill(include_str!("l4gen/Cfi.lean.in")))?;
            let hyps_dead = if dead.is_some() || stack.is_some() {
                include_str!("l4gen/HypsDead.lean.in")
            } else {
                ""
            };
            write_scan(
                "Hyps",
                g.fill(&include_str!("l4gen/Hyps.lean.in").replace("@HYPSDEAD@", hyps_dead)),
            )?;
            let mut tw = String::new();
            for (i, (a, b)) in tcs.iter().enumerate() {
                let _ = writeln!(
                    tw,
                    "theorem text_{i} : walkT (addrLeaf {} {} {} {fsize} {} callSites {a2} {b2}) {a2} {b2} {d} origTree 0 0 = true := by\n  decide +kernel\n",
                    hex(base),
                    hex(t0),
                    hex(tsz),
                    hex(lo),
                    a2 = hex(*a),
                    b2 = hex(*b)
                );
            }
            let _ = writeln!(
                tw,
                "theorem text_walks (x : Nat) (h1 : {} ≤ x) (h2 : x < {} + {}) : ∃ lo hi, lo ≤ x ∧ x < hi ∧\n    walkT (addrLeaf {} {} {} {fsize} {} callSites lo hi) lo hi {d} origTree 0 0 = true := by",
                hex(t0),
                hex(t0),
                hex(tsz),
                hex(base),
                hex(t0),
                hex(tsz),
                hex(lo)
            );
            pick_chain(&mut tw, &tcs, "text");
            let mut dw = String::new();
            let mut dcs = Vec::new();
            for (a, b) in &ranges {
                for (x, y) in chunks(*a, *b, DATA_CHUNK) {
                    dcs.push((x, if y < *b { y + 3 } else { y }));
                }
            }
            for (i, (a, b)) in dcs.iter().enumerate() {
                let _ = writeln!(
                    dw,
                    "theorem data_{i} : walkT (dataLeaf {} {a2} {b2}) {a2} {b2} {d} origTree 0 0 = true := by\n  decide +kernel\n",
                    hex(lo),
                    a2 = hex(*a),
                    b2 = hex(*b)
                );
            }
            let cond = ranges
                .iter()
                .map(|(a, b)| format!("({} ≤ x ∧ x + 4 ≤ {})", hex(*a), hex(*b)))
                .collect::<Vec<_>>()
                .join(" ∨ ");
            let _ = writeln!(
                dw,
                "/-- **No 4-byte value of the loaded file bytes outside the region is the entry.** -/\ntheorem data_free (x : Nat) (hx : {cond}) :\n    le32At {d} origTree x ≠ some {} := by",
                hex(lo)
            );
            for (i, (a, b)) in dcs.iter().enumerate() {
                let _ = writeln!(
                    dw,
                    "  by_cases c{i} : {} ≤ x ∧ x + 4 ≤ {}\n  · exact dataFree_of_walk (by decide) data_{i} x c{i}.1 c{i}.2",
                    hex(*a),
                    hex(*b)
                );
            }
            let _ = writeln!(dw, "  omega");
            write_scan(
                "Addr",
                g.fill(
                    &include_str!("l4gen/Addr.lean.in")
                        .replace("@TEXTWALKS@", &tw)
                        .replace("@DATAWALKS@", &dw),
                ),
            )?;
        }
        let placement_json = oop.as_ref().map(placement_of);
        let mut report = serde_json::json!({
            "modules": format!("{p}.Main"),
            "dir": dir.display().to_string(),
            "keep": keep.display().to_string(),
            "candidate_elf": keep.join("cand.elf").display().to_string(),
            "call_sites": sites.iter().map(|s| hex(*s)).collect::<Vec<_>>(),
            "prechecks": problems,
            "free_pre": free,
            "placement": placement_json,
            "scan_mode": if self.kernel_scans && oop.is_none() { "kernel" } else { "tool-checked" },
            "scan_dir": (self.kernel_scans && oop.is_none()).then(|| scan_dir.display().to_string()),
            "dead_jump_contract": dead_x,
            "dead_map_x": dead_map_x,
            "dead_stack": stack.as_ref().map(|s| serde_json::json!({
                "zone": self.stack_zone,
                "pcs": s.map.len(),
                "read_contract": s.xr.iter().map(|x| hex(*x)).collect::<Vec<_>>(),
                "jump_contract": s.xj.iter().map(|x| hex(*x)).collect::<Vec<_>>(),
            })),
            "theorem": format!("{p}.Main.l4_contracts"),
            "assumptions": crate::l4gen::assumptions::to_json(&assumptions),
            "built": false,
            "verified": false,
        });
        if self.build {
            let module = format!("{p}.Main");
            let mut trusted = generated_imports(&dir);
            trusted.push(format!("{p}.Region"));
            let proof = ProofBuild {
                lean: &self.lean,
                lean_dir: &lean_dir,
                dir: &dir,
                keep: &keep,
                module: module.clone(),
                theorem: format!("{module}.l4_contracts"),
                trusted,
                untrusted: hand.iter().map(|(m, _)| m.clone()).collect(),
                artifacts: vec![
                    ("original_elf".into(), elf_path.clone(), sha.clone()),
                    (
                        "candidate".into(),
                        fs::canonicalize(&cand_path).map_err(|e| e.to_string())?,
                        sha256_hex(cand_src.as_bytes()),
                    ),
                    (
                        "candidate_elf".into(),
                        keep.join("cand.elf"),
                        sha256_hex(&cand_elf),
                    ),
                ],
                tag: "l4",
            };
            proof.build_and_audit(&mut report)?;
        }
        Ok(report)
    }
}

impl Gen {
    fn fill(&self, t: &str) -> String {
        let out = fill(t, &self.vars);
        assert!(
            !out.split('@')
                .skip(1)
                .step_by(2)
                .any(|k| !k.is_empty() && k.chars().all(|c| c.is_ascii_uppercase())),
            "l4gen: a template placeholder is left"
        );
        out
    }
}

/// Read the candidate's actual relocations after linking, with the exact shared context.
fn linked_candidate_words(
    path: &Path,
    original: &ElfFile,
    text: &Seg,
    lo: u64,
    hi: u64,
    isa: &dyn isa::L4Isa,
) -> Result<Vec<u32>, String> {
    let candidate = parse_elf(fs::read(path).map_err(|e| format!("{}: {e}", path.display()))?)?;
    if candidate.machine != original.machine
        || candidate.segs != original.segs
        || candidate.entry != original.entry
        || candidate.phdr != original.phdr
        || candidate.phnum != original.phnum
    {
        return Err("linked candidate changed the ELF load layout".into());
    }
    let from = text.off + lo - text.vaddr;
    let to = from + hi - lo;
    for seg in &original.segs {
        let end = seg
            .off
            .checked_add(seg.filesz)
            .ok_or("ELF segment size overflow")?;
        if end > original.bytes.len() as u64 || end > candidate.bytes.len() as u64 {
            return Err("linked context has a truncated load segment".into());
        }
        for offset in seg.off..end {
            // The separately linked file can place its section headers differently. The output
            // ELF is patched from the original and retains every original ELF metadata byte.
            if !(from..to).contains(&offset)
                && !(40..48).contains(&offset)
                && original.bytes[offset as usize] != candidate.bytes[offset as usize]
            {
                return Err(format!(
                    "linked candidate changed loaded bytes at {}",
                    hex(offset)
                ));
            }
        }
    }
    let image = Text {
        bytes: &candidate.bytes,
        base: text.vaddr,
        off: text.off,
        size: text.filesz,
    };
    isa.check_linked_region(&image, lo, hi)
}

/// Write an `LD_LLD` wrapper that links `left.elf` at `left_va` and `right.elf` at `right_va`.
fn write_ld_wrapper(
    wrapper: &Path,
    ld: &str,
    left_va: u64,
    right_va: u64,
    fallback: Option<u64>,
    callees: &[(String, u64)],
) -> Result<(), String> {
    let mut defsym = fallback.map_or(String::new(), |a| {
        format!(" --defsym={FALLBACK}={}", hex(a))
    });
    for (n, a) in callees {
        let _ = write!(defsym, " --defsym={n}={}", hex(*a));
    }
    let body = if left_va == right_va && defsym.is_empty() {
        format!("#!/bin/sh\nexec {ld} -Ttext={} \"$@\"\n", hex(left_va))
    } else {
        format!(
            "#!/bin/sh\ncase \"$*\" in\n  *right.elf*) exec {ld} -Ttext={}{defsym} \"$@\" ;;\n  *)           exec {ld} -Ttext={} \"$@\" ;;\nesac\n",
            hex(right_va),
            hex(left_va)
        )
    };
    fs::write(wrapper, body).map_err(|e| e.to_string())?;
    set_exec(wrapper)
}

/// The symbol a hot-patch candidate jumps to for the original's behaviour; the tool binds it to
/// the trampoline (the displaced prologue, then a jump back into the original).
pub(crate) const FALLBACK: &str = "nc_fallback";

/// Whether the candidate's assembly jumps to `nc_fallback` without defining it.
fn uses_fallback(src: &str) -> bool {
    let word = |l: &str| {
        l.split(|c: char| !(c.is_ascii_alphanumeric() || c == '_' || c == '.'))
            .any(|w| w == FALLBACK)
    };
    let code = |l: &str| l.split('#').next().unwrap_or("").trim().to_string();
    let lines: Vec<String> = src.lines().map(code).collect();
    let defined = lines.iter().any(|l| {
        l.starts_with(&format!("{FALLBACK}:"))
            || l.starts_with(&format!(".set {FALLBACK},"))
            || l.starts_with(&format!(".equ {FALLBACK},"))
    });
    !defined && lines.iter().any(|l| word(l))
}

/// The original's functions the candidate calls by name (`call`/`tail` operands it does not
/// define, `nc_fallback` aside) and their addresses in the original ELF.
fn original_callees(src: &str, elf: &[u8]) -> Vec<(String, u64)> {
    let code = |l: &str| l.split('#').next().unwrap_or("").trim().to_string();
    let lines: Vec<String> = src.lines().map(code).collect();
    let defined = |n: &str| {
        lines.iter().any(|l| {
            l.starts_with(&format!("{n}:"))
                || l.starts_with(&format!(".set {n},"))
                || l.starts_with(&format!(".equ {n},"))
        })
    };
    let mut out: Vec<(String, u64)> = Vec::new();
    for l in &lines {
        let mut it = l.split_whitespace();
        let (Some(m), Some(op)) = (it.next(), it.next()) else {
            continue;
        };
        if (m == "call" || m == "tail")
            && op != FALLBACK
            && !defined(op)
            && !out.iter().any(|(n, _)| n == op)
        {
            if let Ok((a, _)) = find_symbol(elf, op) {
                out.push((op.to_owned(), a));
            }
        }
    }
    out
}

/// What the hot patch's `Elf` module (`ElfHotPatch.lean.in`) is made of.
struct HotElf<'a> {
    p: &'a str,
    elf: &'a ElfFile,
    elf_path: &'a Path,
    dir: &'a Path,
    name: &'a str,
    cand: &'a str,
    cand_elf: &'a [u8],
    seg: &'a place::NewSegment,
    code_len: u64,
    entry_patch: &'a [u8],
    tramp_len: u64,
    k: u64,
    lo: u64,
    hi: u64,
    /// The callees' regions `[a, b)`: in the run domain, the same code in both images.
    callees: &'a [(u64, u64)],
    ts: &'a Seg,
    isa: &'a dyn isa::L4Isa,
}

/// The hot patch's `Elf` module: the patched file and its image, the hot region and the
/// whole-program theorem (`refine_hotPatch`) with the fast path and the false branch named.
fn hot_patch_elf(h: &HotElf) -> Result<String, String> {
    let lean = h.isa.lean();
    let plen = h.code_len + h.tramp_len;
    let seg_bytes = h
        .cand_elf
        .get(h.seg.offset as usize..(h.seg.offset + plen) as usize)
        .ok_or("the placed file has no new segment's bytes")?;
    let fsize = h.elf.bytes.len() as u64;
    let d = (0..64).find(|d| 8u64 << d >= fsize).unwrap_or(63);
    let seg = |s: &Seg| {
        format!(
            "⟨{}, {}, {}, {}, {}⟩",
            hex(s.vaddr),
            hex(s.off),
            hex(s.filesz),
            hex(s.memsz),
            s.flags
        )
    };
    let bytes = |b: &[u8]| {
        b.iter()
            .map(|x| format!("0x{x:02x}"))
            .collect::<Vec<_>>()
            .join(", ")
    };
    let (t0, tsz, base) = (h.ts.off, h.ts.filesz, h.ts.vaddr);
    let j_len = h.entry_patch.len() as u64;
    let himax = (h.lo + j_len).max((h.seg.vaddr + plen).div_ceil(0x1000) * 0x1000);
    let mut vars: Vec<(&str, String)> = vec![
        ("P", h.p.to_owned()),
        ("MULTI_ELF_IMPORTS", lean.multi_elf_imports.to_owned()),
        ("MULTI_ELF_OPENS", lean.multi_elf_opens.to_owned()),
        ("AGMINIT", lean.agm_init.to_owned()),
        ("EMACHINE", lean.emachine.to_string()),
        ("ISALABEL", lean.isa_label.to_owned()),
        ("PAGERULES", lean.page_rules.to_owned()),
        ("IMGTYPE", lean.image_type.to_owned()),
        ("CHOICETYPE", lean.choice_type.to_owned()),
        ("COUPLED", lean.coupled_pred.to_owned()),
        ("FPBINDER", lean.fp_binder.to_owned()),
        ("INITL", lean.init_l.to_owned()),
        ("INITR", lean.init_r.to_owned()),
        ("ELFPATH", relative(h.elf_path, h.dir)),
        ("ELFNAME", h.name.to_owned()),
        ("CAND", h.cand.to_owned()),
        ("SHA", sha256_hex(&h.elf.bytes)),
        ("D", d.to_string()),
        ("FS", fsize.to_string()),
        (
            "SEGS",
            format!(
                "[{}]",
                h.elf.segs.iter().map(seg).collect::<Vec<_>>().join(", ")
            ),
        ),
        ("TEXTSEG", seg(h.ts)),
        ("ENTRY", hex(h.elf.entry)),
        ("PHDR", hex(h.elf.phdr)),
        ("PHNUM", h.elf.phnum.to_string()),
        ("LO", hex(h.lo)),
        ("RESUME", hex(h.lo + h.k)),
        ("RESTLEN", hex(h.hi - h.lo - h.k)),
        (
            "CALLEEDOM",
            format!(
                "[{}]",
                h.callees
                    .iter()
                    .map(|(a, b)| format!("({}, {})", hex(*a), hex(b - a)))
                    .collect::<Vec<_>>()
                    .join(", ")
            ),
        ),
        ("BASE", hex(base)),
        ("T0", hex(t0)),
        ("TS", hex(tsz)),
        ("JUMPBYTES", bytes(h.entry_patch)),
        ("JUMPLEN", j_len.to_string()),
        ("JUMPHI", hex(h.lo + j_len)),
        ("FOJUMP", hex(t0 + h.lo - base)),
        ("PLACELEN", plen.to_string()),
        ("SEGBYTES", bytes(seg_bytes)),
        ("HIMAX", hex(himax)),
        (
            "DECIDE",
            nocompiler_typed::prove::decide_tactic().to_owned(),
        ),
    ];
    vars.extend(new_seg_vars(
        h.elf,
        h.seg,
        plen,
        h.lo,
        j_len,
        base,
        h.isa,
        lean.init_l,
    ));
    let out = fill(include_str!("l4gen/ElfHotPatch.lean.in"), &vars);
    // a variable left unfilled: `@NAME@`
    let left = out
        .split('@')
        .skip(1)
        .step_by(2)
        .find(|v| !v.is_empty() && v.chars().all(|c| c.is_ascii_uppercase() || c == '_'));
    if let Some(v) = left {
        return Err(format!("ElfHotPatch.lean.in: `@{v}@` is not filled"));
    }
    Ok(out)
}

/// The template variables of the new-segment binding (`ElfNewSeg.lean.in`, `MainNewSeg.lean.in`).
#[allow(clippy::too_many_arguments)]
fn new_seg_vars(
    elf: &ElfFile,
    seg: &place::NewSegment,
    code_len: u64,
    lo: u64,
    len: u64,
    base: u64,
    isa: &dyn isa::L4Isa,
    init_l: &str,
) -> Vec<(&'static str, String)> {
    let phoff = u64::from_le_bytes(elf.bytes[32..40].try_into().unwrap()) + 56 * seg.phdr_index;
    // the header's address where a LOAD maps it (else nowhere: any address will do)
    let phlo = elf
        .segs
        .iter()
        .find(|s| s.off <= phoff && phoff + 56 <= s.off + s.filesz)
        .map_or(0, |s| s.vaddr + phoff - s.off);
    let hdr = place::new_segment_header(seg, code_len);
    let bytes = hdr
        .iter()
        .map(|b| format!("0x{b:02x}"))
        .collect::<Vec<_>>()
        .join(", ");
    let rs = [(lo, lo + len), (seg.vaddr, seg.vaddr + code_len)];
    let prevs: Vec<String> = rs
        .iter()
        .filter_map(|(start, _)| isa.straddle_prev(*start))
        .filter(|p| !rs.iter().any(|(a, b)| a <= p && p < b))
        .map(hex)
        .collect();
    let win = rs
        .iter()
        .map(|(a, b)| format!("({}, {})", hex(a - base), b - a))
        .collect::<Vec<_>>()
        .join(", ");
    let hfetch = format!(
        "    refine fetchG_eq_outside_list (ps := [{}]) (by decide) (by decide) (by decide)\n      (win := [{win}]) (by decide) (fun j hj => ?_) ?_ pc h\n    · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hj\n      apply getL_getT; omega\n    · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,\n        implies_true, and_true]\n      all_goals decide +kernel",
        prevs.join(", ")
    );
    vec![
        ("VADDR", hex(seg.vaddr)),
        ("VOFF", hex(seg.vaddr - base)),
        ("SOFF", hex(seg.offset)),
        (
            "SEGPAGEEND",
            hex((seg.vaddr + code_len).div_ceil(0x1000) * 0x1000),
        ),
        ("PHOFF", hex(phoff)),
        ("PHLO", hex(phlo)),
        ("PHDRBYTES", bytes),
        ("NEWSEG_HFETCH", hfetch),
        ("INITO", init_l.replace("elfL", "elfO")),
    ]
}

/// Recover linked code words from the relational checker's Lean export without asserting size.
fn code_words(stage: &str, side: &str, lo: u64) -> Result<Vec<u32>, String> {
    let prefix = format!("def code{side} : Code := ⟨{}#64, #[", hex(lo));
    let body = stage
        .lines()
        .find_map(|line| line.strip_prefix(&prefix))
        .and_then(|line| line.strip_suffix("]⟩"))
        .ok_or_else(|| format!("Stage1.lean: code{side} does not start at {}", hex(lo)))?;
    body.split(',')
        .map(|word| {
            word.trim()
                .strip_prefix("0x")
                .and_then(|w| w.strip_suffix("#32"))
                .and_then(|w| u32::from_str_radix(w, 16).ok())
                .ok_or_else(|| format!("Stage1.lean: malformed code{side} word {word}"))
        })
        .collect::<Result<Vec<_>, _>>()
}

/// Recover exactly the linked code region from the relational checker's Lean export.
fn region_words(stage: &str, side: &str, lo: u64, len: u64) -> Result<Vec<u32>, String> {
    let words = code_words(stage, side, lo)?;
    if words.len() as u64 * 4 != len {
        return Err(format!(
            "code{side} has {} bytes; expected {len}",
            words.len() * 4
        ));
    }
    Ok(words)
}

/// The list after `key` (`key` ends with `[`) in `cert`: its items (split at top-level commas),
/// and `cert` with the items replaced by `{name}_k`.
pub(super) fn split_list(
    cert: &str,
    key: &str,
    name: &str,
) -> Result<(String, Vec<String>), String> {
    let i = cert
        .find(key)
        .ok_or(format!("no `{key}` in the certificate"))?
        + key.len();
    let (mut depth, mut items, mut cur) = (1i32, Vec::new(), String::new());
    let mut end = None;
    for (j, ch) in cert[i..].char_indices() {
        match ch {
            '(' | '[' | '⟨' | '{' => depth += 1,
            ')' | ']' | '⟩' | '}' => depth -= 1,
            _ => {}
        }
        if depth == 0 {
            end = Some(i + j);
            break;
        }
        if depth == 1 && ch == ',' {
            items.push(cur.trim().to_owned());
            cur.clear();
        } else {
            cur.push(ch);
        }
    }
    let end = end.ok_or(format!("unbalanced `{key}` list"))?;
    if !cur.trim().is_empty() {
        items.push(cur.trim().to_owned());
    }
    let names: Vec<String> = (0..items.len()).map(|k| format!("{name}_{k}")).collect();
    Ok((
        format!("{}{}{}", &cert[..i], names.join(", "), &cert[end..]),
        items,
    ))
}

/// The left and the right signature bodies of `Stage1.lean` (either inline after `def sig_… : Sig
/// :=` or on the following line, left export first).
fn sig_lines(stage1: &str) -> Result<(String, String), String> {
    let ls: Vec<&str> = stage1.lines().collect();
    let mut v = Vec::new();
    for (i, l) in ls.iter().enumerate() {
        if !l.starts_with("def sig_") {
            continue;
        }
        let Some((_, tail)) = l.split_once(": Sig :=") else {
            continue;
        };
        let tail = tail.trim();
        if !tail.is_empty() {
            v.push(tail.to_owned());
        } else if let Some(next) = ls.get(i + 1) {
            v.push(next.trim().to_owned());
        }
    }
    match v.as_slice() {
        [l, r, ..] => Ok((l.clone(), r.clone())),
        _ => Err("Stage1.lean: no left and right signature".into()),
    }
}

/// Rust mirror of `noFpR` on a signature line: no borrows, no takes, no stack.
fn no_fp(sig: &str) -> bool {
    sig.contains("borrow := [], take := []") && sig.trim_end().ends_with("stack := 0 }")
}

/// Rust mirror of `freePre` on a signature line: `noFpR`, precondition `tt`, the input registers
/// distinct plain variables.
fn free_pre(sig: &str) -> bool {
    let Some(a) = sig.find("inRegs := [") else {
        return false;
    };
    let Some(b) = sig.find("], borrow := ") else {
        return false;
    };
    let regs = &sig[a + "inRegs := [".len()..b];
    let mut vars = BTreeSet::new();
    for e in regs.split('⟨').skip(1) {
        let Some(e) = e.split('⟩').next() else {
            return false;
        };
        let Some(k) = e
            .strip_prefix("0, [(1, ")
            .and_then(|k| k.strip_suffix(")]"))
        else {
            return false;
        };
        if !vars.insert(k.to_owned()) {
            return false;
        }
    }
    no_fp(sig) && sig.contains("take := [], pre := .tt,")
}

/// The certificate's definitions (`pre_k`, `ref_k`, `cert`) and its number of table entries.
fn cert_defs(cert: &str) -> Result<(String, usize), String> {
    let (main, ents) = crate::prove::split_table(cert)?;
    let (main, pres) = split_list(&main, "pre := [", "pre")?;
    let mut t = String::new();
    for (k, e) in pres.iter().enumerate() {
        t += &format!("def pre_{k} : Tm := {e}\n");
    }
    for (k, e) in ents.iter().enumerate() {
        t += &format!("def ref_{k} : List (Tm × Bool) × List Typed.Cert := {e}\n");
    }
    t += &format!("def cert : Cert := {main}\n");
    Ok((t, ents.len()))
}

fn table_thms(cert: &str) -> Result<String, String> {
    let dec = nocompiler_typed::prove::decide_tactic();
    let (mut t, n) = cert_defs(cert)?;
    let ents = 0..n;
    let mut v = Vec::new();
    for k in ents.clone() {
        t += &format!(
            "theorem tab_{k} : (refuteQuery ref_{k}.1).check ref_{k}.2 = true := by {dec}\n"
        );
        v.push(format!("tab_{k}"));
    }
    v.push("trivial".into());
    let tab = if n == 0 {
        "trivial".to_string()
    } else {
        format!("⟨{}⟩", v.join(", "))
    };
    t += &format!("theorem tab_ok : TableOk cert.table := {tab}");
    Ok(t)
}

/// The ELF symbol `name` (`.symtab`, a function): its address and size.
pub(crate) fn find_symbol(b: &[u8], name: &str) -> Result<(u64, u64), String> {
    let (shoff, shnum) = (rd(b, 40, 8)?, rd(b, 60, 2)?);
    for i in 0..shnum {
        let s = (shoff + 64 * i) as usize;
        if rd(b, s + 4, 4)? != 2 {
            continue;
        }
        let (off, size, link) = (rd(b, s + 24, 8)?, rd(b, s + 32, 8)?, rd(b, s + 40, 4)?);
        let strs = rd(b, (shoff + 64 * link) as usize + 24, 8)? as usize;
        for k in 0..size / 24 {
            let e = (off + 24 * k) as usize;
            let n = strs + rd(b, e, 4)? as usize;
            let end = b[n..].iter().position(|&c| c == 0).map_or(n, |z| n + z);
            if &b[n..end] == name.as_bytes() && b[e + 4] & 0xf == 2 {
                let (v, sz) = (rd(b, e + 8, 8)?, rd(b, e + 16, 8)?);
                if sz == 0 {
                    return Err(format!("symbol {name} has size 0: give START:END"));
                }
                return Ok((v, sz));
            }
        }
    }
    Err(format!(
        "no function symbol {name} in .symtab (give START:END)"
    ))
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

/// `target` relative to the directory `from`, for `file_tree`, which reads a relative path from the
/// module's directory: the generated modules move with the checkout.
pub(crate) fn relative(target: &Path, from: &Path) -> String {
    let from = std::env::current_dir().map_or(from.to_path_buf(), |c| c.join(from));
    let from: Vec<_> = from
        .components()
        .filter(|c| !matches!(c, std::path::Component::CurDir))
        .collect();
    let to: Vec<_> = target.components().collect();
    let n = from.iter().zip(&to).take_while(|(a, b)| a == b).count();
    if n <= 1 {
        return target.display().to_string();
    }
    let mut r = PathBuf::new();
    for _ in n..from.len() {
        r.push("..");
    }
    for c in &to[n..] {
        r.push(c);
    }
    r.display().to_string()
}

#[cfg(unix)]
fn set_exec(p: &Path) -> Result<(), String> {
    use std::os::unix::fs::PermissionsExt;
    fs::set_permissions(p, fs::Permissions::from_mode(0o755)).map_err(|e| e.to_string())
}

// No execute bit on Windows: whether a file runs is decided by its extension.
#[cfg(not(unix))]
fn set_exec(_: &Path) -> Result<(), String> {
    Ok(())
}

pub(crate) fn sha256_hex(b: &[u8]) -> String {
    use sha2::Digest;
    sha2::Sha256::digest(b)
        .iter()
        .map(|x| format!("{x:02x}"))
        .collect()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn hot_patch_is_detected_by_the_fallback_symbol() {
        assert!(uses_fallback(
            "f:\n    beqz a0, 1f\n    ret\n1:  tail  nc_fallback\n"
        ));
        assert!(uses_fallback("    j nc_fallback # back to the original\n"));
        // defined in the file (the guard harness): not a hot patch
        assert!(!uses_fallback(
            "nc_fallback:\n    ebreak\n    tail nc_fallback\n"
        ));
        assert!(!uses_fallback(
            "    .set nc_fallback, 0x1000\n    tail nc_fallback\n"
        ));
        // a comment, a longer name or no mention at all
        assert!(!uses_fallback("    ret # never nc_fallback\n"));
        assert!(!uses_fallback(
            "    tail nc_fallback2\n    tail my_nc_fallback\n"
        ));
        assert!(!uses_fallback("    ret\n"));
    }

    #[test]
    fn calls_into_the_original_are_bound_by_name() {
        let elf = std::fs::read(concat!(
            env!("CARGO_MANIFEST_DIR"),
            "/../../examples/deploy/person-orig.elf"
        ))
        .unwrap();
        let rq = "_ZN6tflite5micro29MultiplyByQuantizedMultiplierEiii";
        let src = format!(
            "f:\n    call g\n    call\t{rq}\n    call {rq} # again\n    tail nc_fallback\n\
             g:\n    call no_such_function\n    ret\n"
        );
        // the original's function, once; not the candidate's own `g`, not `nc_fallback`, not
        // a name the ELF lacks
        assert_eq!(original_callees(&src, &elf), vec![(rq.to_owned(), 0x8dbf4)]);
        assert!(original_callees(&format!("{rq}:\n    ret\n    tail {rq}\n"), &elf).is_empty());
    }

    const CAND: &str = "#: fn identity [n]
#:   in a0: int(n)
#:   where 0 ≤ n
#:   out a1: int
#:   stack 0
    .text
    .globl identity
identity:
    mv a1, a0
    ret
";

    /// The result registers come from the parsed signature of the named function.
    #[test]
    fn sig_outs_from_the_structured_signature() {
        assert_eq!(rv64::sig_outs(CAND, "identity"), Some(vec![11]));
        // another function: no signature, every register observed
        assert_eq!(rv64::sig_outs(CAND, "other"), None);
        // a result outside a0–a7
        let s0 = CAND.replace("out a1: int", "out s0: int");
        assert_eq!(rv64::sig_outs(&s0, "identity"), None);
        // a commented-out `out` line is not a result (the old text scan read any `#: … out`)
        let two = CAND.replace("#:   stack 0", "#:   stack 0\n# out a2: int");
        assert_eq!(rv64::sig_outs(&two, "identity"), Some(vec![11]));
    }
}
