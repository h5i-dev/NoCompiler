//! Moved from `prove.rs` (section(s) of `nocompiler-rel prove`; move-only, P10).

#![allow(unused_imports)]

use crate::{rules, sigpre};
use nocompiler_proof::{
    axioms::{AxiomPolicy, Evidence},
    lean_runtime::{self, Completion, Limits, Mode, Run},
};
use serde_json::{Map, Value, json};
use sha2::{Digest, Sha256};
use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::Instant;

#[allow(unused_imports)]
use crate::prove::*;

/// What a relational theorem covers, from the narrowest to the widest (the report's `scope`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, clap::ValueEnum)]
pub enum Scope {
    /// Two functions, from sources or bound to the bytes of linked ELF files.
    Function,
    /// A replaced region in its unchanged context: the replacement theorem (for two sources,
    /// two typed RV64 functions; for two linked ELF files, their bytes bound).
    Region,
    /// The run of the whole linked program.
    Program,
    /// From launch or reset to exit, under the start-up model.
    Deployment,
}

impl Scope {
    pub fn as_str(self) -> &'static str {
        match self {
            Self::Function => "function",
            Self::Region => "region",
            Self::Program => "program",
            Self::Deployment => "deployment",
        }
    }
}

/// The relation a theorem states (the report's `property`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, clap::ValueEnum)]
pub enum Property {
    /// Both sides compute the same results.
    Equivalence,
    /// Every outcome of the candidate is an outcome of the original.
    Refinement,
}

impl Property {
    pub fn as_str(self) -> &'static str {
        match self {
            Self::Equivalence => "equivalence",
            Self::Refinement => "refinement",
        }
    }
}

/// How the theorem is reached (the report's `route`), and the scope and property it gives.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Route {
    /// Several regions of one RV64 ELF (`l4multi`).
    MultiRegion,
    /// A built certificate module bound to two ELF files (AArch64, Thumb-2).
    Certificate,
    /// One RV64 region replaced in place (`l4gen`).
    RegionReplacement,
    /// Two functions bound to the bytes of two linked ELF files (L2).
    ElfBinding,
    /// As `ElfBinding`, and the files agree outside the replaced code.
    InPlace,
    /// Two typed RV64 functions (`RelCheck.verified_replacement`).
    TypedReplacement,
}

impl Route {
    pub(crate) fn as_str(self) -> &'static str {
        match self {
            Self::MultiRegion => "multi-region",
            Self::Certificate => "certificate",
            Self::RegionReplacement => "region-replacement",
            Self::ElfBinding => "elf-binding",
            Self::InPlace => "in-place",
            Self::TypedReplacement => "typed-replacement",
        }
    }

    /// The scope and property of the theorem this route proves.
    pub(crate) fn gives(self) -> (Scope, Property) {
        match self {
            Self::MultiRegion | Self::Certificate | Self::RegionReplacement => {
                (Scope::Deployment, Property::Refinement)
            }
            Self::ElfBinding | Self::InPlace | Self::TypedReplacement => {
                (Scope::Function, Property::Equivalence)
            }
        }
    }
}

/// The replacement route's options (`equiv prove ORIG.elf CAND --function F`, `proof export`).
#[derive(clap::Args, Clone, Default)]
pub struct ReplacementOptions {
    /// Two ELF files: also prove that they are equal outside the replaced region (both
    /// ET_EXEC, the functions at the same address).
    #[arg(long)]
    pub in_place: bool,
    /// A Lean module exporting `MODULE.certificate`, the proof to bind to the two ELF files
    /// (AArch64, Thumb-2; a Thumb pair without it uses the certified firmware pair).
    #[arg(long, value_name = "MODULE", conflicts_with = "in_place")]
    pub certificate: Option<String>,
    /// A hand-written region equivalence `FUNC=Module.theorem` used for FUNC in place of the
    /// checks (repeatable; docs/specification/replacement.md). For one RV64 function,
    /// `FUNC=MODULE:THEOREM` proves the statement `proof export ORIG:FUNC CAND --name NAME` wrote
    /// (`L4Gen.NAME.Region`, the observed registers only).
    #[arg(long, value_name = "FUNC=THEOREM")]
    pub region_proof: Vec<String>,
    /// The Lean module name of the generated instance (`L4Gen.<NAME>`).
    #[arg(long, value_name = "NAME")]
    pub name: Option<String>,
    /// The Lean project that receives the generated modules (default: lean).
    #[arg(long, value_name = "DIR")]
    pub lean_dir: Option<String>,
    /// Replace existing generated modules.
    #[arg(long)]
    pub overwrite: bool,
    /// Opt-in: also generate per-binary Lean scan modules under `L4GenScan.<NAME>*`.
    #[arg(long)]
    pub kernel_scans: bool,
    /// Out-of-place placement address inside `.text` (`HEX`, or `FUNC=HEX` repeatable for
    /// several functions).
    #[arg(long, value_name = "HEX | FUNC=HEX")]
    pub place: Vec<String>,
    /// A new segment, when no unused text holds the candidate, goes just below the lowest
    /// `PT_LOAD` and at or above `HEX`, the deployment's `vm.mmap_min_addr`. The program break
    /// stays, so heap addresses agree. Without it the segment goes above the break.
    #[arg(long, value_name = "HEX")]
    pub low_segment: Option<String>,
    /// The region's stack zone: bytes below the entry `sp` the candidate may leave different,
    /// followed after the region by the stack map.
    #[arg(long)]
    pub stack_zone: Option<u64>,
    /// One function: annotated assembly for the original region, with the same function name as
    /// the candidate (its linked words must match the ELF region).
    #[arg(long, hide = true, value_name = "FILE.s")]
    pub original_asm: Option<std::path::PathBuf>,
    /// One function: the candidate independently linked at the original region address, with
    /// the shared ELF context.
    #[arg(long, hide = true, value_name = "FILE.elf")]
    pub linked_candidate: Option<std::path::PathBuf>,
    /// One function: write the modules even if a precheck of a kernel scan fails.
    #[arg(long, hide = true)]
    pub force: bool,
    /// One function: the registers that may differ after the region (ABI names), for the dead
    /// maps' walks.
    #[arg(long, hide = true, value_name = "REGS")]
    pub dead_regs: Option<String>,
    /// One function: a candidate indirect call edge SOURCE:ENTRY (hex), whose coverage the
    /// caller proves in Lean.
    #[arg(long = "indirect-call", hide = true, value_parser = crate::deployment::analysis::continuations::parse_edge)]
    pub indirect_calls: Vec<(u64, u64)>,
}

impl ReplacementOptions {
    /// The first option given that only the replacement route takes.
    pub fn first_given(&self) -> Option<&'static str> {
        [
            ("--in-place", self.in_place),
            ("--certificate", self.certificate.is_some()),
            ("--region-proof", !self.region_proof.is_empty()),
            ("--name", self.name.is_some()),
            ("--lean-dir", self.lean_dir.is_some()),
            ("--overwrite", self.overwrite),
            ("--kernel-scans", self.kernel_scans),
            ("--place", !self.place.is_empty()),
            ("--low-segment", self.low_segment.is_some()),
            ("--stack-zone", self.stack_zone.is_some()),
            ("--original-asm", self.original_asm.is_some()),
            ("--linked-candidate", self.linked_candidate.is_some()),
            ("--force", self.force),
            ("--dead-regs", self.dead_regs.is_some()),
            ("--indirect-call", !self.indirect_calls.is_empty()),
        ]
        .into_iter()
        .find_map(|(n, on)| on.then_some(n))
    }

    /// The Lean project (`--lean-dir`, default `lean`).
    pub fn lean(&self) -> String {
        self.lean_dir.clone().unwrap_or_else(|| "lean".into())
    }
}

/// Prove that the candidate replaces the original: the strongest theorem available for the
/// inputs (ISA from the ELF), reported with the scope it covers and the assumptions left.
pub struct VerifyArgs {
    /// The original: a linked ELF file with `:FUNCTION[,FUNCTION…]` or `:START:END`, or RV64
    /// assembly `FILE.s[:FUNCTION]`.
    pub left: String,
    /// The candidate: assembly `FILE.s[:FUNCTION]` (one per function, comma-separated), or a
    /// linked ELF file.
    pub right: String,
    /// Store proof artifacts under this directory.
    pub keep: Option<String>,
    /// `Prove`: build and audit; `Export`: write the modules only.
    pub mode: VerificationMode,
    /// What the theorem must cover at least (default: what the inputs give).
    pub scope: Option<Scope>,
    /// The relation required.
    pub property: Option<Property>,
    /// The region certificate's proposer (`lean` or `rust`; default lean).
    pub infer: Option<String>,
    /// A supplied region certificate.
    pub cert: Option<String>,
    pub opts: ReplacementOptions,
}

/// The Lean name of a generated instance: the ELF's stem (and the function), alphanumeric,
/// starting with a capital.
pub(crate) fn l4_name(elf: &str, func: Option<&str>) -> String {
    let stem = std::path::Path::new(elf)
        .file_stem()
        .and_then(|s| s.to_str())
        .unwrap_or("Multi");
    let mut out = String::new();
    for part in std::iter::once(stem).chain(func) {
        let mut cs: Vec<char> = part.chars().filter(|c| c.is_ascii_alphanumeric()).collect();
        if let Some(c) = cs.first_mut() {
            *c = c.to_ascii_uppercase();
        }
        out.extend(cs);
    }
    if out.starts_with(|c: char| c.is_ascii_uppercase()) {
        out
    } else {
        format!("M{out}")
    }
}

/// The ELF machine of a file (`e_machine`), if it is an ELF file.
pub(crate) fn elf_machine(path: &str) -> Option<u16> {
    use std::io::Read;
    let mut head = [0u8; 20];
    std::fs::File::open(path).ok()?.read_exact(&mut head).ok()?;
    (head[..4] == *b"\x7fELF").then(|| u16::from_le_bytes([head[18], head[19]]))
}

pub(crate) const EM_ARM: u16 = 40;
pub(crate) const EM_AARCH64: u16 = 183;
pub(crate) const EM_RISCV: u16 = 243;

/// `ORIG.elf:F1,F2,…`: the ELF and the function names, when more than one (or one, with a
/// hand-written region proof, which the multi-region instance takes).
pub(crate) fn multi_functions(left: &str, region_proof: bool) -> Option<(&str, Vec<&str>)> {
    let (elf, fs) = left.rsplit_once(':')?;
    if !fs.contains(',')
        && !(region_proof && matches!(elf_machine(elf), Some(EM_RISCV | EM_AARCH64)))
    {
        return None;
    }
    Some((elf, fs.split(',').collect()))
}

impl VerifyArgs {
    /// `--region-proof F=MODULE:THEOREM` for the one replaced function: the single-region
    /// instance's hand route, whose `MODULE` imports `L4Gen.<NAME>.Region` (written by
    /// `proof export ORIG:FUNC CAND --name NAME`) and proves `Elf.region_equiv`'s statement (the
    /// observed registers only, `RegionEqV … obsV`). `F=Module.theorem` goes to the multi-region
    /// instance instead.
    fn single_region_proof(&self) -> Option<(&str, &str)> {
        let [p] = self.opts.region_proof.as_slice() else {
            return None;
        };
        let (_, what) = self.left.split_once(':')?;
        let (f, proof) = p.split_once('=')?;
        (f == what).then_some(())?;
        proof.split_once(':')
    }

    /// `prove ORIG.elf CAND.s --function FUNC` (or `ORIG.elf:START:END`), RV64: the generated L4
    /// instance (`l4gen`), built.
    pub(crate) fn run_l4(&self) -> (serde_json::Map<String, Value>, u8) {
        let mut res = serde_json::Map::new();
        let (elf, what) = self.left.split_once(':').unwrap_or((&self.left, ""));
        let func = (!what.contains(':') && !what.is_empty()).then_some(what);
        let o = &self.opts;
        let low_segment = match o.low_segment.as_deref().map(crate::l4gen::parse_hex) {
            None => None,
            Some(Ok(v)) => Some(v),
            Some(Err(e)) => {
                res.insert("error".into(), json!(format!("--low-segment: {e}")));
                return (res, 2);
            }
        };
        let args = crate::l4gen::L4Args {
            region: self.left.clone(),
            cand: self.right.clone(),
            name: o
                .name
                .clone()
                .unwrap_or_else(|| l4_name(elf, func.or(Some("Region")))),
            lean: o.lean().into(),
            keep: self.keep.clone().map(Into::into),
            build: self.mode == VerificationMode::Prove,
            force: o.force,
            overwrite: o.overwrite,
            kernel_scans: o.kernel_scans,
            place: o.place.first().cloned(),
            low_segment,
            stack_zone: o.stack_zone.unwrap_or(0),
            original_asm: o.original_asm.clone(),
            linked_candidate: o.linked_candidate.clone(),
            dead_regs: o.dead_regs.clone(),
            indirect_calls: o.indirect_calls.clone(),
            infer: self.infer.clone().unwrap_or_else(|| "lean".into()),
            cert: self.cert.clone().map(Into::into),
            region_proof: self
                .single_region_proof()
                .map(|(m, t)| (m.to_owned(), t.to_owned())),
            ..Default::default()
        };
        match args.generate() {
            Ok(Value::Object(m)) => {
                // Verified only through the audit (`l4gen::ProofBuild`): built is not enough.
                let verified = m.get("verified").and_then(Value::as_bool) == Some(true);
                res.extend(m);
                if verified {
                    res.insert("status".into(), json!("verified-l4"));
                    (res, 0)
                } else if self.mode == VerificationMode::Export {
                    res.insert("status".into(), json!("generated"));
                    (res, 0)
                } else {
                    res.insert("status".into(), json!("not-established"));
                    res.insert("reason".into(), json!("audit-failed"));
                    res.insert(
                        "error".into(),
                        json!("built without an accepted proof audit"),
                    );
                    (res, 1)
                }
            }
            Ok(v) => {
                res.insert("status".into(), json!("tool-error"));
                res.insert("error".into(), json!(format!("unexpected report {v}")));
                (res, 6)
            }
            Err(e) => {
                res.insert("status".into(), json!("not-established"));
                res.insert("reason".into(), json!(l4_failure_reason(&e)));
                res.insert("error".into(), json!(e));
                (res, 1)
            }
        }
    }

    /// `prove ORIG.elf C1.s,C2.s --function F1,F2`: the multi-region L4 instance (`l4multi`).
    pub(crate) fn run_multi(&self, elf: &str, fs: &[&str]) -> (serde_json::Map<String, Value>, u8) {
        let mut res = serde_json::Map::new();
        let cands: Vec<&str> = self.right.split(',').collect();
        let err = |m: String| {
            let mut r = serde_json::Map::new();
            r.insert("status".into(), json!("invalid-input"));
            r.insert("error".into(), json!(m));
            (r, 3u8)
        };
        if cands.len() != fs.len() {
            return err(format!(
                "{} functions but {} candidates (CANDIDATE is C1.s,C2.s,… in the same order)",
                fs.len(),
                cands.len()
            ));
        }
        let mut proofs = std::collections::BTreeMap::new();
        let o = &self.opts;
        for p in &o.region_proof {
            match p.split_once('=') {
                Some((f, t)) if fs.contains(&f) => {
                    proofs.insert(f, t);
                }
                _ => {
                    return err(format!(
                        "--region-proof {p}: expected FUNC=THEOREM, FUNC one of {fs:?}"
                    ));
                }
            }
        }
        let regions = fs
            .iter()
            .zip(&cands)
            .map(|(f, c)| match proofs.get(f) {
                Some(t) => format!("{f}:{c}@{t}"),
                None => format!("{f}:{c}"),
            })
            .collect();
        let name = o.name.clone().unwrap_or_else(|| l4_name(elf, None));
        let spec = crate::l4multi::MultiSpec {
            elf: elf.to_owned(),
            regions,
            name,
            lean: o.lean().into(),
            keep: self.keep.clone().map(Into::into),
            build: self.mode == VerificationMode::Prove,
            force: false,
            overwrite: o.overwrite,
            kernel_scans: o.kernel_scans,
            place: o.place.clone(),
        };
        match spec.generate() {
            Ok(v) => {
                let verified = v.get("verified").and_then(Value::as_bool) == Some(true);
                res.insert(
                    "status".into(),
                    json!(if verified {
                        "verified-l4"
                    } else if self.mode == VerificationMode::Export {
                        "generated"
                    } else {
                        "not-established"
                    }),
                );
                if !verified && self.mode != VerificationMode::Export {
                    res.insert("reason".into(), json!("audit-failed"));
                }
                if let Value::Object(m) = v {
                    res.extend(m);
                }
                let code = if verified || self.mode == VerificationMode::Export {
                    0
                } else {
                    1
                };
                (res, code)
            }
            Err(e) => {
                res.insert("status".into(), json!("not-established"));
                res.insert("reason".into(), json!(l4_failure_reason(&e)));
                res.insert("error".into(), json!(e));
                (res, 1)
            }
        }
    }
}

/// Why a generated L4 instance is not established, from its generation error.
pub(crate) fn l4_failure_reason(e: &str) -> &'static str {
    if e.starts_with(crate::l4gen::AUDIT_FAILED) {
        "audit-failed"
    } else if e.starts_with(crate::l4gen::BUILD_FAILED) {
        "build-failed"
    } else if e.contains("not accepted") {
        "checker-incomplete"
    } else {
        "generation-failed"
    }
}

/// What a verified result covers: `scope`, `property` and `route` (and the former `level`), the
/// status `proved`, and the assumptions left (`assumptions`: the generated theorem's, else the
/// result's `hypotheses`).
pub(crate) fn report_level(res: &mut serde_json::Map<String, Value>, route: Route) {
    let level = match res.get("status").and_then(Value::as_str) {
        Some("verified-l4") => "L4",
        Some("verified-l2") => "L2",
        Some("verified-replacement") => "region",
        _ => return,
    };
    let (scope, property) = route.gives();
    res.insert("status".into(), json!("proved"));
    res.insert("level".into(), json!(level));
    res.insert("scope".into(), json!(scope.as_str()));
    res.insert("property".into(), json!(property.as_str()));
    res.insert("route".into(), json!(route.as_str()));
    if !res.contains_key("assumptions") {
        let hs = res.get("hypotheses").and_then(Value::as_array).cloned();
        res.insert(
            "assumptions".into(),
            json!(
                hs.unwrap_or_default()
                    .iter()
                    .map(assumption)
                    .collect::<Vec<_>>()
            ),
        );
    }
}

/// One entry of a result's `hypotheses` as an assumption `{name, kind, statement?}`: `kind` is
/// `input-precondition` (what the caller of the function guarantees: entry states, return
/// address, precondition), `deployment` (how the code is loaded and protected) or `environment`
/// (the machine and the system around it).
pub(crate) fn assumption(h: &Value) -> Value {
    let name = h
        .get("name")
        .or(Some(h))
        .and_then(Value::as_str)
        .unwrap_or_default();
    let kind = match (name, h.get("category").and_then(Value::as_str)) {
        ("leftReady" | "rightReady" | "mapped" | "protectCode", _) => "deployment",
        ("entries" | "retR" | "pre", _) | (_, Some("input-contract")) => "input-precondition",
        _ => "environment",
    };
    let mut a = json!({"name": name, "kind": kind});
    if let Some(w) = h.get("what") {
        a["statement"] = w.clone();
    }
    a
}

impl VerifyArgs {
    pub fn run(&self) -> std::process::ExitCode {
        // the ISA from the original ELF and the certificate module
        let left_elf = crate::deployment::image::elf_path(&self.left)
            .or_else(|| elf_machine(&self.left).map(|_| self.left.as_str()));
        let right_elf = crate::deployment::image::elf_path(&self.right)
            .or_else(|| elf_machine(&self.right).map(|_| self.right.as_str()));
        let machine = left_elf.and_then(elf_machine);
        let certificate = self.opts.certificate.as_deref();
        let invalid = |error: String| {
            let res = serde_json::Map::from_iter([
                ("status".into(), json!("invalid-input")),
                ("error".into(), json!(error)),
            ]);
            (res, 3u8)
        };
        let multi = multi_functions(&self.left, !self.opts.region_proof.is_empty())
            .filter(|_| self.single_region_proof().is_none());
        let route = if self.single_region_proof().is_some() && machine == Some(EM_RISCV) {
            Route::RegionReplacement
        } else if !self.opts.region_proof.is_empty() && multi.is_none() {
            return finish(invalid(
                "--region-proof applies to RV64 ORIG.elf CANDIDATE --function FUNC[,FUNC]".into(),
            ));
        } else if multi.is_some() {
            Route::MultiRegion
        } else if machine == Some(EM_ARM) || (certificate.is_some() && machine == Some(EM_AARCH64))
        {
            Route::Certificate
        } else if matches!(machine, Some(EM_RISCV | EM_AARCH64))
            && right_elf.is_none()
            && !self.opts.in_place
        {
            Route::RegionReplacement
        } else if crate::deployment::image::is_elf_pair(&self.left, &self.right) {
            if self.opts.in_place {
                Route::InPlace
            } else {
                Route::ElfBinding
            }
        } else if self.opts.in_place {
            return finish(invalid("--in-place applies to two linked ELF files".into()));
        } else {
            Route::TypedReplacement
        };
        // What the inputs can give, against what was asked for, before any proof is run.
        let (scope, property) = route.gives();
        // `region` asks for the replacement route, which every route here is
        if let Some(want) = self.scope.filter(|w| *w > scope && *w > Scope::Region) {
            return finish(invalid(format!(
                "--scope {}: these inputs give a {}-scope theorem ({}); a program or deployment \
                 theorem needs ORIG.elf CANDIDATE --function FUNC, or two ELF files with \
                 --certificate",
                want.as_str(),
                scope.as_str(),
                route.as_str()
            )));
        }
        if self.property == Some(Property::Equivalence) && property == Property::Refinement {
            return finish(invalid(format!(
                "--property equivalence: the {} route proves refinement ({}-scope)",
                route.as_str(),
                scope.as_str()
            )));
        }
        let deployed = match route {
            Route::MultiRegion => {
                let (elf, fs) = multi.expect("route");
                Some(self.run_multi(elf, &fs))
            }
            Route::Certificate if machine == Some(EM_ARM) => {
                Some(crate::deployment::image::verify_thumb_l4(
                    left_elf.unwrap_or(&self.left),
                    right_elf.unwrap_or(&self.right),
                    certificate,
                    self.keep.as_deref(),
                ))
            }
            Route::Certificate => Some(crate::deployment::image::verify_a64_l4(
                left_elf.unwrap_or(&self.left),
                right_elf.unwrap_or(&self.right),
                certificate.expect("route"),
                self.keep.as_deref(),
            )),
            Route::RegionReplacement => Some(self.run_l4()),
            Route::ElfBinding | Route::InPlace => Some(crate::deployment::image::verify(
                &self.left,
                &self.right,
                self.keep.as_deref(),
                self.opts.in_place,
            )),
            Route::TypedReplacement => None,
        };
        if let Some((mut res, code)) = deployed {
            report_level(&mut res, route);
            return finish((res, code));
        }
        let o = Opts {
            left: self.left.clone(),
            right: self.right.clone(),
            keep: self.keep.clone(),
            infer: "lean".into(),
            kernel: true,
            mode: VerificationMode::Prove,
            replacement: true,
            ..Opts::default()
        };
        let missing = [&o.left, &o.right].into_iter().find_map(|spec| {
            let (path, _) = source_spec(spec);
            std::fs::read_to_string(&path)
                .err()
                .map(|e| format!("{path}: {e}"))
        });
        let (mut res, code) = if let Some(error) = missing {
            (
                Map::from_iter([
                    ("status".into(), json!("invalid-input")),
                    ("error".into(), json!(error)),
                ]),
                3,
            )
        } else {
            match prove(&o) {
                Ok(result) => result,
                Err(e) => (Map::from_iter([("error".into(), json!(e))]), 6),
            }
        };
        let success = code == 0 && res.get("theorem").is_some();
        let code = if success {
            res.insert("status".into(), json!("verified-replacement"));
            report_level(&mut res, route);
            0
        } else {
            res.entry("status").or_insert_with(|| {
                json!(if code == 6 {
                    "tool-error"
                } else {
                    "not-established"
                })
            });
            match res["status"].as_str() {
                Some("invalid-input") => 3,
                Some("unsupported") => 4,
                Some("resource-limit") => 5,
                Some("tool-error") => 6,
                _ => 1,
            }
        };
        finish((res, code))
    }
}

/// Print a replacement report (JSON on stdout, the status on stderr) and exit with its code.
fn finish((mut res, code): (serde_json::Map<String, Value>, u8)) -> std::process::ExitCode {
    res.insert("schema_version".into(), json!(1));
    eprintln!("{}", res["status"].as_str().unwrap_or_default());
    println!("{}", Value::Object(res));
    std::process::ExitCode::from(code)
}
