{
  lib,
  rustPlatform,
  ...
}:
let
  manifest = lib.importTOML ./Cargo.toml;
in
rustPlatform.buildRustPackage {
  pname = "nocompiler";
  version = manifest.workspace.package.version;

  src = lib.cleanSource ./.;

  cargoLock.lockFile = ./Cargo.lock;
  cargoBuildFlags = [
    "-p"
    "nocompiler-cli"
  ];

  doCheck = false;

  meta = {
    description = "Not Only Compiler. A typed assembly framework for machine-code generation, optimization, and formal verification in Lean 4.";
    homepage = manifest.workspace.package.repository;
    license = lib.licenses.asl20;
    mainProgram = "nocompiler";
    platforms = lib.platforms.linux;
  };
}
