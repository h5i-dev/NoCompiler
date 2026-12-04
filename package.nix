{
  lib,
  rustPlatform,
  rustToolchain,
  nightlyVersion,
  leanPackages,
  makeWrapper,
  writeShellScriptBin,
  llvmPackages,
  ...
}:
let
  manifest = lib.importTOML ./Cargo.toml;
  inherit (manifest.workspace.package) version;

  mkPinShim =
    name:
    writeShellScriptBin name ''
      case "''${1-}" in
        +*) shift ;;
      esac

      exec ${rustToolchain}/bin/${name} "$@"
    '';

  nocompiler-lean = leanPackages.buildLakePackage {
    pname = "nocompiler-lean";
    inherit version;
    src = lib.cleanSource ./lean;
    buildTargets = [ "NoCompiler" ];
    leanPackageName = "nocompiler";
    lakeHash = "sha256-pQpattmS9VmO3ZIQUFn66az8GSmB4IvYhTTCFn6SUmo=";
    isLibrary = true;
  };

  runtimeTools = [
    (mkPinShim "rustc")
    (mkPinShim "cargo")
    rustToolchain
    leanPackages.lean4 # lean + lake
    llvmPackages.clang # clang
    llvmPackages.lld # ld.lld
    llvmPackages.llvm # llvm-mc, llvm-objdump
  ];
in
rustPlatform.buildRustPackage {
  pname = "nocompiler";
  inherit version;

  src = lib.cleanSource ./.;

  nativeBuildInputs = [ makeWrapper ];

  cargoLock.lockFile = ./Cargo.lock;
  cargoBuildFlags = [
    "-p"
    "nocompiler-cli"
  ];

  doCheck = false;

  postInstall = ''
    # Install the built Lean project next to the binary
    mkdir -p $out/share/nocompiler
    cp -a ${nocompiler-lean} $out/share/nocompiler/lean

    # Point the CLI at the packaged Lean tree
    wrapProgram $out/bin/nocompiler \
      --set NOCOMPILER_LEAN_DIR $out/share/nocompiler/lean \
      --prefix PATH : ${lib.makeBinPath runtimeTools}
  '';

  passthru = {
    lean = nocompiler-lean;
    inherit rustToolchain runtimeTools nightlyVersion;
  };
  meta = {
    description = "Not Only Compiler. A typed assembly framework for machine-code generation, optimization, and formal verification in Lean 4.";
    homepage = manifest.workspace.package.repository;
    license = lib.licenses.asl20;
    mainProgram = "nocompiler";
    platforms = lib.platforms.linux;
  };
}
