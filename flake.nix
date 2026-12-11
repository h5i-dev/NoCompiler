{
  description = "Not Only Compiler Flake";

  inputs = {
    nixpkgs.url = "https://channels.nixos.org/nixpkgs-unstable/nixexprs.tar.zst";
    rust-overlay = {
      url = "github:oxalica/rust-overlay";
      inputs.nixpkgs.follows = "nixpkgs";
    };
  };
  outputs =
    {
      self,
      nixpkgs,
      rust-overlay,
      ...
    }:
    let
      inherit (nixpkgs) lib;

      nightlyVersion = "2026-09-17";
      rustTargets = [ "riscv64imac-unknown-none-elf" ];

      forAllSystems =
        f:
        lib.genAttrs lib.systems.flakeExposed (
          system:
          let
            pkgs = import nixpkgs {
              inherit system;
              overlays = [ rust-overlay.overlays.default ];
            };

            rustToolchain = pkgs.rust-bin.nightly.${nightlyVersion}.default.override {
              extensions = [
                "llvm-tools"
                "rust-src"
              ];
              targets = rustTargets;
            };
          in
          f {
            inherit
              system
              pkgs
              rustToolchain
              nightlyVersion
              ;
          }
        );
    in
    {

      packages = forAllSystems (
        {
          system,
          pkgs,
          rustToolchain,
          nightlyVersion,
        }:
        {
          nocompiler = pkgs.callPackage ./package.nix { inherit rustToolchain nightlyVersion; };
          default = self.packages.${system}.nocompiler;
        }
      );

      apps = forAllSystems (
        { system, ... }: {
          default = {
            type = "app";
            program = "${self.packages.${system}.nocompiler}/bin/nocompiler";
          };
        }
      );
    };
}
