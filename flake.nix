{
  description = "Not Only Compiler Flake";

  inputs.nixpkgs.url = "https://channels.nixos.org/nixpkgs-unstable/nixexprs.tar.zst";

  outputs = inputs: {
    packages = builtins.mapAttrs (system: pkgs: {
      nocompiler = pkgs.callPackage ./package.nix { };

      default = inputs.self.packages.${system}.nocompiler;
    }) inputs.nixpkgs.legacyPackages;

    apps = builtins.mapAttrs (system: _: {
      default = {
        type = "app";
        program = "${inputs.self.packages.${system}.nocompiler}/bin/nocompiler";
      };
    }) inputs.nixpkgs.legacyPackages;
  };
}
