{
  description = "Agda development environment";

  inputs = {
    nixpkgs.url = "github:NixOS/nixpkgs/nixos-unstable";
    agda = {
      url = "github:agda/agda/v2.9.0";
      inputs.nixpkgs.follows = "nixpkgs";
      inputs.flake-parts.inputs.nixpkgs-lib.follows = "nixpkgs";
    };
  };

  outputs =
    { nixpkgs, agda, ... }:
    let
      systems = [
        "x86_64-linux"
        "aarch64-linux"
        "aarch64-darwin"
        "x86_64-darwin"
      ];
    in
    {
      devShells = nixpkgs.lib.genAttrs systems (
        system:
        let
          pkgs = import nixpkgs { inherit system; };
          # Build libraries with the same compiler used in the development shell.
          agdaPackages = pkgs.agdaPackages.override {
            Agda = agda.packages.${system}.base;
          };
        in
        {
          default = pkgs.mkShellNoCC {
            packages = [
              (agdaPackages.agda.withPackages (ps: [ ps.standard-library ]))
            ];
          };
        }
      );
    };
}
