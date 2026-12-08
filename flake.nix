{
  description = "twinpeaks: compact dyadic Merkle + GGM blinded signatures";

  inputs = {
    nixpkgs.url = "nixpkgs/nixos-26.05";
    nixos-unstable.url = "nixpkgs/nixos-unstable-small";

    flake-utils.url = "github:numtide/flake-utils";

    command-utils = {
      url = "git+https://tangled.org/expede.wtf/nix-command-utils";
      inputs.flake-utils.follows = "flake-utils";
      inputs.nixpkgs.follows = "nixpkgs";
    };

    rust-overlay = {
      url = "github:oxalica/rust-overlay";
      inputs.nixpkgs.follows = "nixpkgs";
    };
  };

  outputs = {
    self,
    command-utils,
    flake-utils,
    nixos-unstable,
    nixpkgs,
    rust-overlay,
  } @ inputs:
    flake-utils.lib.eachDefaultSystem (
      system: let
        overlays = [
          (import rust-overlay)
        ];

        pkgs = import nixpkgs {
          inherit system overlays;
          config.allowUnfree = true;
        };

        unstable = import nixos-unstable {
          inherit system overlays;
          config.allowUnfree = true;
        };

        # Single sources of truth for versions that must agree across files.
        # Each is read from the manifest that owns it so the flake cannot drift.
        manifest = builtins.fromTOML (builtins.readFile ./Cargo.toml);

        # Toolchain: rust-toolchain.toml (also read by rustup on non-Nix runners).
        rustVersion = (builtins.fromTOML (builtins.readFile ./rust-toolchain.toml)).toolchain.channel;

        # Minimum supported Rust version: `package.rust-version`.
        # rust-overlay keys are full `x.y.z`; Cargo allows `x.y`.
        msrv = let
          v = manifest.package.rust-version;
        in
          if builtins.length (pkgs.lib.splitString "." v) == 2
          then "${v}.0"
          else v;

        msrv-toolchain = pkgs.rust-bin.stable.${msrv}.minimal;

        rust-toolchain = pkgs.rust-bin.stable.${rustVersion}.default.override {
          extensions = [
            "cargo"
            "clippy"
            "llvm-tools-preview"
            "rust-src"
            "rust-std"
          ];

          targets = [
            "aarch64-apple-darwin"
            "x86_64-apple-darwin"

            "x86_64-unknown-linux-musl"
            "aarch64-unknown-linux-musl"

            "wasm32-unknown-unknown"
            "thumbv6m-none-eabi"
          ];
        };

        verus = pkgs.callPackage ./nix/verus.nix {inherit rust-toolchain;};

        # One Rust version is pinned in four places: rust-toolchain.toml, the
        # toolchain the Verus release links (nix/verus.nix), the `cargo +x.y.z`
        # in verification/deps_args.py, and the Verus version verify.sh
        # expects. Checked at evaluation, so a partial bump fails with a clear
        # message instead of an rlib-version or "toolchain not found" error.
        verify-sh-verus = let
          m = builtins.match ".*\nexpected=([^\n]+)\n.*" (builtins.readFile ./verification/verify.sh);
        in
          if m == null
          then throw "verification/verify.sh: no `expected=` Verus version"
          else builtins.head m;

        pins-agree = assert pkgs.lib.assertMsg (verus.rustVersion == rustVersion)
        "rust-toolchain.toml pins ${rustVersion}, Verus ${verus.version} needs ${verus.rustVersion}";
        assert pkgs.lib.assertMsg (verify-sh-verus == verus.version)
        "verification/verify.sh expects Verus ${verify-sh-verus}, nix/verus.nix provides ${verus.version}";
        assert pkgs.lib.assertMsg
        (pkgs.lib.hasInfix "\"+${rustVersion}\"" (builtins.readFile ./verification/deps_args.py))
        "verification/deps_args.py does not build with cargo +${rustVersion}"; true;

        # deps_args.py runs `cargo +1.99.1 ...` (a rustup convention). There is
        # no rustup in this shell, so this cargo shim accepts the pinned
        # version and routes everything to the pinned toolchain.
        cargo-shim = pkgs.writeShellScriptBin "cargo" ''
          case "''${1-}" in
            +${rustVersion})
              shift
              ;;
            +*)
              echo "cargo shim: unsupported toolchain override '$1'" >&2
              echo "(this Nix shell only provides ${rustVersion})" >&2
              exit 1
              ;;
          esac
          exec "${rust-toolchain}/bin/cargo" "$@"
        '';

        # ------------------------------------------------------------------
        # CI checks: each is a standalone `nix run .#ci-<name>` app so hosted
        # CI and local runs execute byte-identical commands.
        # ------------------------------------------------------------------

        # `stdenv.cc` is the linker for build scripts and host test binaries;
        # without it the apps silently depend on whatever `cc` the host has.
        ci-env = [
          pkgs.stdenv.cc
          rust-toolchain
        ];

        # Rust's std links `-liconv` on darwin. A mkShell puts libiconv on the
        # cc wrapper's search path; these standalone apps have to do it
        # themselves (clang honours LIBRARY_PATH).
        link-env = pkgs.lib.optionalString pkgs.stdenv.isDarwin ''
          export LIBRARY_PATH="${pkgs.libiconv}/lib''${LIBRARY_PATH:+:$LIBRARY_PATH}"
        '';

        mkCheck = name: text:
          pkgs.writeShellApplication {
            name = "twinpeaks-${name}";
            runtimeInputs = ci-env;
            text = ''
              ${link-env}
              set -x
              ${text}
            '';
          };

        ci-checks = {
          ci-fmt = mkCheck "ci-fmt" ''
            cargo fmt --all --check
          '';

          ci-clippy = mkCheck "ci-clippy" ''
            # Default features first: the all-features build below would hide
            # a break in the default configuration consumers actually get.
            cargo check --all-targets
            cargo clippy --all-targets --all-features -- -D warnings
          '';

          ci-test = mkCheck "ci-test" ''
            cargo test
            cargo test --all-features
          '';

          ci-doc = mkCheck "ci-doc" ''
            cargo test --doc --all-features
            RUSTDOCFLAGS="-D warnings" cargo doc --no-deps --all-features
          '';

          # The host check proves the feature gates are self-consistent; the
          # thumbv6m check proves no_std (that target has no `std` at all, so
          # any dependency that pulls it in fails to build).
          ci-no-std = mkCheck "ci-no-std" ''
            cargo check --no-default-features
            cargo check --no-default-features --target thumbv6m-none-eabi
          '';

          # Build with the `rust-version` from Cargo.toml (${msrv}) so the
          # advertised MSRV is real. Library consumers resolve fresh rather
          # than using our committed Cargo.lock, so do the same: re-resolve,
          # preferring MSRV-compatible versions, and restore the committed
          # lockfile afterwards.
          ci-msrv = pkgs.writeShellApplication {
            name = "twinpeaks-ci-msrv";
            runtimeInputs = [msrv-toolchain pkgs.coreutils pkgs.stdenv.cc];
            text = ''
              ${link-env}
              export CARGO_RESOLVER_INCOMPATIBLE_RUST_VERSIONS=fallback
              committed_lock="$(mktemp)"
              cp Cargo.lock "$committed_lock"
              trap 'mv "$committed_lock" Cargo.lock' EXIT
              set -x
              cargo generate-lockfile
              cargo --version
              cargo check
              cargo check --no-default-features
            '';
          };
        };

        # Lean 4 model of the spec (lean/). elan installs the toolchain named
        # in lean/lean-toolchain, the way rustup reads rust-toolchain.toml.
        # `--wfail` keeps the build warning-free, so toolchain bumps surface
        # deprecations immediately instead of letting them pile up.
        ci-lean = pkgs.writeShellApplication {
          name = "twinpeaks-ci-lean";
          runtimeInputs = [pkgs.elan pkgs.git];
          text = ''
            set -x
            cd "$(git rev-parse --show-toplevel)/lean"
            lake build --wfail
          '';
        };

        # Verus proofs of the Rust crate: the trusted-boundary audit, the
        # `--no-cheating` core, then the full crate (exports twinpeaks.vir +
        # libtwinpeaks.rlib to verification/build/).
        ci-verus = assert pins-agree;
          pkgs.writeShellApplication {
            name = "twinpeaks-ci-verus";
            # cargo-shim first: it must shadow the toolchain's `cargo`.
            runtimeInputs = [cargo-shim verus rust-toolchain pkgs.git pkgs.python3 pkgs.stdenv.cc];
            text = ''
              ${link-env}
              set -x
              cd "$(git rev-parse --show-toplevel)"
              bash verification/verify.sh
            '';
          };

        # `cargo mutants` exits 2 for missed mutants, 3 for timeouts only.
        ci-mutants = mkCheck "ci-mutants" ''
          cargo mutants "$@" || [ $? -eq 3 ]
        '';

        proof-checks = {inherit ci-lean ci-verus;};

        ci-all = pkgs.writeShellApplication {
          name = "twinpeaks-ci";
          runtimeInputs = pkgs.lib.attrValues ci-checks ++ pkgs.lib.attrValues proof-checks;
          text =
            pkgs.lib.concatMapStringsSep "\n"
            (check: "twinpeaks-${check}")
            (builtins.attrNames ci-checks ++ builtins.attrNames proof-checks)
            + ''

              echo
              echo "NOT RUN here:"
              echo "  nix run .#ci-mutants  # mutation testing (slow)"
            '';
        };

        cargoPath = "${rust-toolchain}/bin/cargo";

        format-pkgs = with pkgs; [
          alejandra
          nixpkgs-fmt
          taplo
        ];

        cargo-installs = with pkgs; [
          cargo-audit
          cargo-deny
          cargo-expand
          cargo-hack
          cargo-mutants
          cargo-nextest
          cargo-outdated
          cargo-semver-checks
          cargo-sort
          cargo-udeps
          cargo-watch
          typos
        ];

        # Built-in command modules from nix-command-utils
        rust = command-utils.rust.${system};
        cmd = command-utils.cmd.${system};

        projectCommands = {
          "release:host" =
            cmd "Build release for ${system}"
            "${cargoPath} build --release";

          "test:no_std" =
            cmd "Check no_std builds (host + thumbv6m)"
            ''exec ${ci-checks.ci-no-std}/bin/twinpeaks-ci-no-std "$@"'';

          "check:msrv" =
            cmd "Check twinpeaks builds on the MSRV (${msrv})"
            ''exec ${ci-checks.ci-msrv}/bin/twinpeaks-ci-msrv "$@"'';

          "test:mutants" =
            cmd "Run mutation testing (slow; pass --in-diff <file> to scope)"
            ''exec ${ci-mutants}/bin/twinpeaks-ci-mutants "$@"'';

          "proofs" = cmd "Check all proofs (Lean model + Verus)" ''
            set -e
            ${ci-lean}/bin/twinpeaks-ci-lean
            ${ci-verus}/bin/twinpeaks-ci-verus
          '';

          "proofs:lean" =
            cmd "Check the Lean 4 model in lean/"
            ''exec ${ci-lean}/bin/twinpeaks-ci-lean "$@"'';

          "proofs:verus" =
            cmd "Verify the Rust crate with Verus (verification/verify.sh)"
            ''exec ${ci-verus}/bin/twinpeaks-ci-verus "$@"'';

          "ci" =
            cmd "Run the full CI suite (same checks as hosted CI)"
            ''exec ${ci-all}/bin/twinpeaks-ci "$@"'';

          "ci:quick" = cmd "Run quick CI checks (fmt, clippy, test)" ''
            set -e
            ${ci-checks.ci-fmt}/bin/twinpeaks-ci-fmt
            ${ci-checks.ci-clippy}/bin/twinpeaks-ci-clippy
            ${ci-checks.ci-test}/bin/twinpeaks-ci-test
          '';
        };

        command_menu = command-utils.commands.${system} [
          # Rust commands
          (rust.audit {cargo-audit = pkgs.cargo-audit;})
          (rust.build {cargo = pkgs.cargo;})
          (rust.test {
            cargo = pkgs.cargo;
            cargo-watch = pkgs.cargo-watch;
          })
          (rust.lint {cargo = pkgs.cargo;})
          (rust.fmt {cargo = pkgs.cargo;})
          (rust.doc {cargo = pkgs.cargo;})
          (rust.watch {cargo-watch = pkgs.cargo-watch;})
          (rust.semver {cargo-semver-checks = pkgs.cargo-semver-checks;})

          (command-utils.asModule.${system} projectCommands)
        ];
      in {
        packages = {
          inherit verus;
        };

        devShells.default = assert pins-agree;
          pkgs.mkShell {
            name = "twinpeaks_shell";

            nativeBuildInputs =
              # `command_menu` is itself a list of derivations, so splice it
              # in with `++` rather than nesting it as a single element.
              command_menu
              ++ [
                # Before rust-toolchain: shadows `cargo` so verify.sh's
                # `cargo +${rustVersion}` works without rustup.
                cargo-shim
                rust-toolchain

                pkgs.elan # Lean toolchain for lean/ (reads lean/lean-toolchain)
                pkgs.python3 # verification/*.py
                pkgs.rust-analyzer
                verus
              ]
              ++ format-pkgs
              ++ cargo-installs
              ++ pkgs.lib.optionals pkgs.stdenv.isDarwin [
                pkgs.libiconv
              ];

            shellHook = ''
              unset SOURCE_DATE_EPOCH
              export WORKSPACE_ROOT="$(pwd)"
              menu
            '';
          };

        apps =
          pkgs.lib.mapAttrs (name: check: {
            type = "app";
            program = "${check}/bin/twinpeaks-${name}";
          })
          (ci-checks
            // proof-checks
            // {
              ci = ci-all;
              inherit ci-mutants;
            });

        formatter = pkgs.alejandra;
      }
    );
}
