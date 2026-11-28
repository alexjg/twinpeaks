# Verus from the prebuilt release, run against our pinned Rust toolchain.
#
# Verus is not in nixpkgs. The release `rust_verify` links one exact
# `librustc_driver` (`rustVersion` below), which upstream finds through
# rustup. There is no rustup here, so we patch the driver in from
# `rust-toolchain` and set `VERUS_USE_RUSTUP=0`, which makes the launcher
# skip its rustup check and run `rust_verify` directly.
{
  autoPatchelfHook,
  fetchurl,
  lib,
  makeWrapper,
  rust-toolchain,
  stdenv,
  unzip,
}: let
  version = "0.2026.11.02.8bf68ee";

  # The toolchain this release's `rust_verify` was built against
  # (`version.json` in the zip). `rust-toolchain` must be this version.
  rustVersion = "1.99.1";

  assets = {
    aarch64-darwin = {
      name = "arm64-macos";
      hash = "sha256-MIaXTRr+v4ufb+4pObYmSGoSJIwNq1KLkmLqZSuGMyY=";
    };
    aarch64-linux = {
      name = "arm64-linux";
      hash = "sha256-vCiFDdXv0WeaTPT/0zCZIcNSPGn6R1cHnl0S1BItQA0=";
    };
    x86_64-darwin = {
      name = "x86-macos";
      hash = "sha256-xD3JusCjWnVR/9Vsg4q+YUW4WGe1BQYgBjHszyIazS4=";
    };
    x86_64-linux = {
      name = "x86-linux";
      hash = "sha256-86ARkpLfiFXkQ12oEwvuGHOw5qYMMGrM+BoI6mh7ujw=";
    };
  };

  asset =
    assets.${stdenv.hostPlatform.system}
    or (throw "No prebuilt Verus for ${stdenv.hostPlatform.system}");

  # On darwin `rust_verify` finds `librustc_driver` via @rpath; rewriting
  # the Mach-O would break its code signature, so point dyld at it instead.
  wrapperArgs =
    ["--set" "VERUS_USE_RUSTUP" "0" "--prefix" "PATH" ":" "${rust-toolchain}/bin"]
    ++ lib.optionals stdenv.isDarwin ["--prefix" "DYLD_LIBRARY_PATH" ":" "${rust-toolchain}/lib"];
in
  stdenv.mkDerivation {
    pname = "verus";
    inherit version;

    src = fetchurl {
      url = "https://github.com/verus-lang/verus/releases/download/release/${version}/verus-${version}-${asset.name}.zip";
      inherit (asset) hash;
    };

    sourceRoot = "verus-${asset.name}";

    nativeBuildInputs =
      [makeWrapper unzip]
      ++ lib.optionals stdenv.isLinux [autoPatchelfHook];

    # autoPatchelf resolves `librustc_driver-*.so` from the toolchain's lib/,
    # and libstdc++ / libgcc_s (z3, the proc-macro .so files) from cc.cc.lib.
    buildInputs = lib.optionals stdenv.isLinux [
      rust-toolchain
      stdenv.cc.cc.lib
    ];

    dontBuild = true;
    dontConfigure = true;
    dontStrip = true;

    # The launcher locates vstd, z3 and the builtin macros next to its own
    # executable, so the release directory stays intact under libexec/.
    installPhase = ''
      runHook preInstall

      mkdir -p $out/bin $out/libexec
      cp -r . $out/libexec/verus

      for exe in cargo-verus verus; do
        makeWrapper $out/libexec/verus/$exe $out/bin/$exe ${lib.escapeShellArgs wrapperArgs}
      done

      runHook postInstall
    '';

    passthru = {inherit rustVersion;};

    meta = {
      description = "Verified Rust for low-level systems code (prebuilt release)";
      homepage = "https://github.com/verus-lang/verus";
      license = lib.licenses.mit;
      mainProgram = "verus";
      platforms = builtins.attrNames assets;
      sourceProvenance = [lib.sourceTypes.binaryNativeCode];
    };
  }
