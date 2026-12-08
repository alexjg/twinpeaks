#!/usr/bin/env bash
set -euo pipefail

root=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.." && pwd)
verus_bin=${VERUS_BIN:-verus}
expected=0.2026.11.02.8bf68ee

if ! version=$("$verus_bin" --version); then
    echo "Cannot run Verus." >&2
    exit 1
fi
if ! grep -Eq "^[[:space:]]*Version: ${expected//./\\.}$" <<< "$version"; then
    echo "Expected Verus $expected; found:" >&2
    echo "$version" >&2
    exit 1
fi

python3 "$root/verification/check_trusted.py"
python3 "$root/verification/check_correspondence.py"
python3 "$root/verification/extract_transcription.py" --check
python3 "$root/verification/extract_contracts.py" --check

echo "Verifying twinpeaks pure core with --no-cheating"
"$verus_bin" --crate-type lib --edition 2024 --no-cheating --triggers-mode silent \
    "$root/verification/main.rs"

dep_args=$(python3 "$root/verification/deps_args.py")
mapfile -t dep_args <<< "$dep_args"

mkdir -p "$root/verification/build"
echo "Verifying full twinpeaks crate and exporting twinpeaks.vir + libtwinpeaks.rlib"
exec "$verus_bin" --crate-type lib --edition 2024 --crate-name twinpeaks \
    --cfg twinpeaks_full --triggers-mode silent \
    --export "$root/verification/build/twinpeaks.vir" \
    --compile -o "$root/verification/build/libtwinpeaks.rlib" \
    "${dep_args[@]}" "$root/verification/main.rs"
