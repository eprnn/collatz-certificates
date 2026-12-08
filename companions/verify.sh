#!/usr/bin/env bash
set -euo pipefail

root=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.." && pwd)
lean=${LEAN:-lean}
version=$("$lean" --version)
if [[ $version != 'Lean (version 4.36.0,'* ]]; then
    printf 'Expected Lean 4.36.0, got %s\n' "$version" >&2
    exit 2
fi
printf '%s\n' "$version"
lean=$("$lean" --print-prefix)/bin/lean

mathlib_paths=()
if (( $# )); then
    if [[ $# != 2 || $1 != --mathlib ]]; then
        printf 'Usage: %s [--mathlib CHECKOUT_OR_WORKSPACE]\n' "$0" >&2
        exit 2
    fi
    workspace=$(cd -- "$2" && pwd)
    mathlib="$workspace"
    packages="$workspace/.lake/packages"
    if [[ ! -f $mathlib/Mathlib.lean ]]; then
        mathlib="$packages/mathlib"
    fi
    pin=fc4f59e577feb1a4956671bc04ac18aaaf8cd842
    if [[ ! -f $mathlib/Mathlib.lean || $(git -C "$mathlib" rev-parse HEAD) != "$pin" ]]; then
        printf 'Expected Mathlib checkout at %s\n' "$pin" >&2
        exit 2
    fi
    mathlib_paths+=("$mathlib/.lake/build/lib/lean")
    for library in "$packages"/*/.lake/build/lib/lean; do
        if [[ -d $library && $library != "${mathlib_paths[0]}" ]]; then
            mathlib_paths+=("$library")
        fi
    done
    printf 'Mathlib %s\n' "$pin"
fi

build=$(mktemp -d)
trap 'rm -rf -- "$build"' EXIT
export LEAN_PATH="$build"
cd -- "$root/companions"
sha256sum --strict --check SHA256SUMS
check() {
    local directory=$1 module=$2
    (cd -- "$root/$directory" && "$lean" --trust=0 -DwarningAsError=true -o "$build/$module.olean" "$module.lean")
    printf 'checked %s\n' "$module"
}
for module in WQO Lift Period High Coverage Amplify Window Slopes Barrier Infinite Trace; do
    check wqo-lr "PowerClique$module"
done
for module in SolRLPowerComparison OpusSimplificationCertificate LinearOrderBarrier CollatzRLTotalPreorderBarrier OpusTotalCollapse OpusLimitExample; do
    check companions "$module"
done
"$lean" --stdin --trust=0 -DwarningAsError=true <<'LEAN'
import LinearOrderBarrier
#print axioms fR_not_strict_LR
#print axioms fR_not_uniformly_strict_LR
#print axioms tR_not_strict_LR
LEAN

if (( ${#mathlib_paths[@]} )); then
    check rl-poly RLPumpBridge
    for library in "${mathlib_paths[@]}"; do
        LEAN_PATH+=":$library"
    done
    check companions SolRLFiniteTails
fi
