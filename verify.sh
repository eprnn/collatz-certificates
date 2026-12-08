#!/usr/bin/env bash
set -euo pipefail

lean=${LEAN:-lean}
if ! version=$("$lean" --version); then
    printf 'Could not run Lean. Set LEAN to the Lean 4.36.0 executable.\n' >&2
    exit 2
fi
if [[ $version != 'Lean (version 4.36.0,'* ]]; then
    printf 'Expected Lean 4.36.0, got %s\n' "$version" >&2
    exit 2
fi

root=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)
lean=$("$lean" --print-prefix)/bin/lean
extension_args=()
if (( $# )); then
    if [[ $# != 2 || $1 != --mathlib ]]; then
        printf 'Usage: %s [--mathlib CHECKOUT_OR_WORKSPACE]\n' "$0" >&2
        exit 2
    fi
    extension_args=(--mathlib "$(cd -- "$2" && pwd)")
fi
cd -- "$root/lean"
build=$(mktemp -d)
trap 'rm -rf -- "$build"' EXIT
export LEAN_PATH="$build"
printf '%s\n' "$version"

for module in \
    WaveMinimumStormer \
    ResonanceSchedules ResonancePeriods ResonanceGreedy ResonanceCofactor Controls \
    CollatzResonanceTrain ResonancePolynomialShell ResonanceSignedSwitch \
    ResonanceFiniteControl ResonanceObserver CollatzParityReturn \
    Collatz Additive Conserved HWBasinProbe HWShiftedBasin HWInfiniteOddEdges CollatzOddReturns \
    CollatzLandZBarriers NeonOrbit HybridWppTopSharp \
    chatgpt/CollatzResonanceCore chatgpt/CollatzHWExtensions chatgpt/HybridWeakTopCounterexample
do
    printf 'Checking %s.lean\n' "$module"
    "$lean" --trust=0 -DwarningAsError=true -o "$build/${module##*/}.olean" "$module.lean"
done
printf 'All Lean modules checked.\n'

printf 'Checking both orientations of the rewriting system.\n'
bash ../rl-poly/verify.sh "$lean"
python3 -B ../wqo-lr/replay_all_eleven.py

printf 'Checking the one-pair, slice and polynomial extensions.\n'
LEAN="$lean" bash ../extensions/verify.sh "${extension_args[@]}"

printf 'Checking the two-branch product-order theorem.\n'
bash ../hw2/verify.sh "$lean"

printf 'Checking the order and finite-tail companions.\n'
LEAN="$lean" bash ../companions/verify.sh "${extension_args[@]}"
