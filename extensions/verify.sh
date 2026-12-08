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

mathlib_libs=()
if (( $# )); then
    if [[ $# != 2 || $1 != --mathlib ]]; then
        printf 'Usage: %s [--mathlib CHECKOUT_OR_WORKSPACE]\n' "$0" >&2
        exit 2
    fi
    workspace=$(cd -- "$2" && pwd)
    packages="$workspace/.lake/packages"
    mathlib="$workspace"
    if [[ ! -f $mathlib/Mathlib.lean ]]; then
        mathlib="$packages/mathlib"
    fi
    pin=fc4f59e577feb1a4956671bc04ac18aaaf8cd842
    if [[ ! -f $mathlib/Mathlib.lean || $(git -C "$mathlib" rev-parse HEAD) != "$pin" ]]; then
        printf 'Expected Mathlib checkout at %s\n' "$pin" >&2
        exit 2
    fi
    mathlib_libs+=("$mathlib/.lake/build/lib/lean")
    for library in "$packages"/*/.lake/build/lib/lean; do
        if [[ -d $library && $library != "${mathlib_libs[0]}" ]]; then
            mathlib_libs+=("$library")
        fi
    done
    printf 'Mathlib %s\n' "$pin"
fi

build=$(mktemp -d)
trap 'rm -rf -- "$build"' EXIT
export LEAN_PATH="$build"
check() {
    local dir=$1 name=$2
    (cd -- "$root/$dir" && "$lean" --trust=0 -DwarningAsError=true -o "$build/$name.olean" "$name.lean")
    printf 'checked %s\n' "$name"
}
for module in WQO Lift Period High Coverage Amplify Window Slopes Barrier Result HW; do
    check wqo-lr "PowerClique$module"
done
for module in GraphPump RLPumpBridge SupportPeriod; do
    check rl-poly "$module"
done
for module in OnePair Check CutCells UniformSliceThreshold RLSliceResult SolRLSliceClipping SolRLSignedPolynomial; do
    check extensions "$module"
done
"$lean" --stdin --trust=0 -DwarningAsError=true <<'LEAN'
import OnePair
import SolRLSignedPolynomial
#check OnePair.no_uniform_rule_LR
#check RLSliceResult.no_uniform_rule_RL
#check SolRLSignedPolynomial.no_uniform_rule_RL_signed_polynomial
#print axioms OnePair.no_uniform_rule_LR
#print axioms RLSliceResult.no_uniform_rule_RL
#print axioms SolRLSignedPolynomial.no_uniform_rule_RL_signed_polynomial
LEAN

if (( ${#mathlib_libs[@]} )); then
    for library in "${mathlib_libs[@]}"; do
        LEAN_PATH+=":$library"
    done
    check extensions SolRLRealPolynomial
    check extensions SolRLRealPolynomialControls
    "$lean" --stdin --trust=0 -DwarningAsError=true <<'LEAN'
import SolRLRealPolynomialControls
#check SolRLRealPolynomial.no_uniform_rule_RL_real_polynomial
#print axioms SolRLRealPolynomial.no_uniform_rule_RL_real_polynomial
LEAN
fi
