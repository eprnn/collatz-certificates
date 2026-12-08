#!/usr/bin/env bash
set -euo pipefail
lean_bin=${1:-${LEAN:-lean}}
version=$("$lean_bin" --version)
if [[ $version != 'Lean (version 4.36.0,'* ]]; then
    printf 'Expected Lean 4.36.0, got %s\n' "$version" >&2
    exit 2
fi
lean_bin=$("$lean_bin" --print-prefix)/bin/lean
cd -- "$(dirname -- "${BASH_SOURCE[0]}")"
build=$(mktemp -d)
trap 'rm -rf -- "$build"' EXIT
export LEAN_PATH="$build"
sha256sum --strict -c SHA256SUMS
"$lean_bin" --version
"$lean_bin" --trust=0 -DwarningAsError=true -o "$build/SolRLTwoBranchStandalone.olean" SolRLTwoBranchStandalone.lean
"$lean_bin" --trust=0 -DwarningAsError=true --stdin <<'LEAN'
import SolRLTwoBranchStandalone
#check SolRLTwoBranch.no_uniform_rule_RL_HW2
#check SolRLTwoBranch.no_uniform_rule_RL_of_total_aux
#check SolRLTwoBranch.auxiliary_incomparability_of_uniform_rule
LEAN
