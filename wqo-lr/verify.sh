#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
lean_bin="${1:-lean}"
build=$(mktemp -d)
trap 'rm -rf -- "$build"' EXIT
export LEAN_PATH="$build"
"$lean_bin" --version
modules=(WQO Lift Period High Coverage Amplify Window Slopes Barrier Result Infinite Family HW WeakTop Trace)
for module in "${modules[@]}"; do
  name="PowerClique$module"
  "$lean_bin" --trust=0 -DwarningAsError=true -o "$build/$name.olean" "$name.lean"
  echo "checked $name"
done
"$lean_bin" --stdin --trust=0 -DwarningAsError=true <<'LEAN'
import PowerCliqueResult
import PowerCliqueFamily
import PowerCliqueHW
import PowerCliqueWeakTop
import PowerCliqueTrace
#print axioms PowerCliqueTrace.infinite_linked_powers_one_trace
#print axioms PowerCliqueFamily.linked_powers
#print axioms PowerCliqueHW.no_uniform_rule_HW_LR
#print axioms PowerCliqueWeakTop.no_uniform_right_drop_at
#print axioms PowerCliqueResult.no_uniform_rule_LR
#check PowerCliqueResult.no_uniform_rule_LR
#check PowerCliqueHW.no_uniform_rule_HW_LR
#check PowerCliqueTrace.infinite_linked_powers_one_trace
LEAN
python3 -B replay_all_eleven.py
