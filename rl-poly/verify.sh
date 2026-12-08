#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
lean_bin="${1:-lean}"
build=$(mktemp -d)
trap 'rm -rf -- "$build"' EXIT
cp -- ../wqo-lr/*.lean ./*.lean "$build/"
cd -- "$build"
export LEAN_PATH="$build"
"$lean_bin" --version
modules=(WQO Lift Period High Coverage Amplify Window Slopes Barrier Result Infinite Family HW WeakTop Trace RLPumpBridge GraphPump SupportPeriod PolyFaces PolyIteration RLPumpResult RLPumpControls)
for module in "${modules[@]}"; do
  case "$module" in RLPump*|GraphPump|SupportPeriod|PolyFaces|PolyIteration) name="$module" ;; *) name="PowerClique$module" ;; esac
  "$lean_bin" --trust=0 -DwarningAsError=true -o "$build/$name.olean" "$name.lean"
  echo "checked $name"
done
"$lean_bin" --stdin --trust=0 -DwarningAsError=true <<'LEAN'
import RLPumpControls
import PowerCliqueFamily
import PowerCliqueWeakTop
import PowerCliqueTrace
#print axioms RLPumpResult.dimension_uniform
#print axioms RLPumpResult.no_uniform_rule_HW_RL
#print axioms RLPumpBridge.no_uniform_rule
#print axioms RLPumpControls.no_uniform_pump
#check RLPumpResult.no_uniform_rule_RL
#print axioms PowerCliqueTrace.infinite_linked_powers_one_trace
#print axioms PowerCliqueFamily.linked_powers
#print axioms PowerCliqueHW.no_uniform_rule_HW_LR
#print axioms PowerCliqueWeakTop.no_uniform_right_drop_at
#print axioms PowerCliqueResult.no_uniform_rule_LR
#check PowerCliqueResult.no_uniform_rule_LR
#check PowerCliqueHW.no_uniform_rule_HW_LR
#check PowerCliqueTrace.infinite_linked_powers_one_trace
LEAN
