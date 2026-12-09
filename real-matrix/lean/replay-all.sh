#!/usr/bin/env bash
# Requires the pinned packages and prebuilt Mathlib cache from the README.
set -euo pipefail

root=$(cd -- "$(dirname -- "$0")" && pwd)
cd "$root"
scratch=$(mktemp -d)
trap 'rm -rf -- "$scratch"' EXIT

# Keep the replay offline and ignore Lean paths from the caller's workspace.
unset LEAN_PATH LEAN_SRC_PATH
export GIT_CONFIG_COUNT=1 GIT_CONFIG_KEY_0=protocol.allow GIT_CONFIG_VALUE_0=never
lake --no-cache env bash -eu -c '
  scratch=$1
  project_output=$2
  import_path=$scratch
  IFS=: read -r -a paths <<< "${LEAN_PATH:-}"
  for path in "${paths[@]}"; do
    if [[ -n "$path" && "$path" != "$project_output" ]]; then
      import_path="$import_path:$path"
    fi
  done
  export LEAN_PATH=$import_path
  lean --version
  for module in Base Sanity Part1Core Part2Unary Part3Classic Part4TopDP Corollary1; do
    lean --trust=0 -DwarningAsError=true -o "$scratch/$module.olean" "$module.lean"
    printf "%s.lean: OK\n" "$module"
  done
  lean --trust=0 -DwarningAsError=true --stdin << "LEAN_AUDIT"
import Corollary1
import Sanity
import Lean.Util.CollectAxioms

open Lean in
run_cmd do
  let env ← getEnv
  let modules : List Name := [`Base, `Sanity, `Part1Core, `Part2Unary, `Part3Classic, `Part4TopDP, `Corollary1]
  let permitted : List Name := [`propext, `Classical.choice, `Quot.sound]
  let mut seen : List Name := []
  let mut total := 0
  for (name, info) in env.constants.toList do
    unless info.isTheorem do continue
    let some idx := env.getModuleIdxFor? name | continue
    let owner := env.header.moduleNames[idx.toNat]!
    unless modules.contains owner do continue
    let axioms ← collectAxioms name
    let ordered := (axioms.qsort Name.lt).toList
    let names := String.intercalate ", " (ordered.map toString)
    IO.println s!"THEOREM {owner}: {name} [{names}]"
    for ax in ordered do
      unless permitted.contains ax do
        throwError "Unexpected axiom {ax} in {owner}.{name}"
    seen := owner :: seen
    total := total + 1
  for owner in modules do
    let count := (seen.filter (· == owner)).length
    if count == 0 then
      throwError "No kernel theorem constants found for {owner}"
    IO.println s!"AXIOM AUDIT {owner}: {count} theorems"
  IO.println s!"AXIOM AUDIT TOTAL: {total} theorems"
LEAN_AUDIT
' bash "$scratch" "$root/.lake/build/lib/lean"
printf 'REPLAY OK\n'
