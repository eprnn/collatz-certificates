#!/usr/bin/env bash
# Usage: replay.sh /absolute/path/to/lean /absolute/path/to/.lake/packages
set -euo pipefail
lean=$(realpath "${1:?expected Lean binary}")
packages=$(realpath "${2:?expected pinned Lake packages directory}")
src=$(cd "$(dirname "$0")" && pwd)
revision=fc4f59e577feb1a4956671bc04ac18aaaf8cd842
[[ $(git -C "$packages/mathlib" rev-parse HEAD) == "$revision" ]]
version=$("$lean" --version)
[[ "$version" == *"version 4.36.0,"* ]]
printf '%s\nMathlib %s\n' "$version" "$revision"
scratch=$(mktemp -d)
trap 'rm -rf -- "$scratch"' EXIT
modules=(HPadWords HPadNumbers HPadSpec HPadSpelling HPadBounds HPadOrder
         HPadArithmetic HPadFloor HPadValues HPadRewrite HPadIdentity
         HPadRuns HPadTransfer HPadOrbit HPadH11)
for module in "${modules[@]}"; do cp "$src/$module.lean" "$scratch/"; done
cd "$scratch"
export LEAN_PATH="$scratch"
for package in "$packages"/*; do LEAN_PATH="$LEAN_PATH:$package/.lake/build/lib/lean"; done
for module in "${modules[@]}"; do
  sha256sum "$module.lean"
  "$lean" --trust=0 -DwarningAsError=true -o "$module.olean" "$module.lean"
done
