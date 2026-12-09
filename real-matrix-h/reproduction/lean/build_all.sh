#!/usr/bin/env bash
# Builds the Lean results for the H paper: the corollary layer and models (this folder) and the pad
# modules of Lemma 2.1(1)-(3) (folder PADS_DIR, default ./pads). Usage:
#   ./build_all.sh /abs/path/to/lean-4.36.0/bin/lean /abs/path/to/.lake/packages   (Mathlib at fc4f59e5...)
set -euo pipefail
lean=$(realpath "${1:?expected Lean binary}"); packages=$(realpath "${2:?expected pinned Lake packages directory}")
here=$(cd "$(dirname "$0")" && pwd); pads=${PADS_DIR:-$here/pads}
[[ $(git -C "$packages/mathlib" rev-parse HEAD) == fc4f59e577feb1a4956671bc04ac18aaaf8cd842 ]]
"$lean" --version
scratch=$(mktemp -d); trap 'rm -rf -- "$scratch"' EXIT
export LEAN_PATH="$scratch"
for package in "$packages"/*; do LEAN_PATH="$LEAN_PATH:$package/.lake/build/lib/lean"; done
mods=(HPadWords HBase HPart1 HPart2 HPart3 HPart4 HPart4R HBridge HCorollary HModels)
for m in "${mods[@]}"; do cp "$here/$m.lean" "$scratch/"; done
cd "$scratch"
for m in "${mods[@]}"; do sha256sum "$m.lean"; "$lean" --trust=0 -DwarningAsError=true -o "$m.olean" "$m.lean"; done
echo "COROLLARY LAYER AND MODELS: BUILD OK"
bash "$pads/replay.sh" "$lean" "$packages"
echo "PAD MODULES (Lemma 2.1(1)-(3)): BUILD OK"
