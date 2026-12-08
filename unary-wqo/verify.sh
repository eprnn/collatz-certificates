#!/usr/bin/env bash
set -euo pipefail

lean_bin=$(command -v "${1:-lean}")
case "$lean_bin" in /*) ;; *) lean_bin=$PWD/$lean_bin ;; esac
cd "$(dirname "$0")"
"$lean_bin" --version | grep -F 'version 4.36.0,'
sha256sum --quiet --check SHA256SUMS

build=$(mktemp -d)
trap 'rm -rf -- "$build"' EXIT
cp ./*.lean "$build/"
(
    cd "$build"
    export LEAN_PATH="$build"
    for module in CollatzLandZBarriers Subfamily UnaryBarrier ContextCriterion EasyUnary; do
        if ! "$lean_bin" --trust=0 -DwarningAsError=true -o "$module.olean" "$module.lean" > "$module.log"; then
            cat "$module.log" >&2
            exit 1
        fi
        if grep -F 'sorryAx' "$module.log"; then exit 1; fi
        if [[ $module != CollatzLandZBarriers ]]; then cat "$module.log"; fi
        echo "checked $module"
    done
)
python3 -B check_unary.py
