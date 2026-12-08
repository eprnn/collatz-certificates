#!/usr/bin/env bash
set -euo pipefail

lean_bin=$(command -v "${1:-lean}")
case "$lean_bin" in /*) ;; *) lean_bin=$PWD/$lean_bin;; esac
kit=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)
cd -- "$kit"
version=$("$lean_bin" --version)
printf '%s\n' "$version"
if [[ $version != 'Lean (version 4.36.0,'* ]]; then
    printf 'Expected the official Lean 4.36.0 release.\n' >&2
    exit 2
fi
sha256sum --strict --check --quiet SHA256SUMS PREDECESSOR-SHA256SUMS CLOSED-FR-SHA256SUMS GLOBAL-FR-SHA256SUMS
build=$(mktemp -d)
trap 'rm -rf -- "$build"' EXIT
export LEAN_PATH="$build"
cd -- "$kit/lean"
while IFS= read -r module; do
    if ! "$lean_bin" --trust=0 -DwarningAsError=true -o "$build/$module.olean" "$module.lean" > "$build/log"; then
        cat -- "$build/log" >&2
        exit 1
    fi
    case "$module" in
        ClosedFRPacketAudit|FRGlobalExact) python3 -B "$kit/checks/check_axioms.py" "$module" "$build/log" ;;
    esac
    cat -- "$build/log"
    printf 'checked %s\n' "$module"
done < "$kit/MODULES"
cd -- "$kit"
for control in literal_control formula_control all_words_control global_control; do
    python3 -B "checks/$control.py"
done
