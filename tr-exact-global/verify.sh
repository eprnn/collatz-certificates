#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
kit=$PWD
lean_bin=$(command -v "${1:-lean}")
case "$lean_bin" in /*) ;; *) lean_bin=$PWD/$lean_bin;; esac
version=$("$lean_bin" --version)
echo "$version"
[[ $version == *'version 4.36.0,'* ]]
sha256sum --check --quiet SHA256SUMS PREDECESSOR-SHA256SUMS TR-SHA256SUMS
build=$(mktemp -d)
trap 'rm -rf -- "$build"' EXIT
export LEAN_PATH="$build"
cd "$kit/lean"
n=0
while IFS= read -r m; do
  if ! "$lean_bin" --trust=0 -DwarningAsError=true -o "$build/$m.olean" "$m.lean" > "$build/log"; then
    cat "$build/log" >&2
    exit 1
  fi
  if [[ $m == TRExact || $m == TRWinners ]]; then
    python3 - "$m" "$build/log" <<'PY'
import re,sys
from pathlib import Path
lines=Path(sys.argv[2]).read_text().splitlines()
assert len(lines)=={'TRExact':3,'TRWinners':4}[sys.argv[1]],lines
for line in lines:
    assert 'depends on axioms' in line
    assert set(re.search(r'\[(.*?)\]$',line).group(1).split(', '))<={'propext','Quot.sound','Classical.choice'}
    print(line)
PY
  fi
  n=$((n+1))
done < "$kit/MODULES"
[[ $n == 47 ]]
echo "Cold source rebuild passed for all $n modules."
python3 -B "$kit/checks/literal_control.py"
