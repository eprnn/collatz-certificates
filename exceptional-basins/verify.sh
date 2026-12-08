#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
kit=$PWD
lean_bin=$(command -v "${1:-lean}")
case "$lean_bin" in /*) ;; *) lean_bin=$PWD/$lean_bin;; esac
version=$("$lean_bin" --version)
echo "$version"
[[ $version == *'version 4.36.0,'* ]]
if [[ -f SHA256SUMS ]]; then sha256sum --check --quiet SHA256SUMS; fi
sha256sum --check --quiet PREDECESSOR-SHA256SUMS
sha256sum --check --quiet BASIN-SHA256SUMS
build=$(mktemp -d)
trap 'rm -rf -- "$build"' EXIT
mkdir "$build/objects" "$build/checks"
export LEAN_PATH="$build/objects"
cd "$kit/lean"
while IFS= read -r m; do
  "$lean_bin" --trust=0 -DwarningAsError=true -o "$build/objects/$m.olean" "$m.lean" > "$build/log"
  cat "$build/log"
  if [[ $m == BasinAudit ]]; then
    python3 - "$build/log" <<'PY'
import re,sys
from pathlib import Path
lines=[l for l in Path(sys.argv[1]).read_text().splitlines() if 'depends on axioms' in l]
assert len(lines)==8
for line in lines:
    assert set(re.search(r'\[(.*?)\]$',line).group(1).split(', ')) <= {'propext','Quot.sound','Classical.choice'}
PY
  fi
  echo "checked $m"
done < "$kit/MODULES"
cp "$kit"/checks/*.py "$build/checks"
cd "$build/checks"
python3 -B basin.py
cmp automata.json "$kit/checks/automata.json"
python3 -B generate.py
python3 -B generate_seed.py
cmp BasinMachines.lean "$kit/lean/BasinMachines.lean"
cmp BasinSeed.lean "$kit/lean/BasinSeed.lean"
python3 -B window_control.py
python3 -B literal_check.py
python3 -B adverse.py
echo 'Verified the recorded hashes, all 34 Lean modules and both regenerated basin tables.'
