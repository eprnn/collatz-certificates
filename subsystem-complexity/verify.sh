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
sha256sum --check --quiet PREDECESSOR-SHA256SUMS CLASSIFICATION-SHA256SUMS
build=$(mktemp -d)
trap 'rm -rf -- "$build"' EXIT
export LEAN_PATH="$build"
cd "$kit/lean"
while IFS= read -r m; do
  if ! "$lean_bin" --trust=0 -DwarningAsError=true -o "$build/$m.olean" "$m.lean" > "$build/log"; then
    cat "$build/log" >&2
    exit 1
  fi
  cat "$build/log"
  if [[ $m == ClassificationAudit ]]; then
    python3 - "$build/log" <<'PY'
import re,sys
from pathlib import Path
lines=Path(sys.argv[1]).read_text().splitlines()
assert len(lines)==13,lines
for line in lines:
    if line.endswith('does not depend on any axioms'):
        continue
    assert 'depends on axioms' in line
    assert set(re.search(r'\[(.*?)\]$',line).group(1).split(', ')) <= {'propext','Quot.sound','Classical.choice'}
PY
  fi
  echo "checked $m"
done < "$kit/MODULES"
cd "$kit"
python3 -B checks/literal_controls.py
