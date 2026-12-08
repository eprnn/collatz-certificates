#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "${BASH_SOURCE[0]}")"
kit=$PWD
lean_bin=$(command -v "${1:-lean}")
case "$lean_bin" in /*) ;; *) lean_bin=$PWD/$lean_bin ;; esac
version=$("$lean_bin" --version)
revision=611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9
[[ $version == *'version 4.36.0,'* && $version == *"commit $revision,"* ]]
printf 'Lean 4.36.0 (%s)\n' "$revision"
sha256sum --strict --check --quiet SHA256SUMS LEAN-SHA256SUMS
build=$(mktemp -d)
trap 'rm -rf -- "$build"' EXIT
export LEAN_PATH="$build"
cd "$kit/lean"
while IFS= read -r module; do
  "$lean_bin" --trust=0 -DwarningAsError=true -o "$build/$module.olean" "$module.lean" > "$build/$module.log" || { cat "$build/$module.log" >&2; exit 1; }
done < "$kit/MODULES"
python3 - "$kit" "$build" <<'PYTHON'
import re
import sys
from pathlib import Path

kit, build = map(Path, sys.argv[1:])
modules = (kit / 'MODULES').read_text().splitlines()
assert {p.stem for p in (kit / 'lean').glob('*.lean')} == set(modules)
count = 0
for mod in modules:
    source = (kit / 'lean' / (mod + '.lean')).read_text()
    expected = re.findall(r'^#print axioms ([\w.]+)$', source, re.MULTILINE)
    reports = (build / (mod + '.log')).read_text().splitlines()
    assert len(expected) == len(reports), (mod, reports)
    for name, line in zip(expected, reports):
        theorem = name if '.' in name else mod + '.' + name
        match = re.fullmatch(r"'([\w.]+)' depends on axioms: \[(.+)\]", line)
        if match:
            assert match[1] == theorem, (theorem, line)
            assert set(match[2].split(', ')) <= {'propext', 'Classical.choice', 'Quot.sound'}, line
        else:
            assert line == f"'{theorem}' does not depend on any axioms", (theorem, line)
        print(line)
        count += 1
print(f'Cold source rebuild passed for {len(modules)} modules and {count} axiom reports.')
PYTHON
