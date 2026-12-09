#!/usr/bin/env bash
set -euo pipefail

companion_dir="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd -P)"
lean_bin="$(command -v "${LEAN:-lean}")"
lean_bin="$(cd -- "$(dirname -- "$lean_bin")" && pwd -P)/$(basename -- "$lean_bin")"
"$lean_bin" --version
if [[ "$("$lean_bin" --short-version)" != 4.36.0 ||
      "$("$lean_bin" --githash)" != 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9 ]]; then
    printf '%s\n' 'Expected the official Lean 4.36.0 release.' >&2
    exit 1
fi

build_dir="$(mktemp -d "$companion_dir/.build.XXXXXXXX")"
trap 'rm -rf -- "$build_dir"' EXIT
modules=(DigitQuotientCycles DigitQuotientCycleSoundness MacroSuffixTransport)
for module in "${modules[@]}"; do
    cp -- "$companion_dir/$module.lean" "$build_dir/"
done

cd -- "$build_dir"
export LEAN_PATH="$build_dir"
unset LEAN_SRC_PATH
for module in "${modules[@]}"; do
    printf '\n$ lean --trust=0 -DwarningAsError=true -o %s.olean %s.lean\n' "$module" "$module"
    "$lean_bin" --trust=0 -DwarningAsError=true -o "$module.olean" "$module.lean" 2>&1 | tee -a compiler.log
done

cat > Verify.lean <<'LEAN_CHECK'
import DigitQuotientCycleSoundness
import MacroSuffixTransport

#check @DigitQuotientCycles.allTenPairsAllElevenOriginalLabels
#print axioms DigitQuotientCycles.allTenPairsAllElevenOriginalLabels

#check @DigitQuotientCycles.certificateEquality
#print axioms DigitQuotientCycles.certificateEquality

#check @DigitQuotientCycles.framedCertificateEquality
#print axioms DigitQuotientCycles.framedCertificateEquality

#check @DigitQuotientCycles.checkedCase
#print axioms DigitQuotientCycles.checkedCase

#check @DigitQuotientCycles.allEnumeratedFramedRulesHaveEquality
#print axioms DigitQuotientCycles.allEnumeratedFramedRulesHaveEquality

#check @MacroSuffixTransport.transport
#print axioms MacroSuffixTransport.transport
LEAN_CHECK

printf '\n$ lean --trust=0 -DwarningAsError=true Verify.lean\n'
"$lean_bin" --trust=0 -DwarningAsError=true Verify.lean 2>&1 | tee -a compiler.log
if grep -Fq sorryAx compiler.log; then
    printf '%s\n' 'Unexpected sorryAx dependency.' >&2
    exit 1
fi
printf '\n%s\n' 'All three modules and all six exported theorem checks passed.'
