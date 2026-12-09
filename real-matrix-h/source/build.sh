#!/bin/sh
set -eu
cd "$(dirname "$0")"
sha256sum --strict -c SHA256SUMS
compiler=${TECTONIC:-tectonic}
if [ "$("$compiler" --version)" != "Tectonic 0.17.0" ]; then
    printf '%s\n' 'Tectonic 0.17.0 is required.' >&2
    exit 1
fi
export SOURCE_DATE_EPOCH=1796804971
bundle=${TECTONIC_BUNDLE:-https://relay.fullyjustified.net/default_bundle_v33.tar}
"$compiler" --bundle "$bundle" --only-cached --untrusted --keep-logs main.tex
printf '%s  %s\n' 'dfec4e33ee150ccb2875c051103cad9ce8e757e9b66d82711907ed263757177c' main.pdf | sha256sum --strict -c -
mv -f main.pdf paper.pdf
