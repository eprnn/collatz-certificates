#!/bin/sh
set -eu
cd "$(dirname "$0")"
sha256sum --strict -c SHA256SUMS
compiler=${TECTONIC:-tectonic}
if [ "$("$compiler" --version)" != "Tectonic 0.17.0" ]; then
    printf '%s\n' 'Tectonic 0.17.0 is required.' >&2
    exit 1
fi
export SOURCE_DATE_EPOCH=1796777644
if [ -n "${TECTONIC_BUNDLE:-}" ]; then
    "$compiler" --bundle "$TECTONIC_BUNDLE" --only-cached --untrusted --keep-logs main.tex
else
    "$compiler" --only-cached --untrusted --keep-logs main.tex
fi
if ! printf '%s  %s\n' '39503fa8e9697568d65a4aa229845e0b0b1e02890ad4f347c5d3afe5994aca18' main.pdf | sha256sum --strict -c -; then
    printf '%s\n' 'Rebuilt PDF does not match the frozen release. Check the Tectonic bundle and cache.' >&2
    exit 1
fi
mv -f main.pdf paper.pdf
