#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
python=${PYTHON:-python3}
if [[ ${PYTHONOPTIMIZE:-0} != 0 ]]; then
    printf '%s\n' 'Set PYTHONOPTIMIZE=0 so the exact checks remain active.' >&2
    exit 2
fi
"$python" -B pad_arithmetic.py
"$python" -B replay_signed.py
"$python" -B replay_pad_words.py
mkdir -p out/mplcache
TZ=UTC-3 SOURCE_DATE_EPOCH=1796797949 MPLCONFIGDIR="$PWD/out/mplcache" "$python" -B regenerate_figure.py
