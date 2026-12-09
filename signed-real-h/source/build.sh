#!/bin/sh
set -eu
TECTONIC="${TECTONIC:-$(command -v tectonic)}"
PYTHON="${PYTHON:-$(command -v labpy || command -v python3)}"
export SOURCE_DATE_EPOCH="${SOURCE_DATE_EPOCH:-1796832000}"
"$PYTHON" -B make_paper_figures.py
"$TECTONIC" -X compile main.tex
