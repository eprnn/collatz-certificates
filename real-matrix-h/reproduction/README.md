# Reproduction companion for the H real-matrix paper

Verify archive contents from the extracted directory with `sha256sum -c SHA256SUMS`.
The commands use Bash, Git and GNU command-line utilities and were tested on Linux.

## Lean and exact matrix witnesses

From the extracted directory, with Lean installed through Elan, run the following
commands. Lake uses the packaged manifest to fetch pinned source revisions
and Mathlib's compiled cache. You can also pass an existing local package
directory at the manifest's revisions to `build_all.sh`.

```sh
cd lean
lake exe cache get
bash build_all.sh "$(elan which lean)" "$PWD/.lake/packages"
bash replay_witnesses.sh
python3 -I -B check_witnesses.py
python3 -I -B check_remaining_deletions.py
cd ..
```

The build checks both Lean bundles under Lean 4.36.0,
`--trust=0 -DwarningAsError=true`, and Mathlib
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. The bundles contain ten and
fifteen modules respectively, with a byte-identical shared alphabet module.
The claim map identifies the formal statements and their hypotheses.
Lean checks seven models including three additive deletion witnesses. The
Python scripts check the other eight deletion witnesses and both controls for
the two unused rules of the twelve-rule system. `check_witnesses.py` and
`check_remaining_deletions.py` verify the exact matrix identities.

For deletion of `t2 -> 2t`, the bare corner gap of `tttR -> 22R` is zero.
The gap is one at each interior state in column B. The initial `L` marker
places a unit of weight at the initial interior state, and every digit
takes it to another interior state. This gives a gap of one at every
framed occurrence, including after any digit prefix.


## Proper rule subsystems

From the extracted archive root, run:

```sh
cd subsystems
python3 -I -B framed_strict.py witnesses.json out.json
cd ..
```

The program enumerates the reachable row and column supports of the eleven
deletion witnesses. It records lower bounds on framed firing drops and
reports the fifteen forcing arrows and checks that the closure from
each right rule contains all eleven rules.

## Exact finite checks and Figure 1

Use Python 3.14 and a C99 compiler. The checks were run with CPython 3.14.10. Set `CC` to choose another compiler executable and `PYTHON` to choose another Python executable.

```sh
python3 -m venv .venv
. .venv/bin/activate
python -m pip install -r numeric/requirements.txt
bash numeric/replay.sh
```

- `numeric/pad_arithmetic.py` recomputes the pad table through (q=14) and checks the left-rule probabilities by exhaustive integer enumeration for (j=5,\ldots,13). The minimum is the fraction (4096/19683), rounded to 0.20810.
- `numeric/replay_pad_words.py` builds the literal C rewriter, replays all six cases in the paper’s table, and checks the final words, branch histories, and firing counts. The rewriter operates on the segment between the fixed prefix and the final marker, with exact letter substitutions in that segment. An independent inversion count checks the carry totals.
- `numeric/replay_signed.py` applies the paper's negative-input sampling and literal rewriting procedure to 20,000 draws with seed 7. There are 7,467 valid instances and all match the expected branch history and final word.
- `numeric/regenerate_figure.py` runs the author’s original figure program on the regenerated literal replay results, then regenerates Figure 1 in PNG and PDF, verifies all plotted values against the archived reference data, and writes the outputs to `numeric/out/`. The plot uses exact integers and counts as inputs and displays scales and probabilities in floating point.

The finite checks reproduce examples and verify arithmetic and sharpness controls. The mathematical conclusions and their hypotheses are given in the paper and the formal scope is recorded in `lean/CLAIM-MAP.md`.

The figure replay sets `SOURCE_DATE_EPOCH=1796797949` and `TZ=UTC-3` for the
plotting command. This reproduces the source PDF's serialized creation time
of 2026-12-09 09:32:29+03:00. With the pinned Python dependencies, the
regenerated PDF, PNG and figure data matched the paper's source artifacts
byte for byte.
