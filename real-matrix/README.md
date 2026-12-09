# Real Matrix Interpretations Remove No Rule of collatz-T

Erno Pirinen · Preprint, not peer reviewed

[Paper PDF](paper.pdf) · [LaTeX source](main.tex) · [Lean project](lean/README.md) · [Claim map](lean/CLAIM-MAP.md)

For every finite-dimensional family of nonnegative real matrices that weakly orients all eleven rules in written order, each entry of the framed blended-mean product stays bounded as the exponent grows. The statement holds for every fixed blend weight strictly between zero and one, without a diagonal lower bound. Corollary 1 gives the rule-removal consequences for the listed string and unary core classes, the corner, affine and vector classes, and the specified top rules and marked dependency pairs under their respective weak-orientation hypotheses.

The paper concerns termination-proof methods. Collatz convergence remains open.

The Lean project checks the deduction of Corollary 1 from Theorem A and the strictness reduction of Lemmas 2.1 and 2.2 as explicit hypotheses. Their proofs appear in the manuscript. The claim map gives the exact carrier and rule restrictions.

# Rebuild the paper

Unzip this archive and run `sh build.sh` from the extracted directory.
The command verifies the source checksums and checks the rebuilt PDF against
the frozen reading-copy hash before naming it `paper.pdf`. It keeps `main.log`.

The build uses Tectonic 0.17.0, bundle ID `6ffe055852f8faf66c0acbe1a7fb27f87b869a90bad1204f3bf4d9683f597c7c`, and
`SOURCE_DATE_EPOCH=1796777644`. The bundle and required format and font
files must already be in the local Tectonic cache. The build runs offline.
Use `TECTONIC` to select the compiler binary or `TECTONIC_BUNDLE` to select
a local copy of the exact bundle. Use `XDG_CACHE_HOME` to select a seeded
cache on Linux.

On a fresh machine, install Tectonic 0.17.0 and first seed that cache from
the extracted directory with network access:

```sh
tectonic --bundle https://relay.fullyjustified.net/default_bundle_v33.tar --untrusted --keep-logs main.tex
```

Then run the pinned offline replay with the same cache and explicit bundle URL:

```sh
TECTONIC_BUNDLE=https://relay.fullyjustified.net/default_bundle_v33.tar sh build.sh
```

The reproducibility check was run offline with a seeded copy of the exact
bundle cache.

The typesetting inputs are `main.tex`, `research-paper.sty`, and the two
frozen PDFs in `figs/`. The Tectonic bundle supplies Latin Modern and
Computer Modern text and mathematics fonts and AMS blackboard bold.
The figure PDFs embed their own DejaVu Serif, STIX General, and Computer
Modern glyphs. The archive contains no standalone font files.

`make_figures.py` and `data/mean_firings_intervals.tsv` are the sources
for the figures. The two Python scripts in `data/` generate and independently
replay that table. They are separate from the PDF build. Figure regeneration
uses Matplotlib, and the table replay uses NumPy. Use the frozen figure
PDFs for the pinned manuscript build.

The supplied reading-copy SHA-256 is `39503fa8e9697568d65a4aa229845e0b0b1e02890ad4f347c5d3afe5994aca18`.
