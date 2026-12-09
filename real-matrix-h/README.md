# Nonnegative Real Matrix Interpretations Remove No Rule of collatz-T-5or7mod8 or the Ten Used Rules of R_H

Erno Pirinen · Preprint, not peer reviewed

[Paper PDF](paper.pdf) · [LaTeX source](source/main.tex) · [Build instructions](source/README.md) · [Reproduction and Lean instructions](reproduction/README.md) · [Lean claim map](reproduction/lean/CLAIM-MAP.md) · [Edition v1.17.0](https://github.com/eprnn/collatz-certificates/releases/tag/v1.17.0) · [Zenodo edition DOI](https://doi.org/10.5281/zenodo.25004617)

The paper proves a framed-word obstruction to removing any of the eleven
rules of `collatz-T-5or7mod8` or any of the ten used rules of `R_H` with
the specified nonnegative real matrix interpretations. The obstruction
holds in every finite dimension under the paper's orientation and context
hypotheses. The paper also gives integer witnesses for all eleven
single-rule deletions and proves that every proper subsystem of `H` and
its reversal terminates. The Collatz conjecture remains open.

Lean 4.36.0 verifies the homogenization bridge from its stated model
hypotheses, the corollary layer from `HMainBarrier`, seven models, and
Lemma 2.1(1)–(3). Theorem A, Lemma 2.1(4), and Corollary 3 are written
proofs. The reproduction companion includes the exact finite support
enumeration used by Corollary 3.

From `source/`, run `sh build.sh` to rebuild the PDF with the pinned
Tectonic cache. From `reproduction/`, follow its README to build Lean and
run the model, arithmetic, literal rewriting, and figure checks. Each
directory carries the manifest from its release archive.
