# Power-Saving Sparsity, Cofinite Components, and Finite-Window Limits in the Collatz Size-Gap Graph

Erno Pirinen · 8 December 2026 · Preprint

[Paper PDF](paper.pdf) · [LaTeX source](main.tex) · [Source archive](https://github.com/eprnn/collatz-certificates/releases/download/v1.15.0/paper-source.zip)

## Build the PDF

Use Tectonic 0.17.0 with bundle `6ffe055852f8faf66c0acbe1a7fb27f87b869a90bad1204f3bf4d9683f597c7c` available in its local cache, including the Latin Modern and Computer Modern fonts the paper uses. Run from the directory containing `main.tex`, `research-paper.sty`, and `figs/`.

```sh
SOURCE_DATE_EPOCH=1796743973 tectonic --only-cached --untrusted --keep-logs main.tex
```

The released `paper.pdf` has SHA-256 `253f18c43c8a5e4f4a41706576fdb34b9846459cf9b5b4a8da68ce1b33a72dac`. An independent offline build matched the extracted text, embedded font inventory, and all 16 rendered pages. PDF stream encoding can change the byte hash of a rebuild.

[Contact Erno](https://ernopirinen.com/contact/)
