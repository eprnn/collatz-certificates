# Rebuilding the manuscript

The preserved editorial source is `manuscript.md`. The editable typesetting source is `paper.tex`. Keep `research-paper.sty` alongside the TeX file. Appendix A of the manuscript gives the replay commands and identifiers for the mathematical artifacts.

## Compile the editable TeX

The release build used Tectonic 0.17.0, bundle identifier `6ffe055852f8faf66c0acbe1a7fb27f87b869a90bad1204f3bf4d9683f597c7c`, and the build epoch below. Run the command from the directory containing the TeX and style files. The required bundle files must already be in the Tectonic cache. A local bundle can instead be selected with `--bundle` and its path.

~~~sh
export SOURCE_DATE_EPOCH=1796688000
tectonic --only-cached --untrusted --keep-logs paper.tex
~~~

## Regenerate the TeX and PDF from Markdown

Use Python 3.9 or later, Pandoc 3.9 and Tectonic 0.17.0. The converter finds `pandoc` and `tectonic` on PATH. The `PANDOC` and `TECTONIC` environment variables or the command-line options `--pandoc` and `--tectonic` select alternate executables. To choose a local bundle, set `TECTONIC_BUNDLE` or pass `--bundle`. The compiler uses its normal cache discovery, including `XDG_CACHE_HOME` on Linux. For a build-specific cache root, pass `--cache`.

~~~sh
export SOURCE_DATE_EPOCH=1796688000
python3 build.py manuscript.md --jobname paper \
  --sha256 b3f849d9e72e6debb11823db1621d6444902891af6e1295d71cc7aaf6d5fe01b
~~~

The converter verifies the input digest, uses Pandoc to typeset the manuscript and compiles in a fresh staging directory. A successful build writes `paper.tex`, `paper.pdf` and compiler logs beside the script. It preserves the disclosure, mathematics, printed public locators and exact replay commands.

## Check the source files and reading copy

The source archive includes a checksum manifest. The PDF audit requires Pandoc and Poppler with URL reporting in pdfinfo. The optional page renderer uses Poppler and Pillow. Each tool is found on PATH. The scripts also accept executable overrides in `PANDOC`, `PDFTOTEXT`, `PDFINFO` and `PDFTOPPM`.

~~~sh
sha256sum -c SOURCE_SHA256SUMS
python3 audit_pdf.py manuscript.md paper.pdf
python3 render_qa.py paper.pdf qa-pages
~~~

Two clean compilations produced byte-identical TeX and PDF files. The print copy has 27 A4 pages. The rendered pages were visually inspected. Tectonic reported no overfull boxes, oversized floats or missing characters. The audit recovered all nine commands verbatim, including ASCII spaces between arguments, from raw PDF text. The remaining literal checks allow whitespace introduced by typesetting. They cover 390 distinct code spans, 50 digest and commit identifiers, 136 distinct Appendix B trace words, 15 reference keys and 22 printed link destinations. The editable TeX retains all 1,537 mathematical expressions in source order. The recorded result is in `PDF-AUDIT.json`.

| File | SHA-256 |
| --- | --- |
| manuscript.md | `b3f849d9e72e6debb11823db1621d6444902891af6e1295d71cc7aaf6d5fe01b` |
| paper.tex | `977f537044e73065cf38f11d458298d648ec6019c5f9d32cd3862829bc242c66` |
| paper.pdf | `82a381de324e597ae942142f0f8911c99b116cf9670ec47f2a4118951b87d610` |

The source archive contains the Markdown and TeX, style, converter, two inspection scripts, recorded PDF audit, this guide and the source checksum manifest. The PDF is distributed separately.
