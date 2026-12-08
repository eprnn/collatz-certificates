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
  --sha256 f97b59870c4e6bd2dfccaccc49c892c51814ee258336b36cc3dec69037786001
~~~

The converter verifies the input digest, uses Pandoc to typeset the manuscript and compiles in a fresh staging directory. A successful build writes `paper.tex`, `paper.pdf` and compiler logs beside the script. It preserves the disclosure, mathematics, printed public locators and exact replay commands.

## Check the source files and reading copy

The source archive includes a checksum manifest. The PDF audit requires Pandoc and Poppler tools pdftotext, pdftohtml and pdfinfo with URL reporting. The optional page renderer uses Poppler and Pillow. Each tool is found on PATH. The scripts also accept executable overrides in `PANDOC`, `PDFTOTEXT`, `PDFINFO`, `PDFTOHTML` and `PDFTOPPM`.

~~~sh
sha256sum -c SOURCE_SHA256SUMS
python3 audit_pdf.py manuscript.md paper.pdf
python3 render_qa.py paper.pdf qa-pages
~~~

Two clean compilations produced byte-identical TeX and PDF files. The 27-page A4 reading copy has six shell commands as standalone lines on page 25. Each line was compared verbatim in raw and layout PDF text. The general PDF audit reports inline codes and does not count fenced command blocks. Its recorded results are in `PDF-AUDIT.json`.

| File | SHA-256 |
| --- | --- |
| manuscript.md | `f97b59870c4e6bd2dfccaccc49c892c51814ee258336b36cc3dec69037786001` |
| paper.tex | `46ce1a37ca2586c30b30d2157c989d8a42db495199281c04da613a83034e7d15` |
| paper.pdf | `1074be4c11bd3948bdede2053da988fbcd60789069f20d72eb16db3cfbb4c626` |

The source archive contains the Markdown and TeX, style, converter, two inspection scripts, recorded PDF audit, this guide and the source checksum manifest. The PDF is distributed separately.
