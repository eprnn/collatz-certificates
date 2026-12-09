# Rebuild the paper

Extract this archive into a fresh directory and run `sh build.sh`. The
script verifies the included files, builds offline, and compares the SHA-256
of the result to the supplied reading copy before naming it `paper.pdf`.
Tectonic's `main.log` is retained.

The build uses Tectonic 0.17.0, bundle ID
`6ffe055852f8faf66c0acbe1a7fb27f87b869a90bad1204f3bf4d9683f597c7c`,
and `SOURCE_DATE_EPOCH=1796804971`. The required format, packages, and
fonts must be available in the local Tectonic cache. Use `TECTONIC` to
choose the compiler executable, `XDG_CACHE_HOME` to choose a seeded cache
on Linux, or `TECTONIC_BUNDLE` to choose a local copy of the exact bundle.

To seed the cache on a fresh machine, install Tectonic 0.17.0 and first run
this command with network access from the extracted directory:

```sh
tectonic --bundle https://relay.fullyjustified.net/default_bundle_v33.tar --untrusted --keep-logs main.tex
```

The typesetting inputs are `main.tex`, `research-paper.sty`, and the author-
supplied Figure 1 PDF. Figure 1 was plotted in Matplotlib from exact pad
arithmetic, integer interval counts for the left-rule bands, and six literal
H-rewriting replay cases for q = 3, 4, and 5. The PDF rebuild uses the frozen
figure. The companion archive carries the plotting script and its two JSON data files.

The figure PDF embeds subsets of DejaVu Sans, DejaVu Serif, and STIX General.
The TeX bundle supplies additional typography. There are no standalone font
files in this archive. The supplied manuscript sources carry no separate
license notice. Embedded font material remains subject to its upstream
terms, reproduced from Matplotlib’s bundled notices in `licenses/`.

The reading-copy SHA-256 is `dfec4e33ee150ccb2875c051103cad9ce8e757e9b66d82711907ed263757177c`.
