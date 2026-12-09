# Rebuild the paper

Use Tectonic 0.17.0, Python 3.14.10, NumPy 2.5.5 and Matplotlib 3.11.2. The
offline rebuild used a seeded local Tectonic resource cache with bundle ID
`6ffe055852f8faf66c0acbe1a7fb27f87b869a90bad1204f3bf4d9683f597c7c`.

From this directory, verify the inputs with `sha256sum -c SHA256SUMS`.
The supplied `sh build.sh` regenerates both figures and builds `main.pdf`.
To perform the build with no remote bundle lookup, run:

```sh
export SOURCE_DATE_EPOCH=1796832000
python3 -B make_paper_figures.py
tectonic -X compile --only-cached --keep-logs main.tex
```

The reading-copy SHA-256 is `dc6d76a89daa9f44705ac07f3987f2f3517044e029e02c14e17bef64570b27e6`.
