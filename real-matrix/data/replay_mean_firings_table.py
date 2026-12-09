#!/usr/bin/env python3
"""Independent recomputation of the table behind Figure 2 (mean firings per rule over the units of [X, 2X)).
For each row X of the TSV: all n in [X, 2X) with 3 not dividing n; s = floor(J/3) macro steps of the canonical derivation, J = floor(log2 X);
every firing counted letter by letter (digit d meeting letter b: 3b + d = 2d' + b'), value after each step asserted equal to T(n).
usage: recompute.py TSV OUT_TSV OUT_PNG"""
import sys, csv
import numpy as np
RULES = ["fR", "tR", "f0", "f1", "f2", "t0", "t1", "t2", "L0", "L1", "L2"]
def row(X):
    J = X.bit_length() - 1; s = J // 3
    n = np.arange(X, 2 * X, dtype=np.int64); n = n[n % 3 != 0]
    x = n.copy(); cnt = {r: 0 for r in RULES}
    for _ in range(s):
        odd = (x & 1) == 1
        cnt["fR"] += int((~odd).sum()); cnt["tR"] += int(odd.sum())
        N = x >> 1
        k = np.floor(np.log2(N.astype(np.float64))).astype(np.int64)      # letters of the prefix word
        assert np.all((N >> k) == 1)
        d = np.full(x.shape, 2, dtype=np.int64); built = np.zeros_like(x)
        for p in range(int(k.max())):
            act = odd & (p < k)
            b = (N >> p) & 1
            for bb, name in ((0, "f"), (1, "t")):
                for dd in (0, 1, 2):
                    cnt[name + str(dd)] += int((act & (b == bb) & (d == dd)).sum())
            v = 3 * b + d
            built = np.where(act, built | ((v & 1) << p), built)
            d = np.where(act, v >> 1, d)
        for dd in (0, 1, 2): cnt["L" + str(dd)] += int((odd & (d == dd)).sum())
        # the word after the step: left rule output (3 + d in binary) followed by the rebuilt letters
        newx = ((3 + d) << k) | built
        T = np.where(odd, (3 * x + 1) >> 1, x >> 1)
        assert np.all(np.where(odd, newx, T) == T), X
        x = T
    return J, s, len(n), {r: cnt[r] / len(n) for r in RULES}
rows = list(csv.DictReader(open(sys.argv[1]), delimiter="\t"))
out = open(sys.argv[2], "w"); out.write("X\tJ\ts\tunits\t" + "\t".join(RULES) + "\tmin_over_J\tmax_abs_diff_to_table\targmin\n")
Xs, mine, theirs, diffs = [], [], [], []
for r in rows:
    X = int(r["X"]); J, s, u, m = row(X)
    assert J == int(r["J"]) and s == int(r["s"]) and u == int(r["units"]), (X, J, s, u)
    dmax = max(abs(m[k] - float(r[k])) for k in RULES)
    mo = min(m.values()) / J; am = min(m, key=m.get)
    dmax = max(dmax, abs(mo - float(r["min_over_J"])))
    out.write(f"{X}\t{J}\t{s}\t{u}\t" + "\t".join(f"{m[k]:.6f}" for k in RULES) + f"\t{mo:.6f}\t{dmax:.2e}\t{am}\n")
    Xs.append(X); mine.append(mo); theirs.append(float(r["min_over_J"])); diffs.append(dmax)
out.close()
print("rows", len(rows), "| X", min(Xs), "to", max(Xs), "| powers of two among X:", sum(1 for X in Xs if X & (X - 1) == 0))
print("largest difference to the table over all 59 rows and 12 columns: %.2e" % max(diffs))
print("min over rules / J: lowest %.6f at X=%d, highest %.6f" % (min(mine), Xs[mine.index(min(mine))], max(mine)))
import collections; print("argmin rule counts:", dict(collections.Counter(l.split("\t")[-1].strip() for l in open(sys.argv[2]).read().split("\n")[1:] if l)))
import matplotlib; matplotlib.use("Agg"); import matplotlib.pyplot as plt
fig, ax = plt.subplots(1, 2, figsize=(11, 4.2))
o = np.argsort(Xs); Xa = np.array(Xs)[o]
ax[0].plot(Xa, np.array(mine)[o], "-", color="#1f5fa8", lw=1.5, label="recomputation")
ax[0].plot(Xa, np.array(theirs)[o], "o", mfc="none", mec="#c2410c", ms=6, label="manuscript table")
ax[0].axhline(0.02, color="#555", lw=1, ls="--"); ax[0].text(Xa[0], 0.0205, "lemma's bound J/50", fontsize=8, color="#555")
ax[0].set_xscale("log", base=2); ax[0].set_ylim(0, 0.06); ax[0].set_xlabel("X (interval [X, 2X))"); ax[0].set_ylabel("least mean firings of any rule, divided by J")
ax[0].set_title("Least-fired rule over 59 intervals", fontsize=10); ax[0].legend(frameon=False, fontsize=8)
ax[1].semilogy(Xa, np.maximum(np.array(diffs)[o], 1e-9), "o", color="#1f5fa8", ms=4)
ax[1].axhline(5e-7, color="#555", lw=1, ls="--"); ax[1].text(Xa[0], 6e-7, "rounding of a six-decimal table", fontsize=8, color="#555")
ax[1].set_xscale("log", base=2); ax[1].set_ylim(1e-9, 1e-2); ax[1].set_xlabel("X"); ax[1].set_ylabel("largest |recomputed - table| over the 12 columns")
ax[1].set_title("Difference between the recomputation and the table", fontsize=10)
for a in ax: a.grid(alpha=0.25, lw=0.5); a.spines[["top", "right"]].set_visible(False)
fig.tight_layout(); fig.savefig(sys.argv[3], dpi=130)
