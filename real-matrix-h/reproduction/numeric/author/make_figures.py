#!/usr/bin/env python3
"""
Reproducible data verification and Figure 1 generator for:
  "Nonnegative Real Matrix Interpretations Remove No Rule of collatz-T-5or7mod8 or the Ten Used Rules of R_H"

Computes exact pad parameters for q = 3..14 (exact integer arithmetic),
exact left-rule band probabilities for j = 5..13 (exact integer interval count),
and loads exact literal H-rewriting replay logs (q = 3, 4, 5) to generate:
  figs/fig_h_pads_and_replays.pdf
  figs/fig_h_pads_and_replays.png
  data/figure1_summary.json
"""
import argparse
import json
import math
import re
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np

BASE = Path(__file__).resolve().parent
FIGS = BASE / "figs"
DATA = BASE / "data"
FIGS.mkdir(parents=True, exist_ok=True)
DATA.mkdir(parents=True, exist_ok=True)


def _prime_factors(n: int):
    f = {}
    d = 2
    while d * d <= n:
        while n % d == 0:
            f[d] = f.get(d, 0) + 1
            n //= d
        d += 1 if d == 2 else 2
    if n > 1:
        f[n] = f.get(n, 0) + 1
    return f


def _mult_order(a: int, mod: int) -> int:
    pf = _prime_factors(mod)
    order = 1
    for p, e in pf.items():
        order *= (p - 1) * (p ** (e - 1))
    for p in _prime_factors(order):
        while order % p == 0 and pow(a, order // p, mod) == 1:
            order //= p
    return order


def compute_pad_table(q_min=3, q_max=14):
    rows = []
    for q in range(q_min, q_max + 1):
        tau = 2 * q + 1
        beta = 3 * q + 2
        D = 3 ** tau - 2 ** beta
        num = 4 * (9 ** q - 8 ** q)
        k0 = num % D
        assert math.gcd(D, 6) == 1
        assert num - D == 9 ** q
        assert math.gcd(k0, D) == 1
        assert D > (2 ** q - 1)
        Tq = _mult_order(pow(3, tau, D), D)
        assert Tq >= 2
        Mq = Tq * tau
        beta_blk = Tq * beta
        rows.append({
            "q": q,
            "tau": tau,
            "beta": beta,
            "ratio": beta / tau,
            "D": D,
            "log10_D": math.log10(D),
            "log10_type4_max": math.log10(2 ** q - 1),
            "num": num,
            "k0": k0,
            "T_q": Tq,
            "M_q": Mq,
            "beta_blk": beta_blk,
        })
    return rows


def exact_band_min_probs(j_min=5, j_max=13):
    """Exact integer count of P(d_j = c) over M in [3^(j-1), 2*3^(j-1)) and v in {0,1,2}."""
    out = []
    for j in range(j_min, j_max + 1):
        lo = 3 ** (j - 1)
        hi = 2 * lo
        counts = [0, 0, 0]
        # Piecewise exact count by k = floor(log2(M))
        k_lo = lo.bit_length() - 1
        k_hi = (hi - 1).bit_length() - 1
        for k in range(k_lo, k_hi + 1):
            a = max(lo, 1 << k)
            b = min(hi, 1 << (k + 1))
            if a >= b:
                continue
            two_k = 1 << k
            # For each v in {0,1,2}, d = floor((3*M + v)/2^k) - 3 in {0,1,2}.
            # Thresholds: 3*M + v < 4*2^k -> d=0; < 5*2^k -> d=1; else d=2.
            for v in (0, 1, 2):
                # M <= floor((4*2^k - 1 - v)/3) gives d=0
                t0 = (4 * two_k - 1 - v) // 3
                t1 = (5 * two_k - 1 - v) // 3
                c0 = max(0, min(b - 1, t0) - a + 1)
                c1 = max(0, min(b - 1, t1) - max(a, t0 + 1) + 1)
                c2 = (b - a) - c0 - c1
                counts[0] += c0
                counts[1] += c1
                counts[2] += c2
        total = 3 * (hi - lo)
        assert sum(counts) == total
        probs = [c / total for c in counts]
        out.append({
            "j": j,
            "p0": probs[0],
            "p1": probs[1],
            "p2": probs[2],
            "min_p": min(probs),
            "argmin": int(np.argmin(probs)),
        })
    return out


def parse_literal_replays(replays_dir: Path | None = None):
    if replays_dir is None:
        cached = DATA / "replays_q345.json"
        if cached.exists():
            return json.loads(cached.read_text())
        replays_dir = DATA
    pat = re.compile(
        r"q=(\d+)\s+j=(\d+)\s+k=(\d+)\s+prefix='([^']+)':\s+ended_cleanly=True\s+"
        r"final==prefix\+S_\(j\+k\)R:\s+True\s+ffR=(\d+)\s+\(claim\s+(\d+)\)\s+"
        r"tttR=(\d+)\s+\(claim\s+(\d+)\)\s+history==\(ab\^q\)\^\(kT\):\s+True\s+"
        r"carries=(\d+)\s+left-rules=(\d+)"
    )
    runs = []
    for fname in ("replay_q3_out.txt", "replay_q4_out.txt", "replay_q5_out.txt"):
        txt = (replays_dir / fname).read_text()
        for m in pat.finditer(txt):
            q, j, k = int(m.group(1)), int(m.group(2)), int(m.group(3))
            prefix = m.group(4)
            ffR, ffR_cl = int(m.group(5)), int(m.group(6))
            tttR, tttR_cl = int(m.group(7)), int(m.group(8))
            carries, left_r = int(m.group(9)), int(m.group(10))
            assert ffR == ffR_cl and tttR == tttR_cl and left_r == 0
            runs.append({
                "q": q, "j": j, "k": k, "prefix": prefix,
                "ffR": ffR, "tttR": tttR, "carries": carries, "left_rules": left_r,
                "label": f"q={q}\n({j},{k}) {prefix}" if prefix != "L" else f"q={q}\n({j},{k}) L",
            })
    assert len(runs) == 6
    (DATA / "replays_q345.json").write_text(json.dumps(runs, indent=2) + "\n")
    return runs


def main():
    ap = argparse.ArgumentParser(description="Generate Figure 1 and exact summary data.")
    ap.add_argument("--replays-dir", type=Path, default=None,
                    help="Directory containing replay_q{3,4,5}_out.txt (defaults to data/replays_q345.json).")
    args = ap.parse_args()
    pads = compute_pad_table(3, 14)
    bands = exact_band_min_probs(5, 13)
    replays = parse_literal_replays(args.replays_dir)

    summary = {
        "pads": pads,
        "bands": bands,
        "min_band_prob_j5_13": min(b["min_p"] for b in bands),
        "replays": replays,
    }
    (DATA / "figure1_summary.json").write_text(json.dumps(summary, indent=2) + "\n")

    plt.rcParams.update({
        "font.family": "serif",
        "font.size": 9.5,
        "axes.titlesize": 10.5,
        "axes.labelsize": 9.5,
        "xtick.labelsize": 8.5,
        "ytick.labelsize": 8.5,
        "legend.fontsize": 8.2,
        "axes.spines.top": False,
        "axes.spines.right": False,
    })

    fig, axes = plt.subplots(2, 2, figsize=(10.4, 6.5), dpi=220)
    (ax_a, ax_b), (ax_c, ax_d) = axes

    # Panel (a): Pad ratio (3q+2)/(2q+1) trapped inside (3/2, log2 3)
    qs = [r["q"] for r in pads]
    ratios = [r["ratio"] for r in pads]
    log2_3 = math.log2(3)
    ax_a.axhspan(1.5, log2_3, color="#e8f1fa", alpha=0.85, zorder=0, label=r"Open gap $(3/2,\; \log_2 3)$")
    ax_a.axhline(log2_3, color="#b2182b", linestyle="--", linewidth=1.25, label=r"Left wall $\log_2 3 \approx 1.5850$")
    ax_a.axhline(1.5, color="#1b7837", linestyle="-.", linewidth=1.25, label=r"Right wall $3/2 = 1.5000$")
    ax_a.plot(qs, ratios, color="#2166ac", marker="o", markersize=4.8, linewidth=1.6, zorder=3,
              label=r"Pad ratio $\beta_q/\tau_q = (3q+2)/(2q+1)$")
    ax_a.annotate(r"$q=3:\; 11/7 \approx 1.5714$", xy=(3, 11 / 7), xytext=(4.3, 1.573),
                  fontsize=8.2, color="#2166ac",
                  arrowprops=dict(arrowstyle="->", color="#2166ac", lw=0.9))
    ax_a.set_xlim(2.6, 14.4)
    ax_a.set_ylim(1.488, 1.598)
    ax_a.set_xticks(qs)
    ax_a.set_xlabel(r"Orbit parameter $q = \max(3, N)$")
    ax_a.set_ylabel(r"Bit-to-trit ratio $\beta_q / \tau_q$")
    ax_a.set_title("(a) Dimension-dependent pad ratio inside $(3/2, \\log_2 3)$", fontweight="bold", pad=6)
    ax_a.legend(loc="center right", bbox_to_anchor=(0.99, 0.56), frameon=True, framealpha=0.95, edgecolor="#cccccc")
    ax_a.grid(True, linestyle=":", alpha=0.45)

    # Panel (b): Denominator D_q vs Type-4 ceiling 2^q - 1
    logD = [r["log10_D"] for r in pads]
    logT4 = [r["log10_type4_max"] for r in pads]
    ax_b.plot(qs, logD, color="#d95f02", marker="s", markersize=4.8, linewidth=1.7,
              label=r"Pad denominator $\log_{10} D_q$")
    ax_b.plot(qs, logT4, color="#525252", marker="^", markersize=4.4, linestyle="--", linewidth=1.4,
              label=r"Max Type-4 denom. $\log_{10}(2^q - 1)$")
    ax_b.fill_between(qs, logT4, logD, color="#fee8c8", alpha=0.55)
    ax_b.annotate(r"$D_3 = 139 > 7$", xy=(3, logD[0]), xytext=(5.6, 3.3),
                  fontsize=8.2, color="#b34700",
                  arrowprops=dict(arrowstyle="->", color="#b34700", lw=0.9))
    ax_b.annotate(r"$D_{14} \approx 5.10 \times 10^{13}$", xy=(14, logD[-1]), xytext=(9.4, 7.6),
                  fontsize=8.2, color="#b34700",
                  arrowprops=dict(arrowstyle="->", color="#b34700", lw=0.9))
    ax_b.set_xlim(2.6, 14.4)
    ax_b.set_ylim(0.4, 15.2)
    ax_b.set_xticks(qs)
    ax_b.set_xlabel(r"Orbit parameter $q = \max(3, N)$")
    ax_b.set_ylabel(r"$\log_{10}$ (denominator)")
    ax_b.set_title("(b) Single-copy phase-annihilation margin ($D_q > 2^q - 1$)", fontweight="bold", pad=6)
    ax_b.legend(loc="upper left", frameon=True, framealpha=0.95, edgecolor="#cccccc")
    ax_b.grid(True, linestyle=":", alpha=0.45)

    # Panel (c): Exact left-rule band probabilities j = 5..13
    js = [b["j"] for b in bands]
    p0 = [b["p0"] for b in bands]
    p1 = [b["p1"] for b in bands]
    p2 = [b["p2"] for b in bands]
    pmin = [b["min_p"] for b in bands]
    ax_c.plot(js, p0, color="#1b9e77", marker="o", markersize=4.4, linewidth=1.4, alpha=0.92, zorder=3,
              label=r"$\mathbb{P}(d_j = 0)$ ($L0\!\to\!Lt$)")
    ax_c.plot(js, p1, color="#386cb0", marker="s", markersize=4.6, linewidth=1.4, alpha=0.90, zorder=4,
              label=r"$\mathbb{P}(d_j = 1)$ ($L1\!\to\!Lff$)")
    ax_c.plot(js, p2, color="#d95f02", marker="^", markersize=6.0, linewidth=2.0, alpha=0.95, zorder=5,
              label=r"$\mathbb{P}(d_j = 2)$ ($L2\!\to\!Lft$)")
    ax_c.plot(js, pmin, color="#1f1f1f", linestyle="--", dashes=(3.5, 3.0), linewidth=1.25,
              marker="o", markerfacecolor="none", markeredgecolor="#1f1f1f", markersize=9.2, markeredgewidth=1.05,
              zorder=6, label=r"$\min_c \mathbb{P}(d_j = c)$ (equals $c{=}2$)")
    ax_c.axhline(1 / 5 - 4 / 81, color="#7570b3", linestyle="--", linewidth=1.25, label=r"Band bound $\frac{1}{5} - \frac{4}{81} \approx 0.1506$")
    ax_c.axhline(1 / 8, color="#b2182b", linestyle=":", linewidth=1.35, label=r"Lemma floor $1/8 = 0.1250$")
    ax_c.annotate(r"$\min = 4096/19683$" + "\n" + r"$\approx 0.20810$ ($j{=}9, c{=}2$)",
                  xy=(9, 4096 / 19683), xytext=(9.55, 0.174),
                  fontsize=7.3, color="#1f1f1f",
                  arrowprops=dict(arrowstyle="->", color="#1f1f1f", lw=0.85))
    ax_c.set_xlim(4.6, 13.4)
    ax_c.set_ylim(0.08, 0.67)
    ax_c.set_xticks(js)
    ax_c.set_xlabel(r"Ternary step index $j$")
    ax_c.set_ylabel(r"Exact probability $\mathbb{P}(d_j = c)$")
    ax_c.set_title("(c) Exact left-rule band probabilities vs. proved floor", fontweight="bold", pad=6)
    ax_c.legend(loc="upper center", ncol=2, frameon=True, framealpha=0.95, edgecolor="#cccccc", fontsize=7.3)
    ax_c.grid(True, linestyle=":", alpha=0.45)

    # Panel (d): Literal 11-rule H-rewriting replays (q = 3, 4, 5)
    x = np.arange(len(replays))
    w = 0.24
    sep = 0.28
    ffR_vals = [r["ffR"] for r in replays]
    tttR_vals = [r["tttR"] for r in replays]
    carry_vals = [r["carries"] for r in replays]
    b1 = ax_d.bar(x - sep, ffR_vals, width=w, color="#2166ac", label=r"$ffR \to 0R$ (exact $k T_q$)")
    b2 = ax_d.bar(x, tttR_vals, width=w, color="#d95f02", label=r"$tttR \to 22R$ (exact $k q T_q$)")
    b3 = ax_d.bar(x + sep, carry_vals, width=w, color="#1b7837", label=r"Carries $A$ (total)")
    ax_d.set_yscale("log")
    ax_d.set_ylim(40, 2.5e10)
    ax_d.set_xticks(x)
    ax_d.set_xticklabels([r["label"] for r in replays], fontsize=7.6)
    ax_d.set_ylabel("Exact literal rule firings (log scale)")
    ax_d.set_title("(d) Literal $H$-rewriting replays for $q = 3, 4, 5$ ($0$ left rules)", fontweight="bold", pad=6)
    for bar, val in zip(b1, ffR_vals):
        ax_d.text(bar.get_x() + bar.get_width() / 2 - 0.04, val * 1.18, f"{val}", ha="center", va="bottom", fontsize=6.4, color="#2166ac")
    for bar, val in zip(b2, tttR_vals):
        ax_d.text(bar.get_x() + bar.get_width() / 2 - 0.02, val * 1.24, f"{val}", ha="center", va="bottom", fontsize=6.4, color="#b34700")
    for bar, val in zip(b3, carry_vals):
        lbl = f"{val/1e6:.1f}M"
        ax_d.text(bar.get_x() + bar.get_width() / 2, val * 1.20, lbl, ha="center", va="bottom", fontsize=6.4, color="#1b7837")
    ax_d.legend(loc="upper left", frameon=True, framealpha=0.95, edgecolor="#cccccc", fontsize=7.6)
    ax_d.grid(True, axis="y", linestyle=":", alpha=0.45)

    fig.tight_layout(pad=1.35, w_pad=1.6, h_pad=1.8)
    pdf_path = FIGS / "fig_h_pads_and_replays.pdf"
    png_path = FIGS / "fig_h_pads_and_replays.png"
    fig.savefig(pdf_path, bbox_inches="tight")
    fig.savefig(png_path, bbox_inches="tight", dpi=220)
    plt.close(fig)
    print(f"Wrote {pdf_path} and {png_path}")
    print(f"Min band prob j=5..13: {summary['min_band_prob_j5_13']:.6f}")


if __name__ == "__main__":
    main()
