#!/usr/bin/env python3
"""Generate publication-grade figures for the real core matrix barrier paper.

Outputs:
  figs/fig_layered_dag.pdf   (+ .png for visual inspection)
  figs/fig_mean_firings.pdf  (+ .png for visual inspection)
"""
from __future__ import annotations
import csv
import os
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.patches import FancyBboxPatch, FancyArrowPatch
from matplotlib.ticker import FixedLocator, FixedFormatter

BASE = os.path.dirname(os.path.abspath(__file__))
DATA_TSV = os.path.join(BASE, "data", "mean_firings_intervals.tsv")
FIG_DIR = os.path.join(BASE, "figs")
os.makedirs(FIG_DIR, exist_ok=True)

plt.rcParams.update({
    "font.family": "serif",
    "font.serif": ["DejaVu Serif", "Computer Modern Roman", "Times New Roman"],
    "mathtext.fontset": "cm",
    "axes.edgecolor": "#333333",
    "axes.linewidth": 0.8,
})


def make_layered_dag_figure() -> None:
    fig, ax = plt.subplots(figsize=(10.6, 4.45))
    ax.set_xlim(0.0, 10.6)
    ax.set_ylim(0.0, 4.45)
    ax.axis("off")

    c_crit_fill = "#e8f1fa"
    c_crit_edge = "#1f5a96"
    c_left_fill = "#eef7f1"
    c_left_edge = "#1f7a4c"
    c_right_fill = "#fdf3ec"
    c_right_edge = "#b45309"
    c_bridge_fill = "#f3f0fa"
    c_bridge_edge = "#5b3a9e"
    c_contra_fill = "#fbeeee"
    c_contra_edge = "#a32929"

    def rbox(x, y, w, h, fc, ec, lw=1.2, ls="-", r=0.10):
        box = FancyBboxPatch(
            (x, y), w, h,
            boxstyle=f"round,pad=0.02,rounding_size={r}",
            facecolor=fc, edgecolor=ec, linewidth=lw, linestyle=ls, zorder=2
        )
        ax.add_patch(box)

    def arrow(x1, y1, x2, y2, color="#222222", lw=1.35, ls="-", rad=0.0):
        arr = FancyArrowPatch(
            (x1, y1), (x2, y2),
            arrowstyle="-|>,head_length=6,head_width=3.6",
            color=color, linewidth=lw, linestyle=ls,
            connectionstyle=f"arc3,rad={rad}", zorder=4
        )
        ax.add_patch(arr)

    # Outer dashed frame for unit-observable trim S_u
    rbox(1.18, 2.22, 8.24, 2.04, "#fafbfd", "#9ca3af", lw=0.9, ls="--", r=0.12)
    ax.text(
        5.30, 4.10,
        r"Unit-observable trim $S_u$: longest chain of $h+1 \geq 2$ critical SCCs ($\rho(U_C) = \rho(P_C) = \rho(Q_C) = 1$)",
        ha="center", va="center", fontsize=9.6, color="#1f2937", fontweight="bold"
    )

    # Left boundary input lambda
    rbox(0.08, 2.72, 0.86, 0.94, c_left_fill, c_left_edge, lw=1.1, r=0.08)
    ax.text(0.51, 3.31, r"$\lambda = e_i^T M_L$", ha="center", va="center", fontsize=9.2, color="#14532d")
    ax.text(0.51, 2.96, r"entry $\alpha_A > 0$", ha="center", va="center", fontsize=8.0, color="#166534")
    arrow(0.97, 3.19, 1.35, 3.19, color=c_left_edge, lw=1.4)

    # Layer L_0
    rbox(1.38, 2.58, 1.24, 1.22, c_crit_fill, c_crit_edge, lw=1.4, r=0.10)
    ax.text(2.00, 3.50, r"Layer $\mathcal{L}_0$", ha="center", va="center", fontsize=9.8, fontweight="bold", color="#10375c")
    ax.text(2.00, 3.16, r"first critical $A$", ha="center", va="center", fontsize=8.4, color="#1e3a5f")
    ax.text(2.00, 2.81, r"$q_A, v_A > 0$", ha="center", va="center", fontsize=8.4, color="#1e3a5f")

    # Corridor 1 arrow
    arrow(2.65, 3.19, 3.55, 3.19, color="#1f2937", lw=1.45)
    ax.text(3.10, 3.51, r"$(P_1, Q_1)$", ha="center", va="center", fontsize=9.3, color="#111827")
    ax.text(3.10, 2.91, "exact corridor", ha="center", va="center", fontsize=7.6, color="#4b5563")
    ax.text(3.10, 2.68, r"$\rho(U_E) < 1$", ha="center", va="center", fontsize=7.8, color="#4b5563")

    # Layer L_1
    rbox(3.58, 2.58, 1.12, 1.22, c_crit_fill, c_crit_edge, lw=1.4, r=0.10)
    ax.text(4.14, 3.50, r"Layer $\mathcal{L}_1$", ha="center", va="center", fontsize=9.8, fontweight="bold", color="#10375c")
    ax.text(4.14, 3.16, r"critical $B$", ha="center", va="center", fontsize=8.4, color="#1e3a5f")
    ax.text(4.14, 2.81, r"$U_1 > 0$ on edges", ha="center", va="center", fontsize=7.6, color="#1e3a5f")

    # Middle chain H = U_2 ... U_{h-1} (generous gap: 4.73 to 5.87 = 1.14)
    arrow(4.74, 3.19, 5.84, 3.19, color=c_bridge_edge, lw=1.4, ls="--")
    ax.text(5.29, 3.51, r"$H = U_2 \cdots U_{h-1}$", ha="center", va="center", fontsize=8.5, color="#4c1d95")
    ax.text(5.29, 2.90, r"($H = I$ if $h = 2$)", ha="center", va="center", fontsize=7.5, color="#5b3a9e")

    # Layer L_{h-1}
    rbox(5.88, 2.58, 1.18, 1.22, c_crit_fill, c_crit_edge, lw=1.4, r=0.10)
    ax.text(6.47, 3.50, r"Layer $\mathcal{L}_{h-1}$", ha="center", va="center", fontsize=9.8, fontweight="bold", color="#10375c")
    ax.text(6.47, 3.16, r"penultimate $A'$", ha="center", va="center", fontsize=8.4, color="#1e3a5f")
    ax.text(6.47, 2.81, r"$q_{A'}, v_{A'} > 0$", ha="center", va="center", fontsize=8.4, color="#1e3a5f")

    # Corridor h arrow
    arrow(7.09, 3.19, 7.99, 3.19, color="#1f2937", lw=1.45)
    ax.text(7.54, 3.51, r"$(P_h, Q_h)$", ha="center", va="center", fontsize=9.3, color="#111827")
    ax.text(7.54, 2.91, "exact corridor", ha="center", va="center", fontsize=7.6, color="#4b5563")
    ax.text(7.54, 2.68, r"$\rho(U_E) < 1$", ha="center", va="center", fontsize=7.8, color="#4b5563")

    # Layer L_h
    rbox(8.02, 2.58, 1.24, 1.22, c_crit_fill, c_crit_edge, lw=1.4, r=0.10)
    ax.text(8.64, 3.50, r"Layer $\mathcal{L}_h$", ha="center", va="center", fontsize=9.8, fontweight="bold", color="#10375c")
    ax.text(8.64, 3.16, r"last critical $B'$", ha="center", va="center", fontsize=8.4, color="#1e3a5f")
    ax.text(8.64, 2.81, r"$\Pi_{B'} v_C = \gamma_{B'} \Pi_{B'} v_{B'}$", ha="center", va="center", fontsize=7.5, color="#1e3a5f")

    # Right boundary readout z_u
    arrow(9.29, 3.19, 9.65, 3.19, color=c_right_edge, lw=1.4)
    rbox(9.68, 2.66, 0.84, 1.06, c_right_fill, c_right_edge, lw=1.1, r=0.08)
    ax.text(10.10, 3.41, r"$D_{B'} \to z_u$", ha="center", va="center", fontsize=8.8, color="#78350f")
    ax.text(10.10, 3.11, r"$O(\eta^r)$ decay", ha="center", va="center", fontsize=7.6, color="#92400e")
    ax.text(10.10, 2.82, r"$\gamma_{B'} > 0$", ha="center", va="center", fontsize=8.4, color="#78350f")

    # Three inequality cards directly beneath their corresponding layers
    rbox(0.20, 0.98, 3.16, 1.00, c_left_fill, c_left_edge, lw=1.2, r=0.09)
    ax.text(1.78, 1.74, "Left common-prefix bound (Prop. 5.2)", ha="center", va="center", fontsize=8.4, fontweight="bold", color="#14532d")
    ax.text(1.78, 1.38, r"$\alpha^T Q_1 \;\geq\; (\log_2 3)\,\alpha^T P_1$", ha="center", va="center", fontsize=10.6, color="#052e16")
    ax.text(1.78, 1.10, r"from $L$-rules and middle carries ($\log_2 3 \approx 1.585$)", ha="center", va="center", fontsize=7.4, color="#166534")
    arrow(2.00, 2.55, 2.00, 2.02, color=c_left_edge, lw=1.1, ls=":")

    rbox(3.70, 0.98, 3.20, 1.00, c_bridge_fill, c_bridge_edge, lw=1.2, r=0.09)
    ax.text(5.30, 1.74, r"Abel-resolvent bridge (Lem. 7.2, $h \geq 2$)", ha="center", va="center", fontsize=8.4, fontweight="bold", color="#3b0764")
    ax.text(5.30, 1.38, r"$P_1 H Q_h - Q_1 H P_h \;\geq\; 0$", ha="center", va="center", fontsize=10.6, color="#2e1065")
    ax.text(5.30, 1.10, r"$\lim_{z \uparrow 1}(1-z)^h\, q_A [R(z), V]_{AB}\, v_B \geq 0$", ha="center", va="center", fontsize=7.6, color="#4c1d95")
    arrow(5.30, 2.55, 5.30, 2.02, color=c_bridge_edge, lw=1.1, ls=":")

    rbox(7.24, 0.98, 3.16, 1.00, c_right_fill, c_right_edge, lw=1.2, r=0.09)
    ax.text(8.82, 1.74, "Right maximal-run bound (Prop. 6.5)", ha="center", va="center", fontsize=8.4, fontweight="bold", color="#7c2d12")
    ax.text(8.82, 1.38, r"$P_h \gamma \;\geq\; Q_h \gamma$", ha="center", va="center", fontsize=10.6, color="#431407")
    ax.text(8.82, 1.10, r"from $T^m y_j \geq C^m y_j$ and Bell Thm. 1.4 readout", ha="center", va="center", fontsize=7.4, color="#92400e")
    arrow(8.64, 2.55, 8.64, 2.02, color=c_right_edge, lw=1.1, ls=":")

    # Bottom contradiction banner
    rbox(0.20, 0.08, 10.20, 0.66, c_contra_fill, c_contra_edge, lw=1.25, r=0.09)
    ax.text(
        5.30, 0.51,
        r"Pairing ($h=1$ direct; $h \geq 2$ via $a = H P_h \gamma \geq H Q_h \gamma = b$): "
        r"$0 \leq \alpha^T P_1 b - \alpha^T Q_1 a \leq (1 - \log_2 3)\,\alpha^T P_1 a \leq 0$",
        ha="center", va="center", fontsize=8.9, color="#7f1d1d"
    )
    ax.text(
        5.30, 0.22,
        r"$\Longrightarrow\;$ contradiction ($\alpha^T U_1 H U_h \gamma > 0$) $\;\Longrightarrow\;$ every path in $S_u$ visits $\leq 1$ critical SCC $\;\Longrightarrow\;\sup_{n \geq 0}\|(U|_{S_u})^n\|_1 < \infty$ (Theorem A)",
        ha="center", va="center", fontsize=8.5, fontweight="bold", color="#7f1d1d"
    )

    arrow(1.78, 0.96, 2.45, 0.76, color=c_contra_edge, lw=1.1)
    arrow(5.30, 0.96, 5.30, 0.76, color=c_contra_edge, lw=1.1)
    arrow(8.82, 0.96, 8.15, 0.76, color=c_contra_edge, lw=1.1)

    fig.subplots_adjust(left=0.01, right=0.99, top=0.99, bottom=0.01)
    for ext in ("pdf", "png"):
        out = os.path.join(FIG_DIR, f"fig_layered_dag.{ext}")
        fig.savefig(out, dpi=220, bbox_inches="tight", pad_inches=0.04)
        print("wrote", out)
    plt.close(fig)


def make_mean_firings_figure() -> None:
    with open(DATA_TSV, "r", newline="") as f:
        rows = list(csv.DictReader(f, delimiter="\t"))

    middle_rules = ["f0", "f1", "f2", "t0", "t1", "t2"]
    right_rules = ["fR", "tR"]
    left_nonmin = ["L0", "L1"]

    fig, ax = plt.subplots(figsize=(8.6, 4.45))

    xs_all = [int(r["X"]) for r in rows]

    for idx, rule in enumerate(middle_rules):
        ys = [float(r[rule]) / int(r["J"]) for r in rows]
        ax.scatter(
            xs_all, ys, s=12, color="#4e80ab", alpha=0.42, linewidths=0,
            label=r"Middle carry rules ($f0, f1, f2, t0, t1, t2$)" if idx == 0 else None,
            zorder=2
        )

    for idx, rule in enumerate(right_rules):
        ys = [float(r[rule]) / int(r["J"]) for r in rows]
        ax.scatter(
            xs_all, ys, s=15, color="#d97706", alpha=0.62, marker="s", linewidths=0,
            label=r"Right rules ($fR \to R,\; tR \to 2R$)" if idx == 0 else None,
            zorder=3
        )

    for idx, rule in enumerate(left_nonmin):
        ys = [float(r[rule]) / int(r["J"]) for r in rows]
        ax.scatter(
            xs_all, ys, s=15, color="#6d28d9", alpha=0.48, marker="^", linewidths=0,
            label=r"Left rules $L0 \to Lt,\; L1 \to Lff$" if idx == 0 else None,
            zorder=3
        )

    xs_smooth = [int(r["X"]) for r in rows if r["kind"].startswith("X=3R0")]
    ys_smooth = [float(r["min_over_J"]) for r in rows if r["kind"].startswith("X=3R0")]
    xs_arb = [int(r["X"]) for r in rows if not r["kind"].startswith("X=3R0")]
    ys_arb = [float(r["min_over_J"]) for r in rows if not r["kind"].startswith("X=3R0")]

    ax.scatter(
        xs_smooth, ys_smooth, s=30, color="#0f766e", edgecolor="#ffffff", linewidth=0.45,
        marker="o", label=r"Min over 11 rules ($L2 \to Lft$): $X = 3 \cdot 2^a 3^b$ (Lemma 2.2)",
        zorder=5
    )
    ax.scatter(
        xs_arb, ys_arb, s=38, color="#b91c1c", edgecolor="#ffffff", linewidth=0.45,
        marker="D", label=r"Min over 11 rules ($L2 \to Lft$): arbitrary $X$",
        zorder=6
    )

    ax.axhline(0.02, color="#111827", linestyle="--", linewidth=1.25, zorder=4,
               label=r"Proved asymptotic lower bound $J / 50 = 0.02\,J$ (Lemma 2.1)")

    ax.axhspan(0.0135, 0.02, color="#fee2e2", alpha=0.48, zorder=1)
    ax.text(
        2150, 0.0163,
        r"Shaded band: region below the proved asymptotic threshold $0.02\,J$ (observed min $= 0.0321\,J$ across all 58 distinct intervals)",
        fontsize=7.6, color="#7f1d1d", va="center", ha="left"
    )

    ax.set_xscale("log")
    ax.set_yscale("log")
    ax.set_xlim(1800, 175000)
    ax.set_ylim(0.0135, 0.65)

    ax.yaxis.set_major_locator(FixedLocator([0.02, 0.03, 0.05, 0.1, 0.2, 0.3, 0.5]))
    ax.yaxis.set_major_formatter(FixedFormatter(["0.02", "0.03", "0.05", "0.10", "0.20", "0.30", "0.50"]))
    ax.yaxis.set_minor_locator(FixedLocator([]))

    ax.set_xlabel(r"Interval start $X$ (all units $n \in [X, 2X)$ with $3 \nmid n$, first $\lfloor J/3 \rfloor$ macro steps, $J = \lfloor \log_2 X \rfloor$)", fontsize=9.3)
    ax.set_ylabel(r"Mean firings per rule divided by $J$", fontsize=9.3)
    ax.grid(True, which="major", linestyle=":", linewidth=0.6, color="#cbd5e1", zorder=0)
    ax.spines["top"].set_visible(False)
    ax.spines["right"].set_visible(False)

    ax.legend(
        loc="lower center", bbox_to_anchor=(0.5, 1.02),
        fontsize=7.7, frameon=True, facecolor="#ffffff", edgecolor="#cbd5e1",
        ncol=2, columnspacing=1.2, handletextpad=0.4
    )

    fig.tight_layout()
    for ext in ("pdf", "png"):
        out = os.path.join(FIG_DIR, f"fig_mean_firings.{ext}")
        fig.savefig(out, dpi=220, bbox_inches="tight", pad_inches=0.05)
        print("wrote", out)
    plt.close(fig)


if __name__ == "__main__":
    make_layered_dag_figure()
    make_mean_firings_figure()
