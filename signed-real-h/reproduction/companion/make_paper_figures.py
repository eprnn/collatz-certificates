#!/usr/bin/env python3
"""
Reproducible figure generator for:
  "Structural Barriers and Counter-Models for Signed Real Rational-Series
   Interpretations of the Collatz Rewriting System"

Generates two publication figures:
  - figs/fig1_jsr_collapse.png   (Theorem 5.1: LTE Weyl vanishing & JSR collapse)
  - figs/fig2_auerbach_wall.png  (Theorem 6.3: Auerbach-AM-GM ceiling & d_2 wall)
"""
import itertools
import math
import os
from fractions import Fraction
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

plt.rcParams.update({
    "font.family": "serif",
    "mathtext.fontset": "cm",
    "font.size": 8.8,
    "axes.titlesize": 9.2,
    "axes.labelsize": 8.8,
    "legend.fontsize": 7.3,
    "xtick.labelsize": 8.0,
    "ytick.labelsize": 8.0,
    "axes.spines.top": False,
    "axes.spines.right": False,
})

OUT_DIR = os.path.join(os.path.dirname(os.path.abspath(__file__)), "figs")
os.makedirs(OUT_DIR, exist_ok=True)


def mult_order(base: int, mod: int) -> int:
    x = base % mod
    k = 1
    while x != 1:
        x = (x * base) % mod
        k += 1
    return k


def bin_period_bits(num: int, den: int) -> str:
    L = mult_order(2, den)
    rem = num % den
    out = []
    for _ in range(L):
        rem *= 2
        if rem >= den:
            out.append("t")
            rem -= den
        else:
            out.append("f")
    return "".join(out)


def rho_word(Mf: np.ndarray, Mt: np.ndarray, word: str) -> float:
    M = np.eye(Mf.shape[0], dtype=float)
    for ch in word:
        M = M @ (Mf if ch == "f" else Mt)
    return float(max(abs(np.linalg.eigvals(M)))) ** (1.0 / len(word))


def orbit_matrices(D: int, base: int) -> dict:
    orb = sorted(set((pow(2, a, D) * pow(3, b, D)) % D for a in range(D) for b in range(D)))
    idx = {x: i for i, x in enumerate(orb)}
    n = len(orb)
    mats = {}
    for d in range(base):
        M = np.zeros((n, n), dtype=float)
        for j in orb:
            if (j + D * d) % base == 0:
                nj = (j + D * d) // base
                if nj in idx:
                    M[idx[nj], idx[j]] = 1.0
        mats[d] = M
    return mats


def assert_A_and_BH(name: str, ell: np.ndarray, Ms: dict, z: np.ndarray, max_len: int = 3, tol: float = 1e-10):
    """Verify nonnegativity, all 6 carries A, and all 3 left rules B_H on short words."""
    digits = ("f", "t", "0", "1", "2")
    carries = [("f0", "0f"), ("f1", "0t"), ("f2", "1f"), ("t0", "1t"), ("t1", "2f"), ("t2", "2t")]
    lefts = [("0", "t"), ("1", "ff"), ("2", "ft")]

    def eval_w(w: str) -> float:
        M = np.eye(len(z), dtype=float)
        for ch in w:
            M = M @ Ms[ch]
        return float(ell @ M @ z)

    words = [""]
    for L in range(1, max_len + 1):
        words.extend("".join(p) for p in itertools.product(digits, repeat=L))

    for w in words:
        val = eval_w(w)
        assert val >= -tol, f"{name}: negative score {val} at {w}"
    for u in words[:31]:
        for v in words[:31]:
            for lhs, rhs in carries:
                d = eval_w(u + lhs + v) - eval_w(u + rhs + v)
                assert d >= -tol, f"{name}: carry {lhs}->{rhs} failed ({d}) at ({u},{v})"
    for v in words:
        for lhs, rhs in lefts:
            d = eval_w(lhs + v) - eval_w(rhs + v)
            assert d >= -tol, f"{name}: left {lhs}->{rhs} failed ({d}) at v={v}"


# ============================================================================
# FIGURE 1: Universal Binary JSR Collapse (Theorem 5.1)
# ============================================================================
def make_fig1():
    # Unified witness w0 = fftt (N0 = 1, V0 = 3, p = 4 -> Q0 = 1 + 3/15 = 6/5).
    # Here E = 5, v_3(Q0) = 1, m0 = lcm(ord_5(2), 2) = 4, c = v_3(2^4 - 1) = 1.
    # Theorem 5.1 applies for kappa > max(0, v_3(Q0) - b0) = 1 and 3^kappa > 6/5, i.e., kappa >= 2.
    # For xi in {1..5}, max v_3(xi) = 1 (at xi=3), so LTE exact vanishing holds for s = kappa - 1 > c + 1 = 2, i.e., kappa >= 4!
    Q0 = Fraction(6, 5)
    kappas = [2, 3, 4, 5, 6, 7]
    max_weyl_5 = []
    tv_r2 = []
    tv_r4 = []
    q_words = []

    for kap in kappas:
        val = Q0 / (3 ** kap)
        while val < 1:
            val *= 2
        while val >= 2:
            val /= 2
        frac = val - 1
        num, den = frac.numerator, frac.denominator
        L = mult_order(2, den)
        w = bin_period_bits(num, den)
        q_words.append(w)

        phases = np.array([(pow(2, j, den) * num) / den for j in range(L)], dtype=float)
        mw = max(abs(np.mean(np.exp(2j * np.pi * xi * phases))) for xi in range(1, 6))
        max_weyl_5.append(max(mw, 1e-16))

        cyc = w + w[:4]
        for r, lst in [(2, tv_r2), (4, tv_r4)]:
            counts = {}
            for j in range(L):
                sub = cyc[j:j + r]
                counts[sub] = counts.get(sub, 0) + 1
            unif = 2.0 ** (-r)
            tv = 0.5 * sum(
                abs(counts.get(format(m, f"0{r}b").replace("0", "f").replace("1", "t"), 0) / L - unif)
                for m in range(2 ** r)
            )
            lst.append(max(tv, 1e-16))

    print("Fig1 Q0=6/5 (w0=fftt) kappas:", kappas)
    print("Fig1 Weyl(1..5):", [f"{x:.2e}" for x in max_weyl_5])
    print("Fig1 TV(r=2):", [round(x, 4) for x in tv_r2])
    print("Fig1 TV(r=4):", [round(x, 4) for x in tv_r4])

    # Panel (b): Controls on w0 = fftt and reverse-B_H rotated blocks q_kappa (kappa = 2..7)
    o5_bin = orbit_matrices(5, 2)
    o5_ter = orbit_matrices(5, 3)
    O5_f = 2.0 * o5_bin[0]
    O5_t = 2.0 * o5_bin[1]
    A_o5 = max(abs(np.linalg.eigvals(0.5 * (O5_f + O5_t))))

    # Model 1: 6-state null model (full H-weak, in particular A + B_H, A_h = 2)
    J = np.array([[2.0, 1.0], [0.0, 2.0]])
    Df = np.zeros((3, 3)); Dt = np.zeros((3, 3))
    D0 = np.zeros((3, 3)); D1 = np.zeros((3, 3)); D2 = np.zeros((3, 3))
    for r in range(3):
        Df[r, (2 * r) % 3] = 1.0
        Dt[r, (2 * r + 1) % 3] = 1.0
        D0[r, 0] = 1.0; D1[r, 1] = 1.0; D2[r, 2] = 1.0
    S6_Ms = {
        "f": np.kron(J, Df), "t": np.kron(J, Dt),
        "0": np.kron(J @ J, D0), "1": np.kron(J @ J, D1), "2": np.kron(J @ J, D2),
    }
    S6_ell = np.kron(np.array([1.0, 0.0]), np.array([0.0, 1.0, 0.0]))
    S6_z = np.kron(np.array([0.0, 1.0]), np.array([0.0, 1.0, 0.0]))
    assert_A_and_BH("Model1-6state", S6_ell, S6_Ms, S6_z, max_len=2)
    A_S6 = max(abs(np.linalg.eigvals(0.5 * (S6_Ms["f"] + S6_Ms["t"]))))

    # Model 3: 5-state Leb(2,4) -> Orb5(1,4) with full coupling rows (A + B_H, A_h = 2)
    c_rows = {
        "f": np.array([0.0, 0.0, 0.0, 0.0]),
        "t": np.array([0.0, 0.0, 0.0, 0.0]),
        "0": np.array([0.0, 0.0, 4.0, 0.0]),
        "1": np.array([4.0, 0.0, 0.0, 4.0]),
        "2": np.array([0.0, 4.0, 0.0, 0.0]),
    }
    C5_Ms = {}
    for ch in ("f", "t", "0", "1", "2"):
        M = np.zeros((5, 5), dtype=float)
        M[0, 0] = 2.0 if ch in ("f", "t") else 4.0
        M[0, 1:] = c_rows[ch]
        if ch == "f":
            M[1:, 1:] = 2.0 * o5_bin[0]
        elif ch == "t":
            M[1:, 1:] = 2.0 * o5_bin[1]
        else:
            M[1:, 1:] = 12.0 * o5_ter[int(ch)]
        C5_Ms[ch] = M
    C5_ell = np.array([1.0, 1.0, 0.0, 0.0, 0.0])
    C5_z = np.array([0.0, 1.0, 1.0, 1.0, 1.0])
    assert_A_and_BH("Model3-5state", C5_ell, C5_Ms, C5_z, max_len=2)
    A_C5 = max(abs(np.linalg.eigvals(0.5 * (C5_Ms["f"] + C5_Ms["t"]))))

    # 3D signed Lorentz-cone carry-exact A + B_H model (minimal, negative entries, A_h = 1):
    # M_f = M_t = diag(1, 0.5 R(th)), M_0 = M_1 = M_2 = diag(2, 0.5 R(2 th)), th = 1.1.
    # All 6 carries are exact identities; M_d - M_e and M_d - M_{e1 e2} preserve the Lorentz cone!
    th = 1.1
    R1 = np.array([[math.cos(th), -math.sin(th)], [math.sin(th), math.cos(th)]])
    R2 = np.array([[math.cos(2 * th), -math.sin(2 * th)], [math.sin(2 * th), math.cos(2 * th)]])
    Lb = np.block([[np.array([[1.0]]), np.zeros((1, 2))], [np.zeros((2, 1)), 0.5 * R1]])
    Lt = np.block([[np.array([[2.0]]), np.zeros((1, 2))], [np.zeros((2, 1)), 0.5 * R2]])
    L3_Ms = {"f": Lb, "t": Lb, "0": Lt, "1": Lt, "2": Lt}
    L3_ell = np.array([1.0, 0.4, 0.0])
    L3_z = np.array([1.0, 0.0, 0.4])
    assert min(M.min() for M in L3_Ms.values()) < -0.2, "Expected negative entries in Lorentz control"
    assert_A_and_BH("3D-Lorentz-A+BH", L3_ell, L3_Ms, L3_z, max_len=2)
    A_L3 = max(abs(np.linalg.eigvals(0.5 * (L3_Ms["f"] + L3_Ms["t"]))))

    # Zero vertical offsets: separate coincident y = 1.0 curves purely by marker size, fill, and line style!
    models = [
        ("Model 1: 6-state null ($A+B_H$, $A_h=2$)", S6_Ms["f"], S6_Ms["t"], A_S6,
         "#1f77b4", "o", "-", 7.6, "none", 1.5),
        (r"Model 3: 5-state $\mathrm{Leb}\!\to\!\mathrm{Orb}_5$ ($A+B_H$)", C5_Ms["f"], C5_Ms["t"], A_C5,
         "#2ca02c", "s", "--", 5.0, "#2ca02c", 1.0),
        ("3D signed Lorentz ($A+B_H$, neg. entries)", L3_Ms["f"], L3_Ms["t"], A_L3,
         "#9467bd", "^", ":", 3.8, "#9467bd", 0.9),
        (r"4-state $\mathrm{Orb}_5$ ($A$ only, no $B_H$)", O5_f, O5_t, A_o5,
         "#d62728", "D", "-.", 5.2, "#d62728", 1.0),
    ]

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(7.8, 3.25), gridspec_kw={"wspace": 0.28})

    # Panel (a)
    ax1.semilogy(kappas, max_weyl_5, "o-", color="#1f77b4", lw=1.6, ms=5.0,
                 label=r"$\max_{1\leq \xi\leq 5} |S_\kappa(\xi)|$ (Weyl sum)")
    ax1.semilogy(kappas, tv_r2, "s--", color="#ff7f0e", lw=1.4, ms=4.6,
                 label=r"$\mathrm{TV}(\hat{p}_{q_\kappa}^{(2)}, U_2)$ ($r=2$)")
    ax1.semilogy(kappas, tv_r4, "^-.", color="#2ca02c", lw=1.4, ms=4.6,
                 label=r"$\mathrm{TV}(\hat{p}_{q_\kappa}^{(4)}, U_4)$ ($r=4$)")
    ax1.axvline(3.5, color="#555555", ls=":", lw=1.1)
    ax1.text(3.62, 1.5e-6, "LTE cutoff\n$s > c + v_3(\\xi)$", fontsize=7.4, color="#444444")
    ax1.set_xlabel(r"Reverse-$B_H$ depth $\kappa$ ($Q_0 = 6/5$, $w_0 = fftt$)")
    ax1.set_ylabel("Magnitude / total variation")
    ax1.set_title("(a) LTE Weyl vanishing & block equidistribution")
    ax1.set_xticks(kappas)
    ax1.set_ylim(3e-17, 1.8)
    ax1.grid(True, alpha=0.25, ls="--")
    ax1.legend(loc="center right", frameon=True, framealpha=0.93)

    # Panel (b)
    xs = list(range(len(kappas) + 1))
    xlabels = ["$w_0$"] + [rf"$q_{kap}$" for kap in kappas]
    test_words = ["fftt"] + q_words
    for label, Mf, Mt, Ah, col, mk, ls, ms, mfc, mew in models:
        ys = [rho_word(Mf, Mt, w) / Ah for w in test_words]
        print(f"Panel (b) {label}: {[round(y, 6) for y in ys]}")
        ax2.plot(xs, ys, marker=mk, color=col, ls=ls, lw=1.4, ms=ms, mfc=mfc, mew=mew, label=label)

    ax2.axhline(1.0, color="#222222", ls=":", lw=1.0)
    ax2.set_xticks(xs)
    ax2.set_xticklabels(xlabels)
    ax2.set_xlabel(r"Witness $w_0 = fftt$ and reverse-$B_H$ blocks $q_\kappa$")
    ax2.set_ylabel(r"Normalized rate $\rho(M_w)^{1/|w|} / A_h$")
    ax2.set_title(r"(b) Binary rate bound under $A+B_H$ vs. $A$ only")
    ax2.set_ylim(-0.12, 2.75)
    ax2.grid(True, alpha=0.25, ls="--")
    ax2.legend(loc="upper right", frameon=True, framealpha=0.94)

    out_p = f"{OUT_DIR}/fig1_jsr_collapse.png"
    fig.savefig(out_p, dpi=240, bbox_inches="tight")
    plt.close(fig)
    print("Saved:", out_p)


# ============================================================================
# FIGURE 2: Auerbach-AM-GM Ceiling & Exact-Integer Dimension Wall (Theorem 6.3)
# ============================================================================
def lorentz_positive_op_norm(eta: np.ndarray, M: np.ndarray) -> float:
    """Exact closed-form positive operator norm ||M||_{eta,+} on the 3D Lorentz cone.
    For eta in int(K*) and a = eta^T M in K*, maximizing (a^T x)/(eta^T x) over null
    rays x = (1, cos th, sin th) solves the quadratic <eta,eta>_L lam^2 - 2<eta,a>_L lam + <a,a>_L = 0.
    """
    a = eta @ M
    ee = float(eta[0] * eta[0] - eta[1] * eta[1] - eta[2] * eta[2])
    ea = float(eta[0] * a[0] - eta[1] * a[1] - eta[2] * a[2])
    aa = float(a[0] * a[0] - a[1] * a[1] - a[2] * a[2])
    disc = max(0.0, ea * ea - ee * aa)
    return (ea + math.sqrt(disc)) / ee


def make_fig2():
    o5_ter = orbit_matrices(5, 3)
    B_o5 = 1.0 / 3.0
    Ls = [1, 2, 3, 4, 5, 6]

    def lorentz_boost(vx, vy):
        v2 = vx * vx + vy * vy
        gam = 1.0 / math.sqrt(1.0 - v2)
        return np.array([
            [gam, gam * vx, gam * vy],
            [gam * vx, 1.0 + (gam - 1.0) * vx * vx / v2, (gam - 1.0) * vx * vy / v2],
            [gam * vy, (gam - 1.0) * vx * vy / v2, 1.0 + (gam - 1.0) * vy * vy / v2],
        ])

    angles = [0.0, 2.0 * math.pi / 3.0, 4.0 * math.pi / 3.0]
    lor_M = {}
    for d, ang in enumerate(angles):
        u = np.array([1.0, 0.92 * math.cos(ang), 0.92 * math.sin(ang)])
        v = np.array([1.0, -0.88 * math.cos(ang), -0.88 * math.sin(ang)])
        rot = np.array([[1.0, 0.0, 0.0],
                        [0.0, 0.85 * math.cos(ang + 0.6), -0.85 * math.sin(ang + 0.6)],
                        [0.0, 0.85 * math.sin(ang + 0.6),  0.85 * math.cos(ang + 0.6)]])
        lor_M[d] = 0.85 * np.outer(u, v) + 0.15 * lorentz_boost(0.35 * math.cos(ang), 0.35 * math.sin(ang)) @ rot

    Q_lor = (lor_M[0] + lor_M[1] + lor_M[2]) / 3.0
    eigvals, eigvecs = np.linalg.eig(Q_lor.T)
    idx_max = int(np.argmax(np.real(eigvals)))
    B_lor = float(np.real(eigvals[idx_max]))
    eta = np.real(eigvecs[:, idx_max])
    if eta[0] < 0:
        eta = -eta
    eta = eta / eta[0]
    assert eta[0] > math.hypot(eta[1], eta[2]) + 1e-6, f"eta not interior: {eta}"

    # Cross-check exact closed-form polar norm against dense grid on single letters
    thetas = np.linspace(0.0, 2.0 * math.pi, 10000, endpoint=False)
    pts = np.vstack([np.ones_like(thetas), np.cos(thetas), np.sin(thetas)])
    pts = pts / (eta @ pts)
    for d in range(3):
        exact_n = lorentz_positive_op_norm(eta, lor_M[d])
        grid_n = float(np.max((eta @ lor_M[d]) @ pts))
        assert abs(exact_n - grid_n) < 1e-7, f"Lorentz norm mismatch: {exact_n} vs {grid_n}"

    min_lor_entry = min(M.min() for M in lor_M.values())
    print(f"3D Lorentz min entry: {min_lor_entry:.4f}, B_lor={B_lor:.6f}, eta={np.round(eta, 4)}")

    ratios_o5 = []
    ratios_lor = []
    for L in Ls:
        cur_o5 = [np.eye(4)]
        cur_lor = [np.eye(3)]
        for _ in range(L):
            cur_o5 = [M @ o5_ter[d] for M in cur_o5 for d in range(3)]
            cur_lor = [M @ lor_M[d] for M in cur_lor for d in range(3)]
        s_o5 = sum(float(np.max(np.sum(M, axis=0))) for M in cur_o5)
        ratios_o5.append(s_o5 / ((3.0 * B_o5) ** L))
        s_lor = sum(lorentz_positive_op_norm(eta, M) for M in cur_lor)
        ratios_lor.append(s_lor / ((3.0 * B_lor) ** L))

    print("Orb_5 Auerbach ratios:", [round(x, 6) for x in ratios_o5])
    print("Lorentz 3D exact Auerbach ratios:", [round(x, 6) for x in ratios_lor])

    # Panel (b): Exact integer-window wall (eq:auerbach-wall) at gamma = 1/3
    q_specs = [
        (3, "139", 138, 5, "#d62728", "-"),
        (4, "3{,}299", 1649, 8, "#ff7f0e", "--"),
        (6, "545{,}747", 272873, 13, "#1f77b4", "-"),
    ]
    d2_grid = np.logspace(0, 3.3, 400)

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(7.8, 3.25), gridspec_kw={"wspace": 0.28})

    # Panel (a)
    ax1.plot(Ls, ratios_o5, "o-", color="#d62728", lw=1.6, ms=5.0,
             label=r"$\mathrm{Orb}_5$ ($d = 4$, tight $4.000$ for $L \geq 2$)")
    ax1.axhline(4.0, color="#d62728", ls=":", lw=1.0, alpha=0.7)
    ax1.plot(Ls, ratios_lor, "s-", color="#1f77b4", lw=1.6, ms=5.0,
             label=rf"3D signed Lorentz ($d = 3$, $\min M_{{ij}} = {min_lor_entry:.2f}$)")
    ax1.axhline(3.0, color="#1f77b4", ls=":", lw=1.0, alpha=0.7)
    ax1.set_xlabel(r"Block length $L$")
    ax1.set_ylabel(r"Normalized sum $(3B)^{-L}\sum_{|u|=L}\|M_u\|_{\eta,+}$")
    ax1.set_title("(a) Universal Auerbach sum bound")
    ax1.set_xticks(Ls)
    ax1.set_ylim(0.5, 4.55)
    ax1.grid(True, alpha=0.25, ls="--")
    ax1.legend(loc="lower right", frameon=True, framealpha=0.93)

    # Panel (b)
    for q, Dq_str, ord3, Linj, col, ls in q_specs:
        y = (d2_grid / ord3) ** (1.0 / Linj)
        ax2.plot(d2_grid, y, color=col, ls=ls, lw=1.7,
                 label=rf"$q={q}$ ($D_{q}={Dq_str}$, $L_{{\mathrm{{inj}}}}={Linj}$)")
    ax2.axhline(1.0, color="#222222", ls=":", lw=1.1)
    ax2.axvline(138, color="#666666", ls=":", lw=1.0)

    y_q4 = (138 / 1649) ** (1 / 8)
    y_q6 = (138 / 272873) ** (1 / 13)
    ax2.plot([138], [1.0], "o", color="#d62728", ms=5.8, zorder=5)
    ax2.plot([138], [y_q4], "s", color="#ff7f0e", ms=5.5, zorder=5)
    ax2.plot([138], [y_q6], "^", color="#1f77b4", ms=5.8, zorder=5)
    ax2.annotate("1.000 (equality)", xy=(138, 1.0), xytext=(10, 1.08),
                 fontsize=7.3, color="#d62728", arrowprops=dict(arrowstyle="->", color="#d62728", lw=0.8))
    ax2.annotate("0.733 (excluded)", xy=(138, y_q4), xytext=(230, 0.74),
                 fontsize=7.3, color="#cc6600", arrowprops=dict(arrowstyle="->", color="#cc6600", lw=0.8))
    ax2.annotate("0.558 (excluded)", xy=(138, y_q6), xytext=(230, 0.43),
                 fontsize=7.3, color="#1f77b4", arrowprops=dict(arrowstyle="->", color="#1f77b4", lw=0.8))
    ax2.text(152, 0.25, "$d_2 = 138$\n($q=3$ model)", fontsize=7.3, color="#444444")
    ax2.set_xscale("log")
    ax2.set_xlabel(r"Inexact quotient dimension $d_2 = \dim(W_{\mathrm{inex}})$")
    ax2.set_ylabel(r"Wall $(d_2 / \mathrm{ord}_{D_q}(3))^{1/L_{\mathrm{inj}}}$ at $\gamma = 1/3$")
    ax2.set_title(r"(b) Exact integer-window wall at $\gamma = 1/3$")
    ax2.set_ylim(0.22, 1.50)
    ax2.grid(True, which="both", alpha=0.22, ls="--")
    ax2.legend(loc="upper left", frameon=True, framealpha=0.93)

    out_p = f"{OUT_DIR}/fig2_auerbach_wall.png"
    fig.savefig(out_p, dpi=240, bbox_inches="tight")
    plt.close(fig)
    print("Saved:", out_p)


if __name__ == "__main__":
    make_fig1()
    make_fig2()
