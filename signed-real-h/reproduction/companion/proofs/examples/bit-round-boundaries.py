#!/usr/bin/env python3
"""Certify a uniform left-rule frequency in bounded-edit H rounds."""

from collections import Counter
from fractions import Fraction as F
from pathlib import Path

import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt


CARRY = dict(zip(("f0", "f1", "f2", "t0", "t1", "t2"),
                 ("0f", "0t", "1f", "1t", "2f", "2t")))
LEFT = ("t", "ff", "ft")
INTERIORS = ((F(13, 12), F(5, 4)), (F(17, 12), F(19, 12)), (F(7, 4), F(23, 12)))


def normalized_trits(n, z):
    out = []
    for _ in range(n):
        z, digit = divmod(z, 3)
        out.append(str(digit))
    assert z == 0
    return "".join(reversed(out))


def value(word):
    n = 1
    for ch in word:
        n = 2 * n + (ch == "t") if ch in "ft" else 3 * n + int(ch)
    return n


def left_replay(n, z, block):
    trits = normalized_trits(n, z)
    theta = F(3**n + z, 3**n)
    current = []
    counts = Counter()
    for j, trit in enumerate(trits):
        x = theta * 3**j
        m = x.numerator // x.denominator
        m_next = (3 * x).numerator // (3 * x).denominator
        unit = 1 << (m.bit_length() - 1)
        assert value(current) == m and value(current + [trit]) == m_next
        expected = m_next // unit - 3
        assert expected == int(3 * x / unit) - 3
        current.append(trit)
        for at in range(len(current) - 2, -1, -1):
            pair = "".join(current[at:at + 2])
            current[at:at + 2] = CARRY[pair]
        assert int(current[0]) == expected
        counts[expected] += 1
        current[:] = list(LEFT[expected]) + current[1:]
        assert value(current) == m_next
    assert min(counts[e] for e in range(3)) >= n // block
    return [counts[e] for e in range(3)]


def lifts(j, low, high):
    radix = 3**j
    exp = radix.bit_length() - 1
    for e in (exp, exp + 1):
        a = max(F(1), low * (1 << e) / radix)
        b = min(F(2), high * (1 << e) / radix)
        if a < b:
            yield a, b, j


def cover(intervals):
    right = F(1)
    for lo, hi, _ in sorted(intervals):
        if lo > right:
            return False
        right = max(right, hi)
    return right == 2


def certificate():
    for label, (lo, hi) in enumerate(INTERIORS):
        assert F(3 + label, 3) < lo < hi < F(4 + label, 3)
    assert all(hi < next_lo for (_, hi), (next_lo, _) in zip(INTERIORS, INTERIORS[1:]))
    for block in range(1, 100):
        intervals = [[entry for j in range(block) for entry in lifts(j, *window)] for window in INTERIORS]
        if all(map(cover, intervals)):
            print(f"Exact block length L={block}; no floor-error startup constant is required.")
            for label, (window, entries) in enumerate(zip(INTERIORS, intervals)):
                print(f"L{label} interior={window}; {len(entries)} rational preimage intervals cover [1,2).")
            return block, intervals
    raise AssertionError("bounded coverage search failed")


def main():
    block, intervals = certificate()
    rows = []
    for n in (128, 129, 160, 192):
        ternary_width = 3**n
        for b in (ternary_width.bit_length() - 1, ternary_width.bit_length()):
            tails = (0, ternary_width - 1,
                     int(("012" * n)[:n], 3), int(("210" * n)[:n], 3))
            for tail_id, y in enumerate(tails):
                for head_id, head in enumerate((1 << b, (1 << (b + 1)) - 1, (4 << b) // 3)):
                    z = (ternary_width * head + y) // (1 << b) - ternary_width
                    assert 0 <= z < ternary_width
                    counts = left_replay(n, z, block)
                    rows.append((n, counts))
                    print(f"n={n} b={b} tail={tail_id} head={head_id}: literals L0,L1,L2={counts}; "
                          f"guaranteed each >= {n // block}")
    assert len(rows) == 96
    print("All 96 literal normalizations match the exact rotation labels.")
    print("For an arbitrary starting mantissa every block of L steps visits each interior. "
          "The f/t edit sensitivity condition is separate from the quadratic carry-frequency bound.")

    fig, axes = plt.subplots(1, 2, figsize=(9.4, 4.2), layout="constrained")
    colors = ("#245779", "#b48743", "#507d6d")
    for e, entries in enumerate(intervals):
        for lo, hi, j in entries:
            axes[0].hlines(e + (j + 1) / (block + 1) * 0.65, float(lo), float(hi),
                           color=colors[e], linewidth=2)
    axes[0].set(title=f"Exact preimage cover in {block} steps", xlabel="Starting mantissa",
                ylabel="Left-rule window", xlim=(1, 2), yticks=(0.35, 1.35, 2.35),
                yticklabels=("L0", "L1", "L2"))
    ns = sorted({n for n, _ in rows})
    for e in range(3):
        minima = [min(counts[e] for m, counts in rows if m == n) for n in ns]
        axes[1].plot(ns, minima, "o-", color=colors[e], label=f"L{e} observed minimum")
    axes[1].plot(ns, [n // block for n in ns], "s--", color="0.35", label="Uniform certified lower bound")
    axes[1].set(title="Literal left-rule frequencies", xlabel="Ternary width n", ylabel="Firings")
    axes[1].legend()
    for axis in axes:
        axis.grid(alpha=0.25)
    fig.savefig(Path(__file__).with_suffix(".png"), dpi=180)
    plt.close(fig)


if __name__ == "__main__":
    main()
