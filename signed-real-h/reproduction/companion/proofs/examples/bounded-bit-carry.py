#!/usr/bin/env python3
"""Check bounded-edit H rounds and uniform-head carry counts."""

from collections import Counter
from fractions import Fraction
from pathlib import Path
import runpy

import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt


DIGITS = "ft012"
LABELS = ("f0", "f1", "f2", "t0", "t1", "t2")
CARRY = dict(zip(LABELS, ("0f", "0t", "1f", "1t", "2f", "2t")))
LEFT = ("t", "ff", "ft")


def val(word):
    n = 1
    for ch in word:
        n = 2 * n + (ch == "t") if ch in "ft" else 3 * n + int(ch)
    return n


def bits(x):
    return bin(x)[3:].translate(str.maketrans("01", "ft"))


def trit_offset(word):
    n = 0
    for digit in word:
        n = 3 * n + int(digit)
    return n


def carry(word, at):
    pair = "".join(word[at:at + 2])
    rhs = CARRY[pair]
    assert 3 * int(pair[0] == "t") + int(pair[1]) == 2 * int(rhs[0]) + int(rhs[1] == "t")
    word[at:at + 2] = rhs
    return pair


def round_check(initial_head, head, tail):
    b, n = len(bits(head)), len(tail)
    assert len(bits(initial_head)) == b
    head_edits = sum(a != c for a, c in zip(bits(initial_head), bits(head)))
    word = list(bits(head) + tail)
    total = 3**n * head + trit_offset(tail)
    assert total == val(word)
    core = Counter()
    powers = [3**j for j in range(n)]
    for j in range(n):
        for k in range(b):
            at = j + b - k - 1
            lhs = carry(word, at)
            index = total // ((1 << k) * powers[n - j - 1]) % 6
            assert lhs == LABELS[index], (head, tail, k, j, lhs, LABELS[index])
            if k >= (b + 1) // 2 and j < n // 4:
                core[lhs] += 1
    assert val(word) == total
    normal = []
    for trit in word[:n]:
        normal.append(trit)
        for at in range(len(normal) - 2, -1, -1):
            carry(normal, at)
        before = val(normal)
        normal[:] = list(LEFT[int(normal[0])]) + normal[1:]
        assert val(normal) == before
    word = normal + word[n:]
    assert val(word) == total
    b_next = len(normal)
    assert b_next in ((3**n).bit_length() - 1, (3**n).bit_length())
    counts = (2 * b - 3 * n, 2 * n - b)
    assert min(counts) >= 0
    right_edits, remaining = 0, b
    for lhs, rhs in [("ff", "0")] * counts[0] + [("ttt", "22")] * counts[1]:
        assert remaining >= len(lhs)
        right_edits += sum(a != c for a, c in zip(word[-len(lhs):], lhs))
        word[-len(lhs):] = lhs
        before = val(word)
        word[-len(lhs):] = rhs
        remaining -= len(lhs)
        first = len(word) - len(rhs)
        for i in range(len(rhs)):
            at = first + i
            for _ in range(remaining):
                carry(word, at - 1)
                at -= 1
        expected = 3 * before // 4 if lhs == "ff" else (9 * before + 1) // 8
        assert val(word) == expected
    assert remaining == 0 and right_edits <= b and head_edits <= b
    assert len(word) == b_next + n and all(ch in "ft" for ch in word[:b_next])
    assert all(ch in "012" for ch in word[b_next:])
    return [core[label] for label in LABELS], head_edits, right_edits, counts, b_next


def ceil(q):
    return -(-q.numerator // q.denominator)


def expected_counts(b, tail):
    n = len(tail)
    y = trit_offset(tail)
    totals = [Fraction(0)] * 6
    for j in range(n // 4):
        shift = Fraction(y, 3**(n - j))
        fraction = shift - shift.numerator // shift.denominator
        for k in range((b + 1) // 2, b):
            period = 1 << (k + 1)
            assert (1 << b) % period == 0
            edges = [ceil(Fraction(r * (1 << k), 3) - fraction) for r in range(7)]
            counts = [right - left for left, right in zip(edges, edges[1:])]
            assert sum(counts) == period
            for rule, count in enumerate(counts):
                assert (1 << k) // 3 <= count <= -(-(1 << k) // 3)
                assert Fraction(count, period) >= Fraction(1, 8)
                totals[rule] += Fraction(count, period)
    assert min(totals) >= Fraction(n**2, 80)
    return totals


def model_controls():
    known = runpy.run_path(str(Path(__file__).with_name("positive-floor-controls.py")))
    six_state_null = known["six_state_null"]
    assert six_state_null("fff") == six_state_null("f0") == 0 and six_state_null("f1") == six_state_null("0t")
    assert all(six_state_null("f" * n) == six_state_null("t" * n) == n * 2**(n-1) for n in (2, 4, 8, 16))
    print("Six-state null model: fff -> f0 equality, f1 -> 0t exact; "
          "f^(2m) and t^(2m) have unbounded score 2m*2^(2m-1).")
    orbit = known["ORBIT"]["OrbitModel"](139, 34)
    assert (orbit.score("ff"), orbit.score("0")) == (0, 1)
    print("Bare orbit 139 fails ffR -> 0R: 0 -> 1.")
    coupled = known["orb5"]()
    assert (coupled("ff"), coupled("0")) == (4, Fraction(19, 4))
    print("Leb-to-Orbit(5) exact selected readout fails ffR -> 0R: 4 -> 19/4.")


def main():
    summaries = []
    for n in (24, 32, 48, 64):
        for b in ((3**n).bit_length() - 1, (3**n).bit_length()):
            tails = ("0" * n, "2" * n, ("012" * n)[:n], ("210" * n)[:n])
            heads = (1 << b, (1 << (b + 1)) - 1, (1 << b) + (1 << b) // 3)
            for tid, tail in enumerate(tails):
                expectation = expected_counts(b, tail)
                for hid, head in enumerate(heads):
                    actual, first, last, branches, next_width = round_check(heads[-1], head, tail)
                    summaries.append((n, b, tid, hid, min(actual), expectation, first, last))
                    print(f"n={n} b={b} tail={tid} head={hid}: core={actual}; "
                          f"expected={[str(x) for x in expectation]}; edits={first}+{last}; "
                          f"right(a,b)={branches}; output bits={next_width}.")
    model_controls()
    print(f"{len(summaries)} full literal rounds. Every intermediate carry and guard checked.")
    print("Uniform-head expectations are exact for each listed tail; individual heads can miss a rule.")
    fig, axes = plt.subplots(1, 2, figsize=(9.6, 4), layout="constrained")
    ns = sorted({row[0] for row in summaries})
    axes[0].scatter([row[0] for row in summaries], [row[4] for row in summaries],
                    alpha=0.25, label="Observed minimum on one head")
    axes[0].plot(ns, [float(min(min(row[5]) for row in summaries if row[0] == n)) for n in ns],
                 "o-", label="Smallest exact expected count")
    axes[0].plot(ns, [n*n/80 for n in ns], "s--", label="Certified lower bound")
    axes[0].set(title="Core carry opportunities", xlabel="Ternary width n", ylabel="Firings of least frequent carry")
    axes[0].legend()
    axes[1].scatter([row[0] for row in summaries], [row[6] + row[7] for row in summaries],
                    alpha=0.3, label="Actual bit edits")
    axes[1].plot(ns, [max(2 * row[1] for row in summaries if row[0] == n) for n in ns],
                 "o-", label="Edit budget 2b")
    axes[1].plot(ns, [min(n * row[1] for row in summaries if row[0] == n) for n in ns],
                 "s--", label="All sorting opportunities bn")
    axes[1].set(title="Edit budget versus sorting work", xlabel="Ternary width n",
                ylabel="Count (symlog scale)", yscale="symlog")
    axes[1].legend()
    for axis in axes:
        axis.grid(alpha=0.2)
    fig.savefig(Path(__file__).with_suffix(".png"), dpi=180)
    plt.close(fig)


if __name__ == "__main__":
    main()
