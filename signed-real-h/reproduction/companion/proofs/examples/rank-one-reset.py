#!/usr/bin/env python3
"""Check marked periodic sorting and a signed realization with a rank-one reset."""

from fractions import Fraction
from itertools import product
from math import gcd
from pathlib import Path

import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np


DIGITS = "ft012"
CARRY = dict(zip(("f0", "f1", "f2", "t0", "t1", "t2"),
                 ("0f", "0t", "1f", "1t", "2f", "2t")))
BOUNDARY = dict(zip(("L0", "L1", "L2", "ffR", "tttR"),
                    ("Lt", "Lff", "Lft", "0R", "22R")))


def radix(letter):
    return 2 if letter in "ft" else 3


def width_value(word):
    width, offset = 1, 0
    for letter in word:
        p = radix(letter)
        width *= p
        offset = p * offset + (int(letter == "t") if p == 2 else int(letter))
    return width, offset


def encode(offset, radices):
    digits = []
    for p in reversed(radices):
        offset, digit = divmod(offset, p)
        digits.append(("ft" if p == 2 else "012")[digit])
    assert offset == 0
    return "".join(reversed(digits))


def order(base, h):
    n, v = 1, base % h
    while v != 1:
        n, v = n + 1, v * base % h
    return n


def choose_phase(word):
    width, offset = width_value(word)
    for h in range(5, 4000):
        if gcd(h, 6) != 1:
            continue
        k = offset * h // width + 1
        if k * width < (offset + 1) * h:
            return Fraction(k, h)
    raise AssertionError("bounded rational search failed")


def swap(word, index):
    pair = "".join(word[index:index + 2])
    word[index:index + 2] = CARRY[pair]
    return pair


def scheduled_prefix(word, requested):
    comparisons = 0
    for i, wanted in enumerate(requested):
        if radix(word[i]) == radix(wanted):
            continue
        assert radix(wanted) == 3
        trit = next(j for j in range(i + 1, len(word)) if radix(word[j]) == 3)
        for at in range(trit - 1, i - 1, -1):
            swap(word, at)
            comparisons += 1
    return comparisons


def marked_control(lhs, first, last):
    marker = "0"
    requested = marker + first + lhs + last + marker
    mark = len(marker + first)
    phase = choose_phase(requested)
    h = phase.denominator
    i, j = order(2, h), order(3, h)
    n = (sum(radix(d) == 2 for d in requested) + i - 1) // i
    m = (sum(radix(d) == 3 for d in requested) + j - 1) // j
    A = encode(int((2**i - 1) * phase), [2] * i)
    B = encode(int((3**j - 1) * phase), [3] * j)
    word = list(A * n + B * m)
    before = scheduled_prefix(word, requested)
    assert "".join(word[:len(requested)]) == requested
    assert swap(word, mark) == lhs
    assert "".join(word[:len(requested)]) == requested[:mark] + CARRY[lhs] + requested[mark + 2:]
    after = 0
    for at in range(len(word)):
        if radix(word[at]) == 3:
            while at > 0 and radix(word[at - 1]) == 2:
                swap(word, at - 1)
                at -= 1
                after += 1
    assert "".join(word) == B * m + A * n
    assert before + 1 + after == i * n * j * m

    outside = Fraction(1, h) if phase.numerator != 1 else Fraction(h - 1, h)
    assert outside != phase
    width, offset = width_value(requested)
    assert not Fraction(offset, width) <= outside < Fraction(offset + 1, width)
    A2 = encode(int((2**i - 1) * outside), [2] * i)
    B2 = encode(int((3**j - 1) * outside), [3] * j)
    word = list(A2 * n + B2 * m)
    scheduled_prefix(word, requested)
    assert "".join(word[:len(requested)]) != requested
    print(f"{lhs}: requested {requested}, phase={phase}, grid={i*n}x{j*m}, "
          f"firings before/marked/after={before}/1/{after}; outside phase={outside} misses request.")
    return before, after


def score_matrices():
    matrix = {}
    for letter in DIGITS:
        p = radix(letter)
        digit = int(letter == "t") if p == 2 else int(letter)
        rows = np.zeros((6, 6), dtype=object)
        for r in range(3):
            rows[r, (p * r + digit) % 3] = 2 if p == 2 else 4
        if letter == "f":
            rows[3, 4] = 1
        if letter == "1":
            rows[4, 5] = 1
        matrix[letter] = rows
    # Similarity over the integers to give an explicitly signed realization.
    P = np.eye(6, dtype=object)
    P[0, 3] = 1
    P_inv = np.eye(6, dtype=object)
    P_inv[0, 3] = -1
    signed = {letter: P_inv @ M @ P for letter, M in matrix.items()}
    row = np.array([0, 1, 0, 1, 0, 0], dtype=object) @ P
    col = P_inv @ np.array([0, 1, 0, 0, 0, 1], dtype=object)
    assert any(value < 0 for M in signed.values() for value in M.flat)
    # Originally M0 is an outer product of column (4,4,4,0,0,0)
    # and row e0. Conjugation preserves this rank-one factorization.
    reset = np.outer(P_inv @ np.array([4, 4, 4, 0, 0, 0], dtype=object), P[0])
    assert np.array_equal(signed["0"], reset) and np.any(reset)
    return signed, row, col


def check_scores():
    M, row, col = score_matrices()

    def score(word):
        x = row
        for letter in word:
            x = x @ M[letter]
        return x @ col

    checked = 0
    for length in range(5):
        for letters in product(DIGITS, repeat=length):
            payload = "".join(letters)
            framed = "L" + payload + "R"
            width, offset = width_value(payload)
            expected = (1 << sum(1 if radix(ch) == 2 else 2 for ch in payload)) * ((width + offset) % 3 == 1)
            assert score(payload) == expected + int(payload == "f1") >= 0
            for lhs, rhs in (CARRY | BOUNDARY).items():
                at = framed.find(lhs)
                while at >= 0:
                    target = framed[:at] + rhs + framed[at + len(lhs):]
                    assert target != "Lf1R"
                    assert score(payload) >= score(target[1:-1])
                    checked += 1
                    at = framed.find(lhs, at + 1)
    assert (score("f1"), score("0t")) == (9, 8)
    for length in (0, 1, 2, 8, 24):
        assert score("f" * length + "01") == 16 * 2**length
    print(f"Signed reset score: {checked} short rule occurrences checked; f1 -> 0t drops 9 -> 8.")
    print("M0 is a nonzero outer product, hence rank exactly 1; g(f^n01)=16*2^n.")


def main():
    controls = [marked_control(lhs, first, last) for lhs, (first, last) in zip(
        CARRY, (("", ""), ("t", ""), ("", "f"), ("1", ""), ("", "2"), ("f", "1"))
    )]
    check_scores()
    fig, axis = plt.subplots(figsize=(8, 4.2), layout="constrained")
    labels = [f"{lhs} → {rhs}" for lhs, rhs in CARRY.items()]
    relative = [(before + 0.5) / (before + 1 + after) for before, after in controls]
    levels = range(len(labels))
    axis.hlines(list(levels), 0, 1, color="0.75", linewidth=1)
    axis.scatter(relative, [y - 0.10 for y in levels], color="#245779", label="Marked firing at chosen phase", zorder=3)
    axis.scatter(relative, [y + 0.10 for y in levels], marker="x", color="#a56f2d",
                 label="Same checkpoint, off-cylinder phase", zorder=3)
    axis.set(title="Embedding prescribed carries in a periodic sorting grid",
             xlabel="Fraction of the full sort completed", xlim=(0, 1),
             yticks=list(levels), yticklabels=labels, ylim=(len(labels) - 0.5, -0.5))
    axis.legend(loc="lower right")
    axis.grid(axis="x", alpha=0.25)
    fig.savefig(Path(__file__).with_suffix(".png"), dpi=180)
    plt.close(fig)


if __name__ == "__main__":
    main()
