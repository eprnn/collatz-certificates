#!/usr/bin/env python3
"""Rank-deficient exact carry masks with rational interior spikes."""

from fractions import Fraction
from pathlib import Path

import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np


DIGITS = "ft012"
CARRIES = (("f0", "0f"), ("f1", "0t"), ("f2", "1f"),
           ("t0", "1t"), ("t1", "2f"), ("t2", "2t"))
HALF = (Fraction(1, 2), Fraction(0))
THIRD = (Fraction(1, 3), Fraction(2, 3), Fraction(0))
STATES = HALF + THIRD


def digit_parameters(char):
    return (2, int(char == "t")) if char in "ft" else (3, int(char))


def matrices():
    result = {}
    for letter in DIGITS:
        radix, digit = digit_parameters(letter)
        matrix = np.zeros((len(STATES), len(STATES)), dtype=int)
        for offset, states in ((0, HALF), (len(HALF), THIRD)):
            for idx, remainder in enumerate(states):
                target = radix * remainder - digit
                if 0 <= target < 1:
                    matrix[offset + idx, offset + states.index(target)] = 1
        result[letter] = matrix
    return result


def multiply_mask(first, scale, second):
    size = len(STATES)
    out = np.zeros(((len(first) - 1) * scale + len(second), size, size), dtype=int)
    for i, a in enumerate(first):
        for j, b in enumerate(second):
            out[scale * i + j] += a @ b
    return out


def rank(matrix):
    rows = [list(map(Fraction, row)) for row in matrix.tolist()]
    rank_value = 0
    for column in range(len(rows[0])):
        pivot = next((i for i in range(rank_value, len(rows)) if rows[i][column]), None)
        if pivot is None:
            continue
        rows[rank_value], rows[pivot] = rows[pivot], rows[rank_value]
        base = rows[rank_value]
        for i in range(rank_value + 1, len(rows)):
            factor = rows[i][column] / base[column]
            rows[i] = [a - factor * b for a, b in zip(rows[i], base)]
        rank_value += 1
    return rank_value


def main():
    M = matrices()
    for lhs, rhs in CARRIES:
        assert np.array_equal(M[lhs[0]] @ M[lhs[1]], M[rhs[0]] @ M[rhs[1]])
    binary, ternary = [M[c] for c in "ft"], [M[c] for c in "012"]
    assert np.array_equal(multiply_mask(binary, 3, ternary), multiply_mask(ternary, 2, binary))
    for label, mask in (("binary", binary), ("ternary", ternary)):
        active = np.any(np.asarray(mask) != 0, axis=(0, 1))
        lower = rank(sum((2**i * a for i, a in enumerate(mask))))
        assert lower == int(active.sum()) < len(STATES)
        print(f"{label} mask generic rank={lower}/{len(STATES)} "
              "(column support upper bound, exact rank at z=2 lower bound)")
    for digit in DIGITS:
        print(f"M_{digit}={M[digit].tolist()}")

    fig, axes = plt.subplots(1, 2, figsize=(9.4, 3.9), layout="constrained")
    budgets = ((0, 3), (3, 0), (2, 2), (4, 3))
    for axis, (row, column, point) in zip(axes, ((0, 1, Fraction(1, 2)), (2, 4, Fraction(1, 3)))):
        image = []
        widths = []
        for bits, trits in budgets:
            coefficients = [np.eye(len(STATES), dtype=int)]
            for radix in [2] * bits + [3] * trits:
                coefficients = multiply_mask(coefficients, radix, binary if radix == 2 else ternary)
            width = 2**bits * 3**trits
            target = [int(Fraction(k, width) == point) for k in range(width)]
            actual = coefficients[:, row, column].tolist()
            assert actual == target
            image.append(actual)
            widths.append(width)
            print(f"Offset {point}; bits={bits}, trits={trits}, M={width}; "
                  f"nonzero offsets={[k for k, a in enumerate(actual) if a]}.")
        for idx, (width, actual) in enumerate(zip(widths, image)):
            axis.plot([0, (width - 1) / width], [idx, idx], color="0.72", linewidth=1)
            for k, a in enumerate(actual):
                if a:
                    axis.vlines(k / width, idx, idx + 0.7, color="#245779", linewidth=2)
                    axis.scatter([k / width], [idx + 0.7], color="#245779", s=18)
        axis.set(title=f"Interior spike at offset {point}", xlabel="Normalized offset k/M",
                 xlim=(0, 1), yticks=range(len(widths)), yticklabels=[f"M={w}" for w in widths])
        axis.grid(axis="x", alpha=0.25)
    fig.suptitle("Exact carry-commuting masks · each visible spike has coefficient 1")
    fig.savefig(Path(__file__).with_suffix(".png"), dpi=180)
    plt.close(fig)
    print("All six matrix carry identities hold. H weak orientation is not imposed.")


if __name__ == "__main__":
    main()
