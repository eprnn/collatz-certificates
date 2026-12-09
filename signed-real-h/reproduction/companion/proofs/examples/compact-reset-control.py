#!/usr/bin/env python3
"""A minimal nonnegative H score with a rank-two compact normalized return."""

from fractions import Fraction
from itertools import product
from pathlib import Path

import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np


DIGITS = "ft012"
RULES = dict(zip(("f0", "f1", "f2", "t0", "t1", "t2", "L0", "L1", "L2", "ffR", "tttR"),
                 ("0f", "0t", "1f", "1t", "2f", "2t", "Lt", "Lff", "Lft", "0R", "22R")))


def digit_parameters(letter):
    return (2, int(letter == "t")) if letter in "ft" else (3, int(letter))


def matrices():
    result = {}
    for letter in DIGITS:
        p, d = digit_parameters(letter)
        M = np.zeros((9, 9), dtype=object)
        for base, exponents in ((0, (1, 5)), (3, (2, 4))):
            for r in range(3):
                M[base + r, base + ((p * r + d) % 3)] = 2 ** exponents[p - 2]
        if letter == "f":
            M[6, 7] = 1
        elif letter == "1":
            M[7, 8] = 1
        result[letter] = M
    row = np.array([0, 1, 0, 0, 1, 0, 1, 0, 0], dtype=object)
    col = np.array([0, 1, 0, 0, 1, 0, 0, 0, 1], dtype=object)
    return result, row, col


def matrix_word(M, word):
    result = np.eye(9, dtype=object)
    for letter in word:
        result = result @ M[letter]
    return result


def independent_words(words, vector_for):
    pivots = {}
    chosen = []
    for word in words:
        vector = list(map(Fraction, vector_for(word)))
        for index in range(len(vector)):
            value = vector[index]
            if not value:
                continue
            if index not in pivots:
                pivots[index] = [x / value for x in vector]
                chosen.append(word)
                break
            vector = [x - value * y for x, y in zip(vector, pivots[index])]
        if len(chosen) == 9:
            break
    return chosen


def formula(word):
    n, bits, trits = 1, 0, 0
    for letter in word:
        p, d = digit_parameters(letter)
        n = p * n + d
        bits += p == 2
        trits += p == 3
    return ((1 << (bits + 5 * trits)) + (1 << (2 * bits + 4 * trits))) * (n % 3 == 1) + (word == "f1")


def positive_control(words):
    M, row, col = matrices()
    row[1] = 4
    for letter, matrix in M.items():
        p, d = digit_parameters(letter)
        matrix[:6, :6] = 0
        exponent = 1 if p == 2 else 2
        for r in range(3):
            target = (p * r + d) % 3
            matrix[r, target] = 2**exponent
            matrix[3 + r, 3 + target] = (-2)**exponent

    def score(word):
        n = 1
        exponent = 0
        for letter in word:
            p, d = digit_parameters(letter)
            n = p * n + d
            exponent += 1 if p == 2 else 2
        return 2**exponent * (4 + (-1)**exponent) * (n % 3 == 1) + (word == "f1")

    reach = independent_words(words, lambda word: row @ matrix_word(M, word))
    observe = independent_words(words, lambda word: matrix_word(M, word) @ col)
    assert len(reach) == len(observe) == 9
    print("\nAll-sandwich positive control: minimal dimension 9.")
    print("Exact reachability words:", reach)
    print("Exact observability words:", observe)

    S = np.zeros((9, 2), dtype=object)
    S[:3, 0] = 8
    S[3:6, 1] = -8
    R = np.eye(9, dtype=object)[[0, 3]]
    assert np.array_equal(matrix_word(M, "f0"), S @ R)
    for letter, matrix in M.items():
        exponent = 1 if letter in "ft" else 2
        # These identities extend to every word by multiplication. Each
        # residue block is a nonzero scalar times a total deterministic map.
        assert np.array_equal(matrix @ S, S @ np.diag([2**exponent, (-2)**exponent]).astype(object))
        assert np.count_nonzero(matrix[:3, :3]) == np.count_nonzero(matrix[3:6, 3:6]) == 3
    assert np.array_equal(R @ S, np.diag([8, -8]).astype(object))

    compared = 0
    group = set()
    for word in words:
        exponent = sum(1 if ch in "ft" else 2 for ch in word)
        W = matrix_word(M, word)
        assert score(word) == row @ W @ col and score(word) >= 0
        sandwich = R @ W @ S
        expected = np.diag([8 * 2**exponent, -8 * (-2)**exponent]).astype(object)
        assert np.array_equal(sandwich, expected)
        group.add(tuple(value // (8 * 2**exponent) for value in sandwich.flat))
        framed = "L" + word + "R"
        for lhs, rhs in RULES.items():
            at = framed.find(lhs)
            while at >= 0:
                target = framed[:at] + rhs + framed[at + len(lhs):]
                assert target != "Lf1R"
                assert score(word) >= score(target[1:-1])
                compared += 1
                at = framed.find(lhs, at + 1)
    assert group == {(1, 0, 0, 1), (1, 0, 0, -1)}
    assert (score("f1"), score("0t")) == (25, 24)
    assert 2 * min(4 - 1, 4 + 1) > max(4 - 1, 4 + 1)
    print(f"All eleven rules weak in {compared} short checks; f1 -> 0t scores 25 -> 24.")
    print("All word matrices have rank >=2 from two nonzero deterministic blocks.")
    print("C=f0=S R has rank 2; S uses weighted constant columns (8,-8), R selects the two residue-zero rows.")
    print("T(w)=R M_w S=8*2^e diag(1, -(-1)^e), e=bits+2*trits, for every word.")
    print(f"Exact checks on {len(words)} words; normalized group {{I2, diag(1,-1)}}, condition number 1.")

def main():
    M, row, col = matrices()
    words = ["".join(w) for length in range(6) for w in product(DIGITS, repeat=length)]
    reach = independent_words(words, lambda word: row @ matrix_word(M, word))
    observe = independent_words(words, lambda word: matrix_word(M, word) @ col)
    assert len(reach) == len(observe) == 9
    print("Two-slope adverse control: minimal dimension 9. Exact reachability words:", reach)
    print("Exact observability words:", observe)

    checked = 0
    for payload in words:
        source = formula(payload)
        assert source == row @ matrix_word(M, payload) @ col
        framed = "L" + payload + "R"
        for lhs, rhs in RULES.items():
            at = framed.find(lhs)
            while at >= 0:
                target = framed[:at] + rhs + framed[at + len(lhs):]
                assert target != "Lf1R"
                assert source >= formula(target[1:-1])
                checked += 1
                at = framed.find(lhs, at + 1)
    assert (formula("f1"), formula("0t")) == (129, 128)
    print(f"All eleven rules weak in {checked} short checks; f1 -> 0t scores 129 -> 128.")
    print("All word matrices have rank >=2: each of the two deterministic weighted residue blocks is nonzero.")

    C = matrix_word(M, "f0")
    E = np.eye(9, dtype=object)[[0, 3]]
    assert np.array_equal(C, 64 * np.vstack((E[0], E[0], E[0], E[1], E[1], E[1],
                                             np.zeros((3, 9), dtype=object))))
    assert np.array_equal(E @ C, 64 * E)
    assert np.array_equal(E @ M["0"], np.diag([32, 16]).astype(object) @ E)
    n_values = range(1, 21)
    for n in n_values:
        assert np.array_equal(E @ matrix_word(M, "f0" * n), 64**n * E)
    print("C=f0 has rank 2; on its row image C^n = 64^n I2.")
    print("Determinant-normalized return equals I2 for every n; condition number 1.")
    print("Negative control: on the same row space 0^n has condition number 2^n.")

    positive_control(words)

    fig, axis = plt.subplots(figsize=(7.8, 3.8), layout="constrained")
    axis.plot(n_values, [0 for _ in n_values], "o-", markersize=3, label="All-sandwich positive: words 0^n")
    axis.plot(n_values, list(n_values), "s--", markersize=3, label="Two-slope adverse: words 0^n")
    axis.set(title="A compact power sequence alone does not control all sandwiches",
             xlabel="Number of return blocks n", ylabel=r"$\log_2$ condition number after scaling")
    axis.grid(alpha=0.25)
    axis.legend()
    fig.savefig(Path(__file__).with_suffix(".png"), dpi=180)
    plt.close(fig)


if __name__ == "__main__":
    main()
