#!/usr/bin/env python3
"""Exact additive and anchored floor controls for the three named models."""

from fractions import Fraction
from itertools import product
from pathlib import Path
import runpy

import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np
from scipy.optimize import linprog


LOCAL = Path(__file__).parent
ORBIT = runpy.run_path(str(Path(__file__).resolve().parents[2] / "fixed-pad" / "pad-orbit-exit.py"))
DIGITS = "ft012"
CARRY = ORBIT["CARRY"]
LEFT = {"L" + lhs: "L" + rhs for lhs, rhs in ORBIT["LEFT"].items()}
RIGHT = {"ffR": "0R", "tttR": "22R"}


def N(word):
    width, offset = ORBIT["offset_of"](word)
    return width + offset


def six_state_null(word):
    # The e_1^T J^e e_2 readout, with J=[[2,1],[0,2]].
    e = sum(1 if letter in "ft" else 2 for letter in word)
    return (e << (e - 1)) if e and N(word) % 3 == 1 else 0


def orb5():
    # The published VII LP tests feasibility of the coupling, rather than
    # recording one coupling or choosing framed row/column vectors.
    lower = {char: np.zeros((4, 4), dtype=object) for char in DIGITS}
    for letter, edges in {
        "f": [(0, 1), (1, 3)], "t": [(2, 0), (3, 2)],
        "0": [(0, 2)], "1": [(1, 0), (2, 3)], "2": [(3, 1)],
    }.items():
        for i, j in edges:
            lower[letter][i, j] = 2 if letter in "ft" else 12

    def matrices(coupling):
        result = {}
        for i, letter in enumerate(DIGITS):
            matrix = np.zeros((5, 5), dtype=object)
            matrix[0, 0] = 2 if letter in "ft" else 4
            matrix[1:, 1:] = lower[letter]
            matrix[0, 1:] = coupling[4*i:4*i+4]
            result[letter] = matrix
        return result

    def matword(M, word):
        result = np.eye(5, dtype=object)
        for letter in word:
            result = result @ M[letter]
        return result

    def constraints(M):
        inequalities = []
        for lhs, rhs in (CARRY | LEFT).items():
            defect = matword(M, lhs.lstrip("L")) - matword(M, rhs.lstrip("L"))
            inequalities.extend(defect[0, 1:])
        return np.array(inequalities, dtype=object)

    constant = constraints(matrices([0] * 20))
    columns = []
    for i in range(20):
        columns.append(constraints(matrices([int(k == i) for k in range(20)])) - constant)
    linear = np.column_stack(columns)
    trial = linprog(np.arange(20), A_ub=-np.array(linear, dtype=float),
                    b_ub=np.array(constant, dtype=float), A_eq=np.ones((1, 20)), b_eq=[1])
    assert trial.success
    coupling = [Fraction(float(x)).limit_denominator(10**6) for x in trial.x]
    assert sum(coupling) == 1 and all(x >= 0 for x in coupling)
    M = matrices(coupling)
    assert all(x >= 0 for x in constraints(M))
    for lhs, rhs in CARRY.items():
        assert all(x >= 0 for x in (matword(M, lhs) - matword(M, rhs)).flat)
    for lhs, rhs in LEFT.items():
        assert all(x >= 0 for x in (matword(M, lhs[1:]) - matword(M, rhs[1:]))[0])
    print("This control uses the Leb(2,4)->Orb5(1,4) coupling.")
    print("The normalized coupling leaves the scalar readout unspecified. "
          "This exact coupling uses row e0 and an all-ones column:")
    print({letter: tuple(map(str, M[letter][0, 1:])) for letter in DIGITS})
    return lambda word: sum(matword(M, word)[0])


def anchored(word):
    return int(N(word) % 4 in (0, 3))


def main():
    orbit = ORBIT["OrbitModel"](139, 34)
    scores = (six_state_null, orbit.score, orb5(), anchored)
    names = ("Six-state null model", "Orbit exit 139", "Leb-to-Orbit(5)", "Anchored indicator")
    payloads = ["".join(w) for k in range(5) for w in product(DIGITS, repeat=k)]
    rows = []
    for index, (name, score) in enumerate(zip(names, scores)):
        values = {word: score(word) for word in payloads}
        checked = 0
        violations = {}
        for word, before in values.items():
            assert before >= 0
            framed = "L" + word + "R"
            for lhs, rhs in (CARRY | LEFT | RIGHT).items():
                at = framed.find(lhs)
                while at >= 0:
                    target = (framed[:at] + rhs + framed[at + len(lhs):])[1:-1]
                    after = values[target] if target in values else score(target)
                    assert before - after == (before + 1) - (after + 1)
                    if before < after:
                        violations.setdefault(lhs, (word, target, before, after))
                    if index == 3 and lhs in RIGHT:
                        assert before == 1
                    checked += 1
                    at = framed.find(lhs, at + 1)
        floor = min(score(word + "ff") for word in payloads)
        assert min(score(word + "ff") + 1 for word in payloads) == floor + 1 >= 1
        rows.append((floor, floor + 1))
        print(f"{name}: g(empty)={score('')}, g(ff)={score('ff')}, g(0)={score('0')}, "
              f"min g(wff)={floor}, shifted={floor+1}. {checked} identical differences.")
        print(f"  Observed failing rules and first examples: {violations}")
    print("\nControl                         min g(wff)   min shifted")
    for name, (floor, shifted) in zip(names, rows):
        print(f"{name:28} {str(floor):>11} {str(shifted):>13}")
    assert anchored("") == 0 and rows[-1][0] == 1
    assert all((4*x) % 4 == 0 and (8*x + 7) % 4 == 3 for x in range(4))
    print("Anchor V=N with V(empty)=1; every legal right source has score 1. "
          "Carries and left preserve V; right targets have score <=1.")

    fig, axis = plt.subplots(figsize=(8.8, 3.8), layout="constrained")
    ticks = range(len(names))
    for shift, label, color in ((0, "Original", "#245779"), (1, "After adding 1", "#b48743")):
        bars = axis.bar([i + (shift - 0.5) * 0.33 for i in ticks], [float(row[shift]) for row in rows],
                        width=0.33, label=label, color=color)
        axis.bar_label(bars, labels=[str(row[shift]) for row in rows], padding=3)
    axis.set(title="An additive shift raises the floor and preserves every drop",
             ylabel="Minimum on sampled wff", xticks=list(ticks), xticklabels=names,
             ylim=(0, max(float(v) for row in rows for v in row) * 1.19))
    axis.legend()
    axis.grid(axis="y", alpha=0.2)
    fig.savefig(LOCAL / "positive-floor-controls.png", dpi=180)
    plt.close(fig)


if __name__ == "__main__":
    main()
