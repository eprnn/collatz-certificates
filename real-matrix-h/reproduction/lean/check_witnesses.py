"""Fail if an exact script witness differs from the paper's stated result."""

from contextlib import redirect_stdout
import io
from pathlib import Path
import runpy
import sys
from unittest.mock import patch

HERE = Path(__file__).resolve().parent


def inputs(script):
    # The standalone replay reports failure through its last sys.exit call.
    with redirect_stdout(io.StringIO()), patch.object(sys, "exit") as exit_call:
        data = runpy.run_path(str(HERE / script))
    if exit_call.called:
        exit_call.assert_called_once_with(0)
    return data


def check_nonnegative_and_corner(model, corner):
    i, j = corner
    assert set(model) == set("ft012LR")
    n = len(model["f"])
    for matrix in model.values():
        assert len(matrix) == n and all(len(row) == n for row in matrix)
        assert all(type(x) is int and x >= 0 for row in matrix for x in row)
        assert matrix[i][i] >= 1 and matrix[j][j] >= 1


def diff(lhs, rhs):
    return [[a - b for a, b in zip(l, r)] for l, r in zip(lhs, rhs)]


def entries(matrix):
    return [((i, j), val) for i, row in enumerate(matrix) for j, val in enumerate(row) if val]


def check_five_deletions():
    src = inputs("replay_deletions5.py")
    strict_gaps = {
        "f2->1f": {"tttR": 4, "t1": 4, "L1": 3},
        "L0->Lt": {"L2": 2},
        "t1->2f": {"ffR": 2},
        "ffR->0R": {"tttR": 1, "L0": 1},
        "L1->Lff": {"ffR": 1},
    }
    assert len(src["W"]) == len(strict_gaps)
    for deleted, reversed_order, corner, matrices in src["W"]:
        check_nonnegative_and_corner(matrices, corner)
        asserted = strict_gaps.pop(deleted)
        violated, strict = [], {}
        i, j = corner
        for lhs, rhs in src["RULES"]:
            gap = diff(src["word"](matrices, lhs, reversed_order), src["word"](matrices, rhs, reversed_order))
            if any(value < 0 for _, value in entries(gap)):
                violated.append(f"{lhs}->{rhs}")
            elif gap[i][j] > 0:
                strict[lhs] = gap[i][j]
        assert violated == [deleted] and strict == asserted, (deleted, violated, strict)


def check_phase_deletion():
    src = inputs("replay_L2_fourstate.py")
    check_nonnegative_and_corner(src["M"], (0, 1))
    expected = {"ffR": [((0, 1), 1)], "L2": [((0, 2), -1)]}
    for lhs, rhs in src["RULES"]:
        assert entries(diff(src["word"](lhs), src["word"](rhs))) == expected.get(lhs, []), lhs


def check_unused_rules():
    src = inputs("replay_RH_unused.py")
    check_nonnegative_and_corner(src["M"], (0, 2))
    expected = {"ffR": [((1, 2), 1)], "f2": [((1, 2), 1)], "L0": [((0, 2), 1)], "Lf": [((0, 2), 1)]}
    affine = {symbol: [[1, 1], [0, 1]] if symbol in "f0" else [[0, 0], [0, 1]] for symbol in "ft012LR"}
    affine["L"] = [[1, 0], [0, 1]]

    affine_word = inputs("replay_deletions5.py")["word"]
    affine_strict = {"ffR", "f2", "L0", "Lf"}
    for lhs, rhs in src["RH"]:
        assert entries(diff(src["word"](lhs), src["word"](rhs))) == expected.get(lhs, []), lhs
        affine_gap = diff(affine_word(affine, lhs, False), affine_word(affine, rhs, False))
        assert entries(affine_gap) == ([((0, 1), 1)] if lhs in affine_strict else []), lhs



if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without Python optimization so exact checks remain active.")
    check_five_deletions()
    check_phase_deletion()
    check_unused_rules()
    print("Six matrix deletions and both unused-rule controls verified on every rule.")
