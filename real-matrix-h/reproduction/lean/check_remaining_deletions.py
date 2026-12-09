"""Verify the exact matrices and corner gaps for the two final deletions."""

import json
from pathlib import Path

import runpy

HERE = Path(__file__).resolve().parent
CHECK = runpy.run_path(str(HERE / "check_witnesses.py"))
check_nonnegative_and_corner = CHECK["check_nonnegative_and_corner"]
diff, entries, inputs = (CHECK[name] for name in ("diff", "entries", "inputs"))
SOURCE = inputs("replay_deletions5.py")
RULES = SOURCE["RULES"]
WORD = SOURCE["word"]


def load_model(path, states, corner):
    data = json.loads(path.read_text())
    matrices = data["matrices"]
    assert data.get("state_order", data.get("states")) == states, path.name
    assert len(matrices["f"]) == len(states), path.name
    check_nonnegative_and_corner(matrices, corner)
    return data, matrices


def differences(matrices):
    return {lhs: diff(WORD(matrices, lhs, False), WORD(matrices, rhs, False)) for lhs, rhs in RULES}


def check_f0(path):
    _, matrices = load_model(path, ["A", "B", "P0", "P1", "P2"], (0, 1))
    gaps = differences(matrices)
    violated = {rule for rule, gap in gaps.items() if any(value < 0 for _, value in entries(gap))}
    assert violated == {"f0"}, violated
    assert [(coord, value) for coord, value in entries(gaps["f0"]) if value < 0] == [((2, 1), -1)]
    examples = tuple(WORD(matrices, word, False)[0][1] for word in ("ffR", "0R", "LffR", "L0R"))
    assert examples == (4, 3, 8, 5)
    assert gaps["ffR"][0][1] == 1
    print("Deleting f0 -> 0f: all ten kept rules weak, ffR -> 0R bare corner gap +1.")


def check_t2(path):
    states = ["A", "B", *(f"q{i}" for i in range(64))]
    data, matrices = load_model(path, states, (0, 1))
    assert all(value in (0, 1) for matrix in matrices.values() for row in matrix for value in row)
    n = len(states)

    # Reconstruct the digit transitions and both boundary matrices.
    for symbol in "ft012LR":
        expected = [[0] * n for _ in range(n)]
        expected[0][0] = expected[1][1] = 1
        if symbol in "ft012":
            targets = data["transitions"][symbol]
            assert len(targets) == 64
            for state, target in enumerate(targets):
                assert type(target) is int and 0 <= target < 64
                expected[2 + state][2 + target] = 1
        elif symbol == "L":
            expected[0][2] = 1
        else:
            assert data["values"] == [int(state in {3, 9, 23}) for state in range(64)]
            for state, accepted in enumerate(data["values"]):
                expected[2 + state][1] = accepted
        assert matrices[symbol] == expected, symbol

    gaps = differences(matrices)
    for rule, gap in gaps.items():
        nonzero = entries(gap)
        if rule == "t2":
            assert any(value < 0 for _, value in nonzero), rule
        elif rule == "tttR":
            assert nonzero == [((state, 1), 1) for state in range(2, n)], rule
        else:
            assert not nonzero, rule

    bare = gaps["tttR"][0][1]
    framed = WORD(matrices, "LtttR", False)[0][1] - WORD(matrices, "L22R", False)[0][1]
    assert (bare, framed) == (0, 1)
    # Framing puts one unit of weight at q0. Each digit now moves that
    # unit into another q-state. The gap is one at every such state.
    # This proves the framed gap for every L u prefix by induction on u.
    print("Deleting t2 -> 2t: all ten kept rules weak; tttR -> 22R bare gap 0, framed gap +1 for every digit prefix.")


if __name__ == "__main__":
    import argparse

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--f0", type=Path, default=HERE / "model_f0.json")
    parser.add_argument("--t2", type=Path, default=HERE / "model_t2.json")
    args = parser.parse_args()
    if not __debug__:
        raise SystemExit("Run without Python optimization so exact checks remain active.")
    check_f0(args.f0)
    check_t2(args.t2)
