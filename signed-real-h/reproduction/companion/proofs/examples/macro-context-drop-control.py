#!/usr/bin/env python3
"""Check contextual macro replacements and their exact expected firing budget."""

from collections import Counter
from fractions import Fraction
from itertools import product
from pathlib import Path
import runpy

import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt


DIRECTORY = Path(__file__).parent
REFERENCE = Path(__file__).resolve().parents[2] / "fixed-pad" / "hsys.py"


def schedule(word, index, trace):
    assert word[index] == "B"
    if word[index + 1] == "S":
        word[index] = "P"
        trace.append("base")
        return
    trailing_bit = word[index + 1] == "B"
    if trailing_bit:
        schedule(word, index + 1, trace)
    assert word[index:index + 2] == ["B", "P"]
    word[index:index + 2] = ["P", "B"]
    trace.append("swap")
    if not trailing_bit:
        schedule(word, index + 1, trace)


def macro_checks():
    checked = 0
    for length in range(9):
        for suffix in product("BP", repeat=length):
            for prefix in ("", "PB"):
                original = list(prefix) + ["B", *suffix, "S"]
                trace = []
                schedule(original, len(prefix), trace)
                assert original == list(prefix) + ["P", *suffix, "S"]
                assert Counter(trace) == Counter({"swap": length, "base": 1})
                checked += 1
    print(f"{checked} macro schedules through suffix length 8, including nonempty prefix.")
    print("Every schedule restores its suffix and uses exactly |V| swaps and one base gadget.")


def literal_checks():
    hsys = runpy.run_path(str(REFERENCE))
    pad = hsys["Pad"](3)
    B, P, S1, S2 = pad.B, pad.P, pad.S(1), pad.S(2)
    assert (len(B), len(P)) == (1518, 966)
    assert S2 == P + S1

    source = B + P
    word = list(source)
    carries = Counter()
    for bit in range(len(B) - 1, -1, -1):
        for at in range(bit, bit + len(P)):
            lhs = word[at] + word[at + 1]
            rhs = hsys["CARRY"][lhs]
            word[at], word[at + 1] = rhs
            carries[lhs] += 1
    assert "".join(word) == P + B
    assert hsys["val"](source) == hsys["val"]("".join(word))
    assert sum(carries.values()) == len(B) * len(P)
    target, fa, fb, ncar, status = hsys["derive"]("tf0", pad, 1, 1)
    assert status == "DONE" and target == "tf0" + S2
    assert (fa, fb) == (pad.T, 3 * pad.T)
    print(f"S2 equals P S1 exactly. Literal swap counts: {dict(sorted(carries.items()))}.")
    print(f"Literal base, with prefix tf0 preserved: ff={fa}, ttt={fb}, carries={ncar}.")
    return ncar + fa + fb, sum(carries.values()), fa


def floor_witnesses():
    source = runpy.run_path(str(DIRECTORY / "positive-floor-controls.py"))
    orbit = source["ORBIT"]["OrbitModel"](139, 34)
    for name, score, u, v, expected in (
        ("Six-state null model", source["six_state_null"], "fff", "f0", (0, 0)),
        ("Orbit exit 139", orbit.score, "ff", "0", (0, 1)),
        ("Leb-to-Orbit(5) selected readout", source["orb5"](), "ff", "0", (4, Fraction(19, 4))),
    ):
        assert u[:-2] + "0" == v
        assert (score(u), score(v)) == expected
        print(f"{name}: L{u}R -> L{v}R scores {score(u)} -> {score(v)}; no positive uniform ff gap.")


def mean(n, p, a, b):
    total = Fraction(0)
    for word in product("BP", repeat=n):
        source_count = word.count("B")
        potential = sum(a + b * (n - i - 1) for i, letter in enumerate(word) if letter == "B")
        total += potential * p**source_count * (1 - p)**(n - source_count)
    return total


def main():
    macro_checks()
    base, swap, ff = literal_checks()
    floor_witnesses()
    p, p_prime, delta = Fraction(3, 4), Fraction(1, 4), Fraction(1)
    lengths = range(1, 9)
    fig, axis = plt.subplots(figsize=(8, 4), layout="constrained")
    for a, b, label in ((base, swap, "All literal firings"), (ff, 0, "ffR only")):
        values = []
        for n in lengths:
            observed = delta * (mean(n, p, a, b) - mean(n, p_prime, a, b))
            exact = delta * (p - p_prime) * (a * n + b * n * (n - 1) // 2)
            assert observed == exact
            values.append(exact)
        print(f"{label}: a={a}, b={b}, exact expected difference at n=8: {values[-1]}.")
        axis.plot(lengths, values, "o-", label=label)
    axis.set(title="Expected firing budget under a monotone macro coupling",
             xlabel="Number of macro letters n", ylabel="Expected firing difference (log scale)",
             yscale="log", xticks=list(lengths))
    axis.grid(alpha=0.25)
    axis.legend()
    fig.savefig(DIRECTORY / "macro-context-drop-control.png", dpi=180)
    plt.close(fig)


if __name__ == "__main__":
    main()
