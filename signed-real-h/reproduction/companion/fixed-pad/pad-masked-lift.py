#!/usr/bin/env python3
"""Check an H-weak residue mask whose pad terminal exposes an unsafe bare score."""

from itertools import product
from pathlib import Path
import runpy

import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt


DIRECTORY = Path(__file__).parent
ORBIT = runpy.run_path(str(DIRECTORY / "pad-orbit-exit.py"))
DIGITS = ORBIT["DIGITS"]
CARRY = ORBIT["CARRY"]
LEFT = {"L" + lhs: "L" + rhs for lhs, rhs in ORBIT["LEFT"].items()}
RIGHT = {"ffR": "0R", "tttR": "22R"}


def represented(word):
    width, offset = ORBIT["offset_of"](word)
    return width + offset


def main():
    q = 3
    D = 3**7 - 2**11
    j0 = 4 * (9**3 - 8**3) % D
    period = ORBIT["order"](3**7, D)
    width = period * 7
    Pi = ORBIT["spell"]((3**width - 1) * j0 // D, 3, width)
    model = ORBIT["OrbitModel"](D, j0)
    h = model.score
    g = lambda word: h(word) * (represented(word) % 9 == 5)
    alpha, offset = ORBIT["offset_of"](Pi)
    assert (q, D, j0, width) == (3, 139, 34, 966)
    assert alpha == 3**width and D * offset == (alpha - 1) * j0
    assert (alpha % 9, offset % 9) == (0, 5)
    assert (-j0 * pow(D, -1, 9)) % 9 == 5
    assert model.send(Pi, j0) == (j0, 1)
    pad = runpy.run_path(str(ORBIT["REFERENCE"]))["Pad"](q)
    assert Pi == pad.P
    print("q=3: exact Pi has 966 trits; width multiplier=0 mod 9 and offset=5 mod 9.")
    print("Pi column reset is exact and N(w Pi)=5 mod 9 for arbitrary w.")

    for lhs, rhs in CARRY.items():
        assert ORBIT["offset_of"](lhs) == ORBIT["offset_of"](rhs)
    for lhs, rhs in LEFT.items():
        assert represented(lhs[1:]) == represented(rhs[1:])
    for x in range(9):
        assert (3 * x) % 9 != 5 and (9 * x + 8) % 9 == 8
    print("Left and carry rules preserve the mask; both right targets are killed, "
          "including after arbitrary prefixes.")

    comparisons = dict.fromkeys(CARRY | LEFT | RIGHT, 0)
    collar_checks = 0
    for length in range(6):
        for letters in product(DIGITS, repeat=length):
            payload = "".join(letters)
            framed = "L" + payload + "R"
            for lhs, rhs in (CARRY | LEFT | RIGHT).items():
                at = framed.find(lhs)
                while at >= 0:
                    target = framed[:at] + rhs + framed[at + len(lhs):]
                    assert g(payload) >= g(target[1:-1])
                    if lhs in RIGHT:
                        assert g(target[1:-1]) == 0
                    comparisons[lhs] += 1
                    at = framed.find(lhs, at + 1)
            if length <= 3:
                for k in (1, 2):
                    assert g(payload + Pi * k) == h(payload)
                    collar_checks += 1
    assert all(comparisons.values())
    assert (h("ff"), h("0")) == (0, 1)
    assert (g("ff"), g("0")) == (0, 0)
    assert (g("ttt"), g("22")) == (0, 0)
    print(f"Verified {sum(comparisons.values())} framed comparisons and {collar_checks} collar tests.")
    print("Bare h fails LffR -> L0R: 0 -> 1. Unprepared g gives equality 0 -> 0.")
    print("Unprepared g also gives LtttR -> L22R equality 0 -> 0.")
    print("Prepared w↦g(w Pi^k) equals bare h for every k>=1 and every w.")

    words = ("", "ff", "0", "2", "f1", "0t", "ttt", "22")
    series = (
        ("Unprepared g(w)", [g(w) for w in words], "#245779"),
        ("Prepared g(wΠ)", [g(w + Pi) for w in words], "#bd8b38"),
        ("Prepared g(wΠ²)", [g(w + Pi * 2) for w in words], "#58816a"),
    )
    fig, axis = plt.subplots(figsize=(8.8, 3.8), layout="constrained")
    for slot, (label, scores, color) in enumerate(series):
        axis.bar([i + (slot - 1) * 0.24 for i in range(len(words))], scores,
                 width=0.24, label=label, color=color)
    axis.set(title="The matched suffix exposes the bare orbit score",
             xlabel="Payload w", ylabel="Exact score", xticks=range(len(words)),
             xticklabels=[word or "∅" for word in words], yticks=(0, 1), ylim=(0, 1.25))
    axis.legend(loc="upper center", ncol=3)
    axis.grid(axis="y", alpha=0.2)
    fig.savefig(DIRECTORY / "pad-masked-lift.png", dpi=180)
    plt.close(fig)


if __name__ == "__main__":
    main()
