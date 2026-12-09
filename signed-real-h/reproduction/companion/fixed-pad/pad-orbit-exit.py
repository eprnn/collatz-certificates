#!/usr/bin/env python3
"""Check an orbit-and-donor countermodel for nonconstant matched pads."""

from collections import Counter, defaultdict, deque
from fractions import Fraction
from itertools import product
from math import gcd, log2
from pathlib import Path
import runpy

import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt


DIGITS = "ft012"
CARRY = dict(zip(("f0", "f1", "f2", "t0", "t1", "t2"),
                 ("0f", "0t", "1f", "1t", "2f", "2t")))
LEFT = dict(zip(("0", "1", "2"), ("t", "ff", "ft")))
DONOR = -1
ZERO = (None, 0)
REFERENCE = Path(__file__).with_name("hsys.py")


def params(letter):
    return (2, int(letter == "t")) if letter in "ft" else (3, int(letter))


def spell(offset, p, width):
    digits = []
    for _ in range(width):
        offset, d = divmod(offset, p)
        digits.append(("ft" if p == 2 else "012")[d])
    assert offset == 0
    return "".join(reversed(digits))


def offset_of(word):
    M, k = 1, 0
    for letter in word:
        p, d = params(letter)
        M, k = p * M, p * k + d
    return M, k


def order(base, D):
    k, x = 1, base % D
    while x != 1:
        k, x = k + 1, x * base % D
    return k


class OrbitModel:
    def __init__(self, D, j0):
        self.D, self.j0 = D, j0
        assert gcd(D, 6) == 1 and 0 < j0 < D
        self.orbit = {j0}
        queue = deque(self.orbit)
        while queue:
            old = queue.popleft()
            for p in (2, 3):
                new = old * pow(p, -1, D) % D
                if new not in self.orbit:
                    self.orbit.add(new)
                    queue.append(new)
        self.states = {*self.orbit, DONOR}

    def letter(self, state, letter):
        p, d = params(letter)
        if state == DONOR:
            return DONOR, p - 1
        value, rem = divmod(state + self.D * d, p)
        if rem:
            return ZERO if p == 2 else (DONOR, 1)
        assert value in self.orbit
        return value, 1

    def send(self, word, state):
        total = 1
        for letter in reversed(word):
            state, weight = self.letter(state, letter)
            if not weight:
                return ZERO
            total *= weight
        return state, total

    def score(self, word):
        return self.send(word, self.j0)[1]

    def means(self, nmax):
        distribution = {self.j0: Fraction(1)}
        output = [Fraction(1)]
        for n in range(1, nmax + 1):
            next_weights = defaultdict(Fraction)
            for state, mass in distribution.items():
                for letter in "012":
                    dest, weight = self.letter(state, letter)
                    next_weights[dest] += mass * weight / 3
            distribution = next_weights
            total = sum(distribution.values())
            assert total == Fmean(n)
            output.append(total)
        return output


def Fmean(n):
    return Fraction(2 * 2**n, 5) + Fraction(3, 5 * 3**n)


def prove_finite_checks(model, B, Pi, label):
    D, j0 = model.D, model.j0
    for word in (B, Pi):
        width, offset = offset_of(word)
        assert D * offset == (width - 1) * j0
        assert model.send(word, j0) == (j0, 1)
    strict = Counter()
    for j in sorted(model.states):
        for lhs, rhs in CARRY.items():
            source, target = model.send(lhs, j), model.send(rhs, j)
            if j == DONOR:
                assert source == target
            else:
                bit, trit = int(lhs[0] == "t"), int(lhs[1])
                T = j + D * (3 * bit + trit)
                if T % 6 == 0:
                    assert source == target == (T // 6, 1)
                elif T % 3 == 0:
                    assert source == target == ZERO
                elif T % 2 == 0:
                    assert source == target == (DONOR, 1)
                else:
                    assert source == (DONOR, 1) and target == ZERO
                    strict[lhs] += 1
        for lhs, rhs in LEFT.items():
            assert model.send(lhs, j)[1] >= model.send(rhs, j)[1]

    reached = {j0}
    queue = deque(reached)
    while queue:
        for letter in DIGITS:
            state, weight = model.letter(queue[0], letter)
            if weight and state not in reached:
                reached.add(state)
                queue.append(state)
        queue.popleft()
    assert reached == model.states
    bits = D.bit_length()
    mask = 1 << bits
    columns = {(-j * pow(D, -1, mask)) % mask: j for j in model.orbit}
    assert len(columns) == len(model.orbit)
    miss = next(offset for offset in range(mask) if offset not in columns)
    for offset, state in (*columns.items(), (miss, None)):
        word = spell(offset, 2, bits)
        assert {j for j in model.states if model.send(word, j)[1]} == {DONOR, state} - {None}

    witness = next(lhs for lhs, rhs in CARRY.items()
                   if model.score(lhs) == 1 and model.score(rhs) == 0)
    for K in (0, 1, 2, 4):
        for suffix in (B * K, Pi * K, B * K + Pi * K):
            assert (model.score(witness + suffix), model.score(CARRY[witness] + suffix)) == (1, 0)
    print(f"{label}: D={D}, phase={j0}/{D}, |B|={len(B)}, |Pi|={len(Pi)}, "
          f"orbit={len(model.orbit)}, minimal dimension={len(model.states)}.")
    print(f"  Strict carry columns (out of {len(model.states)}): {dict(strict)}.")
    print(f"  Persistent {witness}->{CARRY[witness]} scores 1->0 after either collar.")
    print(f"  Donor reachable; all observability rows isolated using {bits}-bit words.")
    print("  All six carry and three left rules verified on every basis column.")
    return model.means(16)


def main():
    q = 3
    D = 3**7 - 2**11
    j0 = (4 * (9**3 - 8**3)) % D
    period = order(3**7, D)
    m2, m3 = 11 * period, 7 * period
    B = spell(((2**m2 - 1) * j0) // D, 2, m2)
    Pi = spell(((3**m3 - 1) * j0) // D, 3, m3)
    assert (D, j0, m2, m3) == (139, 34, 1518, 966)
    pad = runpy.run_path(str(REFERENCE))["Pad"](q)
    assert (B, Pi) == (pad.B, pad.P)
    print("Independent q=3 word check: exact equality to hsys.Pad(3).B and .P.")
    large = prove_finite_checks(OrbitModel(D, j0), B, Pi, "Actual q=3")
    assert q <= len(OrbitModel(D, j0).states)
    print("Dimension scope: q=3 < 139, so this is not a q>=dimension control.")
    small = prove_finite_checks(OrbitModel(5, 1), "fftt", "0121", "Small phase")
    assert large == small
    print("Both means: h(Q^n)=(2/5)2^n+(3/5)3^(-n); pad powers have score 1.")
    print("The donor eigenvalue 2 survives in the minimal realization.")

    fig, axis = plt.subplots(figsize=(7.8, 4), layout="constrained")
    ns = range(len(large))
    axis.plot(ns, [log2(value) for value in large], "o-", markersize=3,
              label="Uniform ternary mean (both models)")
    axis.plot(ns, [0 for _ in ns], "s--", markersize=3, label="Matched ternary pad powers")
    axis.set(title="An invariant ternary pad can miss donor growth",
             xlabel="Mean steps n or pad copies n", ylabel=r"$\log_2$ exact score")
    axis.grid(alpha=0.25)
    axis.legend()
    fig.savefig(Path(__file__).with_suffix(".png"), dpi=180)
    plt.close(fig)


if __name__ == "__main__":
    main()
