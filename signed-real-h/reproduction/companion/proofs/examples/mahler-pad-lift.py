#!/usr/bin/env python3
"""Check a full q=3 inverse pad period, a guard perturbation, and offset zero."""

from pathlib import Path

import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt


def order(base, modulus):
    power, period = base % modulus, 1
    while power != 1:
        power = power * base % modulus
        period += 1
    return period


def undo(branch, offset, bits, trits):
    if branch == "b":
        if trits < 2 or offset % 9 != 8:
            return None
        previous = (8 * offset - 1) // 9
        assert previous % 8 == 7 and (9 * previous + 1) // 8 == offset
        return previous, bits + 3, trits - 2
    if trits < 1 or offset % 3:
        return None
    previous = 4 * offset // 3
    assert previous % 4 == 0 and 3 * previous // 4 == offset
    return previous, bits + 2, trits - 1


def reverse(route, initial, D, numerator, checkpoint):
    states = [initial]
    for index, branch in enumerate(reversed(route), 1):
        next_state = undo(branch, *states[-1])
        if next_state is None:
            return states, (branch, states[-1][0] % (9 if branch == "b" else 3))
        offset, bits, trits = next_state
        assert 0 <= offset < 2**bits * 3**trits
        states.append(next_state)
        if index % checkpoint == 0:
            assert (D * offset + numerator) % 3**trits == 0
    return states, None


def main():
    q = 3
    tau, beta = 2 * q + 1, 3 * q + 2
    D = 3**tau - 2**beta
    numerator = 4 * (9**q - 8**q)
    k0 = numerator % D
    period = order(3**tau, D)
    M, B = tau * period, beta * period
    route = ("a" + "b" * q) * period
    c1, rem1 = divmod(k0 * 3**M - numerator, D)
    c2, rem2 = divmod(k0 * 3**(2 * M) - numerator, D)
    b_offset, rem3 = divmod(k0 * (2**B - 1), D)
    assert rem1 == rem2 == rem3 == 0
    assert 0 < c2 < 3**(2 * M) - 1
    assert (D * c2 + numerator) % 3**(2 * M) == 0
    good, failure = reverse(route, (c2, 0, 2 * M), D, numerator, q + 1)
    assert failure is None
    assert good[-1] == (b_offset * 3**M + c1, B, M)
    # Follow the same offsets at head 1. Adding the width multiplier preserves
    # every inverse guard and carries the initial head unchanged.
    offset, bits, trits = c2 + 3**(2 * M), 0, 2 * M
    for branch, (expected, next_bits, next_trits) in zip(reversed(route), good[1:]):
        offset, bits, trits = undo(branch, offset, bits, trits)
        assert (offset, bits, trits) == (expected + 2**next_bits * 3**next_trits, next_bits, next_trits)

    off, off_failure = reverse(route, (c2 + 9, 0, 2 * M), D, numerator, q + 1)
    zero, zero_failure = reverse(route, (0, 0, 2 * M), D, numerator, q + 1)
    assert len(off) == 2 and off_failure == ("b", 7)
    assert len(zero) == 1 and zero_failure == ("b", 0)
    # Ignore divisibility briefly to isolate the range obstruction: any forward
    # step b adds a strictly positive constant, so the real inverse of zero
    # under the full affine history has strictly negative offset.
    scale, affine_offset = 1, 0
    for branch in route:
        affine_offset = 3 * affine_offset if branch == "a" else 9 * affine_offset + scale
        scale *= 4 if branch == "a" else 8
    assert scale == 2**B and affine_offset > 0
    print(f"q={q}: D={D}, num={numerator}, k0={k0}, period={period}, M={M}, B-width={B}")
    print(f"S2 widths (0,{2*M}) reverse to B S1 widths ({B},{M}) in {len(route)} legal inverse steps.")
    print(f"3-adic congruence certified at all {period} reverse block boundaries, depth falling from {2*M} to {M}.")
    print("Both head 0 offsets and head 1 represented values checked.")
    print(f"Offset c2+9: one inverse b succeeds; next requires 8 mod 9 and gets {off_failure[1]}.")
    print(f"Offset 0: first inverse b requires 8 mod 9 and gets {zero_failure[1]}; "
          "full real inverse offset is strictly negative.")

    fig, axes = plt.subplots(1, 2, figsize=(9.0, 3.8), layout="constrained")
    blocks = good[::q + 1]
    axes[0].plot(range(len(blocks)), [b for _, b, _ in blocks], label="Binary width")
    axes[0].plot(range(len(blocks)), [t for _, _, t in blocks], label="Ternary width / certified 3-adic depth")
    axes[0].set(title="One complete reverse period", xlabel="Reverse a b³ blocks",
                ylabel="Digits (or 3-adic depth)")
    axes[0].legend()
    bars = axes[1].bar(["Actual S₂", "Offset c₂+9", "Offset 0"],
                      [len(good) - 1, len(off) - 1, len(zero) - 1], color="#245779")
    axes[1].bar_label(bars, padding=3)
    axes[1].set(title="Inverse guard controls", ylabel="Legal inverse firings",
                ylim=(0, len(route) * 1.15))
    for axis in axes:
        axis.grid(axis="y", alpha=0.25)
        axis.set_axisbelow(True)
    fig.savefig(Path(__file__).with_suffix(".png"), dpi=180)
    plt.close(fig)


if __name__ == "__main__":
    main()
