#!/usr/bin/env python3
"""Certify a uniform left-rule frequency in bounded-edit H rounds."""

from fractions import Fraction as F

INTERIORS = ((F(13, 12), F(5, 4)), (F(17, 12), F(19, 12)), (F(7, 4), F(23, 12)))


# For x in [1,2), floor(log2(3**j * x)) is exp or exp + 1.
# Clip each resulting half-open preimage to the starting interval [1,2).
def lifts(j, low, high):
    radix = 3**j
    exp = radix.bit_length() - 1
    for e in (exp, exp + 1):
        a = max(F(1), low * (1 << e) / radix)
        b = min(F(2), high * (1 << e) / radix)
        if a < b:
            yield a, b, j


def cover(intervals):
    right = F(1)
    for lo, hi, _ in sorted(intervals):
        if lo > right:
            return False
        right = max(right, hi)
    return right == 2


def certificate():
    for label, (lo, hi) in enumerate(INTERIORS):
        assert F(3 + label, 3) < lo < hi < F(4 + label, 3)
    assert all(hi < next_lo for (_, hi), (next_lo, _) in zip(INTERIORS, INTERIORS[1:]))
    for block in range(1, 100):
        intervals = [[entry for j in range(block) for entry in lifts(j, *window)] for window in INTERIORS]
        if all(map(cover, intervals)):
            print(f"Exact block length L={block}; no floor-error startup constant is required.")
            for label, (window, entries) in enumerate(zip(INTERIORS, intervals)):
                print(f"L{label} interior={window}; {len(entries)} rational preimage intervals cover [1,2).")
            return block, intervals
    raise AssertionError("bounded coverage search failed")


if __name__ == "__main__":
    block, _ = certificate()
    if block != 12:
        raise AssertionError(f"Expected block length 12, got {block}")
