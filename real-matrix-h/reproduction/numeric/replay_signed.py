#!/usr/bin/env python3
"""Replay signed H derivations over a fixed negative-input sample."""
import argparse
import random


def tern(value, width):
    digits = []
    for _ in range(width):
        value, digit = divmod(value, 3)
        digits.append(str(digit))
    assert value == 0
    return "".join(reversed(digits))


RULES = {  # name: (lhs, rhs)
    'ffR': ('ffR', '0R'), 'tttR': ('tttR', '22R'),
    'f0': ('f0', '0f'), 'f1': ('f1', '0t'), 'f2': ('f2', '1f'),
    't0': ('t0', '1t'), 't1': ('t1', '2f'), 't2': ('t2', '2t'),
    'L0': ('L0', 'Lt'), 'L1': ('L1', 'Lff'), 'L2': ('L2', 'Lft'),
}
CARRY = {lhs: name for name, (lhs, rhs) in RULES.items() if len(lhs) == 2 and lhs[0] in 'ft'}
COUNT = {name: 0 for name in RULES}

def apply(w, pos, name):
    lhs, rhs = RULES[name]
    assert ''.join(w[pos:pos + len(lhs)]) == lhs, (name, pos, ''.join(w[pos:pos + len(lhs)]))
    w[pos:pos + len(lhs)] = list(rhs)
    COUNT[name] += 1

def carry_left(w, p, stop):
    """carry the trit at position p left across bits until position stop"""
    while p > stop and w[p - 1] in 'ft':
        apply(w, p - 1, CARRY[w[p - 1] + w[p]])
        p -= 1
    return p

def run_right(w, first_bit):
    """w = [prefix][trits][bits] R; sort all trits left of bits, then fire right rules.
    first_bit: index where the digit region starts (prefix untouched)."""
    # phase 1: sort
    ntr = first_bit
    for i in range(first_bit, len(w) - 1):
        if w[i] in '012':
            carry_left(w, i, ntr)
            ntr += 1
    hist = []
    while w[-2] in 'ft':
        if w[-3:] == ['f', 'f', 'R']:
            apply(w, len(w) - 3, 'ffR'); hist.append('a')
            p = len(w) - 2
            carry_left(w, p, first_bit); ntr += 1
        elif w[-4:] == ['t', 't', 't', 'R']:
            apply(w, len(w) - 4, 'tttR'); hist.append('b')
            p = len(w) - 3
            q1 = carry_left(w, p, first_bit)
            # second emitted trit now sits at len(w)-2 (bits between q1 and it)
            carry_left(w, len(w) - 2, q1 + 1)
            ntr += 2
        else:
            return hist, False
    return hist, True

def H(n):
    if n % 4 == 0: return 3 * n // 4, 'a'
    if n % 8 == 7: return (9 * n + 1) // 8, 'b'
    return None, None

def signed_trials(trials, seed):
    rng = random.Random(seed)
    tested = passed = skipped = 0
    for _ in range(trials):
        Lw = rng.randint(1, 12)
        # Sample a negative input, then skip when no branch applies.
        n1 = -rng.randint(1, 3 ** Lw)
        hist, n, h, d = [], n1, 0, 0
        while True:
            m, br = H(n)
            if br is None or len(hist) >= 6: break
            hist.append(br); n = m
            h += 2 if br == 'a' else 3; d += 1 if br == 'a' else 2
        if not hist: skipped += 1; continue
        n2 = n
        if not (-3 ** (Lw + d) <= n2 < 0): skipped += 1; continue
        for c in COUNT: COUNT[c] = 0
        w = list('t' * h + tern(3 ** Lw + n1, Lw) + 'R')
        got, ok = run_right(w, 0)
        tested += 1
        good = ok and ''.join(w) == tern(3 ** (Lw + d) + n2, Lw + d) + 'R' and got == hist
        passed += good
        if not good:
            raise AssertionError((n1, Lw, hist, got, ''.join(w)))
    print(f"H-6.0 signed replay: tested={tested} passed={passed} skipped(no history or width)={skipped}")
    return tested, passed, skipped

if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--trials", type=int, default=20_000)
    parser.add_argument("--seed", type=int, default=7)
    args = parser.parse_args()
    tested, passed, skipped = signed_trials(args.trials, args.seed)
    if args.trials == 20_000 and args.seed == 7:
        assert (tested, passed, skipped) == (7467, 7467, 12533)
