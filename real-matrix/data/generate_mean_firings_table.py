#!/usr/bin/env python3
"""Mean firings of the eleven rules of collatz-T over the units of [X, 2X) (Lemma 2.1 of the paper).

Literal letter-by-letter canonical derivation of collatz-T from L bin(n) R,
first s = floor(J/3) macro steps, J = floor(log2 X), all units n in [X, 2X).
Prints, for each X, min over the eleven rules of mean firings divided by J,
and writes a TSV for the figure.  Asserts the value after each macro step equals
the shortcut Collatz iterate and formula (2.1) at every odd step.
"""
import sys

MID = {('f', '0'): ('0', 'f'), ('f', '1'): ('0', 't'), ('f', '2'): ('1', 'f'),
       ('t', '0'): ('1', 't'), ('t', '1'): ('2', 'f'), ('t', '2'): ('2', 't')}
LRULE = {'0': ['t'], '1': ['f', 'f'], '2': ['f', 't']}
RULES = ['fR', 'tR', 'f0', 'f1', 'f2', 't0', 't1', 't2', 'L0', 'L1', 'L2']


def value(word):
    v = 1
    for c in word:
        if c == 'f':
            v = 2 * v
        elif c == 't':
            v = 2 * v + 1
        else:
            v = 3 * v + int(c)
    return v


def tcol(n):
    return n // 2 if n % 2 == 0 else (3 * n + 1) // 2


def run(n, s, counts):
    w = ['f' if c == '0' else 't' for c in bin(n)[3:]]  # letters after L, before R
    x = n
    for _ in range(s):
        assert len(w) >= 4
        last = w[-1]
        if last == 'f':
            w.pop()
            counts['fR'] += 1
        else:
            k = len(w) - 1
            N = value(w[:-1])
            w[-1] = '2'
            counts['tR'] += 1
            p = len(w) - 1
            while p > 0:
                b, d = w[p - 1], w[p]
                d2, b2 = MID[(b, d)]
                counts[b + d] += 1
                w[p - 1], w[p] = d2, b2
                p -= 1
            d = w[0]
            assert int(d) == (3 * N + 2) // 2 ** k - 3, (n, N, k, d)
            counts['L' + d] += 1
            w = LRULE[d] + w[1:]
        x = tcol(x)
        assert value(w) == x
    return w


def mean_firings(X):
    J = X.bit_length() - 1
    s = J // 3
    counts = {r: 0 for r in RULES}
    units = 0
    for n in range(X, 2 * X):
        if n % 3 == 0:
            continue
        units += 1
        run(n, s, counts)
    return J, s, units, {r: counts[r] / units for r in RULES}


def main():
    Xs = []
    # X = 3 R0 for mixed radix products R0 = 2^a 3^b (the values Lemma 2.2 uses)
    for a in range(0, 18):
        for b in range(0, 12):
            R0 = 2 ** a * 3 ** b
            X = 3 * R0
            if 2 ** 11 <= X <= 2 ** 17 and (a + b) >= 3:
                Xs.append((X, 'X=3R0 a=%d b=%d' % (a, b)))
    for X in (4099, 5000, 77777, 100003, 65535, 98304, 131071):
        Xs.append((X, 'arbitrary'))
    Xs.sort()
    out = open(sys.argv[1], 'w') if len(sys.argv) > 1 else None
    if out:
        out.write('X\tkind\tJ\ts\tunits\t' + '\t'.join(RULES) + '\tmin_over_J\n')
    worst = None
    for X, kind in Xs:
        J, s, units, m = mean_firings(X)
        assert units == len([n for n in range(X, 2 * X) if n % 3])
        mn = min(m.values()) / J
        worst = mn if worst is None else min(worst, mn)
        arg = min(m, key=m.get)
        print('%7d %-22s J=%2d s=%d units=%6d min mean/J=%.4f (%s) %s' %
              (X, kind, J, s, units, mn, arg, 'OK>=1/50' if mn >= 1 / 50 else 'BELOW 1/50'))
        if out:
            out.write('%d\t%s\t%d\t%d\t%d\t%s\t%.6f\n' % (X, kind, J, s, units,
                      '\t'.join('%.6f' % m[r] for r in RULES), mn))
    print('worst min mean/J over all X: %.4f (1/50 = 0.02)' % worst)


if __name__ == '__main__':
    main()
