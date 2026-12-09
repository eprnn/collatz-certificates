"""Independent check of an LP infeasibility certificate (written by lpkill.py) in exact arithmetic.

The feature vectors are recomputed here from the definitions on binary strings, WITHOUT features.py, as dicts
{feature key: exact value}. A row is  A_u: f(4u) - f(3u) (>= delta),  B_u: f(8u+7) - f(9u+8) (>= 0),  P_N: f(N) (>= 0).
1. Rigorous bound: with the LP's integer multipliers y >= 0, r = sum y_i row_i exactly, s = sum_{A} y_i;
   every phi = theta . f in the family with (A),(B),(P) on these rows has delta <= ||r||_1 / s when |theta_j| <= 1.
2. Exact certificate: an exact rational y >= 0 on the same rows with sum y_i row_i = 0 and sum_A y_i = 1 is searched
   in the exact null space (python-flint QQ). If found, NO phi in the family (any scale) satisfies (A) with delta > 0,
   (B) and (P) on these rows: the family fails already for u <= max u of the certificate.
Exit 0 if an exact certificate is found (or, for float families, the bound is < 1e-6); exit 1 otherwise.
Usage: check_cert.py CERT.npz FAMILY"""
import sys
from fractions import Fraction

import numpy as np
from sympy import QQ
from sympy.polys.matrices import DomainMatrix

path, fam = sys.argv[1], sys.argv[2]
LAM = Fraction(5, 4)


def digits(n):
    return bin(n)[3:]


def positions(n, r):
    """(i, window, prefix value, suffix value) for i = 1..L; window padded with the head and zeros."""
    s = bin(n)[2:]
    out = []
    for i in range(1, len(s)):
        out.append((i, int(s[max(0, i + 1 - r):i + 1], 2), int(s[:i + 1], 2), int(s[i:], 2)))
    return out


def addk(d, k, v=1):
    d[k] = d.get(k, 0) + v


def E(n, d):
    w = digits(n); L = len(w)
    addk(d, ('const',))
    if n <= 15:
        addk(d, ('small', n))
    for t in range(1, 5):
        if L >= t:
            addk(d, ('last', t, int(w[-t:], 2)))
            addk(d, ('first', t, int(w[:t], 2)))


def runs(n, d):
    b = bin(n)[2:]; w = digits(n)
    T0 = len(b) - len(b.rstrip('0')); T1 = len(b) - len(b.rstrip('1'))
    lead = len(w) - len(w.lstrip(w[0])) if w else 0
    LO = lead if w and w[0] == '1' else 0
    LZ = lead if w and w[0] == '0' else 0
    for nm, T in (('T0', T0), ('T1', T1), ('LO', LO), ('LZ', LZ)):
        addk(d, ('cnt', nm), T)
        addk(d, ('oh', nm, min(T, 10)))


def wins(n, r, d, key=('win',), lab=None):
    for i, x, p, s in positions(n, r):
        addk(d, key + ((lab,) if lab is not None else ()) + (x,))


def feat(n):
    d = {}
    L = len(digits(n))
    if fam[0] == 'a' and fam[1:].isdigit():
        wins(n, int(fam[1:]), d)
    elif fam[0] == 'b' and fam[1:].isdigit():
        M = 3 ** int(fam[1:])
        wins(n, 4, d, ('winres',), n % M); addk(d, ('endres', n % (16 * M)))
    elif fam.startswith('cpre'):
        q = int(fam[4:])
        for i, x, p, s in positions(n, 4):
            addk(d, ('pre', p % q, x))
    elif fam.startswith('cmod2t'):
        wins(n, 4, d, ('win2t',), n % (1 << int(fam[6:])))
    elif fam == 'cdeg2':
        wins(n, 6, d)
        c = [0] * 8
        for i, x, p, s in positions(n, 3):
            c[x] += 1
        for i in range(8):
            for j in range(i, 8):
                addk(d, ('prod', i, j), c[i] * c[j])
    elif fam.startswith('dsuf'):
        q = int(fam[4:])
        for i, x, p, s in positions(n, 4):
            addk(d, ('suf', s % q, x))
    elif fam == 'druns':
        wins(n, 4, d); runs(n, d)
    elif fam == 'dmix72':
        wins(n, 4, d, ('win72',), n % 72); addk(d, ('end144', n % 144))
    elif fam == 'dpos':
        wins(n, 4, d)
        for i, x, p, s in positions(n, 3):
            addk(d, ('top', x), i); addk(d, ('bot', x), L - i + 1)
        runs(n, d)
    elif fam == 'dexp':
        wins(n, 4, d)
        for i, x, p, s in positions(n, 3):
            addk(d, ('etop', x), LAM ** i); addk(d, ('ebot', x), LAM ** (L - i + 1))
    elif fam == 'dall':
        wins(n, 6, d); wins(n, 4, d, ('win72',), n % 72); wins(n, 4, d, ('win64',), n % 64)
        addk(d, ('end144', n % 144))
        c = [0] * 8
        for i, x, p, s in positions(n, 4):
            addk(d, ('pre', p % 9, x)); addk(d, ('suf', s % 9, x))
        for i, x, p, s in positions(n, 3):
            c[x] += 1; addk(d, ('top', x), i); addk(d, ('bot', x), L - i + 1)
        for i in range(8):
            for j in range(i, 8):
                addk(d, ('prod', i, j), c[i] * c[j])
        runs(n, d)
    else:
        raise KeyError(fam)
    E(n, d)
    return d


def sub(a, b):
    d = dict(a)
    for k, v in b.items():
        d[k] = d.get(k, 0) - v
    return {k: v for k, v in d.items() if v != 0}


z = np.load(path)
kinds, ids, y = z['kinds'], z['ids'].tolist(), [int(v) for v in z['y']]
rows = []
for k, i in zip(kinds, ids):
    if k == 'A':
        rows.append(sub(feat(4 * i), feat(3 * i)))
    elif k == 'B':
        rows.append(sub(feat(8 * i + 7), feat(9 * i + 8)))
    else:
        rows.append({kk: v for kk, v in feat(i).items() if v != 0})
isA = [k == 'A' for k in kinds]
keys = sorted({k for r in rows for k in r}, key=repr)
# 1. rigorous bound from the LP's own integer multipliers
r = {k: 0 for k in keys}
for yi, row in zip(y, rows):
    for k, v in row.items():
        r[k] += yi * v
s = sum(yi for yi, a in zip(y, isA) if a)
bound = Fraction(sum(abs(v) for v in r.values())) / s if s > 0 else None
maxu = max([i for k, i in zip(kinds, ids) if k != 'P'] + [0])
print('%s: %d rows (A %d, B %d, P %d), %d feature keys, max u %d; LP multipliers: s = %d, ||r||_1/s = %s' % (
    fam, len(rows), sum(isA), int((kinds == 'B').sum()), int((kinds == 'P').sum()), len(keys), maxu, s,
    'inf' if bound is None else '%.3e' % float(bound)))
# 2. exact certificate in the null space of the row matrix
ki = {k: j for j, k in enumerate(keys)}
Mt = [[QQ(0)] * len(rows) for _ in keys]                  # keys x rows
for c, row in enumerate(rows):
    for k, v in row.items():
        v = Fraction(v)
        Mt[ki[k]][c] = QQ(v.numerator, v.denominator)
NS = DomainMatrix(Mt, (len(keys), len(rows)), QQ).nullspace().to_list()   # basis rows, each of length len(rows)
exact = None
if NS:
    yf = np.array(y, float) / max(y)
    B = np.array([[float(v) for v in b] for b in NS])
    if len(NS) == 1:
        cands = [[Fraction(1)]]
    else:
        c, *_ = np.linalg.lstsq(B.T, yf, rcond=None)
        cands = [[Fraction(float(ci)).limit_denominator(10 ** dd) for ci in c] for dd in (4, 6, 9, 12)]
    for cc in cands:
        for sign in (1, -1):
            ye = [sign * sum(Fraction(int(b[j].numerator), int(b[j].denominator)) * ci for b, ci in zip(NS, cc))
                  for j in range(len(rows))]
            sA = sum(v for v, a in zip(ye, isA) if a)
            if min(ye) >= 0 and sA > 0:
                ye = [v / sA for v in ye]
                tot = {k: Fraction(0) for k in keys}       # re-verify sum y_i row_i = 0 from the dict rows
                for yi, row in zip(ye, rows):
                    for k, v in row.items():
                        tot[k] += yi * Fraction(v)
                if all(v == 0 for v in tot.values()):
                    exact = ye
                    break
        if exact:
            break
print('null space dimension %d; exact certificate: %s' % (len(NS), 'FOUND' if exact else 'not found'))
if exact:
    sup = [(k, i, v) for k, i, v in zip(kinds, ids, exact) if v != 0]
    print('exact certificate: %d rows with y > 0, sum_A y = 1, sum y_i row_i = 0 exactly; largest denominator %d' % (
        len(sup), max(v.denominator for _, _, v in sup)))
    if len(sup) <= 12:
        for k, i, v in sup:
            print('   %s %-8d y = %s' % (k, i, v))
    sys.exit(0)
floatfam = fam == 'dexp'
if floatfam and bound is not None and bound < 1e-6:
    print('float family: no exact certificate, rigorous bound delta <= %.3e under |theta| <= 1' % float(bound))
    sys.exit(0)
sys.exit(1)
