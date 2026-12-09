"""Reviewer's own model of system H (sections 4-6 review). Exact integers only.
Digits: bits f,t (0,1), trits 0,1,2. Value from head 1: bit n->2n+e, trit n->3n+d."""
from fractions import Fraction as Fr
from math import gcd

CARRY = {'f0': '0f', 'f1': '0t', 'f2': '1f', 't0': '1t', 't1': '2f', 't2': '2t'}
LEFT = {'0': 't', '1': 'ff', '2': 'ft'}
RULES = ['f0', 'f1', 'f2', 't0', 't1', 't2', 'L0', 'L1', 'L2', 'ffR', 'tttR']
DIG = {'f': (2, 0), 't': (2, 1), '0': (3, 0), '1': (3, 1), '2': (3, 2)}
for _k, _v in CARRY.items():       # 3e+d = 2d'+e'
    assert 3 * 'ft'.index(_k[0]) + int(_k[1]) == 2 * int(_v[0]) + 'ft'.index(_v[1])


def val(w, n=1):
    for ch in w:
        m, a = DIG[ch]
        n = m * n + a
    return n


def counts(w):
    i = sum(1 for ch in w if ch in 'ft')
    return i, len(w) - i


def rewrites(w):
    """all legal framed rewrites of L w R: yields (rule, target)."""
    for p in range(len(w) - 1):
        r = CARRY.get(w[p:p + 2])
        if r:
            yield w[p:p + 2], w[:p] + r + w[p + 2:]
    if w and w[0] in LEFT:
        yield 'L' + w[0], LEFT[w[0]] + w[1:]
    if w.endswith('ff'):
        yield 'ffR', w[:-2] + '0'
    if w.endswith('ttt'):
        yield 'tttR', w[:-3] + '22'


def spell(n, base, width):
    ds = []
    for _ in range(width):
        n, r = divmod(n, base)
        ds.append(r)
    assert n == 0
    ds.reverse()
    return ''.join(('ft'[d] if base == 2 else str(d)) for d in ds)


def word_of(i, j, N, pattern=None):
    """a literal word with i bits, j trits and value N (N in [M,2M)); pattern = string over '2','3'
    (radix of each place, in written order); default trits first then bits."""
    M = 2 ** i * 3 ** j
    assert M <= N < 2 * M
    pattern = pattern or '3' * j + '2' * i
    assert pattern.count('2') == i and pattern.count('3') == j
    k = N - M
    ds = []
    for rad in reversed(pattern):
        b = int(rad)
        k, r = divmod(k, b)
        ds.append('ft'[r] if b == 2 else str(r))
    assert k == 0
    w = ''.join(reversed(ds))
    assert val(w) == N
    return w


class Pad:
    def __init__(self, q):
        self.q = q
        self.tau = 2 * q + 1
        self.beta = 3 * q + 2
        self.D = 3 ** self.tau - 2 ** self.beta
        self.num = 4 * (9 ** q - 8 ** q)
        self.k0 = self.num % self.D
        a = pow(3, self.tau, self.D)
        T = 1
        x = a
        while x != 1:
            x = x * a % self.D
            T += 1
        self.T = T
        self.M = T * self.tau
        self.bb = T * self.beta
        assert gcd(self.D, 6) == 1 and pow(2, self.bb, self.D) == 1 and pow(3, self.M, self.D) == 1
        self.B = spell(self.k0 * (2 ** self.bb - 1) // self.D, 2, self.bb)
        self.P = spell(self.k0 * (3 ** self.M - 1) // self.D, 3, self.M)

    def c(self, j):
        n, r = divmod(self.k0 * 3 ** (j * self.M) - self.num, self.D)
        assert r == 0
        return n

    def S(self, j):
        return spell(self.c(j), 3, j * self.M)


def derive(W, pad, k, j):
    """Literal rewriting L W B^k S_j R ->* ? using carries (only inside B^k S_j) and the right rules
    at R. Every step is checked to be a literal redex. Returns (final word, #ffR, #tttR, #carries)."""
    w = list(W + pad.B * k + pad.S(j))
    lw = len(W)
    nb = k * pad.bb
    ncar = 0
    # phase 1: move every bit of B^k right across the trits of S_j, rightmost bit first
    end = len(w)
    for b in range(lw + nb - 1, lw - 1, -1):
        p = b
        while p + 1 < end and w[p + 1] in '012':
            t = CARRY[w[p] + w[p + 1]]          # KeyError if not a literal redex
            w[p], w[p + 1] = t[0], t[1]
            p += 1
            ncar += 1
    lo = len(w) - nb                              # start of the bit block; W and trits before it
    assert all(ch in 'ft' for ch in w[lo:]) and all(ch in '012' for ch in w[lw:lo])
    fa = fb = 0
    while nb > 0:
        if nb >= 2 and w[-2] == 'f' and w[-1] == 'f':
            del w[-2:]
            w.append('0')
            nb -= 2
            fa += 1
            new = 1
        elif nb >= 3 and w[-3] == 't' and w[-2] == 't' and w[-1] == 't':
            del w[-3:]
            w += ['2', '2']
            nb -= 3
            fb += 1
            new = 2
        else:
            return ''.join(w), fa, fb, ncar, 'STUCK'
        # carry the remaining nb bits right across the new trits: move each new trit left to lo
        for t in range(new):
            p = len(w) - new + t                  # position of this trit; bits occupy [lo, p)
            while p > lo:
                tg = CARRY[w[p - 1] + w[p]]
                w[p - 1], w[p] = tg[0], tg[1]
                p -= 1
                ncar += 1
            lo += 1
    return ''.join(w), fa, fb, ncar, 'DONE'
