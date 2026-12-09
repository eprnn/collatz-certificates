"""Exact integer replay (Python 3 standard library only) of the 66-state 0/1 model for H minus t2 -> 2t.
Usage: python3 -I -B replay_t2_automaton.py model_t2.json [NMAX]
From the matrices in the file:
 (1) entries are 0/1 and (A,A) = (B,B) = 1 for every letter;
 (2) the nine kept rules other than tttR -> 22R hold with entrywise EQUALITY; tttR -> 22R is weak entrywise;
     t2 -> 2t fails somewhere;
 (3) the matrices equal the rebuild from the description: a TOTAL deterministic automaton delta on q0..q63 over the
     digits, L: (A,q0) = 1, R: (q,B) = 1 exactly for the accepting states, (A,A) = (B,B) = 1, nothing else;
 (4) framed strictness: by (3), row A of M_L M_m is e_A + e_q with q = delta(q0, m) for EVERY digit word m (delta is
     total), and every framed occurrence of tttR is L m tttR (R is the last letter). The corner difference is therefore
     Delta(A,B) + Delta(q,B) with Delta = M_tttR - M_22R; the script checks Delta(q,B) = 1 for every automaton state q and
     reports Delta(A,B) (the bare corner difference, which is 0: the drop of 1 is a FRAMED drop, not a bare one);
 (5) by simulation of H minus t2 -> 2t with own rewriting code on every framed word L m R, |m| <= NMAX (default 8):
     corner(L m R) - corner(normal form) equals the number of tttR -> 22R firings, which is 0 or 1."""
import sys, json, itertools
d = json.load(open(sys.argv[1])); NMAX = int(sys.argv[2]) if len(sys.argv) > 2 else 8
S = d['state_order']; N = len(S); M = d['matrices']; A, B = S.index('A'), S.index('B')
RULES = [('ffR', '0R'), ('tttR', '22R'), ('f0', '0f'), ('f1', '0t'), ('f2', '1f'), ('t0', '1t'), ('t1', '2f'), ('t2', '2t'),
         ('L0', 'Lt'), ('L1', 'Lff'), ('L2', 'Lft')]
DEL, STRICT = 't2', 'tttR'
def mul(X, Y):
    Yt = list(zip(*Y)); return [[sum(a * b for a, b in zip(r, c)) for c in Yt] for r in X]
def word(w):
    P = [[int(i == j) for j in range(N)] for i in range(N)]
    for ch in w: P = mul(P, M[ch])
    return P
ok = all(v in (0, 1) for s in M for row in M[s] for v in row) and all(M[s][A][A] == 1 and M[s][B][B] == 1 for s in M)
print('(1) 0/1 entries, (A,A) = (B,B) = 1 for all seven letters:', ok)
DS = None
for l, r in RULES:
    D = [[x - y for x, y in zip(u, v)] for u, v in zip(word(l), word(r))]
    neg = sum(v < 0 for row in D for v in row); pos = sum(v > 0 for row in D for v in row)
    good = (neg > 0) if l == DEL else (neg == 0) if l == STRICT else (neg == 0 and pos == 0)
    if l == STRICT: DS = D
    ok &= good
    print('(2) %-5s -> %-4s negative entries %3d, positive entries %3d  %s' % (l, r, neg, pos, 'OK' if good else 'FAIL'))
Q = ['q%d' % k for k in range(N - 2)]; qi = [S.index(x) for x in Q]
tr = d['transitions']
total = all(isinstance(tr[s][k], int) and 0 <= tr[s][k] < len(Q) for s in 'ft012' for k in range(len(Q)))
acc = [i for i in qi if M['R'][i][B] == 1]
def rebuilt(s):
    R = [[0] * N for _ in range(N)]; R[A][A] = 1; R[B][B] = 1
    if s in 'ft012':
        for k in range(len(Q)): R[qi[k]][qi[tr[s][k]]] = 1
    if s == 'L': R[A][S.index('q0')] = 1
    if s == 'R':
        for i in acc: R[i][B] = 1
    return R
same = total and all(rebuilt(s) == M[s] for s in M); ok &= same
print('(3) delta total: %s; matrices equal the rebuild (accepting states %s): %s' % (total, [S[i] for i in acc], same))
every = all(DS[i][B] == 1 for i in qi); ok &= every and DS[A][B] >= 0
print('(4) Delta_tttR(q,B) = 1 for all %d automaton states: %s; bare corner difference Delta_tttR(A,B) = %d;'
      ' framed drop at every firing = %d + 1' % (len(qi), every, DS[A][B], DS[A][B]))
acc_k = {int(S[i][1:]) for i in acc}
def corner(m):                                   # (L m R)_(A,B) = R(A,B) + [delta(q0,m) accepting], valid by (3)
    q = 0
    for ch in m: q = tr[ch][q]
    return M['R'][A][B] + (q in acc_k)
KEEP = [(l, r) for l, r in RULES if l != DEL]
def step(w):
    for i in range(len(w)):
        for l, r in KEEP:
            if w.startswith(l, i): return w[:i] + r + w[i + len(l):], l
    return None, None
bad = tested = maxf = 0
for n in range(NMAX + 1):
    for m in itertools.product('ft012', repeat=n):
        w = 'L' + ''.join(m) + 'R'; fires = 0
        while True:
            nxt, rule = step(w)
            if nxt is None: break
            fires += rule == STRICT; w = nxt
        assert w[0] == 'L' and w[-1] == 'R' and 'L' not in w[1:-1] and 'R' not in w[1:-1]
        c0 = corner(''.join(m)); c1 = corner(w[1:-1]); tested += 1; maxf = max(maxf, fires)
        bad += (c0 - c1 != fires) or c0 not in (0, 1)
ok &= bad == 0
print('(5) framed words |m| <= %d: %d tested; corner drop = number of tttR firings in all but %d; max firings %d' % (NMAX, tested, bad, maxf))
print('ALL CHECKS PASS:', ok)
sys.exit(0 if ok else 1)
