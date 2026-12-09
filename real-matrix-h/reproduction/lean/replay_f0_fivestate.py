"""Exact integer replay (Python 3 standard library only) of the 5-state natural-number model for H minus f0 -> 0f
(Table 1, Appendix A). States A, B, P0, P1, P2; written composition order (M_{s1...sk} = M_{s1} ... M_{sk}).
Checks: nonnegative integers; (A,A) = (B,B) = 1 for every letter; the ten kept rules weak entrywise; ffR -> 0R
has bare corner difference (A,B) >= 1, hence (M_u Delta M_v)_(A,B) >= (M_u)_(A,A) Delta_(A,B) (M_v)_(B,B) >= 1 in
EVERY context u, v; the deleted rule f0 -> 0f fails somewhere."""
import sys
LET = 'ft012LR'
M = {
    'f': [[1, 2, 0, 0, 0], [0, 1, 0, 0, 0], [0, 1, 0, 1, 0], [0, 0, 0, 0, 1], [0, 0, 0, 0, 0]],
    't': [[1, 2, 0, 0, 0], [0, 1, 0, 0, 0], [0, 3, 0, 0, 0], [0, 1, 0, 0, 0], [0, 1, 0, 0, 0]],
    '0': [[1, 3, 0, 0, 0], [0, 1, 0, 0, 0], [0, 2, 0, 0, 0], [0, 0, 0, 0, 0], [0, 0, 0, 0, 0]],
    '1': [[1, 3, 0, 0, 0], [0, 1, 0, 0, 0], [0, 2, 0, 0, 1], [0, 1, 0, 0, 0], [0, 0, 0, 0, 0]],
    '2': [[1, 3, 0, 0, 0], [0, 1, 0, 0, 0], [0, 3, 0, 0, 0], [0, 1, 0, 0, 0], [0, 1, 0, 0, 0]],
    'L': [[1, 0, 1, 0, 0], [0, 1, 0, 0, 0], [0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [0, 0, 0, 0, 0]],
    'R': [[1, 0, 0, 0, 0], [0, 1, 0, 0, 0], [0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [0, 3, 0, 0, 0]]}
RULES = [('ffR', '0R'), ('tttR', '22R'), ('f0', '0f'), ('f1', '0t'), ('f2', '1f'), ('t0', '1t'), ('t1', '2f'), ('t2', '2t'),
         ('L0', 'Lt'), ('L1', 'Lff'), ('L2', 'Lft')]
DEL, STRICT, A, B = 'f0', 'ffR', 0, 1
def mul(X, Y): return [[sum(X[i][k] * Y[k][j] for k in range(5)) for j in range(5)] for i in range(5)]
def word(w):
    P = [[int(i == j) for j in range(5)] for i in range(5)]
    for c in w: P = mul(P, M[c])
    return P
ok = all(isinstance(v, int) and v >= 0 for s in LET for row in M[s] for v in row)
ok &= all(M[s][A][A] == 1 and M[s][B][B] == 1 for s in LET)
print('nonnegative integers, (A,A) = (B,B) = 1 for all seven letters:', ok)
for l, r in RULES:
    D = [[x - y for x, y in zip(u, v)] for u, v in zip(word(l), word(r))]
    neg = [(i, j, D[i][j]) for i in range(5) for j in range(5) if D[i][j] < 0]
    good = bool(neg) if l == DEL else (not neg and (D[A][B] >= 1 if l == STRICT else True))
    ok &= good
    print('%-5s -> %-4s weak %-5s corner difference %d %s %s' % (l, r, not neg, D[A][B], ('negative ' + str(neg)) if neg else '', 'OK' if good else 'FAIL'))
print('ALL CHECKS PASS:', ok)
sys.exit(0 if ok else 1)
