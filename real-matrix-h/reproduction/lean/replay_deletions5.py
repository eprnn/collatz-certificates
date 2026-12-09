"""Exact integer replay of the five corner-monotone single-deletion witnesses of Table 1 (f2->1f, L0->Lt, t1->2f,
ffR->0R, L1->Lff), matrices as printed in Appendix A. Checks: nonnegative integers; corner monotonicity (M_s)_{ii} >= 1
for the strict corner's row and column index for EVERY letter incl. L, R; all ten kept rules entrywise (LR = written
order, RL = reversed order); strict drop at the corner; deleted rule violated somewhere. Also the context argument:
with Delta >= 0 entrywise and diagonal corner entries >= 1, (M_u Delta M_v)_{ij} >= (M_u)_{ii} Delta_{ij} (M_v)_{jj} >= Delta_{ij}."""
RULES = [('ffR', '0R'), ('tttR', '22R'), ('f0', '0f'), ('f1', '0t'), ('f2', '1f'), ('t0', '1t'), ('t1', '2f'), ('t2', '2t'),
         ('L0', 'Lt'), ('L1', 'Lff'), ('L2', 'Lft')]
def mul(A, B): return [[sum(A[i][k] * B[k][j] for k in range(len(B))) for j in range(len(B[0]))] for i in range(len(A))]
def word(M, w, rl):
    n = len(M['f']); P = [[int(i == j) for j in range(n)] for i in range(n)]
    for c in (reversed(w) if rl else w): P = mul(P, M[c])
    return P
def hom(A, b):
    return {s: [A[s][i] + [b[s][i]] for i in range(len(A[s]))] + [[0] * len(A[s]) + [1]] for s in A}
W = [
 ('f2->1f', False, (0, 0), {'f': [[2,0],[0,0]], 't': [[2,0],[4,0]], '0': [[4,0],[0,0]], '1': [[4,0],[3,0]], '2': [[2,0],[4,0]], 'L': [[2,1],[2,1]], 'R': [[1,0],[0,0]]}),
 ('L0->Lt', False, (0, 0), {'f': [[1,0],[3,0]], 't': [[1,0],[4,0]], '0': [[1,0],[0,0]], '1': [[1,0],[3,0]], '2': [[1,0],[4,0]], 'L': [[4,2],[0,0]], 'R': [[4,0],[0,0]]}),
 ('t1->2f', False, (0, 0), {'f': [[1,0,1],[0,0,1],[0,1,0]], 't': [[1,2,1],[0,0,0],[0,0,0]], '0': [[1,0,0],[0,1,0],[0,0,1]], '1': [[1,2,2],[0,1,0],[0,2,0]], '2': [[1,2,2],[0,0,2],[0,0,1]], 'L': [[1,2,1],[0,0,0],[0,0,0]], 'R': [[2,2,2],[2,0,0],[0,0,0]]}),
 ('ffR->0R', True, (0, 2), hom({'f': [[1,0],[0,0]], 't': [[1,0],[0,1]], '0': [[1,0],[2,0]], '1': [[1,0],[2,0]], '2': [[1,0],[0,1]], 'L': [[2,2],[2,1]], 'R': [[2,3],[0,0]]},
                               {'f': [1,1], 't': [1,1], '0': [2,1], '1': [2,2], '2': [2,1], 'L': [3,1], 'R': [1,0]})),
 ('L1->Lff', False, (0, 2), hom({'f': [[1,0],[1,0]], 't': [[1,0],[1,0]], '0': [[1,0],[1,0]], '1': [[1,0],[1,0]], '2': [[1,0],[1,0]], 'L': [[3,3],[2,2]], 'R': [[1,2],[1,2]]},
                               {'f': [2,0], 't': [2,2], '0': [3,1], '1': [3,0], '2': [3,3], 'L': [0,0], 'R': [1,1]})),
]
ALL = True
for drop, rl, (i0, j0), M in W:
    n = len(M['f'])
    nonneg = all(x >= 0 for s in M for r in M[s] for x in r)
    mono = all(M[s][i0][i0] >= 1 and M[s][j0][j0] >= 1 for s in M)
    weak_ok, strict, deleted_viol = True, [], False
    for l, r in RULES:
        A, B = word(M, l, rl), word(M, r, rl)
        if '%s->%s' % (l, r) == drop:
            deleted_viol = any(A[i][j] < B[i][j] for i in range(n) for j in range(n)); continue
        if any(A[i][j] < B[i][j] for i in range(n) for j in range(n)): weak_ok = False
        if A[i0][j0] > B[i0][j0]: strict.append('%s->%s (%d>%d)' % (l, r, A[i0][j0], B[i0][j0]))
    print('%-8s dim %d %s corner %s: nonneg %s, corner-monotone %s, ten rules weak %s, deleted rule violated %s, strict %s'
          % (drop, n, 'RL' if rl else 'LR', (i0, j0), nonneg, mono, weak_ok, deleted_viol, strict))
    ALL = ALL and nonneg and mono and weak_ok and deleted_viol and bool(strict)
print('ALL CHECKS PASS:', ALL)
import sys
sys.exit(0 if ALL else 1)
