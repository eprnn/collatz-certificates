"""Exact integer replay of the four-state witness for the deletion of L2->Lft (Table 1, Appendix A).
States A, B, E, O = 0, 1, 2, 3."""
A, B, E, O = 0, 1, 2, 3
def Z(): return [[0] * 4 for _ in range(4)]
M = {}
for s in 'ft012':
    X = Z(); X[A][A] = 1; X[B][B] = 1; X[A][B] = 2 if s in 'ft' else 3; M[s] = X
M['f'][E][O] = 1
M['t'][E][B] = 1; M['t'][O][E] = 1
M['1'][E][B] = 1; M['2'][E][B] = 1; M['2'][O][B] = 1
X = Z(); X[A][A] = 1; X[A][E] = 1; X[B][B] = 1; M['L'] = X
X = Z(); X[A][A] = 1; X[B][B] = 1; M['R'] = X
def mul(P, Q): return [[sum(P[i][k] * Q[k][j] for k in range(4)) for j in range(4)] for i in range(4)]
def word(w):
    P = [[int(i == j) for j in range(4)] for i in range(4)]
    for c in w: P = mul(P, M[c])
    return P
RULES = [('ffR', '0R'), ('tttR', '22R'), ('f0', '0f'), ('f1', '0t'), ('f2', '1f'), ('t0', '1t'), ('t1', '2f'), ('t2', '2t'),
         ('L0', 'Lt'), ('L1', 'Lff'), ('L2', 'Lft')]
names = 'ABEO'
ALL = True; STRICT_AB = []
for l, r in RULES:
    D = [[a - b for a, b in zip(x, y)] for x, y in zip(word(l), word(r))]
    neg = [(names[i] + names[j], D[i][j]) for i in range(4) for j in range(4) if D[i][j] < 0]
    pos = [(names[i] + names[j], D[i][j]) for i in range(4) for j in range(4) if D[i][j] > 0]
    print('%-5s -> %-4s weak %-5s  equality %-5s  strict entries %s  negative entries %s' % (l, r, not neg, not neg and not pos, pos, neg))
    if l == 'L2': ALL = ALL and bool(neg)
    else:
        ALL = ALL and not neg
        if D[A][B] >= 1: STRICT_AB.append(l + '->' + r)
mono = all(M[s][A][A] == 1 and M[s][B][B] == 1 for s in M)
print('corner diagonals (A,A) and (B,B) equal 1 for every letter:', mono)
ALL = ALL and mono and bool(STRICT_AB)
print('strict at corner (A,B) in every context:', STRICT_AB)
print('ALL CHECKS PASS:', ALL)
import sys
sys.exit(0 if ALL else 1)
