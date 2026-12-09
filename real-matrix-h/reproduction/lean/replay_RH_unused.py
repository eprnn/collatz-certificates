"""Exact replay (integers) of the paper's monotone 3x3 witness for the two UNUSED rules L0 -> L, Lf -> L of R_H
(Remark after Corollary 2; Section 8.1 control 4): M_f = M_0 = I + E23, M_t = M_1 = M_2 = M_R = E11 + E33,
M_L = E11 + E12 + E33 (1-indexed). Checks all twelve rules of R_H entrywise and the drop at corner (1,3)."""
def Z(): return [[0] * 3 for _ in range(3)]
def E(i, j): m = Z(); m[i - 1][j - 1] = 1; return m
def add(*ms): return [[sum(m[i][j] for m in ms) for j in range(3)] for i in range(3)]
I3 = add(E(1, 1), E(2, 2), E(3, 3))
M = {'f': add(I3, E(2, 3)), '0': add(I3, E(2, 3))}
for s in 't12R': M[s] = add(E(1, 1), E(3, 3))
M['L'] = add(E(1, 1), E(1, 2), E(3, 3))
def mul(P, Q): return [[sum(P[i][k] * Q[k][j] for k in range(3)) for j in range(3)] for i in range(3)]
def word(w):
    P = I3
    for c in w: P = mul(P, M[c])
    return P
RH = [('ffR', '0R'), ('tttR', '22R'), ('f0', '0f'), ('f1', '0t'), ('f2', '1f'), ('t0', '1t'), ('t1', '2f'), ('t2', '2t'),
      ('L0', 'L'), ('L1', 'Lt'), ('L2', 'Ltf'), ('Lf', 'L')]
ok = True
for l, r in RH:
    D = [[a - b for a, b in zip(x, y)] for x, y in zip(word(l), word(r))]
    weak = all(v >= 0 for row in D for v in row); ok &= weak
    print('%-5s -> %-4s weak %-5s corner(1,3) drop %d' % (l, r, weak, D[0][2]))
print('corner diagonals (1,1), (3,3) equal 1 for all letters:', all(M[s][0][0] == 1 and M[s][2][2] == 1 for s in M))
print('ALL TWELVE WEAK:', ok, ' unused rules strict:', word('L0')[0][2] - word('L')[0][2] == 1 and word('Lf')[0][2] - word('L')[0][2] == 1)
import sys
ALL = ok and word('L0')[0][2] - word('L')[0][2] == 1 and word('Lf')[0][2] - word('L')[0][2] == 1 and all(M[s][0][0] == 1 and M[s][2][2] == 1 for s in M)
print('ALL CHECKS PASS:', ALL)
sys.exit(0 if ALL else 1)
