"""Exact check behind the corollary "every proper subsystem of H terminates".

Input: witnesses.json, one natural-number matrix model per deleted rule of H (eleven models).
For a model with corner (i,j) (products in written order; models given in reversed order are transposed first) the drop
of the corner entry at a firing of a rule l -> r inside a framed word  L u [l] v R  is
    x_u . D . y_v,     x_u = row i of M_L M_u,   y_v = column j of M_v M_R,   D = M_l - M_r   (entrywise >= 0 for a kept rule)
(right rule: v is empty and D = M_l M_R - M_r M_R;  left rule: u is empty and D = M_L M_l - M_L M_r).
All entries are natural numbers.  Hence the drop is positive exactly when D has a positive entry on supp(x_u) x supp(y_v),
and then it is at least the sum of D over that support rectangle, which is at least 1.
The supports reachable over all digit words u and v form two finite sets; both are enumerated completely.
So the script DETECTS STRICTNESS EXACTLY and certifies a positive lower bound on every framed drop; it does not compute the
exact infimum of the drop.

Output: for every model (deleted rule a) and kept rule b, the certified lower bound; the relation "b forces a"
(b strict at every framed firing in the model for a: infinitely many b-steps force infinitely many a-steps);
the closure of that relation from each rule.  The run fails unless every model is weak on its ten kept rules, violates its
deleted rule, and the closure from each of the two right rules is all eleven rules.
usage: python3 -I -B framed_strict.py witnesses.json out.json"""
import json, sys
RULES = [('ffR', '0R'), ('tttR', '22R'), ('f0', '0f'), ('f1', '0t'), ('f2', '1f'), ('t0', '1t'), ('t1', '2f'), ('t2', '2t'), ('L0', 'Lt'), ('L1', 'Lff'), ('L2', 'Lft')]
NAME = {l: l + '->' + r for l, r in RULES}
def transpose(M): return [list(r) for r in zip(*M)]
def mul(X, Y):
    n = len(X); Yc = [[Y[k][j] for k in range(n)] for j in range(n)]
    return [[sum(a * b for a, b in zip(row, col) if a and b) for col in Yc] for row in X]
def prod(M, w):
    P = M[w[0]]
    for ch in w[1:]: P = mul(P, M[ch])
    return P
def analyse(M, ci, cj):
    n = len(M['f'])
    for s in 'LRft012': assert len(M[s]) == n and all(len(r) == n and all(isinstance(x, int) and x >= 0 for x in r) for r in M[s]), 'entries must be natural numbers'
    def closure(start, step):
        seen = {start}; todo = [start]
        while todo:
            s = todo.pop()
            for d in 'ft012':
                u = step(s, M[d])
                if u not in seen: seen.add(u); todo.append(u)
        return seen
    X = closure(frozenset(j for j in range(n) if M['L'][ci][j]), lambda s, A: frozenset(j for i in s for j in range(n) if A[i][j]))
    Y = closure(frozenset(i for i in range(n) if M['R'][i][cj]), lambda s, A: frozenset(i for j in s for i in range(n) if A[i][j]))
    out = {}
    for l, r in RULES:
        Pl, Pr = prod(M, l), prod(M, r); D = [[Pl[a][b] - Pr[a][b] for b in range(n)] for a in range(n)]
        if min(min(row) for row in D) < 0: out[NAME[l]] = None; continue
        if l.endswith('R'): out[NAME[l]] = min(sum(D[a][cj] for a in sx) for sx in X)
        elif l.startswith('L'): out[NAME[l]] = min(sum(D[ci][b] for b in sy) for sy in Y)
        else: out[NAME[l]] = min(sum(D[a][b] for a in sx for b in sy) for sx in X for sy in Y)
    return out, len(X), len(Y)
J = json.load(open(sys.argv[1])); res = {}; edges = set()
for w in J['witnesses']:
    M = w['matrices']; ci, cj = w['corner']
    if w['composition'] == 'reversed': M = {s: transpose(M[s]) for s in M}; ci, cj = cj, ci
    out, nx, ny = analyse(M, ci, cj); bad = [b for b, v in out.items() if v is None]
    assert bad == [w['deleted_rule']], (w['deleted_rule'], bad)          # weak on the ten kept rules, violated exactly on the deleted one
    strict = sorted(b for b, v in out.items() if v is not None and v >= 1)
    assert strict, 'no rule is strict at every framed firing in the model for ' + w['deleted_rule']
    res[w['deleted_rule']] = {'source': w['source'], 'dimension': len(M['f']), 'row_supports': nx, 'column_supports': ny,
                              'lower_bound_on_framed_drop': out, 'strict_at_every_framed_firing': strict}
    for b in strict: edges.add((b, w['deleted_rule']))
    print('%-10s dim %2d  supports %2d x %2d  strict at every framed firing: %s' % (w['deleted_rule'], len(M['f']), nx, ny, ', '.join(strict)))
assert sorted(res) == sorted(NAME.values()), 'one model per rule is required'
def reach(src):
    seen = {src}; todo = [src]
    while todo:
        b = todo.pop()
        for (x, a) in edges:
            if x == b and a not in seen: seen.add(a); todo.append(a)
    return seen
sizes = {b: len(reach(b)) for b in NAME.values()}
print('implications "b forces a":', len(edges), '| closure from ffR->0R:', sizes['ffR->0R'], 'of 11 | from tttR->22R:', sizes['tttR->22R'], 'of 11')
json.dump({'models': res, 'implications': sorted(edges), 'closure_sizes': sizes}, open(sys.argv[2], 'w'), indent=1)
ok = sizes['ffR->0R'] == 11 and sizes['tttR->22R'] == 11
print('VERDICT:', 'PASS' if ok else 'FAIL'); sys.exit(0 if ok else 1)
