"""Exact block bounds for the eight-state orbit example; requires SymPy."""
from sympy import Matrix, Rational, eye, ones, zeros, diag, kronecker_product

bits, trits = "ft", "012"
alphabet = bits + trits
def automaton(s):
    radix = 2 if s in bits else 3
    label = (bits if radix == 2 else trits).index(s)
    orbit = zeros(4)
    for r in range(1, 5):
        digit, nxt = divmod(radix * r, 5)
        if digit == label:
            orbit[r - 1, nxt - 1] = radix
    factor = diag(2, Rational(3, 2)) if radix == 2 else Matrix([[4,4],[0,0]])
    return kronecker_product(factor, orbit)

def prod(ms, word):
    result = eye(next(iter(ms.values())).rows)
    for s in word:
        result = result * ms[s]
    return result

def orbit_rank(start, matrices):
    columns = start
    while True:
        candidates = columns.row_join(Matrix.hstack(*(m * columns for m in matrices)))
        basis = candidates.rref()[1]
        if len(basis) == columns.cols:
            return len(basis)
        columns = candidates[:, list(basis)]

ms = {s: automaton(s) for s in alphabet}
z = Matrix([0]*4 + [1]*4)
ell = ones(1,8)/4
for lhs, rhs in zip(("f0","f1","f2","t0","t1","t2"), ("0f","0t","1f","1t","2f","2t"), strict=True):
    assert all(t >= 0 for t in prod(ms,lhs) - prod(ms,rhs))

p = (ms["f"] + ms["t"])/2
q = (ms["0"] + ms["1"] + ms["2"])/3
u = (p+q)/2
assert all(m[4:,:4] == zeros(4) for m in ms.values())
lo = u[4:,4:]
assert all(sum(lo.row(i)) == Rational(3,4) for i in range(4))
top = Matrix([1]*4+[0]*4)
assert u * top == 3 * top and all(sum(u[:4,:4].row(i)) == 3 for i in range(4))
assert orbit_rank(top,list(ms.values())) == 4

# Exact projection onto the 3-eigenspace along the image of U-3I.
d = u-3*eye(8)
basis = Matrix.hstack(*d.nullspace(), *d.columnspace())
assert len(d.nullspace()) == 1 and basis.rank() == 8
projection = basis * diag(1,0,0,0,0,0,0,0) * basis.inv()
for row in (ell, ell * projection):
    assert orbit_rank(row.T,[m.T for m in ms.values()]) == 8
assert orbit_rank(z,list(ms.values())) == 8

# In the infinity norm, each digit has row sum at most its indicated rate.
# A four-digit product fixes e_1 with multiplier equal to that rate to the fourth.
for name, dim_slice, letters, word, rate in (
    ("top bits",slice(0,4),bits,"fftt",4),
    ("top trits",slice(0,4),trits,"0121",12),
    ("quotient bits",slice(4,8),bits,"fftt",3),
    ("quotient trits",slice(4,8),trits,"0121",0)):
    block = {s: ms[s][dim_slice,dim_slice] for s in letters}
    for b in block.values():
        assert all(t >= 0 for t in b)
        assert all(sum(b.row(i)) <= rate for i in range(4))
    e1 = eye(4)[:,0]
    assert prod(block,word)*e1 == rate**len(word)*e1
    print(name, "joint spectral radius =",rate)
print("Eight-state original and projected-row series both minimal; peripheral-generated block dimension 4.")
