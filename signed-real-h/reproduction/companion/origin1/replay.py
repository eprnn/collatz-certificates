"""Exact checks for the 162-coordinate fixed-pad example. Python 3 standard library."""
from fractions import Fraction
import json

transform = {"f": (2, 0), "t": (2, 1), "0": (3, 0), "1": (3, 1), "2": (3, 2)}
carry = {"f0": "0f", "f1": "0t", "f2": "1f", "t0": "1t", "t1": "2f", "t2": "2t"}

def origin(n):
    return n % 3 == 1 or n % 9 in {2, 5}

def coefficient(m):
    if origin(m) or (m % 3 == 0 and origin(4 * (m // 3))):
        return Fraction(1)
    if m % 9 == 8 and origin(8 * ((m + 1) // 9) - 1):
        return Fraction(8, 9)
    return Fraction(0)

def score(m):
    return (m + 1) * coefficient(m)

def affine(word):
    scale, offset = 1, 0
    for ch in word:
        a, b = transform[ch]
        scale, offset = a * scale, a * offset + b
    return scale, offset

def check_rules():
    assert all(affine(lhs) == affine(rhs) for lhs, rhs in carry.items())
    assert all(sum(affine(lhs)) == sum(affine(rhs))
               for lhs, rhs in {"0": "t", "1": "ff", "2": "ft"}.items())
    for word_l, word_r in [("ff", "0"), ("ttt", "22")]:
        a, b = affine(word_l)
        c, d = affine(word_r)
        # Each coefficient depends only on m mod 81, also after replacing m by a*m+b.
        # Thus a positive residue class gives a linear function of the period count.
        for u in range(1, 82):
            lo = coefficient(a * u + b)
            hi = coefficient(c * u + d)
            assert score(a * u + b) >= score(c * u + d)
            assert a * lo >= c * hi
    mask = {r for r in range(9) if origin(8 * r + 7)}
    assert mask == {0, 2, 3, 5, 6}
    for r in range(81):
        assert score(9 * r + 8) == 8 * (r + 1) * (r % 9 in mask)
        assert 8 not in mask
    return mask

def mixed_mean(mask, depth):
    # For each residue of X, keep its probability and first moment. X starts at 1.
    cells = {1: (Fraction(1), Fraction(1))}
    data = []
    for n in range(depth + 1):
        p = sum(prob for prob, _ in cells.values())
        mean = sum(moment for _, moment in cells.values())
        assert p == 1 and mean == (3 * Fraction(5, 2)**n - 1) / 2
        value = sum(8 * (prob + moment) for r, (prob, moment) in cells.items() if r in mask)
        lower = Fraction(0)
        if n >= 2:
            earlier = (3 * Fraction(5, 2)**(n-2) - 1) / 2
            lower = 8 * (9 * earlier + 1) / 36
        upper = 8 * (mean + 1)
        assert lower <= value <= upper
        data.append({"depth": n, "mean22": str(value), "lower": str(lower), "upper": str(upper)})
        new = {}
        for r, (prob, moment) in cells.items():
            for a, b in transform.values():
                weight = Fraction(1, 2 * a)
                r_next = (a * r + b) % 9
                prob_prev, moment_prev = new.get(r_next, (Fraction(0), Fraction(0)))
                new[r_next] = (prob_prev + weight * prob, moment_prev + weight * (a * moment + b * prob))
        cells = new
    return data

if __name__ == "__main__":
    mask = check_rules()
    data = mixed_mean(mask, 40)
    print("All six carries, three left rules and both right inequalities hold by affine residue checks.")
    print("The last two zero trits give the positive lower bound; the unrestricted mean gives the upper bound.")
    print(json.dumps(data))
