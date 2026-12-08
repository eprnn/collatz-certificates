"""Replay a small shared-suffix link in the literal YAH system, then test a scope control."""
from collections import Counter

RULES = {
    "fR": "R", "tR": "2R", "f0": "0f", "f1": "0t", "f2": "1f",
    "t0": "1t", "t1": "2f", "t2": "2t", "L0": "Lt", "L1": "Lff", "L2": "Lft",
}


def canonical(n):
    assert n > 0
    return "L" + bin(n)[3:].translate(str.maketrans("01", "ft")) + "R"


def canonical_step(n, uses):
    start = canonical(n)
    word = start
    while True:
        candidates = [i for i in range(len(word) - 1) if word[i:i + 2] in RULES]
        assert candidates
        # After the boundary step, carry normalization takes priority.
        i = candidates[0]
        lhs = word[i:i + 2]
        uses[lhs] += 1
        word = word[:i] + RULES[lhs] + word[i + 2:]
        if all(d not in word for d in "012"):
            return word


def test_common_suffix():
    path = (41, 62, 31, 47, 71, 107, 161, 242, 121, 182, 91, 137)
    assert (path[0], path[-1]) == (2 * 16 + 9, 8 * 16 + 9)
    assert canonical(path[0]) == "Lf" + "tfft" + "R"
    assert canonical(path[-1]) == "Lfff" + "tfft" + "R"
    seen = Counter()
    for x, y in zip(path, path[1:]):
        assert y == ((3 * x + 1) // 2 if x % 2 else x // 2)
        assert canonical_step(x, seen) == canonical(y)
    assert set(seen) == set(RULES)
    print("41 to 137:", sum(seen.values()), "literal rewrites", dict(sorted(seen.items())))


def test_weak_only():
    # On {0,1}, every map is constant. Digits 0,1,2 return 1, all others return 0.
    def value(word, seed):
        for s in word:
            seed = int(s in "012")
        return seed

    strict = {lhs for lhs, rhs in RULES.items()
              if all(value(lhs, x) > value(rhs, x) for x in (0, 1))}
    assert strict == set(RULES) - {"tR", "fR"}
    assert all(value(lhs, x) >= value(rhs, x) for lhs, rhs in RULES.items() for x in (0, 1))
    assert value(canonical(41), 1) == value(canonical(137), 1) == 0
    print("Nine bare strict rules collapse in right context R under weak-only monotonicity.")


if __name__ == "__main__":
    test_common_suffix()
    test_weak_only()
