"""Literal Zantema Z, YAH Example 3.1. Check both three-step witnesses."""
from collections import Counter

RULES = (("h11", "1h"), ("11h#", "11s#"), ("1s", "s1"),
         ("#s", "#h"), ("h1#", "t11#"), ("1t", "t111"), ("#t", "#h"))


def config(n):
    return "#h" + "1" * n + "#"


def shortcut(n):
    return n // 2 if n % 2 == 0 else (3 * n + 1) // 2


def next_moves(word):
    for i, (left, right) in enumerate(RULES):
        start = word.find(left)
        if start >= 0:
            assert word.find(left, start + 1) < 0
            yield i, word[:start] + right + word[start + len(left):]


def macro(n):
    word = config(n)
    target = config(shortcut(n))
    count = Counter()
    # Both canonical sweeps cost a number of steps linear in the input.
    for _ in range(3 * n + 10):
        moves = list(next_moves(word))
        assert len(moves) == 1, (n, word, moves)
        rule, word = moves[0]
        count[rule] += 1
        if word == target:
            return shortcut(n), count
    raise AssertionError(("macro did not finish", n))


def check(source, target, parity):
    n = source
    count = Counter()
    for bit in parity:
        assert n % 2 == bit
        n, local = macro(n)
        count.update(local)
    assert n == target
    assert len(count) == len(RULES)
    return sum(count.values())


def main():
    # The canonical even simulation is disabled at 2 in this literal machine.
    assert list(next_moves("#1h#")) == []
    total1 = total2 = 0
    for gap in range(1, 65):
        total1 += check(8 * gap - 5, 9 * gap - 5, (1, 1, 0))
        if gap >= 2:
            total2 += check(8 * gap - 7, 9 * gap - 7, (1, 0, 1))
    print("Z OOE: gaps 1..64, seven labels per path,", total1, "individual rewrites")
    print("Z OEO: gaps 2..64, seven labels per path,", total2, "individual rewrites")
    print("Z input 2: after h11 -> 1h the word #1h# is stuck")


if __name__ == "__main__":
    main()
