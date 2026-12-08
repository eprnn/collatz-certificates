"""Bounded search for exact growth links with fixed small trailing offsets."""
from collections import Counter


def shortcut(n):
    return (3 * n + 1) // 2 if n & 1 else n // 2


def valuation(n):
    return (n & -n).bit_length() - 1


def scan(maximum_start, max_suffix_offset, min_prefix_zeros, horizon):
    histogram = Counter()
    best = None
    known_control = False
    total_starts = 0
    for b in range(max_suffix_offset + 1):
        for start in range(b + (1 << min_prefix_zeros), maximum_start + 1, 1 << min_prefix_zeros):
            i = valuation(start - b)
            if b >= 1 << i or start <= 1:
                continue
            total_starts += 1
            high = (start - b) >> i
            y = start
            for count in range(1, horizon + 1):
                y = shortcut(y)
                if y == 1:
                    break
                if y <= start:
                    continue
                j = valuation(y - b)
                if j <= i or ((y - b) >> j) != high:
                    continue
                histogram[i] += 1
                witness = (i, start, y, b, j, high, count)
                if best is None or witness > best:
                    best = witness
                if (start, y, b) == (41, 137, 9):
                    known_control = True
    print('Exact inputs', maximum_start, max_suffix_offset, min_prefix_zeros, horizon)
    print('Starts with offsets counted', total_starts)
    print('Histogram i -> links', sorted(histogram.items()))
    print('Maximal i witness (i,start,target,B,j,P,steps)', best)
    assert known_control, 'expected growth link missing'
    print('41 -> 137 with B=9 recovered')


if __name__ == '__main__':
    scan(1 << 19, 15, 5, 400)
