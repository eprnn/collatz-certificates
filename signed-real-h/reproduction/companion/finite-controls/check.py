#!/usr/bin/env python3
"""Exact arithmetic checks for six finite signed-H controls."""
from fractions import Fraction as F
from itertools import product
import argparse

DIGITS = "ft012"
CARRIES = tuple(zip(("f0", "f1", "f2", "t0", "t1", "t2"),
                    ("0f", "0t", "1f", "1t", "2f", "2t")))
LEFT = (("0", "t"), ("1", "ff"), ("2", "ft"))
RIGHT = (("ff", "0"), ("ttt", "22"))
BITS = "ft"


def require(condition, message):
    if not condition:
        raise ValueError(message)


def basis(n, i):
    return [int(j == i) for j in range(n)]


def square(n):
    return [[0] * n for _ in range(n)]


def row_mul(row, matrix):
    output = [0] * len(matrix[0])
    for coefficient, source in zip(row, matrix):
        if coefficient:
            for j, entry in enumerate(source):
                if entry:
                    output[j] += coefficient * entry
    return output


def mul(a, b):
    return [row_mul(row, b) for row in a]


def column(matrix, vector):
    return [sum(x * y for x, y in zip(row, vector)) for row in matrix]


def kron(a, b):
    return [[x * y for x in arow for y in brow] for arow in a for brow in b]


def differences(a, b):
    return [x - y for x, y in zip(a, b)]


def nonnegative(values):
    return all(x >= 0 for x in values)


def words(alphabet, limit):
    for n in range(limit + 1):
        for letters in product(alphabet, repeat=n):
            yield "".join(letters)


def mat_word(mats, word):
    size = len(next(iter(mats.values())))
    value = [basis(size, i) for i in range(size)]
    for digit in word:
        value = mul(value, mats[digit])
    return value


def score(model, word):
    row, mats, terminal = model
    for digit in word:
        row = row_mul(row, mats[digit])
    return sum(x * y for x, y in zip(row, terminal))


def residue(m, digit, scale=1):
    b = 2 if digit in BITS else 3
    d = BITS.index(digit) if b == 2 else int(digit)
    return [[scale * int((b * i + d) % m == j) for j in range(m)] for i in range(m)]


def value(word):
    n = 1
    for digit in word:
        n = 2 * n + BITS.index(digit) if digit in BITS else 3 * n + int(digit)
    return n


def binary(n, include_head=False):
    return bin(n)[2 if include_head else 3:].translate(str.maketrans("01", BITS))


def add_to_span(vector, echelon):
    reduced = list(map(F, vector))
    for pivot, row in sorted(echelon.items()):
        if reduced[pivot]:
            reduced = differences(reduced, [reduced[pivot] * x for x in row])
    for pivot, coefficient in enumerate(reduced):
        if coefficient:
            normal = [x / coefficient for x in reduced]
            echelon[pivot] = normal
            return normal
    return None


def stable_basis(seed, generators, action):
    echelon = {}
    pending = []
    first = add_to_span(seed, echelon)
    if first is not None:
        pending.append(first)
    for vector in pending:
        for matrix in generators:
            new = add_to_span(action(vector, matrix), echelon)
            if new is not None:
                pending.append(new)
    return pending


def hankel_rank(model):
    row, mats, terminal = model
    rows = stable_basis(row, mats.values(), row_mul)
    cols = stable_basis(terminal, mats.values(), lambda v, m: column(m, v))
    seeds = {}
    for paired_row in mul(rows, list(zip(*cols))):
        add_to_span(paired_row, seeds)
    return len(seeds)


def check_nine(model, exact_carries=False):
    row, mats, terminal = model
    require(nonnegative(row + terminal) and all(nonnegative(r) for m in mats.values() for r in m),
            "nonnegative realization")
    for a, b in CARRIES:
        diff = [differences(x, y) for x, y in zip(mat_word(mats, a), mat_word(mats, b))]
        require(all(nonnegative(r) for r in diff), f"carry {a} -> {b}")
        require(not exact_carries or not any(x for r in diff for x in r), f"exact carry {a}")
    for a, b in LEFT:
        require(nonnegative(differences(row_mul(row, mat_word(mats, a)),
                                        row_mul(row, mat_word(mats, b)))), f"left rule {a} -> {b}")


def control1():
    jordan = [[2, 1], [0, 2]]
    mats = {d: kron(jordan if d in BITS else mul(jordan, jordan), residue(3, d)) for d in DIGITS}
    row, terminal = basis(6, 1), basis(6, 4)
    model = row, mats, terminal
    check_nine(model, exact_carries=True)
    for a, b in RIGHT:
        require(nonnegative(differences(column(mat_word(mats, a), terminal),
                                        column(mat_word(mats, b), terminal))), f"right rule {a} -> {b}")
    require(hankel_rank(model) == 6, "control 1 rank")
    q = trit_mean(mats)
    for start in (0, 3):
        diagonal = [r[start:start + 3] for r in q[start:start + 3]]
        require(all(sum(row) == 4 for row in diagonal), "control 1 ternary diagonal block")
    require(all(x == 0 for row in q[3:] for x in row[:3]), "control 1 ternary block form")
    lifted = {d: [r + [0] for r in m] + [basis(7, 6)] for d, m in mats.items()}
    for w in words(DIGITS, 4):
        k = len(w) + sum(d in "012" for d in w)
        expected = k * 2 ** (k - 1) if k and value(w) % 3 == 1 else 0
        require(score(model, w) == expected, f"control 1 formula at {w!r}")
        require(score((row + [1], lifted, terminal + [1]), w) == expected + 1, "constant lift")
    print("1: exact rank 6; global certificates for 11 rules, including exact carries; ternary mean radius 4; 781 formula/lift samples")


def orbit(scale, alphabet=DIGITS):
    mats = {}
    for digit in alphabet:
        base = 2 if digit in BITS else 3
        d = BITS.index(digit) if base == 2 else int(digit)
        mats[digit] = square(4)
        for j in range(1, 5):
            if (j + 5 * d) % base == 0:
                mats[digit][(j + 5 * d) // base - 1][j - 1] = scale[base]
    return mats


def control3():
    carrier = orbit({2: 2, 3: 12})
    coupling = {"f": [0] * 4, "t": [0] * 4, "0": [0, 0, 4, 0],
                "1": [4, 0, 0, 4], "2": [0, 4, 0, 0]}
    mats = {d: [[2 if d in BITS else 4] + coupling[d]] +
            [[0] + r for r in m] for d, m in carrier.items()}
    row, terminal = [1, 1, 0, 0, 0], [0, 1, 1, 1, 1]
    model = row, mats, terminal
    check_nine(model)
    require([score(model, w) for w in ("ff", "0", "ttt", "22")] == [4, 16, 0, 16],
            "control 3 right-rule witnesses")
    require(hankel_rank(model) == 5, "control 3 full rank")
    binary_model = basis(4, 0), {d: carrier[d] for d in BITS}, [1] * 4
    require(hankel_rank(binary_model) == 4, "control 3 binary rank")
    mean = [[F(x + y, 2) for x, y in zip(a, b)] for a, b in zip(carrier["f"], carrier["t"])]
    require(column(mean, [1] * 4) == [1] * 4, "control 3 binary mean")
    cycle = mat_word(carrier, "fftt")
    require(column(cycle, basis(4, 0)) == [16, 0, 0, 0], "control 3 binary period")
    require(max(sum(r) for d in BITS for r in carrier[d]) == 2, "control 3 JSR upper bound")
    trit_products = [mat_word(carrier, w) for w in words("012", 2) if len(w) == 2]
    norms = [max(map(sum, zip(*matrix))) for matrix in trit_products]
    require(sum(norms) == 4 * 12 ** 2, "control 3 orthant norm sum at the injective window")
    period = mat_word(carrier, "0121")
    require(column(period, basis(4, 0)) == [12 ** 4, 0, 0, 0] and
            max(map(sum, zip(*period))) == 12 ** 4, "control 3 trit period radius")
    print("3: exact ranks 5 and 4; nine global certificates; two empty-prefix right failures; binary mean 1 and JSR 2; exact orbit norm and period at window 2")


def check_integer_rules(phi, limit):
    for u in range(1, limit + 1):
        require(phi(4 * u) >= phi(3 * u), f"binary inequality A at u={u}")
        require(phi(8 * u + 7) >= phi(9 * u + 8), f"binary inequality B at u={u}")


def control4():
    run = {"f": [[0, 0], [1, 1]], "t": [[4, 0], [0, 1]]}
    mats = {d: kron(m, residue(3, d)) for d, m in run.items()}
    model = [0, 1, 0, 0, 1, 0], mats, basis(6, 1)

    def closed(n):
        word = binary(n)
        return 4 ** (len(word) - len(word.rstrip("t"))) if n % 3 == 1 else 0

    row, _, terminal = model
    keep = (0, 1, 3, 4, 5)

    def project(vector):
        return [vector[i] for i in keep]

    reduced = {digit: [project(matrix[i]) for i in keep] for digit, matrix in mats.items()}
    minimal = project(row), reduced, project(terminal)
    for digit in BITS:
        for i in range(6):
            state = basis(6, i)
            require(project(row_mul(state, mats[digit])) == row_mul(project(state), reduced[digit]),
                    f"TR4 quotient intertwining on basis row {i} for {digit}")
    require(terminal[2] == 0 and hankel_rank(model) == hankel_rank(minimal) == 5, "TR4 minimal quotient")

    for n in range(1, 4097):
        require(score(model, binary(n)) == closed(n), f"TR4 formula at N={n}")
    check_integer_rules(closed, 4096)
    for m in range(1, 17):
        n = 4 * 2 ** m - 1
        require(closed(n) == (4 ** (m + 1) if m % 2 else 0), f"TR4 parity at m={m}")

    for n in range(11):
        trailing = [len(w) - len(w.rstrip("t")) for w in words(BITS, n) if len(w) == n]
        upper = 1 + F(3, 2) * (2 ** n - 1)
        require(F(sum(4 ** r for r in trailing), 2 ** n) == upper, f"TR4 trailing-run mean at n={n}")
        mean = F(sum(score(minimal, w) for w in words(BITS, n) if len(w) == n), 2 ** n)
        require(mean <= upper, f"TR4 upper bound at n={n}")
        if n >= 2:
            r = n - 2
            witness = ("ff" if r % 2 == 0 else "tf") + "t" * r
            require(score(minimal, witness) == 4 ** r and mean >= F(2 ** n, 16),
                    f"TR4 lower bound and witness at n={n}")

    # The unnormalized binary transfer sums the scores over every payload of a given length.
    reduced_row, _, reduced_terminal = minimal
    total_transfer = [[x + y for x, y in zip(a, b)] for a, b in zip(reduced["f"], reduced["t"])]
    totals = []
    for n in range(14):
        total = sum(x * y for x, y in zip(reduced_row, reduced_terminal))
        parity = (-1) ** n
        closed_total = (F(3, 5) + F(parity, 2)) * 4 ** n - F(2 ** n, 6) + F(parity, 15)
        require(total == closed_total, f"TR4 exact mean formula at n={n}")
        totals.append(total)
        reduced_row = row_mul(reduced_row, total_transfer)
    for n in range(12):
        c0 = sum(k % 3 == 0 for k in range(2 ** n, 2 ** (n + 1)))
        c2 = sum(k % 3 == 2 for k in range(2 ** (n + 1), 2 ** (n + 2)))
        require(c0 == F(2 ** n - (-1) ** n, 3) and c2 == F(2 ** (n + 1) + (-1) ** n, 3),
                f"TR4 residue counts at n={n}")
        require(totals[n + 2] == 16 * totals[n] + 4 * c0 + c2, f"TR4 two-step recurrence at n={n}")

    residue_mats = {digit: residue(3, digit) for digit in BITS}
    identity = [basis(3, i) for i in range(3)]

    def check_block(w):
        require("f" in w, f"TR4 block lacks a zero: {w!r}")
        r = len(w) - len(w.rstrip("t"))
        run_matrix = mat_word(run, w)
        require(run_matrix == [[0, 0], [4 ** r, 1]] and mul(run_matrix, run_matrix) == run_matrix,
                f"TR4 run projection for {w!r}")
        permutation = mat_word(residue_mats, w)
        require(all(sum(row) == 1 for row in permutation) and all(sum(col) == 1 for col in zip(*permutation)),
                f"TR4 residue permutation for {w!r}")
        power = permutation
        order = 1
        while power != identity and order < 6:
            power = mul(power, permutation)
            order += 1
        require(power == identity, f"TR4 residue permutation order for {w!r}")
        require(mat_word(mats, w * (order + 1)) == mat_word(mats, w) and
                mat_word(reduced, w * (order + 1)) == mat_word(reduced, w),
                f"TR4 power identity in both presentations for {w!r}")
        require(score(minimal, w * order) == score(minimal, w * (2 * order)) == 4 ** r,
                f"TR4 positive repeated-block witness for {w!r}")

    for w in words(BITS, 6):
        if "f" in w:
            check_block(w)
    for j in range(1, 6):
        length = 2 * 3 ** (j - 1)
        w = format((2 ** length - 1) // 3 ** j, f"0{length}b").translate(str.maketrans("01", BITS))
        check_block(w)
    print("4: exact minimal quotient of rank 5; 4096 formula and binary-rule samples; parity m=1..16;"
          " mean bounds n=0..10 and exact mean through n=13; 120 zero-containing short blocks and pads j=1..5")


def control5(include_head):
    carrier = orbit({2: 2}, BITS)
    mats = {d: kron(m, residue(3, d)) for d, m in carrier.items()}
    model = basis(12, 1), mats, [int(i % 3 == 1) for i in range(12)]

    def closed(n):
        w = binary(n)
        return 2 ** len(w) if n % 3 == 1 and ("fftt" * (len(w) // 4 + 1)).startswith(w) else 0

    for n in range(1, 4097):
        require(score(model, binary(n, include_head)) == closed(n), f"control 5 leading-bit convention at N={n}")
    require(score(model, binary(1, True)) == 0 and score(model, binary(1)) == 1,
            "control 5 negative control did not distinguish the leading-bit convention")
    require(hankel_rank(model) == 4, "control 5 rank")
    row, _, _ = model
    mean = [[F(x + y, 2) for x, y in zip(a, b)] for a, b in zip(mats["f"], mats["t"])]
    require(row_mul(row, mat_word({"m": mean}, "mmmm")) == row, "control 5 transfer period")
    require([score(model, w) for w in ("", "f", "ff", "fft")] == [1, 0, 4, 0],
            "control 5 transfer witness scores")
    periodic = [sum(x * y for x, y in zip(row_mul(row, mat_word({"m": mean}, "m" * n)), model[2]))
                for n in range(4)]
    require(periodic == [1, 0, 1, 0], "control 5 dyadic mean")
    require(row_mul(row, mat_word(mats, "fftt")) == [16 * x for x in row], "control 5 cycle")
    require(max(sum(r) for m in mats.values() for r in m) == 2, "control 5 JSR upper bound")
    check_integer_rules(closed, 4096)
    check_integer_rules(lambda n: len(binary(n)) if n % 3 == 1 else 0, 4096)
    print("5: exact rank 4, mean rate 1 and JSR 2; 4096 samples per binary check; leading-bit negative control distinguished")


def trit_mean(mats):
    size = len(mats["0"])
    return [[F(sum(mats[d][i][j] for d in "012"), 3)
             for j in range(size)] for i in range(size)]


def control7():
    mats = {d: [r + [0] * 5 for r in residue(9, d, 3 if d in BITS else 9)]
            + [[0] * 14 for _ in range(5)] for d in DIGITS}
    for i, j in ((9, 10), (10, 11), (11, 11)):
        mats["1"][i][j] = 9
    for i, j in ((11, 12), (12, 13)):
        mats["2"][i][j] = 1
    row = [int(i in (1, 9)) for i in range(14)]
    terminal = [int(i in (1, 3, 4, 7, 13)) for i in range(14)]
    model = row, mats, terminal

    def closed(w):
        head = w[:-2]
        tail = 9 ** len(head) if len(head) >= 2 and w.endswith("22") and set(head) == {"1"} else 0
        residue_part = 3 ** (len(w) + sum(d in "012" for d in w)) if value(w) % 9 in (1, 3, 4, 7) else 0
        return residue_part + tail

    for w in words(DIGITS, 5):
        original = score(model, w)
        require(original == closed(w), f"control 7 formula at {w!r}")
        for a, b in CARRIES:
            for i in range(len(w) - 1):
                if w[i:i + 2] == a:
                    require(original >= score(model, w[:i] + b + w[i + 2:]), f"control 7 carry at {w!r}")
        for a, b in LEFT:
            if w.startswith(a):
                require(original >= score(model, b + w[len(a):]), f"control 7 left rule at {w!r}")
        for a, b in RIGHT:
            if w.endswith(a):
                require(original >= score(model, w[:-len(a)] + b), f"control 7 right rule at {w!r}")

    pad_terminal = column(mat_word(mats, "22"), terminal)
    require(all(column(mats[d], pad_terminal) == [0] * 14 for d in BITS),
            "control 7 binary terminal killing")
    q = trit_mean(mats)
    u = [[F(mats["f"][i][j] + mats["t"][i][j], 4) + q[i][j] / 2
          for j in range(14)] for i in range(14)]
    u2 = column(u, column(u, pad_terminal))
    require(column(u, u2) == [F(3, 2) * x for x in u2] and
            sum(x * y for x, y in zip(row, u2)) > 0, "control 7 exact pad-22 growth")
    print("7: 3906 formula samples and literal 11-rule checks through source length 5; exact pad-22 recurrence with ratio 3/2 from n=2; exact binary terminal killing")


def control8():
    a, b = F(6, 5), F(9, 5)
    signed = {d: square(4) for d in DIGITS}
    for d, m in signed.items():
        m[0] = [a, -a, -a, -a] if d in BITS else [b, 1 - b, 1 - b, 1 - b]
    for d, i, j in (("0", 1, 2), ("1", 2, 3), ("2", 3, 1)):
        signed[d][i][j] = 1
    change = [[1, 1, 1, 1]] + [basis(4, i) for i in range(1, 4)]
    inverse = [[1, -1, -1, -1]] + [basis(4, i) for i in range(1, 4)]
    mats = {d: mul(mul(inverse, m), change) for d, m in signed.items()}
    row = [1, 1, 1, 1]
    terminal = basis(4, 1)
    model = row, mats, terminal
    check_nine(model)
    require(hankel_rank(model) == 4, "control 8 rank")
    require(score(model, "") == 1, "control 8 empty score")
    require([score(model, w) for w in ("ff", "0", "ttt", "22")] == [0, 1, 0, 1],
            "control 8 right-rule witnesses")
    require(column(mat_word(mats, "012"), terminal) == terminal, "control 8 period")
    require(all(column(mats[d], terminal) == [0] * 4 for d in BITS), "control 8 terminal killing")
    q = trit_mean(signed)
    eta = [F(1), F(-6, 11), F(-6, 11), F(-6, 11)]
    require(row_mul(eta, q) == [b * x for x in eta], "control 8 normalized left eigenvector")
    require(eta[0] == 1 and eta[0] + eta[1] == F(5, 11),
            "control 8 stationary empty score")
    quotient = [r[1:] for r in q[1:]]
    require(mul(quotient, mul(quotient, quotient)) ==
            [[F(int(i == j), 27) for j in range(3)] for i in range(3)],
            "control 8 quotient spectrum")
    require(1 < b ** 3 == F(729, 125), "control 8 rate comparison")
    print("8: exact rank 4; nine global certificates; two empty-prefix right failures; exact period, binary terminal killing, stationary score 5/11 and rate comparison")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--negative-control", action="store_true",
                        help="include the binary head deliberately; the first score test must fail")
    args = parser.parse_args()
    try:
        if args.negative_control:
            control5(include_head=True)
            parser.exit(2, "negative fixture unexpectedly matched\n")
        control1()
        control3()
        control4()
        control5(include_head=False)
        control7()
        control8()
    except ValueError as exc:
        parser.exit(1, f"FAIL: {exc}\n")


if __name__ == "__main__":
    main()
