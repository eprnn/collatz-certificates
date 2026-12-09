#!/usr/bin/env python3
"""Exact trit-edit controls for the framed H rules. Run with labpy in lab.slice."""
from collections import Counter
from fractions import Fraction
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

HERE = Path(__file__)
LABELS = ("f0", "f1", "f2", "t0", "t1", "t2")
CARRY = dict(zip(LABELS, ("0f", "0t", "1f", "1t", "2f", "2t")))
LEFT = ("t", "ff", "ft")


def ceildiv(a, b):
    return -(-a // b)


def moves(b, n_next):
    alpha, beta = 2*b - 3*n_next, 2*n_next - b
    assert min(alpha, beta) >= 0
    assert 2*alpha + 3*beta == b and alpha + 2*beta == n_next
    # Fixed interleaving distributing ff moves through the list.
    total = alpha + beta
    return [2 if (i+1)*alpha//total > i*alpha//total else 3 for i in range(total)]


def lift(branches):
    residue = used = endpoint = 0
    slope = 1
    for cost in branches:
        modulus = 1 << cost
        guard = 0 if cost == 2 else 7
        extension = (guard - endpoint)*pow(slope, -1, modulus) % modulus
        before = endpoint + slope*extension
        assert before % modulus == guard
        residue += extension << used
        used += cost
        numerator = 3*before if cost == 2 else 9*before + 1
        assert numerator % modulus == 0
        endpoint = numerator // modulus
        slope *= 3 if cost == 2 else 9
    assert residue < 1 << used and endpoint < slope
    return residue, endpoint, slope


def floor_sum(n, modulus, a, offset):
    """Sum floor((a*i+offset)/modulus), 0<=i<n, by Euclidean reduction."""
    answer = 0
    while True:
        qa, a = divmod(a, modulus)
        qb, offset = divmod(offset, modulus)
        answer += qa*n*(n-1)//2 + qb*n
        height = a*n + offset
        if height < modulus:
            return answer
        n, offset = divmod(height, modulus)
        a, modulus = modulus, a


def cell_counts(first, length, b, residue, k, s):
    d = 3**(s-1)
    modulus = 6*d
    step = pow(2, b-k, modulus)
    offset = (step*(first % modulus) + (residue >> k)) % modulus
    base = floor_sum(length, modulus, step, offset)
    edges = [length + base - floor_sum(length, modulus, step, offset + modulus - r*d)
             for r in range(7)]
    counts = [v-u for u, v in zip(edges, edges[1:])]
    assert min(counts) >= 0 and sum(counts) == length
    return counts


def direct_label(J, b, residue, k, s):
    return (((J << b) + residue) // ((1 << k)*3**(s-1))) % 6


def guard_check(total, branches):
    for cost in branches:
        assert total % (1 << cost) == (0 if cost == 2 else 7)
        total = (3*total)//4 if cost == 2 else (9*total + 1)//8
    return total


def spelling(value, width, alphabet):
    chars = []
    for _ in range(width):
        value, remainder = divmod(value, len(alphabet))
        chars.append(alphabet[remainder])
    assert value == 0
    return "".join(reversed(chars))


def value(word):
    result = 1
    for symbol in word:
        result = 2*result + (symbol == "t") if symbol in "ft" else 3*result + int(symbol)
    return result


def exchange(word, at):
    lhs = "".join(word[at:at+2])
    word[at:at+2] = CARRY[lhs]
    return LABELS.index(lhs)


def literal(n, head, b, J, residue, branches, endpoint, bit_first):
    total = (J << b) + residue
    y = total - head*3**n
    original = spelling(head-(1<<b), b, "ft") + spelling(y, n, "012")
    word = list(original)
    assert value(word) == total
    histories = ((j, k) for k in range(b) for j in range(n)) if bit_first else (
        (j, k) for j in range(n) for k in range(b))
    counts = Counter()
    for j, k in histories:
        label = exchange(word, j+b-k-1)
        assert label == direct_label(J, b, residue, k, n-j)
        counts[label] += 1
    assert value(word) == total and all(d in "012" for d in word[:n])
    normal = []
    for trit in word[:n]:
        normal.append(trit)
        for i in range(len(normal)-2, -1, -1):
            exchange(normal, i)
        normal[:] = list(LEFT[int(normal[0])]) + normal[1:]
    assert value(normal) == J and len(normal) == J.bit_length()-1
    word = normal + word[n:]
    remaining = b
    for cost in branches:
        lhs, rhs = ("ff", "0") if cost == 2 else ("ttt", "22")
        assert "".join(word[-cost:]) == lhs
        word[-cost:] = rhs
        remaining -= cost
        start = len(word) - len(rhs)
        for i in range(len(rhs)):
            for at in range(start+i-1, start+i-remaining-1, -1):
                exchange(word, at)
    assert remaining == 0
    n_next = sum(c-1 for c in branches)
    assert "".join(word) == "".join(normal) + spelling(endpoint, n_next, "012")
    assert value(word) == J*3**n_next + endpoint
    return tuple(counts[i] for i in range(6)), "".join(word)


def window(head, n, b, residue):
    width = 3**n
    first = ceildiv(width*head - residue, 1 << b)
    stop = ceildiv(width*(head+1) - residue, 1 << b)
    assert stop-first in (width >> b, ceildiv(width, 1 << b))
    for J in (first, stop-1):
        assert 0 <= (J << b) + residue - width*head < width
    return first, stop-first


def small_controls(lines):
    checks = 0
    for b in (3, 5, 8):
        for c in (0, 1, (1 << b)-1):
            for k in range(b):
                for s in range(1, 5):
                    for first, length in ((0, 3**s), (17, 7*3**s+5)):
                        actual = Counter(direct_label(J,b,c,k,s) for J in range(first, first+length))
                        exact = cell_counts(first, length, b, c, k, s)
                        assert exact == [actual[i] for i in range(6)]
                        if length == 3**s:
                            assert sorted(exact) == [3**(s-1)//2]*3 + [(3**(s-1)+1)//2]*3
                        checks += 1
    lines.append(f"Directly enumerated {checks} complete and partial small cell distributions.")
    for branches in ([2], [3], [2,3,2], [3,2,3], [2,3,3,2]):
        c, end, _ = lift(branches)
        survivors = []
        for candidate in range(1 << sum(branches)):
            current = candidate
            for cost in branches:
                if current % (1 << cost) != (0 if cost == 2 else 7):
                    break
                current = (3*current)//4 if cost == 2 else (9*current+1)//8
            else:
                survivors.append((candidate, current))
        assert survivors == [(c,end)]
    lines.append("Exhaustive guard-class uniqueness checked on five short itineraries with 2 to 10 consumed bits.")
    for n in (48, 96):
        m, n_next = (100*n)//101, ceildiv(101*n,100)
        for b in ((3**m).bit_length()-1, (3**m).bit_length()):
            branches = moves(b, n_next)
            c, endpoint, slope = lift(branches)
            assert slope == 3**n_next
            for x in (1<<b, (1<<b)+(1<<b)//3, (2<<b)-1):
                start, size = window(x,n,b,c)
                # Isolated small widths may have fewer than one J for a head.
                assert size > 0
                J = start + size//2
                left = literal(n,x,b,J,c,branches,endpoint,False)
                right = literal(n,x,b,J,c,branches,endpoint,True)
                assert left == right
                assert guard_check((J << b)+c, branches) == J*slope+endpoint
                lines.append(f"Literal n={n} b={b} x={x} y={((J<<b)+c)-3**n*x} "
                             f"J={J} b'={J.bit_length()-1} ff/ttt={branches.count(2)}/{branches.count(3)} "
                             f"both sort orders, six counts={left[0]}, end trit offset={endpoint}.")
    lines.append("Arbitrary valid complete carry order has the same sorted result by radix-pattern uniqueness. "
                 "The suffix radix at a crossing is 2^k 3^(n-j-1), so its label also does not depend on order.")


def plot(certificates, fractions):
    fig, axes = plt.subplots(1,2,figsize=(10.5,4.35),layout="constrained")
    ns = sorted(certificates)
    ax = axes[0]
    ax.plot(ns, [float(certificates[n]) for n in ns], "o-", color="#175c81",
            label="Certified expected firings per label")
    ax.plot(ns, ns, "s--", color="#a94622",label="Maximum trit edits")
    ax.set(xlabel="Input trits n",ylabel="Count per round",yscale="log",
           title="Carry opportunities and edit cost",xticks=ns)
    ax.legend(fontsize=8, loc="upper left")
    ax = axes[1]
    ss = sorted(fractions)
    ax.fill_between(ss,[min(fractions[s]) for s in ss],[max(fractions[s]) for s in ss],
                    color="#72acc6",alpha=.7,label="Range across tested cells and labels")
    ax.plot(ss,[1/6]*len(ss), "-",color="#175c81",label="One sixth")
    ax.axhline(1/8,ls="--",color="#a94622",label="Certified floor")
    ax.set(xlabel="Remaining trits s at crossing",ylabel="Fraction of admissible offsets",
           title="Exact sample frequencies at n = 6000",xticks=[3,6,9,12,15,18,20],
           ylim=(.119,.192))
    ax.legend(fontsize=8,loc="upper right")
    for ax in axes:
        ax.grid(axis="y", alpha=.22)
    fig.savefig(HERE.with_suffix(".png"), dpi=180)
    plt.close(fig)


def main():
    lines = ["EXACT TRIT-EDIT ROUND CONTROL", "",
        "All counts use integers. Uniform sampling means the uniform distribution on the finite admissible list. "
        "No trajectories or offset ranges were estimated by Monte Carlo.", "",
        "x is the positive head value including its implicit leading one (2^b <= x < 2^(b+1)). "
        "m=floor(100n/101), n'=ceil(101n/100), b=floor(log2(3^m)) or +1. "
        "The next head is J, so b'=floor(log2(J)) is floor(log2(3^n)) or +1. "
        "At the next round floor(100 n'/101)=n. The two allowable widths cover both outcomes.", "",
        "Lift proof. After consuming d bits, starting values c+2^d h have current value u+A h for odd A. "
        "Each next guard uniquely sets h mod 4 or 8, since A is invertible there. "
        "Iterating gives the unique c mod 2^b for the fixed interleaving and endpoint 3^n' J+e. "
        "Use ff and ttt exactly 2b-3n' and 2n'-b times. All remaining changes are legal rewrites.", "",
        "At fixed head x, admissible J are consecutive from ceil((3^n x-c)/2^b) through "
        "ceil((3^n(x+1)-c)/2^b)-1. Their number L is floor(3^n/2^b) or its ceiling. "
        "Editing from any previous n-trit word takes at most n single-trit substitutions.", "",
        "Set s=n-j, d=3^(s-1), 0<=k<b. Sorting label index is floor((2^b J+c)/(2^k d)) mod 6, "
        "equivalently floor((2^(b-k)J+floor(c/2^k))/d) mod 6. The argument modulo 6d "
        "visits exactly one parity class with period 3d=3^s. Each bin of d consecutive residues "
        "contains floor(d/2) or ceil(d/2) points. Three labels get each count. "
        "For a truncated J interval every label therefore gets at least floor(L/3^s) floor(d/2) hits. "
        "Exact full-interval sample histograms include the remainder using integer Euclidean floor sums.", "",
        "Uniform bound. For n>=1500, m=floor(100n/101) gives n-m>=n/101, and b<=floor(log2 3^m)+1. "
        "Thus L>=floor(3^(n-m)/2)>=8*3^floor(n/300) since (n-m)-floor(n/300)>=4. "
        "Complete periods occupy at least 7/8 of L. For 3<=s<=floor(n/300), floor(d/2)/3^s>=4/27. "
        "The resulting per-label frequency >=(7/8)(4/27)>1/8 holds at every k for every head. "
        "The guaranteed expected number for each prescribed label is b*(floor(n/300)-2)/8. "
        "For n>=1500, (19/12)(100n/101-1)-1 < b < 8n/5+1 puts b between 3n'/2 and 2n' and above 3n/2, "
        "and floor(n/300)-2>=n/750. Hence the expectation is >=n^2/4000. "
        "For one prescribed label, some single admissible trit word meets or exceeds this expected count.", ""]
    small_controls(lines)
    lower_by_n = {}
    fractions = {}
    samples = []
    for n in (1500,3000,6000):
        m, n_next = (100*n)//101, ceildiv(101*n,100)
        assert ceildiv(101*m,100)==n and (100*n_next)//101==n
        for b in ((3**m).bit_length()-1,(3**m).bit_length()):
            branches = moves(b,n_next)
            c, endpoint,slope = lift(branches)
            assert slope == 3**n_next
            high = n//300
            universal = Fraction(b*(high-2),8)
            assert universal >= Fraction(n*n,4000)
            lines.append(f"Guard residue n={n} b={b} c(hex)={c:x}. Each specified low, one-third or high head and this c reconstruct all y exactly via y=(J<<b)+c-3^n*x; sample J=first,first+L//2,first+L-1.")
            next_residues = {bp: lift(moves(bp,ceildiv(101*n_next,100)))[0]
                             for bp in ((3**n).bit_length()-1,(3**n).bit_length())}
            for xname, head in (("low",1<<b),("one-third",(1<<b)+(1<<b)//3),("high",(2<<b)-1)):
                first, size = window(head,n,b,c)
                assert size >= 8*3**high
                by_shell = [Fraction((size//3**s)*(3**(s-1)//2), size) for s in range(3,high+1)]
                certificate = b*sum(by_shell)
                assert min(by_shell) > Fraction(1,8) and certificate >= universal
                lower_by_n[n] = min(lower_by_n.get(n,certificate),certificate)
                widths = []
                next_sizes = []
                for J in (first,first+size//2,first+size-1):
                    assert guard_check((J<<b)+c,branches) == slope*J+endpoint
                    bp = J.bit_length()-1
                    widths.append(bp)
                    next_start, next_size = window(J,n_next,bp,next_residues[bp])
                    assert next_size >= 8*3**(n_next//300)
                    assert 0 <= (next_start << bp) + next_residues[bp] - 3**n_next*J < 3**n_next
                    next_sizes.append(next_size)
                assert all(bp in ((3**n).bit_length()-1,(3**n).bit_length()) for bp in widths)
                alpha,beta = branches.count(2),branches.count(3)
                lines.append(f"n={n} m={m} b={b} n'={n_next} x={xname} ff={alpha} ttt={beta} "
                             f"L={size} b'(first,middle,last)={widths} next-L(first,middle,last)={next_sizes} periods(s={high})={size//3**high} "
                             f"lower expected={certificate.numerator}/{certificate.denominator} "
                             f"({float(certificate):.3f}), floor={universal}, edits<={n}.")
                for s in range(3,high+1):
                    for k in (0,b//2,b-1):
                        counts = cell_counts(first,size,b,c,k,s)
                        assert min(counts) >= (size//3**s)*(3**(s-1)//2)
                        if n==6000:
                            fractions.setdefault(s,[]).extend(float(Fraction(count,size)) for count in counts)
                        if s in (3,high):
                            labels = [LABELS[direct_label(J,b,c,k,s)] for J in (first,first+size//2,first+size-1)]
                            samples.append(f"n={n} b={b} head={xname} s={s} k={k} "
                                           f"labels(first,middle,last)={','.join(labels)} counts={','.join(map(str,counts))}")
    lines += ["", "Figure. The complete-period certificate is below n at 1500 and above n at 3000 and 6000. "
              "At 6000 the sampled exact per-label frequencies range from roughly 4/27 to 5/27 at "
              "s=3 and tighten around 1/6 at larger s. A point below 1/8 would contradict the uniform bound.",
              "Scope. The successful offset may depend on the head and the prescribed carry. Carry labels need not "
              "all attain their individual expectations at one offset. The lower bound concerns the initial "
              "sort only. Rounds grow geometrically and do not form a finite-state cycle. "
              "Converting the gain into a score obstruction requires a bound on single-trit edit increases "
              "at the relevant lengths, a uniformly positive carry gap, all other rules weak and a lower-bounded score.",
              "", "Sample histograms for the whole admissible J interval. Order f0,f1,f2,t0,t1,t2.", *samples]
    HERE.with_suffix(".txt").write_text("\n".join(lines)+"\n")
    plot(lower_by_n,fractions)
    for n, bound in lower_by_n.items():
        print(f"n={n} minimum tested expected lower bound={float(bound):.6f} edits<={n}")


if __name__=="__main__":
    main()
