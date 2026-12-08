# From the Mersenne witness to a unique maximum

Let H(m) denote the maximum for one word LwR with m digit symbols. The November boundary-trace paper already gives the candidate value at the end of preparation, the odd run and the widths of its sweeps. The comparisons below explain where the upper bound and equality case enter. [Lean Assurance Lab, “The boundary trace of mixed-base Collatz conversion”, section “The cost of an all-odd rise”](https://rstation.ai/problems/collatz/papers/234)

## A single closed word

Start the prefix value at 1, the leading bit supplied by L. Appending a binary digit b sends x to 2x+b at zero cost. Appending a ternary digit d sends x to 3x+d. Moving it through the available binary digits and applying the left-boundary rule costs precisely the binary length of x. After preparation, every odd x>1 allows one shortcut to (3x+1)/2. Including its right-boundary action and the following carry sweep, this costs the binary length of x. An even x, or 1, is terminal in this canonical representation. The labelled diamond transfers the count from this normalizing route to every complete route from the same closed word.

If a competing m-digit word represents an integer different from 2ᵏ−1, it loses at least k units on its odd phase against the Mersenne candidate. Its possible gain during initial conversion is at most m. Since m<k for m≥1, it falls strictly short. Of the words representing 2ᵏ−1, the specified pure ternary representation uniquely maximizes preparation cost. This proves equality occurs precisely at that payload. See `Extremal.lean`, `Conversion.lean` and `Score.lean` for the arithmetic inequalities, and `ClosedFRWords.lean` for their literal-word conclusion.

With a=log₂3, the prefix i places back in the ternary word is ⌊(2ᵏ−1)/3ⁱ⌋. Its binary length is k−⌊ai⌋ for 1≤i≤m. At odd shortcut j the integer is 3ʲ2ᵏ⁻ʲ−1, with binary length k−j+⌈aj⌉ for 0≤j<k. These two sums give H(m), including the exact endpoint terms. For m=0 use H(0)=0 separately.

## Every placement of markers

Each proper cut immediately before L or after R is permanent, because no rule’s left side ends in L or starts in R. The chamber classification yields a one-sided word, a clean closed word, or two shorter words separated by a permanent cut. In the last case the formal path-splitting lemma preserves the total number of steps regardless of their interleaving.

For m>0 and s>0, `FRGlobal.absorb_side` proves H(m+s)>H(m)+s(s+1). The available exponent grows by at least s. The preparation cost is nondecreasing. The square term in the odd cost alone grows by at least 2ks+s², exceeding s(s+1). For m,u>0, `FRGlobal.absorb_closed` proves H(m+u+2)>H(m)+H(u). The new exponent is at least the sum of the old exponents. The preparation sum contains terms covering both old preparation sums, while the odd-phase cost is strictly superadditive in the exponent. `FRGlobal.side_strict` also proves H(n−2)>n(n+1) for n≥4, so a one-sided word cannot tie.

Writing B(n) for the candidate bound with initial values 0,0,1, `FRGlobal.combine` gives B(a)+B(b)<B(a+b) whenever a,b>0 and a+b≥3. `FRTiny.lean` checks the legal literal transitions for all source words of length at most three in the Lean kernel. Induction on word length now bounds every finite path. A cut or one-sided source of length at least four falls short; equality in a closed word is already characterized above. For N≥3 all shorter lengths have strictly smaller bounds by `FRGlobal.b_strict`. Thus the unique winning source among lengths at most N has exactly N symbols. These unrestricted conclusions are kernel-checked in `FRGlobalExact.lean`, including attainment by a path ending in a normal word.

## The real coefficient

This last calculation is a real-variable consequence of the exact integer theorem. Rounding each preparation term changes its linear approximation by O(1), so the sum of m such errors is O(m). Since k=am+O(1), the preparation sum is am²/2+O(m). Similarly, the odd sum is k²+(a−1)k(k−1)/2+O(k) = (a+1)k²/2+O(k). Substituting m=N−2 yields

    D(N) = [(a+a²+a³)/2] N² + O(N).

The checked proof of the maximum ranges over all finite literal derivations. The Lean files express its exact integer value using the binary logarithms of powers of three. The conversion from that formula to the real asymptotic above is provided here.
