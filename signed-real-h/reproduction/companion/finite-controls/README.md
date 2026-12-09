# Exact finite controls for the Collatz rewriting system H

Run the six checks with Python 3. No third-party libraries are required. The script uses exact integers and fractions. A failed requirement exits with status 1.

    python3 check.py

For the deliberate negative fixture, run:

    python3 check.py --negative-control

Including the leading 1 in the binary payload intentionally fails the first score check for Control 5 at N=1 and exits 1. The normal run tests both conventions at that input. Mixed-radix scores start at N(L)=1 and process digit matrices in written order. Binary payloads omit the leading 1.

| Control | Algebraic checks | Bounded comparisons |
| --- | --- | --- |
| 1 · Nilpotent-minimum null model | Exact rank 6, all eleven rule certificates with exact carries, and ternary mean radius 4. A unit constant lift is represented by adding a direct-sum constant state. | Closed form and lifted score on 781 payloads of length at most 4. The checks do not classify least-rank limits. |
| 3 · Lebesgue donor into Orbit(5) | Exact ranks 5 and 4 for the full model and binary restriction, nine global rule certificates, two empty-prefix right failures, binary mean rate 1 and JSR 2 for the restriction. The four-state carrier has exact orthant norms at window 2 and period radius 12^4 in the printed scaling. | The four-state norm identity makes no equality claim for the wall in the five-state coupled model. |
| 4 · TR4 | Exact five-dimensional minimal quotient of the six-coordinate presentation. The nonnegative closed form makes both weak inequalities global because their right-hand arguments are 0 and 2 modulo 3. The arguments below give mean rate 2 and pad radius 1 for every j. | Scores and both inequalities through 4096, parity at m=1–16, mean bounds at n=0–10, exact mean through n=13, all 120 zero-containing nonempty blocks of length at most 6, and the specified pads at j=1–5. |
| 5 · Orbit(5) residue mask and W | Exact rank 4, binary mean rate 1 and JSR 2 for the orbit-mask model. For both formulas, the residue mask makes the right-hand side of each weak inequality zero. | Formula comparison through N=4096, plus both inequalities through u=4096 for each formula. |
| 7 · 1star22_mod9 | Exact annihilation of the fixed pad-22 terminal by each bit matrix. If U is the average of the binary and ternary means and v is the pad-22 terminal, U³v=(3/2)U²v and the score at n=2 is positive. | 3,906 literal source payloads through length 5, with every applicable rewrite on each source checked. The fixed-pad result does not certify universal scalar weakness, dominance of an exact-carry subspace, or annihilation for the manuscript’s dimension-dependent pads. |
| 8 · Lebesgue plus 012 cycle | Exact rank 4, nine global rule certificates, two empty-prefix right failures, period 012 fixes the terminal, and the binary matrices kill it. The normalized stationary row gives 5/11 at the empty payload and the calculated rates satisfy 1<729/125. | The period is the stated toy period. The binary pad comparison needed for the stronger result fails for this model. |

Rank checks generate the full invariant spans of reachable columns and observable rows and calculate the rank of their pairing. The calculation gives exact ranks from the invariant spans. Positivity checks on carry matrices and the boundary row or column certify every context where stated. The literal checks listed separately cover only their printed domains.


## Control 4 mean and pad rates

Let R be the number of trailing ones in a uniform payload of length n. Then Pr(R≥r)=2^(-r) for 0≤r≤n. Summing the increments 4^r−4^(r−1) against these probabilities gives E[4^R]=1+(3/2)(2^n−1), an upper bound on the mean score. For n≥2, put r=n−2. Choose the prefix 00 if r is even and 10 otherwise, followed by r ones. Starting from 1, the two-bit prefix gives residue representatives 4 and 6 respectively. In either case the resulting number is 1 modulo 3. Because the prefix ends in zero, the score on this payload is 4^r. Its contribution gives the lower bound 2^n/16. The nth root of the mean thus tends to 2.

The two parity limits also have exact values. Write W_n(s) for the total weight 4^R of length-n payloads with represented residue s, and C_n(s) for their count. A final zero sends residue 2 to 1 with weight 1. A final one sends residue 0 to 1 and quadruples the weight. Applying the same transition to W_(n+1)(0) gives
`W_(n+2)(1) = 16 W_n(1) + 4 C_n(0) + C_(n+1)(2)`.
The length-n payloads represent precisely the integers from 2^n to 2^(n+1)−1. Counting residues gives
`C_n(0) = (2^n−(−1)^n)/3` and `C_(n+1)(2) = (2^(n+1)+(−1)^n)/3`.
With W_0(1)=1 and W_1(1)=0, substitution gives
`W_n(1) = (3/5+(−1)^n/2)4^n − 2^n/6 + (−1)^n/15`.
The mean divided by 2^n is W_n(1)/4^n. Its even and odd limits are 11/10 and 1/10 respectively.

For any block B containing a zero, with r trailing ones, the row run map is (x,c) ↦ (4^r c,c). The last zero resets the score coordinate to c before the trailing ones multiply it by 4, so the block run map is idempotent. The action on residues modulo 3 is a permutation, of some order e. In the tensor presentation the full block matrix therefore satisfies M_B^(e+1)=M_B. Every repeating block B_j for 1/3^j with j≥1 contains a zero, since its first binary fractional digit is zero.

In the six-coordinate row model, the unit row on the score coordinate for residue 2 maps to zero on 0 and to four times itself on 1. Its scalar output is zero. Deleting that coordinate intertwines both digit actions, preserves the initial row and terminal pairing, and gives a five-dimensional model. The exact Hankel rank 5 proves it is minimal. The block power identity descends to this quotient. Every B^(ke) with k≥1 returns the residue to 1 and has score 4^r, so the minimal block matrix is not nilpotent. Its eigenvalues satisfy λ^(e+1)=λ, and at least one is nonzero. Its spectral radius is therefore 1.

Along N=4·2^m−1, stripping the leading 1 leaves m+1 trailing ones. The exact score is 4^(m+1) at odd m and zero at even m.
