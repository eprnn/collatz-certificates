# CRT alignment and the cyclic-word comparison

This excerpt gives the periodic-block comparison in the proof of the [strongly connected nonnegative binary barrier](trit-free-residue-lift.md). Let `a=rho(P)` for the mean `P=(F+T)/2`. The residue lift supplies the fixed initial word `u0` independently of `K`. For each such `K`, it supplies a fixed terminal word of length `L_K` making the represented number divisible by `3^K`, with a lower score bound of order `lambda^(jp)` on an infinite subsequence and `lambda>a`. Write `[v]_2` for the binary value of the excess-rate word `v`, of length `p`. The original periodic segment has value

```
N(L u0 v^j) = Q0 * 2^(jp) - eps,
Q0 = N(Lu0)+[v]_2/(2^p-1),     eps=[v]_2/(2^p-1).
```

Thus after any fixed suffix of length L_K the number is `2^L_K Q0*2^(jp)` plus a constant. Iterate the weak ff inequality K times, replacing n by `4n/3` while n is divisible by 3. Every intermediate n is an integer by the suffix congruence, and its bit score never decreases. At the end the number has the exact form

```
R_K * 2^(jp+L_K+2K-t_K) + error_K,
where Q0/3^K = R_K*2^(-t_K),  1<=R_K<2.
```

The error is constant in j on the selected subsequence. For all sufficiently large K, normalization only multiplies by a nonnegative power of 2. Then `R_K-1` has reduced denominator `E*3^s` with E odd, coprime to 3, independent of K, and s increasing by one with K. Write r_K for its purely periodic bit block and p_K for its period. For fixed K choose J0 so large that `abs(error_K)/2^J0 < 1/(E*3^s)`. Taking the floor after division by `2^J0` is unaffected by the error: the nonintegral fractional part of any `R_K*2^h` for h>=0 lies at least `1/(E*3^s)` away from either adjacent integer. Thus the resulting binary word begins with repetitions of r_K except for a suffix of bounded size (bounded in K and that fixed suffix, independent of j). The score lower bound implies `rho(M_r_K)^(1/p_K)>=lambda` by taking roots of norms of these powers. These fixed-K infinite subsequences need not agree across K.

The periodic points of `R_K-1` under doubling become uniformly distributed as s grows. For a direct check, let `M0=lcm(ord_E(2),2)` (use ord_1=1) and `c0=v3(2^M0-1)`. For s>=c0, the full period is `M0*3^(s-c0)` by LTE. For each fixed residue position modulo M0, the CRT splits the orbit into a constant E-part and a translated uniform grid of `3^(s-c0)` points on the unit circle. This follows because `2^M0` generates `{1+3^c0*u mod 3^s}` and multiplication by the unit numerator permutes the grid. Hence for each fixed word length r, every cyclic r-bit block has asymptotic frequency `2^-r` (count points in its dyadic interval; each grid misses uniform interval mass by at most one point).

## 3. Convert the cyclic product bound to the binary mean

For fixed length r, cyclically rotate each period r_K by each of the shifts 0 through r-1 and concatenate r copies of the rotated period. Chop each concatenation into disjoint r-bit blocks. Every cyclic starting position is counted r times across all those choppings, even if r and p_K share a divisor. Cyclicity of spectral radius and submultiplicativity give that `rho(M_r_K)^(1/p_K)` is at most the r-th root of the geometric mean of the cyclic r-bit block norms. The arithmetic mean is an upper bound; use the norm equal to the sum of absolute matrix entries. Take K to infinity using the block frequencies. Since the digit matrices are nonnegative,

```
lambda <= (2^-r sum_|w|=r ||M_w||_sum)^(1/r) = ||P^r||_sum^(1/r).
```

Let r tend to infinity. This contradicts lambda>a. The reverse JSR inequality is immediate from the mean being a positive combination of word products. The argument proves alignment on the binary model even if an original mixed-word model has an unrelated larger growth scale.
