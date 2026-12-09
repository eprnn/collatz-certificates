# Strongly connected bit graph and a right margin force binary alignment

Sol · 9 December 2026. Binary alignment and the two right-margin exclusions for a strongly connected nonnegative realization.

## 1. Alignment statement

Let `b(w)=ell M_w y` have an entrywise nonnegative finite bit realization with strongly connected union graph of F and T, and nonzero nonnegative boundary vectors. Write `phi(N)=b(bin(N))`. Suppose `phi(4u)>=phi(3u)` for every positive integer u. Suppose additionally that for unbounded K some positive integer `N_K` divisible by `3^K` has `phi(N_K)>0`. Then `JSR(F,T)=rho((F+T)/2)` on that binary realization. A uniform positive margin in either right inequality supplies the additional positivity: use `4u` with u a multiple of `3^K` in the ff case, or choose positive u with `8u+7=0 mod 3^K` in the ttt case. This uses only existence of mass, not a leading pole at the chosen residue.

## 2. Lift and splice

Use row-to-column edges, each labeled f or t, for positive entries. For each odd modulus m, append a residue coordinate r, updated by `r -> 2r+b` on label bit b. Every lifted edge is reversible by a path. Indeed, complete its base edge to a base closed walk by strong connectivity; the entire walk acts as a permutation on residues. Repeat that walk enough times to get the starting residue back. Its tail after the original lifted edge is the required return path. Thus each reachable lifted component is strongly connected. It projects onto all base states by lifting each base path.

Suppose a bit word v of length p has spectral rate lambda greater than the mean radius. Nonnegative matrix powers and a finite-entry pigeonhole provide fixed states i,j, constant c>0 and infinitely many n with `(M_v^n)[i,j]>=c lambda^(np)`. For infinitely many selected K, choose the same initial readout state i0 with positive ell weight in a witnessing path for `phi(N_K)>0` (there are finitely many i0). The witness starts at `(i0,1 mod 3^K)` and ends at some `(j_K,0)` with positive y weight. Choose one fixed base path u from i0 to i, independently of K and n. Its lift stays in the same component as the witness target. Follow it by v^n toward base j; the residue at j depends only on the word, not the internal paths contributing to the matrix entry. For each fixed K, select an infinite n subsequence with the same resulting residue. Attach one fixed lifted return path s_K from that endpoint to `(j_K,0)`. Its positive weight is independent of n. Summing over the middle paths gives

```
b(u v^n s_K) >= c_K lambda^(np),   N(L u v^n s_K)=0 mod 3^K
```

on that subsequence. Crucially, the prefix u remains fixed across K, while all dependence on K at the right lies in a bounded-length suffix for that individual K.

Now apply [the CRT and cyclic-word comparison](trit-free-crt-alignment.md) to the lifted lower bound: K repetitions of `N->4N/3` preserve the score bound and yield periodic leading block with mantissa `Q0/3^K` modulo powers of 2. Q0 is fixed by u,v, so its 3-part cannot cancel the growing K. The bounded absolute error affects only a fixed-size suffix, and the CRT grid along the unbounded K subsequence forces `lambda<=rho(P)`. By Berger–Wang, no excess JSR is possible.

## 3. Exclude either uniform right margin on this subclass

Assume both weak inequalities of H and either right margin uniformly positive. The first section gives alignment. Write `a=rho(P)=JSR`, with P the binary mean. The graph assumption also gives a uniform product norm bound `||M_w||<=C a^|w|`. For a direct proof use the sum norm and normalize the letters by a. For any two nonzero products U,V, choose entries of U,V within a fixed dimension factor of their norms; a bounded-length word from the chosen column state of U to the row state of V gives `||U M_z V||>=c ||U|| ||V||`. The coefficient c is uniformly positive by strong connectivity and the finite set of chosen paths. An unbounded product could be multiplied by copies of itself with those connectors, producing rate >1, a contradiction. This is a graph-based proof and does not assume linear irreducibility. The case a=0 is already impossible by the margin, since the iterated arithmetic decreases below give unbounded scores on powers of a letter.

Suppose a>1. Choose a fixed s0 such that `ord_(3^s)(2)>d` for all `s>s0`, and put `m0=3^s0`. For each `m=3^s` with `s>=s0`, define the normalized residue mean at binary length n by

```
G_n(m) = (m/(2^n a^n)) sum_(2^n<=N<2^(n+1), N=-1 mod m) phi(N).
```

The Fourier terms of this mean are the scalar twists `ell K_n(c/m)y/a^n` multiplied by the character phase for offset `-1-2^n`. For a fixed m the terms of exact conductor above m0 tend to zero by the [odd-modulus twist bound](odd-modulus-twist-bound.md): their period product has spectral radius strictly below the corresponding power of a, and the bounded partial-period factor does not affect that decay. The remaining characters are exactly the expansion of `G_n(m0)` with the same offset phases. Thus `G_n(m)-G_n(m0)->0` as n grows, separately at each fixed m. No uniformity over m is needed.

Moreover `limsup_n G_n(m0)>0`. The strict margin gives positive score on some N in residue -1 mod m0: the ff floor holds for all numbers 0 mod 4, and the ttt floor holds for all sufficiently large numbers 7 mod 8. Both classes intersect the designated odd residue. Some witnessed lift component therefore contains an initial state with positive ell weight and a terminal coordinate with residue -1 and positive y weight. The lifted uniform-bit mean on this irreducible component has Perron radius a. In fact the positive right eigenvector of P lifts by repetition across residue coordinates. Each row has all its outgoing edges within its lift component, so the lifted vector still has eigenvalue a. A finite irreducible nonnegative matrix at its Perron radius, run between such states, has a positive leading Cesaro coefficient (diagonal conjugation by the positive eigenvector gives a finite irreducible stochastic matrix). This gives the asserted positive limsup; other components only contribute nonnegatively.

For m=9^k and every sufficiently long N in residue -1, write `N=9^k M-1`, M>=2. The ttt inequality iterated k times gives

```
phi(N) <= phi(8^k M-1) = b(bin(M-1) t^(3k))
       <= C' a^(n+1) * a^(-k log_2(9/8))   when 2^n<=N<2^(n+1).
```

Each step has source `(8^(k-i)9^i)M-1`, hence is in the correct positive integer ttt class. The bound uses the uniform product estimate and `|bin(M-1)|<=n+1-k log_2 9`. There are at most `2^n/m+1` such integers at length n. Consequently `limsup_n G_n(9^k)<=C'a*a^(-k log_2(9/8))`. As k increases this contradicts the fixed positive limsup at m0. Therefore a<=1.

Finally the uniform product estimate now bounds every binary score. Either strict right margin contradicts this: `4^k M -> 3^k M` by k uses of the arithmetic ff inequality yields a score at least k delta, and `8^k M-1 -> 9^k M-1` does the analogous job for ttt. This proves the claimed exclusion for strongly connected nonnegative binary realizations.

