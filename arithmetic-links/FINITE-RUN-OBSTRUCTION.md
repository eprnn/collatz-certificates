# No bounded number of runs gives arbitrarily large fixed-tail growth links

Fix a finite catalogue of nonempty guarded shortcut Collatz blocks. Mixed expanding and contracting blocks are allowed. Each block acts as `(a x+c)/q` on its guarded inputs, with a power of three `a`, a positive power of two `q=2^k`, and `c≥0`. A run is a consecutive positive number of repetitions of one catalogue block. Fix a positive numerical tail `B` whose actual shortcut trajectory reaches 1. Consider growing links

```
n=P·2^i+B →* y=P·2^j+B,   P≥1, j>i,
```

realized with `s` runs. For large `n`, such links must satisfy

```
s ≥ log₂(log n) − log₂(log log n) − O(1).
```

The bound is uniform for finite sets of such positive tails and a fixed catalogue. In particular with bounded `s` only finitely many endpoint triples `(P,i,j)` occur. The same finiteness statement holds for fixed tail `B=0`. This is a mathematical proof with an imported linear-forms estimate.

## Exact bounds inside runs

For one block let `E(x)=(a−q)x+c`. Composition gives `q E(F(x))=a E(x)`, so if a run starts at `x` and lasts `r` repetitions, then `q^r` divides `E(x)` because `a` is odd. If `E(x)=0`, a valid guarded block returns to `x`; determinism traps the rest of the trajectory in a finite cycle whose peak depends only on the block. The finite catalogue bounds all such peaks. Therefore a growing link with sufficiently large endpoint never encounters such a run. At every remaining run start use `|E(x)|≤H(x+1)` for a fixed catalogue constant `H≥1`. This gives

```
2^(k r) ≤ H(x+1).
```

Each shortcut step is at most twice its input. Thus the peak of the run is at most `H x(x+1)`, and its individual-step count is at most `log₂(H(x+1))`. By iterating these two bounds, the sum of step counts of `s` runs from `n` satisfies `K≤C·2^s log(n+2)` for a fixed `C`. Starting at any intermediate state `z` in the same execution, the endpoint satisfies `log(y+2)≤C'·2^s log(z+2)`. For this suffix estimate, first complete at most one partial catalogue block of uniformly bounded length, then use the same peak bound for the remaining full runs. Neither estimate uses global Collatz convergence.

## The dip estimate with an initial-size condition

The small-intermediate-state argument in FIXED-TAIL-DELAY.md works under the weaker hypothesis `log K=o(log n)` in place of `log K=o(i)`. Here is the precise change. For any growing sequence `n→∞`, the link has `K>i` eventually. If `K≤i`, the exact endpoint formula after matching the parity of `B` says

```
P·2^i (2^(K+j−i)−3^r_K) = 2^K(T^K(B)−B),
```

where `r_K` is the odd count in the first `K` shortcut steps of `B`. If `K` is bounded this gives bounded `P·2^i`, since the integer factor on the left cannot vanish. If `K→∞`, the ratio `3^r_K/2^K` tends to zero while `T^K(B)` is bounded, so the endpoint is smaller than the start for large `n`. This excludes every sufficiently large link with `K≤i`.

At step `i` the actual value is `3^r_i P+b_i`, where `b_i=T^i(B)` is uniformly bounded and `r_i=i/2+O_B(1)` (including bounded `i`, by adjusting the constant). Put `α=log₂(3)/2∈(0,1)`. Then `P3^r_i≥c_B n^α` and `P2^j≥n−B`. If `M` denotes the maximum of the two exponents in the ratio used in FIXED-TAIL-DELAY.md and 2, then `M=O(K)`. In the error estimate, `B/(P2^j)` is negligible compared with the Matveev bound `c M^(−μ)`, and `P3^r_i M^(−μ)→∞`, whenever `log K=o(log n)`. These are the only required tail-smallness conditions. Repeating the coefficient bound and the minimizing-odd-start argument gives an intermediate `z≤C'' K^(μ+1)` after step `i`, uniformly in `P`. [Matveev, Izvestiya 2000](https://doi.org/10.1070/IM2000v064n06ABEH000314)

## Run-count consequence

Assume `s≤log₂(log n)` (the complementary case already satisfies the claimed lower bound). The first run estimate gives `K=O((log n)^2)`, so `log K=o(log n)`. The dip estimate and the suffix run estimate now give

```
log(n+2) ≤ log(y+2) ≤ C'·2^s log(z+2) ≤ C'''·2^s log log n.
```

Rearranging gives the stated bound. With `s` bounded this excludes large `n`. For bounded `n`, the high-endpoint argument bounds the number of steps and the endpoint whenever the endpoint lies above the fixed cycle-peak cutoff. Endpoints below the cutoff are bounded already. Hence the endpoint triples are finite. Arbitrarily many traversals of a bounded cycle need not give distinct endpoint triples.

## Tail zero

With `B=0`, the first `i` steps are halvings, leaving `P`. The target `P·2^j` returns to `P` by `j` halvings, so any such link lies on a genuine finite positive cycle starting at `P`. If `P` stays bounded then each of these finitely many cycles has finite peak, bounding `j` and `i`. Otherwise start the analysis at `P` and retain the target `P·2^j` and the suffix with at most `s` remaining runs and one bounded partial block. With bounded `s` its length is `O(log(P+2))`. Apply the same coefficient argument with the cut at input time zero, `r=0`, `b=0`, and start `P`. The two tail-smallness requirements then hold as `P→∞`, and it gives an intermediate value polynomial in that length. The remaining bounded-run suffix has peak polynomial in the same length. This cannot reach an endpoint greater than `P` for large `P`. Thus with bounded `s` only finitely many endpoint triples occur here too.

The result excludes growth constructions with a bounded number of runs from a fixed catalogue. It places no bound on arbitrary parity words with unbounded switching and does not settle whether a finite set of tails can supply the links needed for the right-to-left barrier.
