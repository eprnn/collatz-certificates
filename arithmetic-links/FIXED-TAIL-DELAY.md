# Fixed-tail growth of subexponential length forces a small intermediate state

Use the shortcut Collatz map `T(n)=n/2` on even inputs and `(3n+1)/2` on odd inputs. Fix a positive integer `B` whose trajectory is known to reach 1. Consider any sequence of exact growing links `P·2^i+B →* P·2^j+B`, with `P≥1`, `j>i→∞`, allowing `P` to vary with the link. Let `K` be the number of shortcut steps and assume `log K=o(i)` along the sequence. Then an intermediate positive state after step `i` is bounded by an absolute fixed power of `K`. More precisely, writing `r_i=i/2+O_B(1)` for the odd count in the first `i` steps and `k,e` for the odd and even counts after step `i`,

```
e ≥ r_i log₂(3) + log₂(P) − O_B(log K),
k log₂(3/2) ≥ j + log₂(P) − O_B(log K).
```

In particular `K ≥ (1+log₂(3)/2+1/log₂(3/2)−o(1))i`, with constant about 3.502. The same asymptotic conclusions are uniform over a fixed finite set of positive tails with checked convergence. A tail `B=0` is separate. A positive growth link there followed by `j−i` halvings would close a cycle, so it cannot supply arbitrarily high exponents unless a nontrivial positive cycle exists.

## Proof

The parity of the first `i` steps of `P·2^i+B` agrees with that of `B`. Inductively, at time `s≤i` the state is `3^{r_s} P·2^{i−s}+T^s(B)`. Each odd choice multiplies the difference by 3 before halving, and each even choice simply halves the difference. Since `B` reaches the shortcut cycle `1↔2`, for all sufficiently large `i` the state at time `i` is `v=3^{r_i}P+b`, where `b∈{1,2}` and `r_i=i/2+O_B(1)`. A growing link must have `K>i` at those heights, since through time `i` its steps agree with an eventually contracting fixed orbit and `T^i(P·2^i+B)<P·2^i+B`; to see why no shorter link is possible, for `s≤i` the ratio between the leading terms is `3^{r_s}/2^s`, bounded by a constant depending on B and actually below 1 for `s` larger than a fixed threshold. For bounded `s`, a growth link would require the fixed nontrivial rational slope `3^{r_s}/2^s` to approach the power of two `2^{j−i}` as `i→∞`, impossible with `j−i` then bounded. The case `s=0` cannot grow.

Write `m=K−i=k+e`. The remaining block acts as `(3^k v+C)/2^m`, with

```
C/3^k = (1/3) Σ_{l=0}^{k−1} 2^{t_l}/3^l,
```

where `t_l` is the index, starting at zero, immediately before the `(l+1)`st odd step in that remaining block. This follows by composing the affine steps, since an odd injection has numerator one and each later odd step multiplies it by three. Let `A=3^{r_i+k}`, `Q=2^{m+j}`, `M=max(2,r_i+k,m+j)` and `ε=|1−A/Q|`. Then exact linkage gives

```
P·2^j+B = (AP+3^k b+C)/2^m,
A/Q ≤ 1+B/(P·2^j) ≤ 2,
ε ≤ (A/Q)(b+C/3^k)/(P·3^{r_i}) + B/(P·2^j)
```

at large `i`. Also `M=O(K)`, since each shortcut step is at most twice its input and comparing the endpoints gives `j≤i+K+1`. The powers A and Q are distinct. Matveev's lower bound for the nonzero form `(r_i+k)log 3−(m+j)log 2` gives constants `c,μ>0` such that `ε≥c M^(−μ)`. For a logarithmic form of modulus at most one, the corresponding ratios differ from one by at least the modulus divided by the natural exponential constant, by the mean value theorem. Larger modulus already gives a constant lower bound. [Matveev, Izvestiya 2000](https://doi.org/10.1070/IM2000v064n06ABEH000314)

Since `log K=o(i)`, the tail term `B/(P·2^j)` is negligible compared with `c M^(−μ)` and `P·3^{r_i}M^(−μ)` tends to infinity uniformly in `P≥1`. Rearranging yields, for a fixed positive constant `c'`,

```
C/3^k ≥ c' P·3^{r_i} M^(−μ).
```

In particular `k>0`. Each summand `2^{t_l}/3^l=(2/3)^l 2^{t_l−l}` is ≤`2^e`, giving `2^e ≥ 3c' P·3^{r_i}M^(−μ)/k`. This proves the even count lower bound. Also `C/2^m ≤ (3/2)^k`; it follows from the same odd injection formula by `t_l≤l+e` and the geometric sum, equivalently by moving even steps before all odd steps to maximize the additive constant. Hence the endpoint inequality implies

```
1 ≤ ((3/2)^k/(P·2^j)) · (1+(P·3^{r_i}+b)/2^e).
```

The parenthesis is polynomial in `M` by the even count bound. This proves the odd count lower bound.

Finally choose `l*` minimizing `s_l=3^l/2^{t_l}` among the `k` odd-start indices. The lower bound on `C/3^k` and the sum formula give `s_{l*} ≤ k M^μ/(3c' P·3^{r_i})`. At that odd-start time the state equals

```
s_{l*} · (v + (1/3) Σ_{l<l*} 1/s_l).
```

The minimum property bounds its contribution from the sum by `l*/3`. Its contribution from `v` is at most a fixed constant times `k M^μ`, with the factor `P·3^{r_i}` cancelling. The bound on `s_{l*}` tends to zero, so this is strictly after step `i`. Thus that intermediate state is `O(K^(μ+1))` independently of the size of the high prefix `P`. The argument does not bound how high the trajectory can climb from this intermediate state and does not exclude long fixed-tail links.

## A repeated fixed expanding block supplies only finitely many fixed-tail links

Fix `B≥0` and one parity block with affine action `(a n+c)/q`, where `a=3^u>q=2^v`, `c≥0`, and `v>0`. For a valid execution of `r` repetitions, let `A=a^r`, `Q=q^r` and `β=c/(a−q)`. The action transforms `n+β` by the factor `A/Q`. If the repeated block links `P·2^i+B` to `P·2^j+B` with `d=j−i>0`, put `D=Q·2^d−A`. Then

```
P·2^i · D = (B+β)(A−Q).
```

If `B+β=0` this is impossible since `D` is nonzero. Otherwise it forces `D>0`. Multiplying by the fixed positive integer `a−q` and reducing modulo `D` gives `D | ((a−q)B+c)·Q·(2^d−1)`. The odd integer `D` is coprime to `Q`, so `D≤((a−q)B+c)(2^d−1)`. In particular `D/(Q·2^d)≤((a−q)B+c)/Q` is exponentially small in `r`. For large `r` this upper bound also gives `1/2<A/(Q·2^d)<1`, bounding `d=O(r)`. Matveev's lower bound for the same two fixed logarithms then contradicts the exponential estimate for large `r`. Thus `r` is bounded. For bounded `r`, `P·2^i` and `d` are bounded directly by the affine linkage identity, which leaves only finitely many `P,i,j`. A finite catalogue of choices of `B` and of the repeated fixed expander also gives only finitely many such links. Mixed blocks with an unbounded pattern of switches remain outside this argument.
