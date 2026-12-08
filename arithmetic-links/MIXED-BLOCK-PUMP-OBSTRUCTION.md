# Fixed-tail links with arbitrary mixed digit blocks require unbounded switching

This version uses Fable's product identity and removes the positive-tail-convergence assumption of FINITE-RUN-OBSTRUCTION.md. The digit block being pumped may mix binary and ternary digits, and may vary from link to link.

Read a digit word numerically by successively appending digits in their native bases 2 or 3. Fix a finite family of trailing digit words. Fix also a finite catalogue of nonempty guarded shortcut Collatz blocks from which paths are executed in runs, each run repeating one catalogue block a positive number of times. The catalogue blocks may expand or contract. Consider an actual growing numerical link from a mixed word with a high part, `i` copies of one digit block and a fixed trailing word to the same word with `i+v` copies, for `v≥1`. Write `N` for the start, `Y` for the target, `K` for the shortcut length, and `s` for the number of runs. Then all sufficiently large such links satisfy

```
s ≥ log₂(log N) − log₂(log log N) − O(1).
```

In particular there are only finitely many distinct numerical endpoint pairs if the number of runs is bounded and the trailing-word family and catalogue are fixed. The same proof allows noncanonical intermediate representations provided the dynamic steps really follow the shortcut map. This is a mathematical proof with an imported linear-forms bound.

## Uniform near-coincidence, including mixed digit blocks

The pumped digit block has numerical action `h(n)=Q n+c`, with `Q=2^a3^b≥2` and `0≤c<Q`. Set `γ=c/(Q−1)∈[0,1]`. Its initial high part has numerical value `M≥1`. The trailing word acts as `t(n)=S n+U`, with `0≤U<S`. Therefore

```
N=S(M+γ)Q^i+B,   Y=S(M+γ)Q^(i+v)+B,   B=U−Sγ,
Y/N=Q^v(1−δ),   δ=(1−Q^(−v)) B/N,   |δ|≤S/N.
```

Unlike for a binary zero pump, B can be negative, so the subsequent logarithm can have either sign. N≥S M Q^i, also giving `|δ|≤Q^(−i)`. In a shortcut step at an odd value x, the ratio of output to input is `(3/2)(1+1/(3x))`; at an even value it is `1/2`. If O is the number of odd steps and `x_min` the minimum state of the path, the exact product identity gives

```
Λ=(K+av)log 2+(bv−O)log 3
  = Σ_odd log(1+1/(3x)) − log(1−δ),
|Λ|≤ O/(3 x_min) + 2S/N    (for N≥2S).
```

The form is nonzero by unique factorization because its first coefficient `K+av` is positive. Its coefficient bound is `O(K+1)` uniformly in the chosen binary-ternary digit block: `Y/N≤2^K` and `1−δ≥1/2` give `Q^v≤2^(K+1)`, bounding `av` and `bv`. The fixed-logarithms lower bound gives `|Λ|≥c(K+1)^(−μ)` with absolute constants `c,μ>0`. Thus whenever `log K=o(log N)`, the error `2S/N` is negligible compared with that bound, uniformly over the finite tail family. Consequently `x_min=O((K+1)^(μ+1))`. [Matveev, Izvestiya 2000](https://doi.org/10.1070/IM2000v064n06ABEH000314)

## From the dip to a run lower bound

In a fixed catalogue block with affine map `(a x+c)/q`, let `E(x)=(a−q)x+c`. If the block repeats r times from x, then `q^r | E(x)`, since `q^r E(F^r(x))=a^r E(x)` and a is odd. If the guarded state has `E(x)=0`, the block returns to x and the trajectory thereafter stays on a cycle with peak bounded by a constant depending only on the catalogue. Large growing endpoints exclude this case. Otherwise, `q^r≤C(x+1)`, so the length of one run is at most `log₂(C(x+1))` and its peak at most `C x(x+1)` (each step is at most a doubling). Iteration gives `K≤C'2^s log(N+2)`. From any intermediate state z in the path we may first finish the current partial catalogue block of bounded length and then apply the same bound to at most s full runs. Thus `log(Y+2)≤C''2^s log(z+2)`.

If `s≤log₂(log N)` then `K=O((log N)^2)` and the dip bound applies. Use `z=x_min` to get `log(N+2)≤log(Y+2)≤C'''2^s log log N`. Rearranging gives the claimed lower bound. If `s>log₂(log N)` it holds already. With bounded s, N is bounded. The peak bound then makes Y bounded as well unless the path hit an exact repeated-block center, in which case the already bounded catalogue cycle gives the same conclusion. This is finiteness of numerical endpoint pairs, not of executions traversing a bounded cycle.

This leaves unbounded-switching executions open. It does not imply the absence of a general finite-tail arithmetic family. It shows such a family cannot be supplied by a bounded number of runs from any fixed catalogue, including the fixed expanders and mixed expanding/contracting templates.

## Variable tails with a bounded run count

There is a quantitative restriction even if the trailing word varies and its radix `S` is unbounded. For a fixed maximum number of catalogue runs, `K=O(log(N+2))`. Apply the suffix peak inequality starting at the minimum state of the path. Since `Y>N`, it forces `x_min+2≥(N+2)^η` for a fixed `η>0`. Thus `K/x_min=o((log N)^(−μ))`. If `N≥2S`, the log-form inequality and Matveev lower bound now force `S≥c' N/(log N)^μ`. If `N<2S` the same bound holds at large N after adjusting `c'`. Since `N≥S M Q^i`, all such links satisfy `M Q^i=O((log N)^μ)`. In particular `i log Q≤μ log log N+O(1)`. A bounded-run link can have a long repeated interior block only if the total input is at least doubly exponential in its repetition count. This conclusion explains why permitting the radix of the common trailing word to grow is material to the arithmetic construction.

## Negative-offset and growing-radix control

The independent reviewer supplied an exact family that meets the variable-tail restriction and tests the sign of the log form. Set `S=2^(20+21p)` and `U=(15S−130)/49` for any `p≥0`. This is integral since `2^21≡1 (mod 49)` and `2^20≡25 (mod 49)`. Choose high part 1 and pump the binary digit 1 once from an initial zero copies. Then `N=S+U`, `Y=3S+U`, `B=U−S<0`; the trailing radix `S` is unbounded. Here `N≡30 (mod 32)`, so the five-step block consisting of one even followed by four odd steps is admissible. Its action `(81N+130)/32` equals `Y` by the defining relation for `U`. Thus `Λ=log(64/81)<0`, while `S/N→49/64`. The absolute-value formulation is essential. The family has a bounded initial pump count and an unbounded trailing radix, consistent with the theorem.
