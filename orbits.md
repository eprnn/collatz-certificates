# Orbit witnesses for the shortcut map

Let $T$ send even $n$ to $n/2$ and odd $n$ to $(3n+1)/2$. The rewrite witnesses use canonical words bracketed by `L` and `R` in the binary encoding of Yolcu, Aaronson and Heule. Their order on the natural square compares both coordinates weakly and requires additional strict decrease in the first coordinate for a strict comparison. [Yolcu, Aaronson and Heule, §3.2](https://doi.org/10.1007/s10817-022-09658-8)

## Capped two-coordinate witnesses

For every finite cap $N$, Gemini Neon gives monotone interpretations weak on all eleven rules of T. In each row, all listed edges for the same $N$ are strict at every base input under one interpretation.

| Family | Edges |
| --- | --- |
| `hwPow2LR N` and `hwPow2RL N` | $2^{k+1}\to2^k$ for every $k<N$, with score $x+\min(k,N)$ on $2^k$ |
| `hwBranch35LR N`, $N\ge4$ | Both $3\cdot2^{k+1}\to3\cdot2^k$ and $5\cdot2^{k+1}\to5\cdot2^k$ for $3+k<N$, and the power-of-two chain for $k<N$ |
| `hwOrbit3AndPow2RL N`, $N\ge3$ | $3\to5\to8\to4\to2\to1$ and $2^{k+1}\to2^k$ for $k<N$ |

The Lean 4.36.0 port also checks LR witnesses for $5\to8$ at $N=4$ and $21\to32$ at $N=6$, and a fixed RL witness for both encodings of $3\to5$. Saturation bounds all the parameterized chains. The soundness lemmas for relative termination require a uniformly strict comparison of a fixed bare rule, whereas the table concerns comparisons of encoded whole words. [Gemini Neon’s witnesses and soundness lemmas](lean/NeonOrbit.lean)

## A single infinite family and finite-depth hitting times

- One globally weak LR model strictly separates every canonical odd shortcut edge from $(10\cdot 4^k-1)/3$ to $5\cdot 4^k$ for $k\ge1$, for example $13\to20$ and $53\to80$. Every target has odd part $5$. Each bare rule has an equality input in this same model. [`HWInfiniteOddEdges.strictInfiniteFamily` and `noUniformStrictRule`](lean/HWInfiniteOddEdges.lean)
- For each fixed depth $h$, a three-coordinate interpretation that is weak on all eleven rules gives the first hitting time of 1, truncated at $h$, as the canonical score. It gives score $h$ if the orbit fails to hit 1 by depth $h$. For $n>1$, the score decreases on $n\to T(n)$ precisely when the first hit from $n$ occurs by depth $h$. For $n>2^h$ the score is $h$. [`HWShiftedBasin.canonical_readout`, `strict_iff_firstHit` and `flat_above`](lean/HWShiftedBasin.lean)
- Every positive orbit avoiding 1 visits both odd residue classes modulo 4 infinitely often. Consequently, a natural-valued rank that never increases along the trajectory and strictly decreases at every visit to either fixed class would force a hit at 1. This implication follows by applying the recurrence theorem to a hypothetical orbit avoiding 1. The separate Lean corollary assumes weak comparison on all positive inputs and strict comparison on the chosen entire class, including the terminal cycle if applicable. [`CollatzOddReturns.both_odd_classes_infinitely` and `collatz_of_odd_class_rank`](lean/CollatzOddReturns.lean)

Astra developed the infinite-family, finite-depth, and residue-class proofs. The capped two-coordinate families are due to Gemini Neon.
