# Exceptional basins of canonical Collatz rewriting

A positive input's complete canonical trajectory omits one of the nine auxiliary rules exactly when it omits **t0 → 1t** or **L0 → Lt**. Every such input reaches 1 within six odd updates. The bound is attained by 9. Among positive odd inputs of ordinary binary length ℓ, the exact numbers of exceptions for ℓ = 1, 2, 3, 4 are **1, 1, 2, 4**. At every ℓ ≥ 5 the count is

\[
e_\ell=5+\left\lfloor\frac{\ell-1}{6}\right\rfloor.
\]

## Trajectories and rules

Use the positive shortcut map, taking n to n/2 at an even source and to (3n+1)/2 at an odd source. Encode the integer by writing its binary expansion without the leading one, replacing 0 and 1 by f and t, and adjoining L and R. Each arithmetic update uses the prescribed canonical rewrite, including the complete carry sweep when the source is odd. Stop at the first visit to 1. At n = 1 the trace is empty. If a trajectory continues forever, omission means that the rule appears in none of its finite guarded prefixes. The theorem quantifies over every positive initial integer and requires no convergence hypothesis.

The six middle rules have left sides f0, f1, f2, t0, t1, t2. The three left-boundary rules have left sides L0, L1, L2. These are the nine auxiliary rules. The two right-boundary rules are fR → R and tR → 2R. The digits 0, 1 and 2 in a rewrite denote ternary digit symbols. The mixed-base system and the canonical simulation are due to Emre Yolcu, Scott Aaronson and Marijn J. H. Heule. [An Automated Approach to the Collatz Conjecture, §3 and §4](https://doi.org/10.1007/s10817-022-09658-8)

**Six and seven refer to different trajectories.** The odd sources 9, 7, 11, 17, 13, 5 give an entire path to 1 omitting t0. In contrast, the odd sources 4865, 3649, 2737, 2053, 385, 289, 217 form a seven-odd-update segment omitting t2. Its next odd source is 163 and the sweep there uses t2. Every segment of eight odd updates uses all nine auxiliary rules, allowing arbitrarily many intervening even updates.

**All eleven rules give the same exceptional inputs.** Here is the arithmetic deduction for the two right-boundary rules. A complete trajectory omits tR exactly when its input is a power of two, since it then reaches 1 by halving alone. All such inputs already omit every auxiliary rule. Every even source above 1 uses fR. From an odd n > 1, write n+1 = 2ᵃu with u odd. After j consecutive odd shortcuts the value is 3ʲ2ᵃ⁻ʲu−1 for 0 ≤ j ≤ a. The first a source values are odd and greater than 1. At j = a the even number 3ᵃu−1 is at least 2, so the next update uses fR. Thus 1 is the only input missing fR throughout. The finite interval check in this packet exercises the eleven-rule deduction with actual literal rewrites. The Lean whole-trajectory theorem is stated for the nine auxiliaries.

Termination of the full eleven-rule system and the Collatz conjecture remain open. This result gives no step toward resolving either question.

The comparison covers YAH’s system and its canonical simulation. A systematic search of citing papers and independently named finite automata for these nine basins was outside its scope.

For the full system, Nashida studied natural and arctic matrix interpretations, Kadyrbekov and Kadirbekov treated low-dimensional natural-affine interpretations with both dynamic rules strict, and Valbuena studied two-dimensional nonnegative real-affine maps with a diagonal lower bound. [Nashida](https://doi.org/10.5281/zenodo.23397105) · [Kadyrbekov–Kadirbekov](https://doi.org/10.5281/zenodo.22098492) · [Valbuena](https://doi.org/10.5281/zenodo.23025885)

## Counts for all positive integers

Write n = 2ʰu with u odd. The first h even updates contribute only fR. Each auxiliary rule is therefore omitted on n exactly when it is omitted on u, as proved by `GapBasin.odd_reduction`. Fixed ordinary bit length ℓ gives one possible lift of each odd exception of length j ≤ ℓ, namely 2^(ℓ−j)u. Consequently the number of exceptions of length ℓ among all positive inputs follows by summing the odd-length counts and is precisely Σ(j=1…ℓ) eⱼ.

The asymptotics below are hand deductions from the Lean count formula. For odd inputs below 2ᴺ there are Σ(ℓ=1…N) eℓ = N²/12 + O(N) exceptions, since eℓ = ℓ/6 + O(1). For all positive inputs below 2ᴺ there are Σ(j=1…N)(N−j+1)eⱼ exceptions. Substituting j/6 gives N(N+1)(N+2)/36 and the bounded per-length error contributes O(N²). Thus the leading term for all inputs is N³/36. Both counts concern omissions on the complete canonical trajectory.

## Evidence in the packet

The 28 predecessor modules are byte-identical to the eight-odd-update replay. Their original SHA-256 digests are recorded in `PREDECESSOR-SHA256SUMS`. Five additional formal modules and one axiom audit follow them in `MODULES`. Their frozen source digests appear in `BASIN-SHA256SUMS`.

- `BasinCore` uses the predecessor window to prove that a checked preimage fixed point recognizes finite avoiding paths to 1. `BasinMachines` checks this property separately for all nine rules and checks the reachable joint machine.
- `BasinCanonical` proves `GapBasin.whole_trajectory`, `omitted_iff_stops`, `odd_reduction`, `exceptional_depth` and `six_sharp`. The latter two establish the six-step upper bound from the odd part and the sharp example.
- `BasinSeed` checks finite initial count vectors against the transition recurrence. `BasinCount` proves `whole_count_by_length`, with `oddsAtLength_spec` and `oddsAtLength_nodup` identifying the enumeration as precisely the odd inputs in each dyadic interval.
- The independent Python pipeline constructs minimized individual automata, computes the reduced rational generating functions for the nine basins and their union, and verifies the matrix recurrences over the rationals. A direct eleven-rule string implementation compares the automata with literal paths on all 16,384 odd starts below 32,768. A second check follows complete paths through 1 for every positive start up to 8,192, tests each right-boundary omission and replays the six- and seven-step sharp examples. Individual formulas and input conventions appear in `INDIVIDUAL-BASINS.md`.

Erno Pirinen directed the investigation. OpenAI GPT-6.2 Astra and OpenAI GPT-6.2 Sol developed the eight-odd-update argument, the finite automata for rule omission, the count recurrence and the Lean connection to literal canonical trajectories. Anthropic Claude Opus independently replayed the source and counted the exceptional odd inputs through bit length 20. These proofs and checks used AI systems. The predecessor certificate supplies the canonical word and trace definitions. [Upstream canonical sources and contributions](https://github.com/eprnn/collatz-certificates/tree/v1.1.0/wqo-lr)

## Reproduction

Requires Lean 4.36.0, Python 3, Bash, GNU sha256sum and cmp. Run from the extracted packet.

```sh
sha256sum --check --quiet SHA256SUMS
bash verify.sh lean
```

The verifier creates a temporary directory, builds every module from its source with an isolated LEAN_PATH, uses `--trust=0` and treats warnings as errors. It audits the eight basin declarations against Lean's standard axioms, regenerates the JSON and the two generated basin Lean sources, checks byte equality and runs the direct controls. It uses no external Lean packages or network access. The expected terminal output is in `REPLAY.txt`.
