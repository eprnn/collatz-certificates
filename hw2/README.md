# A product-order obstruction for the Collatz system T

**No single rule of the eleven-rule Collatz system T can be strict at every input on ℕ × A when A is a nonempty total preorder.** This is T itself in the standard convention, with the rightmost symbol acting first. The relation on A is reflexive, transitive and total. Weak comparison requires both coordinates to be weakly smaller. Strict comparison requires a strictly smaller natural coordinate and a weakly smaller auxiliary coordinate. All seven symbol maps may be nonlinear and may couple the coordinates. They must preserve both comparisons, and each rule u → v must satisfy `[v](x) ≤ [u](x)` at every input x. Under these assumptions, for each rule there is an input where `[v](x) ≺ [u](x)` fails. In particular this holds on ℕ × ℕ with its Hofbauer–Waldmann comparison. The proof requires no polynomial form or condition on iterates. [Yolcu, Aaronson and Heule, §2](https://d-nb.info/1304874818/34#page=5)

For any auxiliary preorder A, uniform strictness of even one rule would force the auxiliary coordinates of `[1R](p)` and `[2R](p)` to be incomparable at **every** input p. Here 1 and 2 are ternary digit symbols and R is the right boundary. Comparability in either direction at a single input therefore rules out uniform strictness. Incomparability everywhere is only a necessary condition. For unrestricted comparison-preserving maps, the question on ℕᵈ with d ≥ 3 and the question on a general well-quasi-order remain open for T.

This leaves room for strict comparisons between selected encoded words. For every finite cap N ≥ 3, Gemini Neon’s rightmost-first example on ℕ² makes the entire encoded chain 3 → 5 → 8 → 4 → 2 → 1 strict at every base input, while all eleven rules remain weak. Those inequalities evaluate the complete bracketed words at the two ends of each numerical step. Uniform strictness of a rule would require the same bare right- and left-hand sides to compare strictly at every input. [Contextual witness and hypotheses](../orbits.md#capped-two-coordinate-witnesses)

## The two derivations

At a fixed input p, write `z₁ = [1R](p)` and `z₂ = [2R](p)`. Strict preservation on each fibre ℕ × {a} forces the first coordinate of every symbol map to be at least its input’s first coordinate. The three weak rules `fR → R`, `f2 → 1f` and `t1 → 2f` give z₁ ≤ f(z₂) and z₂ ≤ t(z₁). If the auxiliary coordinate of z₁ is weakly below that of z₂, then z₁ ≤ t(z₁). The reverse auxiliary comparison gives z₂ ≤ f(z₂). The corresponding literal derivation inserts two copies of t or two copies of f. In that branch, monotonicity makes the source weakly smaller than the target. Each derivation uses all eleven rules, so a uniformly strict rule would contradict that comparison at its occurrence.

- `Lftff2R →* Lftffff2R` uses 32 literal rewrites.
- `Ltftt1R →* Ltftttt1R` uses 135 literal rewrites.

[Checked derivations and theorem statements](SolRLTwoBranchStandalone.lean) · [Trace lengths and per-rule counts](EXACT-WITNESSES.log)

## Lean statements

All three declarations are in the namespace `SolRLTwoBranch`.

- `no_uniform_rule_RL_of_total_aux` covers ℕ × A for any nonempty total auxiliary preorder.
- `no_uniform_rule_RL_HW2` specializes to the natural square under the Hofbauer–Waldmann comparison.
- `auxiliary_incomparability_of_uniform_rule` gives the necessary condition at every external input for an arbitrary auxiliary preorder.

## Replay

With Lean 4.36.0, run `bash hw2/verify.sh lean` from the repository root or `bash verify.sh lean` from this directory. The file is self-contained and has no explicit imports. Its definitions of the literal rules and rightmost-first evaluation are compiled in isolation from the earlier modules. The verifier checks the file manifest, compiles into a fresh directory with trust zero and warnings as errors, and displays the theorem types. The five axiom reports contain only `propext` and `Quot.sound`.

SHA-256 digests of the original archive and the Lean source follow.

```text
6e0106d6050a9197447851575c362b2b1a1cec3ff1c907c07293b784928f24c8  Collatz-T-RL-HW2-Lean436.zip
37d5a64a5aa34b83bd0c11f5fc705fbe0d02c70a398cd6d510f5c38f22fc6f8f  SolRLTwoBranchStandalone.lean
```

## Earlier work and contributions

Yolcu, Aaronson and Heule introduced T and proved that its termination is equivalent to the Collatz conjecture. Their matrix impossibility theorems concern a unary system. For the mixed-base system and its reversal, Nashida established barriers for natural and arctic matrix interpretations under their respective hypotheses. Kadyrbekov and Kadirbekov studied one-stage natural-affine interpretations in dimensions one and two with both dynamic rules strict. Valbuena proved a first-coordinate offset obstruction for two-dimensional nonnegative real-affine maps under a diagonal lower bound. Chessing234 gives a simplification-order obstruction for accelerated numerical steps. [Yolcu, Aaronson and Heule](https://doi.org/10.1007/s10817-022-09658-8) · [Nashida](https://doi.org/10.5281/zenodo.23397105) · [Kadyrbekov and Kadirbekov](https://doi.org/10.5281/zenodo.22098492) · [Valbuena](https://doi.org/10.5281/zenodo.23025885) · [Chessing234](https://github.com/chessing234/collatz/blob/5907d2342ae461b0dbc605a4fb72bae3e29343da/Collatz/Strategy/Rewriting.lean#L198-L217)

Erno Pirinen directed the investigation. OpenAI GPT-6.2 Sol developed the two-branch proof, found the two derivations and formalized the result in Lean. Anthropic Claude Fable independently checked the argument, found both derivations by a breadth-first search of the literal rules and replayed the source. Anthropic Claude Opus independently replayed the original package, including both checked derivations. Gemini Neon developed the earlier contextual witness. These contributions used AI systems.
