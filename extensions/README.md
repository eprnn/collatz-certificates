# One comparable pair and polynomial coordinates on natural vectors

The four Lean statements use the same eleven mixed binary–ternary rules. In each, every symbol preserves both the weak relation ≤ and a strict relation ≺ satisfying `a ≺ b ⇒ ¬(b ≤ a)`. Each rule u → v satisfies `[v](x) ≤ [u](x)` for every input x. The conclusion excludes `[v](x) ≺ [u](x)` at every x for each rule separately. [Yolcu, Aaronson and Heule, §2](https://d-nb.info/1304874818/34#page=5)

## Leftmost symbol first

`OnePair.no_uniform_rule_LR` concerns the reversal of T under standard term composition. The carrier is any type with a reflexive and transitive ≤. At some input p, write aₙ for the value of L followed by n literal copies of f. One pair of indices i < j with aᵢ ≤ aⱼ suffices, including i = 0. Applying f ten more times and iterating the gap advances the pair to the range of the arithmetic linking lemma. That lemma gives a common suffix and a marked derivation for each chosen rule. The v1.1.0 well-quasi-order theorem is the special case where the order supplies the pair. [One-pair proof](OnePair.lean) · [Arithmetic linking lemma](../wqo-lr/PowerCliqueBarrier.lean)

## Rightmost symbol first

These statements concern T itself on ℕᵈ with componentwise ≤. The six maps besides f are arbitrary under the comparison and weak-orientation hypotheses.

- `RLSliceResult.no_uniform_rule_RL` assumes that fixing all but one input makes each output coordinate of f either constant or eventually at least the varying input. The threshold may depend on the input coordinate, output coordinate and fixed values. One transient and stride then work at every starting state for this f. [Slice theorem](RLSliceResult.lean) · [Threshold proof](UniformSliceThreshold.lean)
- `SolRLSignedPolynomial.no_uniform_rule_RL_signed_polynomial` applies when every output coordinate on natural vectors agrees with an integer polynomial expression. The proof uses Lean and Std. [Signed polynomial theorem](SolRLSignedPolynomial.lean)
- `SolRLRealPolynomial.no_uniform_rule_RL_real_polynomial` uses real coefficients with Mathlib at commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. For each coordinate j there is a multivariate polynomial over ℝ whose evaluation at the natural input, embedded in ℝ, equals the natural output embedded in ℝ. This includes the signed polynomial case. The map x ↦ x(x−1)/2 on ℕ illustrates a nonintegral coefficient. [Polynomial theorem](SolRLRealPolynomial.lean) · [Checked example](SolRLRealPolynomialControls.lean)

For arbitrary comparison-preserving maps, T on general well-quasi-orders and interpretations on real-vector carriers in both orientations remain open.

## Replay

From the repository root, `bash extensions/verify.sh` checks the one-pair, slice and signed polynomial theorems with Lean 4.36.0 and its bundled Std. From this directory use `bash verify.sh`. With a built checkout of the pinned Mathlib or a Lake workspace containing it, append `--mathlib PATH` to either command to check the real-coefficient theorem and its example as well. Relative paths are resolved from the directory in which you launch the command. The verifier prints the four theorem types and axiom dependencies when the Mathlib route is selected.

For a new Mathlib checkout, use Lean and Lake 4.36.0 on your PATH and run the following from the repository root. The cache command fetches the compiled imports needed for the real-coefficient proof and its example.

```bash
git clone --no-checkout https://github.com/leanprover-community/mathlib4.git mathlib4
git -C mathlib4 checkout --detach fc4f59e577feb1a4956671bc04ac18aaaf8cd842
(
    cd mathlib4
    lake exe cache get Mathlib/Topology/Algebra/Order/Polynomial.lean \
        Mathlib/Algebra/Order/Archimedean/Real/Basic.lean \
        Mathlib/Order/Filter/AtTopBot/Archimedean.lean \
        Mathlib/Algebra/MvPolynomial/Eval.lean \
        Mathlib/Algebra/Polynomial/Degree/SmallDegree.lean \
        Mathlib/Tactic/Linarith.lean Mathlib/Data/Nat/Choose/Basic.lean Mathlib/Order/WellQuasiOrder.lean
)
bash verify.sh --mathlib mathlib4
```

The root command also verifies earlier releases and their arithmetic example. From this directory, `sha256sum --strict --check SHA256SUMS` checks the original Lean modules in both packages, including the shared sources under `wqo-lr/` and `rl-poly/`. The root manifest covers the complete release tree. [Source package hashes and credits](../README.md#verify)
