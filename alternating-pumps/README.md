# Iterate comparisons for ft and tf preclude uniformly strict Collatz rules

In the original eleven-rule mixed-base Collatz system T, evaluate words from right to left, so I(ab)(x) = I_a(I_b(x)). Choose either binary block ft or tf, where f represents zero and t one. Its map g is respectively I_f ∘ I_t or I_t ∘ I_f. Suppose fixed integers K ≥ 0 and d > 0 satisfy gᴷ(x) ≤ gᴷ⁺ᵈ(x) for every state x. Either block on its own suffices. Under the order and weak-orientation hypotheses below, no rule of T is uniformly strict. A well-quasi-order alone is outside this right-to-left result.

Let X be nonempty. The weak relation ≤ on X is reflexive and transitive. A second relation ≺ satisfies a ≺ b ⇒ ¬(b ≤ a). Each of the seven symbol maps preserves both relations. Every rule u → v is weakly oriented, meaning I(v)(p) ≤ I(u)(p) for every p in X. Uniform strictness of that rule would mean I(v)(p) ≺ I(u)(p) for every p. The conclusion has one negated universal for each of the eleven rules. The state at which strictness fails may depend on the rule.

A second theorem gives a concrete sufficient condition using the single digit t. On ℕ × A × ℕ, let A be a nonempty preorder. Compare the three coordinates componentwise for the weak relation. For the strict relation require a strictly smaller first coordinate and weak comparisons in the other two. All symbol maps preserve both relations and all eleven rules are weakly oriented. Suppose some B ≥ 0 bounds the last coordinate of I_t(p) for every p. Applying I_t strictly decreases each positive last coordinate and weakly increases the middle coordinate at every state. Then no rule is uniformly strict. After B + 1 applications the last coordinate is zero, and preservation of the strict relation implies that I_t weakly increases the first coordinate. The single-digit comparison follows with K = B + 1 and d = 1.

The endpoint words for ft are L (ft)ⁿ 0 w R and L (ft)ⁿ⁺ʰᵈ 0 w R. For tf they are L f (tf)ⁿ 1 w R and L f (tf)ⁿ⁺ʰᵈ 1 w R. Here 0 and 1 are ternary symbols, w is the same binary suffix at both endpoints, and the leading f in the second pair is a binary zero. For every n ≥ 10 and d > 0 the construction gives h > 0 and a suffix w such that for each of the eleven rules there is a path between the two endpoints containing that rule. A carry sweep converts the source to a binary word. The last odd sweep stops at the target ternary digit and fR → R removes the trailing binary zeros. Taking n = K + 10 places the assumed comparison inside the common word context. A uniformly strict marked rule then contradicts compatibility of the two relations.

The main theorems are `SolMixedComparison.no_uniform_rule` and `SolTFiniteContraction.no_uniform_rule`. The alternating words and their marked paths are formalized in `SolMixedPrefix.word` and `SolMixedMarked.allrules`. Lean checks both interpretation obstructions and the witness construction. The bundle includes the single-digit theorem `SolTPumpBridge.no_uniform_rule` used for the product corollary.

For plain T the unrestricted question about strict rules on a general well-quasi-ordered carrier remains open. Termination of the full system and the Collatz conjecture both remain open. These interpretation results give no step toward proving convergence.

## Related work and contributors

Yolcu, Aaronson and Heule introduced this mixed-base presentation and proved termination for every proper subsystem. For the full system, Nashida proved obstructions for natural and arctic matrix interpretations in both directions. Kadyrbekov and Kadirbekov studied one- and two-dimensional natural-affine interpretations requiring both dynamic rules to be strict. Valbuena studied two-dimensional nonnegative real-affine maps with a diagonal lower bound. The comparison here concerns these named works. [Yolcu–Aaronson–Heule](https://d-nb.info/1304874818/34) · [Nashida](https://doi.org/10.5281/zenodo.23397105) · [Kadyrbekov–Kadirbekov](https://doi.org/10.5281/zenodo.22098492) · [Valbuena](https://doi.org/10.5281/zenodo.23025885)

Erno Pirinen directed the investigation. OpenAI GPT-6.2 Sol developed and formalized the binary-one and alternating constructions and the bounded-contraction corollary. OpenAI GPT-6.2 Astra developed the earlier arithmetic and marked-path proofs used here, including the right-to-left comparison for the digit f. Anthropic Claude Opus independently rebuilt the proofs and inspected the statements of `SolMixedComparison.no_uniform_rule` and `SolTFiniteContraction.no_uniform_rule`. These proofs and checks used AI systems. [Arithmetic foundation](https://github.com/eprnn/collatz-certificates/releases/tag/v1.1.0) · [Right-to-left foundation](https://github.com/eprnn/collatz-certificates/releases/tag/v1.2.0)

## Replay

Use the official Lean 4.36.0 distribution (commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`), Bash, Python 3 and GNU sha256sum. The verifier checks the source hashes, compiles all 20 modules in fresh object storage with `--trust=0 -DwarningAsError=true`, and checks 13 named axiom reports against Lean’s standard axioms. From the extracted directory, run the commands below. The replay uses the standard library bundled with Lean.

```sh
sha256sum --strict --check --quiet SHA256SUMS
bash verify.sh lean > replay.local.txt
diff -u REPLAY.txt replay.local.txt
```
