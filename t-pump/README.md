# An iterate comparison for binary one precludes uniformly strict Collatz rules

In the original eleven-rule mixed-base Collatz system T, evaluate words from right to left, so I(ab)(x) = I_a(I_b(x)). Write g = Iₜ for the map interpreting the binary digit one. Suppose there are fixed integers K ≥ 0 and d > 0 such that gᴷ(x) ≤ gᴷ⁺ᵈ(x) for every state x, where the exponents denote iteration. Under the order and weak-orientation hypotheses below, no rule of T is uniformly strict. A well-quasi-order alone is outside this right-to-left result.

Let X be nonempty. The weak relation ≤ on X is reflexive and transitive. A second relation ≺ satisfies a ≺ b ⇒ ¬(b ≤ a). Each of the seven symbol maps preserves both relations. Every rule u → v is weakly oriented, meaning I(v)(p) ≤ I(u)(p) for every p in X. Uniform strictness of that rule would mean I(v)(p) ≺ I(u)(p) for every p. The conclusion has one negated universal for each of the eleven rules. The state at which strictness fails may depend on the rule.

The proof chooses i = K + 10 and constructs two closed words L tⁱ w R and L tⁱ⁺ʰᵈ w R, with h > 0 and exactly the same binary suffix w. For each of the eleven rules there is a rewrite path between these same endpoints with a distinguished occurrence of that rule. The odd sweeps after 1, 2 and 5 odd shortcut steps account for the six internal and three left-boundary rules. Odd and even steps supply the two right-boundary rules. Interpreting the common suffix at any state gives one input to the assumed iterate comparison. Weak monotonicity extends that comparison forward between the endpoints. Uniform strictness of the marked rule would give a strict comparison on its occurrence, incompatible with the reverse weak comparison obtained from the two parts of the path.

The main theorem is `SolTPumpBridge.no_uniform_rule`. Its arithmetic lift and rule-by-rule marked paths are formalized in `SolTPumpLift.tOrbitFromGaps` and `SolTPumpCoverage.marked_ones_block`. Lean checks the interpretation obstruction and these witness constructions.

For plain T the unrestricted question about strict rules on a general well-quasi-ordered carrier remains open. Termination of the full system and the Collatz conjecture both remain open. These interpretation results give no step toward proving convergence.

## Related work and contributors

Yolcu, Aaronson and Heule introduced this mixed-base presentation and proved termination for every proper subsystem. For the full system, Nashida proved obstructions for natural and arctic matrix interpretations in both directions. Kadyrbekov and Kadirbekov studied one- and two-dimensional natural-affine interpretations requiring both dynamic rules to be strict. Valbuena studied two-dimensional nonnegative real-affine maps with a diagonal lower bound. The comparison here concerns these named works. [Yolcu–Aaronson–Heule](https://d-nb.info/1304874818/34) · [Nashida](https://doi.org/10.5281/zenodo.23397105) · [Kadyrbekov–Kadirbekov](https://doi.org/10.5281/zenodo.22098492) · [Valbuena](https://doi.org/10.5281/zenodo.23025885)

Erno Pirinen directed the investigation. OpenAI GPT-6.2 Sol developed and formalized the binary-one construction. OpenAI GPT-6.2 Astra developed the earlier arithmetic and marked-path proofs used here, including the right-to-left comparison for the digit f. Anthropic Claude Opus independently rebuilt the proofs and inspected the statement of `SolTPumpBridge.no_uniform_rule`. These proofs and checks used AI systems. [Arithmetic foundation](https://github.com/eprnn/collatz-certificates/releases/tag/v1.1.0) · [Right-to-left foundation](https://github.com/eprnn/collatz-certificates/releases/tag/v1.2.0)

## Replay

Use the official Lean 4.36.0 distribution (commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`), Bash, Python 3 and GNU sha256sum. The verifier checks the source hashes, compiles all 14 modules in fresh object storage with `--trust=0 -DwarningAsError=true`, and checks 6 named axiom reports against Lean’s standard axioms. From the extracted directory, run the commands below. The replay uses the standard library bundled with Lean.

```sh
sha256sum --strict --check --quiet SHA256SUMS
bash verify.sh lean > replay.local.txt
diff -u REPLAY.txt replay.local.txt
```
