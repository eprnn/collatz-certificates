# Lean companion for the Collatz matrix barrier

This project checks the reductions of Corollary 1 for the eleven-rule system and its reversal. `Base` defines the rule list, matrix evaluation, and analytic inputs. `Sanity` checks the definitions on concrete controls. `Part1Core` checks the core-domain reductions. `Part2Unary` checks the unary affine reductions. `Part3Classic` checks the corner, linear and affine, and vector forms. `Part4TopDP` checks the top and essential dependency-pair reductions with no diagonal lower bound. `Corollary1` collects the results supplied by those modules.

The reductions take two propositions as explicit hypotheses. `CollatzT.TheoremA` is boundedness of each blended mean boundary entry for every weak model and every blend parameter (0<\theta<1). `CollatzT.StrictReduction` is the weighted mean-firings implication of Lemmas 2.1 and 2.2, from a uniform positive drop in the stated contexts to a linear lower bound. The manuscript contains the analytic proofs. Lean checks the reductions from these inputs.

Use Lean 4.36.0. The supplied Lake manifest pins Mathlib and its transitive dependencies. With the official toolchain selected, fetch the pinned dependencies and Mathlib build cache, then build:

```sh
lake exe cache get
lake build
```

With those dependencies and artifacts already available under `.lake/packages`, run `lake --no-cache build` from the project directory. A fresh copy of the project sources can reuse that dependency directory while building its own modules from scratch. The project passes `--trust=0` and treats Lean warnings as errors. The printed axiom reports describe kernel dependencies separately from the explicit hypotheses in theorem statements.
